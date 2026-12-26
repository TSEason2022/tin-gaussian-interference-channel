import TIN.Encoding
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Selection of deterministic two-user codes

The input estimates below concern single tests on a transmitted word
or an independent competitor. We allow arbitrary real scores, including
likelihood ratios, on measurable alphabets. The physical channel, noise,
and finite-message decoder laws are parameters of the experiment.
-/

namespace TIN.RandomCode

noncomputable section
open MeasureTheory ProbabilityTheory Filter Encoding
open scoped Topology

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {M N : ℕ}

/-- Unit first moment of a likelihood score under the product of the word
and output laws. The condition uses no paired, transmitted observation. -/
def UnitMoment (μ : Measure Ω) (X Y : Ω → E) (score : E × E → ℝ) : Prop :=
  let ν := (μ.map X).prod (μ.map Y)
  Integrable score ν ∧ (∫ p, score p ∂ν) ≤ 1

/-- Independence identifies the law in the false-alarm term. Markov's
inequality then gives 1/T with no channel-specific distribution assumption. -/
theorem competitor {X Y : Ω → E} {score : E × E → ℝ} {T : ℝ}
    (hx : Measurable X) (hy : Measurable Y) (hind : IndepFun X Y μ)
    (hs : Measurable score) (hs₀ : ∀ p, 0 ≤ score p)
    (hm : UnitMoment μ X Y score) (ht : 0 < T) :
    μ.real {ω | T ≤ score (X ω, Y ω)} ≤ 1 / T := by
  let ν := (μ.map X).prod (μ.map Y)
  have hmap : μ.map (fun ω => (X ω, Y ω)) = ν :=
    hind.map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable
  have hset : MeasurableSet {p | T ≤ score p} :=
    measurableSet_le measurable_const hs
  have he : μ.real {ω | T ≤ score (X ω, Y ω)} = ν.real {p | T ≤ score p} := by
    rw [measureReal_def, measureReal_def, ← hmap, Measure.map_apply (hx.prodMk hy) hset]
    rfl
  rw [he, le_div_iff₀ ht, mul_comm]
  exact (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hs₀) hm.1 T).trans hm.2

/-- Two independent lists of codewords and one channel noise vector.
The two lists need not have the same word distribution. -/
def draw (X : Fin M → Ω → E) (W : Fin N → Ω → E) (Z : Ω → E) :
    Fin M ⊕ (Fin N ⊕ Unit) → Ω → E :=
  Sum.elim X (Sum.elim W (fun _ => Z))

omit [IsProbabilityMeasure μ] in
/-- The unused codeword is independent of the actual observation.
Both transmitted words and the channel noise enter the observation. -/
theorem unused_independent {X : Fin M → Ω → E} {W : Fin N → Ω → E} {Z : Ω → E}
    (hdraw : iIndepFun (draw X W Z) μ) (hmeas : ∀ i, Measurable (draw X W Z i))
    {ch : E × E × E → E} (hc : Measurable ch) {j i : Fin M} (hji : j ≠ i) (k : Fin N) :
    IndepFun (X j) (fun ω => ch (X i ω, W k ω, Z ω)) μ := by
  let S : Finset (Fin M ⊕ (Fin N ⊕ Unit)) := {.inl j}
  let U : Finset (Fin M ⊕ (Fin N ⊕ Unit)) := {.inl i, .inr (.inl k), .inr (.inr ())}
  have hd : Disjoint S U := by simp [S, U, hji]
  let j' : S := ⟨.inl j, by simp [S]⟩
  let i' : U := ⟨.inl i, by simp [U]⟩
  let k' : U := ⟨.inr (.inl k), by simp [U]⟩
  let z' : U := ⟨.inr (.inr ()), by simp [U]⟩
  have hleft : Measurable (fun f : S → E => f j') := measurable_pi_apply j'
  have hright : Measurable (fun f : U → E => ch (f i', f k', f z')) :=
    hc.comp ((measurable_pi_apply i').prodMk
      ((measurable_pi_apply k').prodMk (measurable_pi_apply z')))
  exact (hdraw.indepFun_finset S U hd hmeas).comp hleft hright

/-- For fixed transmitted messages, unique acceptance forces correct
decoding. Any tie-breaking rule is allowed. -/
theorem receiver_union {X : Fin M → Ω → E} {Y : Ω → E} {guess : Ω → Fin M}
    {score : E × E → ℝ} {T δ : ℝ} (i : Fin M)
    (hx : ∀ j, Measurable (X j)) (hy : Measurable Y)
    (hs : Measurable score) (hs₀ : ∀ p, 0 ≤ score p) (ht : 0 < T)
    (hdec : ∀ ω, T ≤ score (X i ω, Y ω) →
      (∀ j, j ≠ i → score (X j ω, Y ω) < T) → guess ω = i)
    (hmiss : μ.real {ω | score (X i ω, Y ω) < T} ≤ δ)
    (hwrong : ∀ j, j ≠ i → IndepFun (X j) Y μ ∧ UnitMoment μ (X j) Y score) :
    μ.real {ω | guess ω ≠ i} ≤ δ + ((M - 1 : ℕ) : ℝ) * (1 / T) := by
  let J := Finset.univ.erase i
  let hit := fun j => {ω | T ≤ score (X j ω, Y ω)}
  let miss := {ω | score (X i ω, Y ω) < T}
  have hsub : {ω | guess ω ≠ i} ⊆ miss ∪ ⋃ j ∈ J, hit j := by
    intro ω hω
    by_cases hi : score (X i ω, Y ω) < T
    · exact .inl hi
    right
    by_contra h
    apply hω
    apply hdec ω (le_of_not_gt hi)
    intro j hj
    exact lt_of_not_ge fun hj' => h (Set.mem_iUnion₂.mpr
      ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩, hj'⟩)
  apply (measureReal_mono hsub).trans
  apply (measureReal_union_le _ _).trans
  refine add_le_add hmiss ((measureReal_biUnion_finset_le J hit).trans ?_)
  have hc : J.card = M - 1 := by simp [J]
  rw [← hc, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun j hj => ?_
  obtain ⟨hi,hm⟩ := hwrong j (Finset.mem_erase.mp hj).1
  exact competitor (hx j) hy hi hs hs₀ hm ht

/-- Combine independence and the union bound for one receiver.
A second application interchanges the books at the other receiver. -/
theorem two_book_union {X : Fin M → Ω → E} {W : Fin N → Ω → E} {Z : Ω → E}
    (hdraw : iIndepFun (draw X W Z) μ) (hmeas : ∀ j, Measurable (draw X W Z j))
    {ch : E × E × E → E} (hc : Measurable ch)
    {score : E × E → ℝ} {T δ : ℝ} (hs : Measurable score) (hs₀ : ∀ p, 0 ≤ score p)
    (ht : 0 < T) (i : Fin M) (k : Fin N) (guess : Ω → Fin M) :
    let Y := fun ω => ch (X i ω, W k ω, Z ω)
    (∀ ω, T ≤ score (X i ω, Y ω) →
      (∀ j, j ≠ i → score (X j ω, Y ω) < T) → guess ω = i) →
    μ.real {ω | score (X i ω, Y ω) < T} ≤ δ →
    (∀ j, j ≠ i → UnitMoment μ (X j) Y score) →
    μ.real {ω | guess ω ≠ i} ≤ δ + ((M - 1 : ℕ) : ℝ) * (1 / T) := by
  intro Y hdec hmiss hm
  have hx : ∀ j, Measurable (X j) := fun j => hmeas (.inl j)
  have hw : Measurable (W k) := hmeas (.inr (.inl k))
  have hz : Measurable Z := hmeas (.inr (.inr ()))
  have hy : Measurable Y := hc.comp ((hx i).prodMk (hw.prodMk hz))
  exact receiver_union i hx hy hs hs₀ ht hdec hmiss fun j hj =>
    ⟨unused_independent hdraw hmeas hc hj k, hm j hj⟩

/-- The finite decoder error is the uniform average over the two independent
messages of one minus the conditional success probability. -/
theorem error_eq (D : Decoder M N) (hm : 0 < M) (hn : 0 < N) :
    (D.table hm hn).error = (1 / (M : ℝ)) *
      ∑ i, (1 / (N : ℝ)) * ∑ k, (1 - D.prob i k i) := by
  have hn' : 0 < (N : ℝ) := Nat.cast_pos.mpr hn
  let J := D.table hm hn
  rw [Fano.Joint.error, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (∑ j, if i = j then (0:ℝ) else J.p i j) + J.p i i = 1 / (M:ℝ) := by
    rw [← J.uniform i]
    have hi : (∑ j, if i = j then J.p i j else 0) = J.p i i := by simp
    rw [← hi, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j <;> simp [hij]
  rw [show (∑ j, if i = j then (0:ℝ) else J.p i j) = 1 / (M:ℝ) - J.p i i from
    eq_sub_of_add_eq e]
  simp only [J, Decoder.table, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, mul_sub, one_div_mul_cancel hn'.ne']

omit [IsProbabilityMeasure μ] in
/-- Uniform averaging preserves an upper bound on the expectation. -/
private theorem average {δ : ℝ} (hm : 0 < M)
    (f : Fin M → Ω → ℝ) (hf : ∀ i, Integrable (f i) μ ∧ (∫ ω, f i ω ∂μ) ≤ δ) :
    let a := fun ω => (1 / (M:ℝ)) * ∑ i, f i ω
    Integrable a μ ∧ (∫ ω, a ω ∂μ) ≤ δ := by
  intro a
  have hm' : 0 < (M : ℝ) := Nat.cast_pos.mpr hm
  have hint : ∀ i ∈ Finset.univ, Integrable (f i) μ := fun i _ => (hf i).1
  refine ⟨(integrable_finsetSum Finset.univ hint).const_mul _, ?_⟩
  unfold a
  rw [integral_const_mul, integral_finsetSum _ hint]
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    (fun i (_ : i ∈ Finset.univ) => (hf i).2)) (one_div_pos.mpr hm').le).trans
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, one_div_mul_cancel hm'.ne', one_mul]

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} [IsProbabilityMeasure ν]

/-- Average over the independent channel noise for each fixed pair of books,
then integrate over the book distribution using the product measure. -/
theorem error_moment (D : Ω → Decoder M N) (hm : 0 < M) (hn : 0 < N)
    (guess : Fin M → Fin N → Ω × Z → Fin M) (hguess : ∀ i k, Measurable (guess i k))
    (hmatch : ∀ ω i k, (D ω).prob i k i = ν.real {z | guess i k (ω,z) = i})
    {δ : ℝ} (hb : ∀ i k, (μ.prod ν).real {x | guess i k x ≠ i} ≤ δ) :
    Integrable (fun ω => ((D ω).table hm hn).error) μ ∧
      (∫ ω, ((D ω).table hm hn).error ∂μ) ≤ δ := by
  simp_rw [error_eq]
  apply average hm
  intro i
  apply average hn
  intro k
  let B := {x | guess i k x ≠ i}
  have hmB : MeasurableSet B := (measurableSet_eq_fun (hguess i k) measurable_const).compl
  have he : (fun ω => 1 - (D ω).prob i k i) = fun ω => ν.real (Prod.mk ω ⁻¹' B) := by
    funext ω
    rw [hmatch]
    have hs : MeasurableSet {z | guess i k (ω,z) = i} :=
      measurableSet_eq_fun ((hguess i k).comp measurable_prodMk_left) measurable_const
    change 1 - _ = ν.real {z | guess i k (ω,z) = i}ᶜ
    rw [measureReal_compl hs, probReal_univ]
  rw [he]
  refine ⟨Measure.integrable_measure_prodMk_left hmB (by finiteness), ?_⟩
  have eq : (∫ ω, ν.real (Prod.mk ω ⁻¹' B) ∂μ) = (μ.prod ν).real B := by
    simp only [measureReal_def, Measure.prod_apply hmB]
    exact integral_toReal (measurable_measure_prodMk_left hmB).aemeasurable
      (Eventually.of_forall fun _ => measure_lt_top _ _)
  exact eq.trans_le (hb i k)

/-- A first-moment bound on the union of the two budget violations.
Positive tolerances separate nominal ensemble powers from the budgets.
The dominating random quantities may, for example, be squared deviations. -/
theorem budget_violations (w : Ω → Trial) {P Q a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {U V : Ω → ℝ} (hiU : Integrable U μ) (hiV : Integrable V μ)
    (hU : ∀ ω, 0 ≤ U ω) (hV : ∀ ω, 0 ≤ V ω)
    (hgood : ∀ ω, U ω < a → V ω < b → (w ω).Budget P Q) :
    μ.real {ω | ¬ (w ω).Budget P Q} ≤ (∫ ω, U ω ∂μ) / a + (∫ ω, V ω ∂μ) / b := by
  have hsub : {ω | ¬ (w ω).Budget P Q} ⊆ {ω | a ≤ U ω} ∪ {ω | b ≤ V ω} := by
    intro ω h
    exact or_iff_not_imp_left.mpr fun hu =>
      le_of_not_gt fun hv => h (hgood ω (lt_of_not_ge hu) hv)
  apply (measureReal_mono hsub).trans
  apply (measureReal_union_le _ _).trans
  apply add_le_add
  · rw [le_div_iff₀ ha, mul_comm]
    exact mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hU) hiU a
  · rw [le_div_iff₀ hb, mul_comm]
    exact mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hV) hiV b

/-- One common pair of deterministic books meets both budgets and both
error requirements. The books need not have independent error events, or
error events independent of power. -/
theorem deterministic (w : Ω → Trial) {P Q ε β δ₁ δ₂ : ℝ}
    (hε : 0 < ε)
    (hbudget : μ.real {ω | ¬ (w ω).Budget P Q} ≤ β)
    (h₁ : Integrable (fun ω => (w ω).first.error) μ ∧
      (∫ ω, (w ω).first.error ∂μ) ≤ δ₁)
    (h₂ : Integrable (fun ω => (w ω).second.error) μ ∧
      (∫ ω, (w ω).second.error ∂μ) ≤ δ₂)
    (hslack : δ₁ + δ₂ < ε * (1 - β)) :
    ∃ ω, (w ω).Budget P Q ∧ (w ω).code.error ≤ ε := by
  let err := fun ω => (w ω).first.error + (w ω).second.error
  have hn : ∀ ω, 0 ≤ err ω := fun ω =>
    add_nonneg (w ω).first.error_mem.1 (w ω).second.error_mem.1
  have hint : Integrable err μ := h₁.1.add h₂.1
  have hi : (∫ ω, err ω ∂μ) ≤ δ₁ + δ₂ := by
    unfold err
    rw [integral_add h₁.1 h₂.1]
    exact add_le_add h₁.2 h₂.2
  have ht : μ.real {ω | ε ≤ err ω} < 1 - β := by
    rw [← mul_lt_mul_iff_right₀ hε]
    exact (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hn) hint ε).trans_lt
      (hi.trans_lt hslack)
  by_contra! h
  have hsub : Set.univ ⊆ {ω | ¬ (w ω).Budget P Q} ∪ {ω | ε ≤ err ω} := by
    intro ω _
    by_cases hb : (w ω).Budget P Q
    · right
      apply (h ω hb).le.trans
      exact max_le (le_add_of_nonneg_right (w ω).second.error_mem.1)
        (le_add_of_nonneg_left (w ω).first.error_mem.1)
    · exact Or.inl hb
  have hh := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)
  rw [probReal_univ] at hh
  linarith only [ht, hbudget, hh]

end
end TIN.RandomCode
