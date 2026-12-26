import TIN.CodeAchieve

/-!
# Two random books with general word distributions and threshold scores

A draw from either word law may have arbitrary dependence between its
coordinates. Only the words, the books and the channel noise are drawn
independently. We keep the physical Gaussian channel and its signed gains.
-/

namespace TIN.BlockBooks

noncomputable section

open MeasureTheory ProbabilityTheory PhysicalCode Encoding RandomCode
open scoped ENNReal
open CodeBooks (Books X W Z meas_X meas_W meas_Z draw_meas draw_swap_meas)
abbrev received {n : ℕ} := CodeAchieve.received (n := n)

/-- Independent draws of whole words from the two probability measures. -/
def law (n M N : ℕ) (p q : Measure (Space n)) : Measure (Books n M N) :=
  (Measure.pi fun _ : Fin M => p).prod (Measure.pi fun _ : Fin N => q)

instance law_prob (n M N : ℕ) (p q : Measure (Space n))
    [IsProbabilityMeasure p] [IsProbabilityMeasure q] :
    IsProbabilityMeasure (law n M N p q) := by
  unfold law
  infer_instance

abbrev sample (n M N : ℕ) (p q : Measure (Space n)) :=
  (law n M N p q).prod (stdGaussian (Space n))

/-- Joint distribution of the transmitted words and the noise. -/
def sent (n : ℕ) (p q : Measure (Space n)) :=
  p.prod (q.prod (stdGaussian (Space n)))

/-- Probability that the transmitted word fails the test. -/
def miss (n : ℕ) (p q : Measure (Space n)) (g : ℝ)
    (R : Space n × Space n → ℝ) (T : ℝ) :=
  (sent n p q).real {t | R (t.1, received g t) < T}

variable {n M N : ℕ}

section
variable (p q : Measure (Space n)) [IsProbabilityMeasure p] [IsProbabilityMeasure q]

omit [IsProbabilityMeasure p] in
theorem fst_law :
    (law n M N p q).map Prod.fst = Measure.pi (fun _ : Fin M => p) := by
  simp [law]

theorem snd_law :
    (law n M N p q).map Prod.snd = Measure.pi (fun _ : Fin N => q) := by
  simp [law]

theorem word_X (i : Fin M) :
    (law n M N p q).map (fun ω => ω.1 i) = p := by
  rw [show (fun ω : Books n M N => ω.1 i) = Function.eval i ∘ Prod.fst by rfl,
    ← Measure.map_map (measurable_pi_apply _) measurable_fst, fst_law]
  exact (measurePreserving_eval _ i).map_eq

theorem word_W (k : Fin N) :
    (law n M N p q).map (fun ω => ω.2 k) = q := by
  rw [show (fun ω : Books n M N => ω.2 k) = Function.eval k ∘ Prod.snd by rfl,
    ← Measure.map_map (measurable_pi_apply _) measurable_snd, snd_law]
  exact (measurePreserving_eval _ k).map_eq

theorem map_X (i : Fin M) :
    (sample n M N p q).map (X i) = p := by
  have hm : Measurable (fun ω : Books n M N => ω.1 i) :=
    (measurable_pi_apply _).comp measurable_fst
  rw [show X (n := n) (N := N) i = (fun ω : Books n M N => ω.1 i) ∘ Prod.fst by rfl,
    ← Measure.map_map hm measurable_fst]
  simp [sample, word_X]

theorem map_W (k : Fin N) :
    (sample n M N p q).map (W k) = q := by
  have hm : Measurable (fun ω : Books n M N => ω.2 k) :=
    (measurable_pi_apply _).comp measurable_snd
  rw [show W (n := n) (M := M) k = (fun ω : Books n M N => ω.2 k) ∘ Prod.fst by rfl,
    ← Measure.map_map hm measurable_fst]
  simp [sample, word_W]

theorem map_Z :
    (sample n M N p q).map Z = stdGaussian (Space n) := by
  change (sample n M N p q).map Prod.snd = _
  simp [sample]

end

/-- Finite rectangular events factor under the product law of the
codebooks and the independent channel noise. -/
theorem indep (n M N : ℕ) (p q : Measure (Space n))
    [IsProbabilityMeasure p] [IsProbabilityMeasure q] :
    iIndepFun (RandomCode.draw X W Z) (sample n M N p q) := by
  let f := RandomCode.draw (X (n := n) (M := M) (N := N)) W Z
  have hm : ∀ j, Measurable (f j) := draw_meas
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun j => (hm j).aemeasurable)]
  symm
  apply Measure.pi_eq
  intro s hs
  have he : (fun ω j => f j ω) ⁻¹' Set.univ.pi s =
      (Set.univ.pi (fun i : Fin M => s (.inl i)) ×ˢ
       Set.univ.pi (fun k : Fin N => s (.inr (.inl k)))) ×ˢ s (.inr (.inr ())) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
    constructor
    · intro h
      exact ⟨⟨fun i => h (.inl i), fun k => h (.inr (.inl k))⟩, h (.inr (.inr ()))⟩
    · rintro ⟨⟨hx, hw⟩, hz⟩ (i | k | u)
      · exact hx i
      · exact hw k
      · exact hz
  rw [Measure.map_apply (measurable_pi_iff.mpr hm) (.univ_pi hs), he,
    Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [Fintype.prod_unique, f, RandomCode.draw, Sum.elim_inl, Sum.elim_inr, map_X, map_W, map_Z]
  rw [sample, law, Measure.prod_prod, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, mul_assoc]

private def swapIndex : Fin N ⊕ (Fin M ⊕ Unit) → Fin M ⊕ (Fin N ⊕ Unit) :=
  Sum.elim (fun k => .inr (.inl k)) (Sum.elim Sum.inl (fun u => .inr (.inr u)))

/-- Swapping the roles of the two books only relabels the independent
family. The underlying probability space stays the same. -/
theorem indep_swap (n M N : ℕ) (p q : Measure (Space n))
    [IsProbabilityMeasure p] [IsProbabilityMeasure q] :
    iIndepFun (RandomCode.draw W X Z) (sample n M N p q) := by
  have hi : Function.Injective (swapIndex (M := M) (N := N)) := by
    apply Function.LeftInverse.injective (g := swapIndex)
    rintro (i | k | u) <;> rfl
  have he : RandomCode.draw (W (n := n) (M := M) (N := N)) X Z =
      fun j => RandomCode.draw X W Z (swapIndex j) := by
    funext j
    rcases j with i | k | u <;> rfl
  rw [he]
  exact (indep n M N p q).precomp hi

private theorem map_draw {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {x : Fin M → Ω → E} {w : Fin N → Ω → E} {z : Ω → E}
    (hi : iIndepFun (RandomCode.draw x w z) μ)
    (hm : ∀ j, Measurable (RandomCode.draw x w z j)) (i : Fin M) (k : Fin N) :
    μ.map (fun ω => (x i ω, w k ω, z ω)) =
      (μ.map (x i)).prod ((μ.map (w k)).prod (μ.map z)) := by
  have hx : Measurable (x i) := hm (.inl i)
  have hw : Measurable (w k) := hm (.inr (.inl k))
  have hz : Measurable z := hm (.inr (.inr ()))
  have ht : IndepFun (x i) (fun ω => (w k ω, z ω)) μ :=
    (hi.indepFun_prodMk hm (.inr (.inl k)) (.inr (.inr ())) (.inl i)
      (by simp) (by simp)).symm
  have hp : IndepFun (w k) z μ :=
    hi.indepFun (i := .inr (.inl k)) (j := .inr (.inr ())) (by simp)
  rw [ht.map_prod_eq_prod_map_map hx.aemeasurable (hw.prodMk hz).aemeasurable,
    hp.map_prod_eq_prod_map_map hw.aemeasurable hz.aemeasurable]


section
variable (p q : Measure (Space n)) [IsProbabilityMeasure p] [IsProbabilityMeasure q]

/-- Joint law of the transmitted words and noise at the first receiver. -/
theorem map_triple (i : Fin M) (k : Fin N) :
    (sample n M N p q).map (fun ω => (X i ω, W k ω, Z ω)) = sent n p q := by
  rw [map_draw (indep n M N p q) draw_meas i k, map_X, map_W, map_Z]
  rfl

/-- Joint law at the second receiver, with its desired word first. -/
theorem map_triple_swap (i : Fin M) (k : Fin N) :
    (sample n M N p q).map (fun ω => (W k ω, X i ω, Z ω)) = sent n q p := by
  rw [map_draw (indep_swap n M N p q) draw_swap_meas k i, map_W, map_X, map_Z]
  rfl

end

/-- The normalization used in the false-alarm estimate concerns an
independent word and observation. The paired law is used only in `miss`. -/
structure Test (p q : Measure (Space n)) (g : ℝ)
    (R : Space n × Space n → ℝ) : Prop where
  meas : Measurable R
  nonneg : ∀ z, 0 ≤ R z
  moment :
    let ν := p.prod ((sent n p q).map (received g))
    Integrable R ν ∧ (∫ z, R z ∂ν) ≤ 1

/-- Fixed-candidate normalization implies independent-product normalization
for any probability distribution of the candidate word. -/
theorem product_moment {R : Space n × Space n → ℝ} {ξ : Measure (Space n)}
    [IsProbabilityMeasure ξ] (hR : Measurable R) (h0 : ∀ z, 0 ≤ R z)
    (hm : ∀ x, Integrable (fun y => R (x,y)) ξ ∧ (∫ y, R (x,y) ∂ξ) = 1)
    (μ : Measure (Space n)) [IsProbabilityMeasure μ] :
    Integrable R (μ.prod ξ) ∧ (∫ z, R z ∂μ.prod ξ) = 1 := by
  have h1 (x) := (hm x).2
  have hi : Integrable R (μ.prod ξ) := by
    refine (integrable_prod_iff hR.aestronglyMeasurable).mpr
      ⟨ae_of_all _ (fun x => (hm x).1), ?_⟩
    simp only [Real.norm_eq_abs, abs_of_nonneg (h0 _), h1]
    exact integrable_const _
  refine ⟨hi, ?_⟩
  rw [integral_prod R hi]
  simp [h1]

@[fun_prop] theorem measurable_received (g : ℝ) : Measurable (received (n := n) g) := by
  unfold received CodeAchieve.received
  fun_prop

instance sent_prob (n : ℕ) (p q : Measure (Space n))
    [IsProbabilityMeasure p] [IsProbabilityMeasure q] :
    IsProbabilityMeasure (sent n p q) := by
  unfold sent
  infer_instance

instance received_prob (p q : Measure (Space n)) [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (g : ℝ) : IsProbabilityMeasure ((sent n p q).map (received g)) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_received g).aemeasurable).mpr inferInstance

theorem Test.of_normalized {p q : Measure (Space n)}
    [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {g : ℝ} {R : Space n × Space n → ℝ} (hR : Measurable R) (h0 : ∀ z, 0 ≤ R z)
    (hm : ∀ x, Integrable (fun y => R (x,y)) ((sent n p q).map (received g)) ∧
      (∫ y, R (x,y) ∂(sent n p q).map (received g)) = 1) :
    Test p q g R := by
  have h := product_moment hR h0 hm p
  exact ⟨hR, h0, h.1, h.2.le⟩

variable {p q : Measure (Space n)} {R : Space n × Space n → ℝ} {g T P Q ε : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- For fixed messages, the transmitted triple determines the observation.
An unused word is independent of that triple and has marginal law p. -/
theorem pair_error (X : Fin M → Ω → Space n) (W : Fin N → Ω → Space n) (Z : Ω → Space n)
    (hi : iIndepFun (draw X W Z) μ) (hmeas : ∀ j, Measurable (draw X W Z j))
    (hR : Test p q g R) (ht : 0 < T) (i : Fin M) (k : Fin N)
    (hlaw : μ.map (fun ω => (X i ω, W k ω, Z ω)) = sent n p q)
    (hbook : ∀ j, μ.map (X j) = p) (guess : Ω → Fin M) :
    let Y := fun ω => received g (X i ω, W k ω, Z ω)
    (∀ ω, T ≤ R (X i ω, Y ω) →
      (∀ j, j ≠ i → R (X j ω, Y ω) < T) → guess ω = i) →
    μ.real {ω | guess ω ≠ i} ≤ miss n p q g R T + ((M - 1 : ℕ) : ℝ) * (1 / T) := by
  intro Y hdec
  have hc := measurable_received (n := n) g
  have hx : Measurable (X i) := hmeas (.inl i)
  have hw : Measurable (W k) := hmeas (.inr (.inl k))
  have hz : Measurable Z := hmeas (.inr (.inr ()))
  have htr := hx.prodMk (hw.prodMk hz)
  refine two_book_union hi hmeas hc hR.meas hR.nonneg ht i k guess hdec ?_ ?_
  · have hs : MeasurableSet {t : Space n × Space n × Space n |
        R (t.1, received g t) < T} :=
      measurableSet_lt (hR.meas.comp (measurable_fst.prodMk hc)) measurable_const
    unfold miss
    rw [measureReal_def, measureReal_def, ← hlaw, Measure.map_apply htr hs]
    exact le_rfl
  · intro j _
    have hY : μ.map Y = (sent n p q).map (received g) := by
      change μ.map (received g ∘ (fun ω => (X i ω, W k ω, Z ω))) = _
      rw [← Measure.map_map hc htr, hlaw]
    change UnitMoment μ (X j) Y R
    unfold UnitMoment
    rw [hY, hbook]
    exact hR.moment

open ThresholdDecoder

/-- Average the conditional decoding error over both messages, the codebooks
and the additive noise. Both receivers can use the same underlying space. -/
theorem receiver_error (x : Ω → Fin M → Space n) (y : Ω → Fin N → Space n)
    (hx : Measurable x) (hy : Measurable y)
    (hi : iIndepFun (draw (fun i ω => x ω.1 i) (fun k ω => y ω.1 k) Prod.snd)
      (μ.prod (stdGaussian (Space n))))
    (hR : Test p q g R) (ht : 0 < T) (hm : 0 < M) (hn : 0 < N)
    (htr : ∀ i k, (μ.prod (stdGaussian (Space n))).map
      (fun ω => (x ω.1 i, y ω.1 k, ω.2)) = sent n p q)
    (hbook : ∀ j, (μ.prod (stdGaussian (Space n))).map (fun ω => x ω.1 j) = p) :
    let D := fun ω => ThresholdDecoder.decoder hm (x ω) (y ω) g R T
    let f := fun ω => ((D ω).table hm hn).error
    Integrable f μ ∧ (∫ ω, f ω ∂μ) ≤ miss n p q g R T + ((M - 1 : ℕ) : ℝ) * (1 / T) := by
  intro D f
  let X := fun (i : Fin M) (ω : Ω × Space n) => x ω.1 i
  let W := fun (k : Fin N) (ω : Ω × Space n) => y ω.1 k
  let Y := fun i k (ω : Ω × Space n) => received g (X i ω, W k ω, ω.2)
  have hX (j) : Measurable (X j) := (measurable_pi_apply _).comp (hx.comp measurable_fst)
  have hW (k) : Measurable (W k) := (measurable_pi_apply _).comp (hy.comp measurable_fst)
  have hY (i k) : Measurable (Y i k) :=
    (measurable_received g).comp ((hX i).prodMk ((hW k).prodMk measurable_snd))
  have hmeas : ∀ j, Measurable (draw X W Prod.snd j) := by
    rintro (j | k | _)
    · exact hX j
    · exact hW k
    · exact measurable_snd
  let decide := fun i k (ω : Ω × Space n) => guess hm (x ω.1) R T (Y i k ω)
  refine error_moment (ν := stdGaussian (Space n)) D hm hn decide ?_ ?_ ?_
  · intro i k
    exact measurable_guess_comp (x := fun ω : Ω × Space n => x ω.1) hm T hX (hY i k) hR.meas
  · exact fun ω i k => prob_eq hm (x ω) (y ω) g T hR.meas i k i
  · intro i k
    refine pair_error X W Prod.snd hi hmeas hR ht i k (htr i k) hbook (decide i k) ?_
    exact fun ω => guess_unique hm (x ω.1) R T i (Y i k ω)

/-- One pair of deterministic codebooks satisfies both energy budgets and
both receiver error limits. The selected trial retains both message counts. -/
theorem one_shot [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (g₁ g₂ : ℝ) {T₁ T₂ β : ℝ} {R₁ R₂ : Space n × Space n → ℝ}
    (h₁ : Test p q g₂ R₁) (h₂ : Test q p g₁ R₂)
    (hn : 0 < n) (hm : 0 < M) (hk : 0 < N) (ht₁ : 0 < T₁) (ht₂ : 0 < T₂)
    (he : 0 < ε)
    (hb : (law n M N p q).real {ω | ¬
        ((∑ i, ∑ t, (ω.1 i t)^2) ≤ M * (n * P) ∧
         (∑ j, ∑ t, (ω.2 j t)^2) ≤ N * (n * Q))} ≤ β)
    (hslack : (miss n p q g₂ R₁ T₁ + ((M - 1 : ℕ) : ℝ) * (1 / T₁)) +
      (miss n q p g₁ R₂ T₂ + ((N - 1 : ℕ) : ℝ) * (1 / T₂)) < ε * (1 - β)) :
    ∃ w : Trial, Realizes g₁ g₂ w ∧ w.Budget P Q ∧ w.n = n ∧ w.code.error ≤ ε ∧
      w.code.rate = (Real.log M + Real.log N) / n ∧ w.M = M ∧ w.N = N := by
  let w := fun ω : Books n M N =>
    ThresholdDecoder.trial hn hm hk ω.1 ω.2 g₁ g₂ R₁ R₂ T₁ T₂
  let ν := law n M N p q
  have hbudget : ν.real {ω | ¬ (w ω).Budget P Q} ≤ β := hb
  have he₁ := receiver_error (μ := ν) (n := n) (M := M) (N := N)
    Prod.fst Prod.snd measurable_fst measurable_snd
    (indep n M N p q) h₁ ht₁ hm hk (map_triple p q) (map_X p q)
  have he₂ := receiver_error (μ := ν) (n := n) (M := N) (N := M)
    Prod.snd Prod.fst measurable_snd measurable_fst
    (indep_swap n M N p q) h₂ ht₂ hk hm (fun k i => map_triple_swap p q i k) (map_W p q)
  obtain ⟨ω, hbw, herr⟩ := deterministic (μ := ν) w he hbudget he₁ he₂ hslack
  exact ⟨w ω, trial_realizes hn hm hk ω.1 ω.2 g₁ g₂ T₁ T₂ h₁.meas h₂.meas,
    hbw, rfl, herr, rfl, rfl, rfl⟩


end
end TIN.BlockBooks
