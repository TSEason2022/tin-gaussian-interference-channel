import TIN.ThresholdDecoder
import TIN.MessageCount
import TIN.CodeMiss
import TIN.RandomCode
import TIN.CodeScore
import TIN.CodeBooks
import TIN.CodeBudget
import TIN.CodeShare
import TIN.CodeConcat

/-!
# Achievability in the physical Gaussian experiment

We evaluate the threshold decoder averaged over independent message words
and standard Gaussian noise. The same pair of books must work at both
receivers and satisfy both power constraints.
-/

namespace TIN.CodeAchieve

open MeasureTheory ProbabilityTheory PhysicalCode KernelDPI Filter Encoding
open CodeScore RandomCode
noncomputable section

variable {n M N : ℕ} {p q P Q ε T : ℝ}

/-- Distribution of the actual transmitted words and this receiver's noise. -/
def sent (n : ℕ) (p q : ℝ) :=
  (white (Space n) p).prod ((white (Space n) q).prod (stdGaussian (Space n)))

/-- The channel gain is the signed incoming gain of this receiver. -/
def received (g : ℝ) (t : Space n × Space n × Space n) : Space n :=
  t.1 + (g • t.2.1 + t.2.2)

def miss (n : ℕ) (p q g T : ℝ) :=
  (sent n p q).real {t | score p (1 + g^2*q) (t.1, received g t) < T}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- One fixed message pair. The law of the observations comes from the
transmitted triple, while each competing word is independent of that triple. -/
theorem pair_error (X : Fin M → Ω → Space n) (W : Fin N → Ω → Space n) (Z : Ω → Space n)
    (hi : iIndepFun (draw X W Z) μ) (hmeas : ∀ j, Measurable (draw X W Z j))
    (hp : 0 < p) (hq : 0 < q) (g : ℝ) (ht : 0 < T)
    (i : Fin M) (k : Fin N)
    (hlaw : μ.map (fun ω => (X i ω, W k ω, Z ω)) = sent n p q)
    (guess : Ω → Fin M) :
    let Y := fun ω => received g (X i ω, W k ω, Z ω)
    let R := score (n := n) p (1 + g^2*q)
    (∀ ω, T ≤ R (X i ω, Y ω) →
      (∀ j, j ≠ i → R (X j ω, Y ω) < T) → guess ω = i) →
    μ.real {ω | guess ω ≠ i} ≤ miss n p q g T + ((M - 1 : ℕ) : ℝ) * (1 / T) := by
  intro Y R hdec
  have hc : Measurable (received (n := n) g) := by unfold received; fun_prop
  have hR : Measurable R := score_measurable n _ _
  have hx : ∀ j, Measurable (X j) := fun j => hmeas (.inl j)
  have hw : Measurable (W k) := hmeas (.inr (.inl k))
  have hz : Measurable Z := hmeas (.inr (.inr ()))
  have htr := (hx i).prodMk (hw.prodMk hz)
  refine two_book_union hi hmeas hc hR (fun z => (score_pos _ _ z).le) ht i k guess
    hdec ?_ ?_
  · have hs : MeasurableSet {t : Space n × Space n × Space n |
        R (t.1, received g t) < T} :=
      measurableSet_lt (hR.comp (measurable_fst.prodMk hc)) measurable_const
    unfold miss
    rw [measureReal_def, measureReal_def, ← hlaw, Measure.map_apply htr hs]
    exact le_rfl
  · intro j _
    have hY : μ.map Y = white (Space n) (p + (1 + g^2*q)) := by
      change μ.map (received g ∘ (fun ω => (X i ω, W k ω, Z ω))) = _
      rw [← Measure.map_map hc htr, hlaw]
      exact output_law n hp hq g
    have : IsProbabilityMeasure (μ.map (X j)) :=
      (Measure.isProbabilityMeasure_map_iff (hx j).aemeasurable).mpr inferInstance
    change UnitMoment μ (X j) Y R
    unfold UnitMoment
    rw [hY]
    have hm := product_moment n hp (show 0 < 1 + g^2*q by positivity) (μ.map (X j))
    exact ⟨hm.1, hm.2.le⟩

open ThresholdDecoder

/-- Integrate the actual error probability of the physical threshold decoder.
The two books are arbitrary measurable projections of one common sample. -/
theorem receiver_error (x : Ω → Fin M → Space n) (y : Ω → Fin N → Space n)
    (hx : Measurable x) (hy : Measurable y)
    (hi : iIndepFun (draw (fun i ω => x ω.1 i) (fun k ω => y ω.1 k) Prod.snd)
      (μ.prod (stdGaussian (Space n))))
    (hp : 0 < p) (hq : 0 < q) (g : ℝ) (ht : 0 < T)
    (hm : 0 < M) (hn : 0 < N)
    (htr : ∀ i k, (μ.prod (stdGaussian (Space n))).map
      (fun ω => (x ω.1 i, y ω.1 k, ω.2)) = sent n p q) :
    let D := fun ω => ThresholdDecoder.decoder hm (x ω) (y ω) g (score p (1 + g^2*q)) T
    let f := fun ω => ((D ω).table hm hn).error
    Integrable f μ ∧ (∫ ω, f ω ∂μ) ≤ miss n p q g T + ((M - 1 : ℕ) : ℝ) * (1 / T) := by
  intro D f
  let X := fun (i : Fin M) (ω : Ω × Space n) => x ω.1 i
  let W := fun (k : Fin N) (ω : Ω × Space n) => y ω.1 k
  let Y := fun i k (ω : Ω × Space n) => received g (X i ω, W k ω, ω.2)
  let R := score (n := n) p (1 + g^2*q)
  have hR : Measurable R := score_measurable n _ _
  have hX (j) : Measurable (X j) := (measurable_pi_apply _).comp (hx.comp measurable_fst)
  have hW (k) : Measurable (W k) := (measurable_pi_apply _).comp (hy.comp measurable_fst)
  have hY (i k) : Measurable (Y i k) := by
    unfold Y received
    exact (hX i).add (((hW k).const_smul g).add measurable_snd)
  have hmeas : ∀ j, Measurable (draw X W Prod.snd j) := by
    rintro (j | k | _)
    · exact hX j
    · exact hW k
    · exact measurable_snd
  let decide := fun i k (ω : Ω × Space n) => guess hm (x ω.1) R T (Y i k ω)
  refine error_moment (ν := stdGaussian (Space n)) D hm hn decide ?_ ?_ ?_
  · intro i k
    exact measurable_guess_comp (x := fun ω : Ω × Space n => x ω.1) hm T hX (hY i k) hR
  · exact fun ω i k => prob_eq hm (x ω) (y ω) g T hR i k i
  · intro i k
    refine pair_error X W Prod.snd hi hmeas hp hq g ht i k (htr i k) (decide i k) ?_
    exact fun ω => guess_unique hm (x ω.1) R T i (Y i k ω)

/-- Finite length selection. The two ensemble error bounds are charged
against the probability that *both* power constraints hold. -/
theorem one_shot (g₁ g₂ : ℝ) {T₁ T₂ β : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hn : 0 < n) (hm : 0 < M) (hk : 0 < N) (ht₁ : 0 < T₁) (ht₂ : 0 < T₂)
    (he : 0 < ε)
    (hb : (CodeBooks.law n M N p q).real {ω | ¬
        ((∑ i, ∑ t, (ω.1 i t)^2) ≤ M * (n * P) ∧
         (∑ j, ∑ t, (ω.2 j t)^2) ≤ N * (n * Q))} ≤ β)
    (hslack : (miss n p q g₂ T₁ + ((M - 1 : ℕ) : ℝ) * (1 / T₁)) +
      (miss n q p g₁ T₂ + ((N - 1 : ℕ) : ℝ) * (1 / T₂)) < ε * (1 - β)) :
    ∃ w : Trial, Realizes g₁ g₂ w ∧ w.Budget P Q ∧ w.n = n ∧ w.code.error ≤ ε ∧
      w.code.rate = (Real.log M + Real.log N) / n := by
  let b₁ := 1 + g₂^2*q
  let b₂ := 1 + g₁^2*p
  let w := fun ω : CodeBooks.Books n M N =>
    ThresholdDecoder.trial hn hm hk ω.1 ω.2 g₁ g₂ (score p b₁) (score q b₂) T₁ T₂
  let ν := CodeBooks.law n M N p q
  have hbudget : ν.real {ω | ¬ (w ω).Budget P Q} ≤ β := hb
  have h₁ := receiver_error (μ := ν) (n := n) (M := M) (N := N)
    Prod.fst Prod.snd measurable_fst measurable_snd
    (CodeBooks.indep n M N p q) hp hq g₂ ht₁ hm hk
    (CodeBooks.map_triple (n := n) p q)
  have h₂ := receiver_error (μ := ν) (n := n) (M := N) (N := M)
    Prod.snd Prod.fst measurable_snd measurable_fst
    (CodeBooks.indep_swap n M N p q) hq hp g₁ ht₂ hk hm
    (fun k i => CodeBooks.map_triple_swap (n := n) p q i k)
  obtain ⟨ω, hbw, herr⟩ := deterministic (μ := ν) w he hbudget h₁ h₂ hslack
  exact ⟨w ω, trial_realizes hn hm hk ω.1 ω.2 g₁ g₂ T₁ T₂
    (score_measurable n p b₁) (score_measurable n q b₂), hbw, rfl, herr, rfl⟩

/-- Every sufficiently large length admits a deterministic Gaussian TIN
code at any strictly positive pair of power budgets. -/
theorem single (g₁ g₂ : ℝ) {P Q ε : ℝ} (hP : 0 < P) (hQ : 0 < Q) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ w : Trial, Realizes g₁ g₂ w ∧ w.Budget P Q ∧ w.n = n ∧
      w.code.error ≤ ε ∧ TimeDivision.tinRate (g₁^2) (g₂^2) P Q - ε ≤ w.code.rate := by
  obtain ⟨p, q, δ, hp, hq, hpp, hqq, hd, hcounts⟩ :=
    MessageCount.exists_counts hP hQ he g₁ g₂
  have he' : 0 < ε / 8 := by positivity
  filter_upwards [eventually_gt_atTop 0, hcounts,
    CodeMiss.miss hp hq g₂ hd he', CodeMiss.miss hq hp g₁ hd he',
    CodeBudget.budget hp hq hpp hqq (by norm_num : (0 : ℝ) < 1/4)]
    with n hn hc miss₁ miss₂ hb
  obtain ⟨M, N, hm, hk, hr, hfa₁, hfa₂⟩ := hc
  let T₁ := Real.exp ((n:ℝ) * (Real.log (1 + p / (1 + g₂^2*q)) / 2 - δ))
  let T₂ := Real.exp ((n:ℝ) * (Real.log (1 + q / (1 + g₁^2*p)) / 2 - δ))
  have hm₁ : miss n p q g₂ T₁ ≤ ε / 8 := miss₁
  have hm₂ : miss n q p g₁ T₂ ≤ ε / 8 := miss₂
  have hslack : ε/8 + ε/8 + (ε/8 + ε/8) < ε * (1 - 1/4) := by linarith only [he]
  obtain ⟨w, hw, hbw, hen, herr, hrate⟩ :=
    one_shot (T₁ := T₁) (T₂ := T₂) g₁ g₂ hp hq hn hm hk (Real.exp_pos _)
      (Real.exp_pos _) he (hb M N hm hk)
      ((add_le_add (add_le_add hm₁ hfa₁) (add_le_add hm₂ hfa₂)).trans_lt hslack)
  exact ⟨w, hw, hbw, hen, herr, hrate.symm ▸ hr⟩

/-- The physical experiment implements two-mode sharing, including boundary
power allocations by approximation. No achievability hypothesis is needed. -/
theorem sharing {c : Deficits.Channel} {g₁ g₂ : ℝ}
    (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    (hp : 0 < c.P₁) (hq : 0 < c.P₂) :
    Model.Sharing c (Encoding.rates (experiment c g₁ g₂) c.P₁ c.P₂) :=
  CodeShare.sharing hg₁ hg₂ hp hq (fun hP hQ he => single g₁ g₂ hP hQ he)
    (fun hw hv hbw hbv => CodeConcat.concat hw hv hbw hbv)

end
end TIN.CodeAchieve
