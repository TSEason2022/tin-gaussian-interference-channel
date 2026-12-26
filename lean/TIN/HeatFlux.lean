import TIN.HeatEstimates

/-!
# Integrability of the heat flux

The square of a logarithmic derivative is controlled by integrating
a nonnegative square against the Gaussian kernel. After expanding
the reference score, the two terms quadratic in the reference score
cancel in the spatial derivative of the flux.
-/

namespace TIN.HeatFlux

open TIN.HeatFlow MeasureTheory Set
open scoped RealInnerProductSpace

noncomputable section

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {s v : ℝ} {f : E → ℝ}

private theorem weighted (hf : Integrable f) {g : E → ℝ}
    (hg : Measurable g) {C : ℝ} (hb : ∀ y, ‖g y‖ ≤ C) :
    Integrable (fun y => f y * g y) :=
  (hf.norm.mul_const C).mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (ae_of_all _ fun y => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb y) (norm_nonneg _))

/-- Conditional variance of the Gaussian score is nonnegative. -/
theorem fisher_bound (B : OrthonormalBasis ι ℝ E) (hf : Integrable f)
    (hp : ∀ y, 0 < f y) (hs : 0 < s) (i : ι) (x : E) :
    (smooth B f).dx s i x ^ 2 / (smooth B f).p s x ≤
      (smooth B f).dxx s i x + (1/s) * (smooth B f).p s x := by
  have hi : Integrable (fun y => f y * (normal B 0 y).p s x) := by
    apply weighted (g := fun y => (normal B 0 y).p s x)
      hf (by dsimp [normal, gaussian]; fun_prop) (C := gaussian s (0 : E))
    intro y
    simpa [normal, Real.norm_of_nonneg (gaussian_pos s (x - y)).le] using gaussian_le hs (x - y)
  have hd := weighted (g := fun y => (normal B 0 y).dx s i x) hf
    (by dsimp [normal, gaussian]; fun_prop) (fun y => (normal_bounds B hs i y x).1)
  have hdd := weighted (g := fun y => (normal B 0 y).dxx s i x) hf
    (by dsimp [normal, gaussian]; fun_prop) (fun y => (normal_bounds B hs i y x).2)
  have h (t : ℝ) : 0 ≤ (smooth B f).dxx s i x + (1/s + t^2) * (smooth B f).p s x -
      2 * t * (smooth B f).dx s i x := by
    have hsum : Integrable (fun y => f y * (normal B 0 y).dxx s i x +
        (1 / s + t ^ 2) * (f y * (normal B 0 y).p s x)) :=
      hdd.add (hi.const_mul (1 / s + t ^ 2))
    dsimp only [smooth]
    rw [ite_eq_right hs.ne', ← integral_const_mul, ← integral_const_mul,
      ← integral_add hdd (hi.const_mul (1 / s + t ^ 2)),
      ← integral_sub hsum (hd.const_mul (2 * t))]
    refine integral_nonneg (fun y => ?_)
    simp only [normal, zero_add]
    convert mul_nonneg (mul_nonneg (hp y).le (gaussian_pos s (x - y)).le)
      (sq_nonneg (-⟪x - y, B i⟫ / s - t)) using 1
    ring
  have hpos := smooth_positive hf hp B hs x
  have h₁ := h ((smooth B f).dx s i x / (smooth B f).p s x)
  field_simp at h₁ ⊢
  linarith only [h₁]


private theorem unweight {g : E → ℝ} (hm : Measurable g)
    (h : Integrable (fun x => (1 + ‖x‖ ^ 2) * ‖g x‖)) : Integrable g := by
  refine h.mono' hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  exact le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))

private theorem mult_weight {g a : E → ℝ} (hm : Measurable g)
    (h : Integrable (fun x => (1 + ‖x‖ ^ 2) * ‖g x‖))
    (ha : Measurable a) {K : ℝ} (hb : ∀ x, ‖a x‖ ≤ K * (1 + ‖x‖ ^ 2)) :
    Integrable (fun x => a x * g x) := by
  refine (h.const_mul K).mono' (ha.mul hm).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [norm_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem score_growth (B : OrthonormalBasis ι ℝ E) (i : ι) (c : E)
    {w : ℝ} (hw : 0 < w) (x : E) :
    ‖-⟪x - c, B i⟫ / w‖ ≤ ((1 + ‖c‖) / w) * (1 + ‖x‖ ^ 2) := by
  rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hw, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hw.le
  have hc : |⟪x - c, B i⟫| ≤ ‖x - c‖ := by
    simpa [B.orthonormal.norm_eq_one i] using abs_real_inner_le_norm (x - c) (B i)
  apply (hc.trans (norm_sub_le x c)).trans
  linarith only [sq_nonneg (‖x‖ - 1), sq_nonneg ‖x‖, mul_nonneg (norm_nonneg c) (sq_nonneg ‖x‖)]

private theorem expand {p q d e t w L : ℝ} (hp : 0 < p) (hq : 0 < q) (hw : 0 < w) :
    p * (d / p - ((-t / w) * q) / q) ^ 2 -
      (p / q * ((t ^ 2 / w ^ 2 - 1 / w) * q) - L * e) =
      d ^ 2 / p - 2 * ((-t / w) * d) + (1 / w) * p + L * e := by
  field_simp
  ring

/-- Gaussian smoothing controls both the flux and its derivative as soon as
the three kernel derivatives are integrable with a second-moment weight
and the relative log density has at most quadratic growth. -/
theorem flux_pair_of_bounds (B : OrthonormalBasis ι ℝ E) (hf : Integrable f)
    (hp : ∀ y, 0 < f y) (hv : 0 < v) (c : E) (hs : 0 < s)
    (hm : Measurable ((smooth B f).p s))
    (hd : ∀ i, Measurable ((smooth B f).dx s i))
    (he : ∀ i, Measurable ((smooth B f).dxx s i))
    (h₀ : Integrable (fun x => (1 + ‖x‖ ^ 2) * ‖(smooth B f).p s x‖))
    (h₁ : ∀ i, Integrable (fun x => (1 + ‖x‖ ^ 2) * ‖(smooth B f).dx s i x‖) ∧
      Integrable (fun x => (1 + ‖x‖ ^ 2) * ‖(smooth B f).dxx s i x‖))
    {K : ℝ} (hl : ∀ x,
      ‖1 + Real.log ((smooth B f).p s x / (normal B v c).p s x)‖ ≤ K * (1 + ‖x‖ ^ 2)) :
    (∀ i, Integrable (flux (smooth B f) (normal B v c) s i)) ∧
    ∀ i, Integrable (fluxDeriv (smooth B f) (normal B v c) s i) := by
  have hw := add_pos hv hs
  have hlog : Measurable (fun x =>
      1 + Real.log ((smooth B f).p s x / (normal B v c).p s x)) := by
    have hq : Measurable ((normal B v c).p s) := by dsimp [normal, gaussian]; fun_prop
    fun_prop
  have ha (i : ι) : Measurable (fun x => -⟪x - c, B i⟫ / (v+s)) := by fun_prop
  constructor
  · intro i
    have ht := mult_weight (hd i) (h₁ i).1 hlog hl
    have hu := mult_weight hm h₀ (ha i) (score_growth B i c hw)
    refine (ht.sub hu).congr (ae_of_all _ fun x => ?_)
    dsimp only [Pi.sub_apply, flux, normal]
    have hq := gaussian_pos (v+s) (x-c)
    field_simp
  · intro i
    have hfisher : Integrable (fun x =>
        (smooth B f).dx s i x ^ 2 / (smooth B f).p s x) := by
      have hmaj := (unweight (he i) (h₁ i).2).add ((unweight hm h₀).const_mul (1/s))
      refine hmaj.mono' (Measurable.aestronglyMeasurable (by fun_prop))
        (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (smooth_positive hf hp B hs x).le)]
      exact fisher_bound B hf hp hs i x
    have hcross := (mult_weight (hd i) (h₁ i).1 (ha i) (score_growth B i c hw)).const_mul 2
    have hc := (unweight hm h₀).const_mul (1/(v+s))
    have hlast := mult_weight (he i) (h₁ i).2 hlog hl
    refine (((hfisher.sub hcross).add hc).add hlast).congr (ae_of_all _ fun x => ?_)
    exact (expand (t := ⟪x - c, B i⟫) (d := (smooth B f).dx s i x)
      (e := (smooth B f).dxx s i x) (L := 1 + Real.log ((smooth B f).p s x / (normal B v c).p s x))
      (smooth_positive hf hp B hs x) (gaussian_pos (v+s) (x-c)) hw).symm


theorem flux_pair_of_log (B : OrthonormalBasis ι ℝ E) (hf : Integrable f)
    (hm : Measurable f) (hp : ∀ y, 0 < f y)
    (hprob : IsProbabilityMeasure (HeatBoundary.law f))
    (h₂ : Integrable (fun y => f y * ‖y‖ ^ 2)) (hv : 0 < v) (c : E) (hs : 0 < s)
    {K : ℝ} (hl : ∀ x,
      ‖1 + Real.log ((smooth B f).p s x / (normal B v c).p s x)‖ ≤ K * (1 + ‖x‖ ^ 2)) :
    (∀ i, Integrable (flux (smooth B f) (normal B v c) s i)) ∧
    ∀ i, Integrable (fluxDeriv (smooth B f) (normal B v c) s i) := by
  obtain ⟨h₀, h₁⟩ := HeatEstimates.weighted_integrable B hf hm hp hprob h₂ hs
  exact flux_pair_of_bounds B hf hp hv c hs (HeatEstimates.p_measurable B hm hs)
    (HeatEstimates.dx_measurable B hm hs) (HeatEstimates.dxx_measurable B hm hs) h₀ h₁ hl

/-- Both spatial integrability conditions in `HeatFlow.Regular` follow from
a finite second moment at time zero. No Fisher-information bound on the
initial density is needed for these positive-time estimates. -/
theorem flux_pair (B : OrthonormalBasis ι ℝ E) (hf : Integrable f)
    (hm : Measurable f) (hp : ∀ y, 0 < f y)
    (hprob : IsProbabilityMeasure (HeatBoundary.law f))
    (h₂ : Integrable (fun y => f y * ‖y‖ ^ 2)) (hv : 0 < v) (c : E) (hs : 0 < s) :
    (∀ i, Integrable (flux (smooth B f) (normal B v c) s i)) ∧
    ∀ i, Integrable (fluxDeriv (smooth B f) (normal B v c) s i) := by
  obtain ⟨K, _, hl⟩ := HeatBounds.uniform_log B hf hm hp hprob h₂ hv c hs
  exact flux_pair_of_log B hf hm hp hprob h₂ hv c hs
    (hl s ⟨by linarith, by linarith⟩)

end

end TIN.HeatFlux
