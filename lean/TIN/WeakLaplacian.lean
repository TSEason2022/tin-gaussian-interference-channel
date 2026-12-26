import TIN.Score
import TIN.Mollify
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Regularizing the weak equation Δf = W f

Test the weak equation against the reflected translate of a smooth, compactly
supported kernel. Both derivatives can be passed through the convolution.
Consequently the regularized residual is the difference between multiplication
by W before and after smoothing. On compact sets, both terms converge to W f.
-/

namespace TIN.WeakLaplace

noncomputable section

open MeasureTheory Score
open scoped Convolution ContDiff

variable {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {f W φ : E → ℝ}

local notation "L" => (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)

/-- The first derivative in the reflected variable has a minus sign. -/
theorem pd_reflect (hφ : ContDiff ℝ ∞ φ) (x v : E) :
    pd v (fun y => φ (x - y)) = fun y => -pd v φ (x - y) := by
  funext y
  have ha := (hasFDerivAt_const x y (𝕜 := ℝ)).sub (hasFDerivAt_id (𝕜 := ℝ) y)
  have hb := ((hφ.differentiable (by simp) (x - y)).hasFDerivAt).comp y ha
  change fderiv ℝ (φ ∘ fun z => x - z) y v = _
  rw [hb.fderiv]
  simp [pd]

/-- The second derivative in the reflected variable has a positive sign. -/
theorem pd2_reflect (hφ : ContDiff ℝ ∞ φ) (x v : E) :
    pd v (pd v (fun y => φ (x - y))) = fun y => pd v (pd v φ) (x - y) := by
  rw [pd_reflect hφ]
  funext y
  have hneg : pd v (fun z => -pd v φ (x - z)) y =
      -pd v (fun z => pd v φ (x - z)) y := by
    simp [pd, fderiv_fun_neg]
  rw [hneg, pd_reflect (smooth_pd hφ v), neg_neg]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Differentiate a convolution in any fixed direction. -/
theorem pd_convolution (hf : LocallyIntegrable f μ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (v : E) :
    pd v (f ⋆[L, μ] φ) = f ⋆[L, μ] pd v φ := by
  funext x
  unfold pd
  rw [(hc.hasFDerivAt_convolution_right L hf (hφ.of_le (by simp)) x).fderiv]
  exact convolution_precompR_apply L hf (hc.fderiv ℝ) (hφ.continuous_fderiv (by simp)) x v

variable [Fintype J] {e : J → E}

/-- The equation holds pointwise after smoothing. No differentiability of
f or W is required. -/
theorem regularized (hf : LocallyIntegrable f μ) (hW : Continuous W)
    (h : ∀ g, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∫ x, f x * (W x * g x - ∑ i, pd (e i) (pd (e i) g) x) ∂μ) = 0)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (x : E) :
    (∑ i, pd (e i) (pd (e i) (f ⋆[L, μ] φ)) x) = ((W * f) ⋆[L, μ] φ) x := by
  have hc' (i : J) : HasCompactSupport (pd (e i) φ) := hc.fderiv_apply ℝ _
  have hcc (i : J) : HasCompactSupport (pd (e i) (pd (e i) φ)) :=
    (hc' i).fderiv_apply ℝ _
  have hv : Integrable (fun y => W y * f y * φ (x - y)) μ :=
    hc.convolutionExists_right L (hf.continuous_mul hW) hφ.continuous x
  have hi (i : J) : Integrable (fun y => f y * pd (e i) (pd (e i) φ) (x - y)) μ :=
    (hcc i).convolutionExists_right L hf (smooth_pd (smooth_pd hφ _) _).continuous x
  have ht : ContDiff ℝ ∞ (fun y => φ (x - y)) := hφ.comp (contDiff_const.sub contDiff_id)
  have htc : HasCompactSupport (fun y => φ (x - y)) :=
    hc.comp_homeomorph (Homeomorph.subLeft x)
  have heq := h _ ht htc
  simp only [pd2_reflect hφ, mul_sub, Finset.mul_sum, ← mul_assoc, mul_comm (f _) (W _)]
    at heq
  rw [integral_sub hv (integrable_finsetSum _ fun i _ => hi i),
    integral_finsetSum _ (fun i _ => hi i), sub_eq_zero] at heq
  simp_rw [pd_convolution hf hφ hc, pd_convolution hf (smooth_pd hφ _) (hc' _)]
  exact heq.symm

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
private theorem squared_error_bound {K : Set E} (hK : IsCompact K)
    (hf : MemLp f 2 μ) (hW : Continuous W) {u v : E → ℝ}
    (hu : Continuous u) (hv : Continuous v) {C : ℝ} (hC : ∀ x ∈ K, ‖W x‖ ≤ C) :
    (∫ x in K, (W x * u x - v x)^2 ∂μ) ≤
      2 * C^2 * (∫ x in K, (f x - u x)^2 ∂μ) +
      2 * (∫ x in K, (W x * f x - v x)^2 ∂μ) := by
  have hcont {w : E → ℝ} (hw : Continuous w) : MemLp w 2 (μ.restrict K) :=
    (memLp_two_iff_integrable_sq hw.aestronglyMeasurable).mpr
      ((hw.pow 2).continuousOn.integrableOn_compact hK)
  have hW' : MemLp W ⊤ (μ.restrict K) := memLp_top_of_bound hW.aestronglyMeasurable C
    ((ae_restrict_mem hK.measurableSet).mono hC)
  have hWf : MemLp (W * f) 2 (μ.restrict K) := hW'.mul (hf.restrict K)
  have h₁ : Integrable (fun x => (f x - u x)^2) (μ.restrict K) :=
    ((hf.restrict K).sub (hcont hu)).integrable_sq
  have h₂ : Integrable (fun x => (W x * f x - v x)^2) (μ.restrict K) :=
    (hWf.sub (hcont hv)).integrable_sq
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (h₁.const_mul _) (h₂.const_mul _)]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    ((h₁.const_mul _).add (h₂.const_mul _)) ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  have hsq : W x ^ 2 ≤ C ^ 2 := by
    rw [← sq_abs, ← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC x hx) _
  nlinarith only [mul_le_mul_of_nonneg_right hsq (sq_nonneg (f x - u x)),
    sq_nonneg (W x * (f x - u x) + (W x * f x - v x))]

/-- Approximation by smooth functions in local L², with vanishing residual for
the same operator. The approximants need not solve the equation exactly. -/
theorem approximate (hf : MemLp f 2 μ) (hW : Continuous W)
    (h : ∀ g, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∫ x, f x * (W x * g x - ∑ i, pd (e i) (pd (e i) g) x) ∂μ) = 0)
    (K : Set E) (hK : IsCompact K)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ (∫ x in K, (f x - g x)^2 ∂μ) ≤ ε ∧
      (∫ x in K, (W x * g x - ∑ i, pd (e i) (pd (e i) g) x)^2 ∂μ) ≤ ε := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hW.continuousOn
  let δ := ε / (2 * C^2 + 2)
  have hd : 0 < δ := by unfold δ; positivity
  have he : 2 * C^2 * δ + 2 * δ = ε := by
    rw [← add_mul, mul_div_cancel₀ _ (by positivity : 2 * C^2 + 2 ≠ 0)]
  obtain ⟨φ, hφ, hc, h₁, h₂⟩ := Mollify.approximate hf hW K hK δ hd
  have hi := hf.locallyIntegrable (by norm_num)
  have hg : ContDiff ℝ ∞ (f ⋆[L, μ] φ) := hc.contDiff_convolution_right L hi hφ
  have hv : ContDiff ℝ ∞ ((W * f) ⋆[L, μ] φ) :=
    hc.contDiff_convolution_right L (hi.continuous_mul hW) hφ
  refine ⟨_, hg, h₁.trans ?_, ?_⟩
  · nlinarith only [hd, he, mul_nonneg (sq_nonneg C) hd.le]
  · simp_rw [regularized hi hW h hφ hc]
    exact (squared_error_bound hK hf hW hg.continuous hv.continuous hC).trans
      ((add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
        (mul_le_mul_of_nonneg_left h₂ (by positivity))).trans_eq he)
end
end TIN.WeakLaplace
