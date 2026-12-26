import TIN.Score
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Constancy from vanishing distributional first derivatives

Convolution with any smooth compactly supported kernel gives a constant
function. Normalized shrinking kernels then recover the original locally
integrable function at almost every point. No global integrability or
continuity assumption on that function is needed.
-/

namespace TIN.WeakConstant

open MeasureTheory Filter ContinuousLinearMap
open scoped Topology Convolution ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {f : E → ℝ}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem reflected {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (x e y : E) :
    Score.pd (-e) (fun t => g (x - t)) y = fderiv ℝ g (x - y) e := by
  have hd := ((hg.differentiable (by simp)) (x-y)).hasFDerivAt.comp y
    ((hasFDerivAt_const (𝕜 := ℝ) x y).sub (hasFDerivAt_id (𝕜 := ℝ) y))
  rw [Score.pd, show (fun t => g (x - t)) = g ∘ (fun t => x - t) from rfl, hd.fderiv]
  simp

private theorem constant_convolution (hf : LocallyIntegrable f μ)
    (h : ∀ (e : E) (g : E → ℝ), ContDiff ℝ ∞ g → HasCompactSupport g →
      (∫ x, f x * Score.pd e g x ∂μ) = 0)
    {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (x y : E) :
    (g ⋆[lsmul ℝ ℝ, μ] f) x = (g ⋆[lsmul ℝ ℝ, μ] f) y := by
  have hcomm : g ⋆[lsmul ℝ ℝ, μ] f = f ⋆[lsmul ℝ ℝ, μ] g := by
    funext z
    rw [convolution_lsmul_swap, convolution_lsmul]
    simp only [smul_eq_mul, mul_comm]
  rw [hcomm]
  have hg₁ : ContDiff ℝ 1 g := hg.of_le (by simp)
  have hd := hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hf hg₁
  refine is_const_of_fderiv_eq_zero (fun z => (hd z).differentiableAt) ?_ x y
  intro z
  rw [(hd z).fderiv]
  apply ContinuousLinearMap.ext
  intro e
  rw [convolution_precompR_apply (lsmul ℝ ℝ) hf (hc.fderiv ℝ)
    (hg₁.continuous_fderiv one_ne_zero), convolution_lsmul]
  have hs : ContDiff ℝ ∞ (fun t => g (z - t)) :=
    hg.comp (contDiff_const.sub contDiff_id)
  have hsc : HasCompactSupport (fun t => g (z - t)) :=
    hc.comp_homeomorph (Homeomorph.subLeft z)
  simpa only [reflected hg, smul_eq_mul, zero_apply] using h (-e) _ hs hsc

/-- Vanishing against all derivatives of smooth compactly supported tests
forces a locally integrable function to be constant almost everywhere. -/
theorem ae_const (hf : LocallyIntegrable f μ)
    (h : ∀ (e : E) (g : E → ℝ), ContDiff ℝ ∞ g → HasCompactSupport g →
      (∫ x, f x * Score.pd e g x ∂μ) = 0) :
    ∃ c : ℝ, ∀ᵐ x ∂μ, f x = c := by
  let φ : ℕ → ContDiffBump (0 : E) := fun i =>
    ⟨1 / ((i : ℝ) + 1) / 2, 1 / ((i : ℝ) + 1), by positivity, half_lt_self (by positivity)⟩
  have hφ : Tendsto (fun i => (φ i).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hr : ∀ᶠ i in atTop, (φ i).rOut ≤ 2 * (φ i).rIn :=
    Eventually.of_forall fun i => by dsimp [φ]; linarith
  have ht := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ := φ) hφ hr hf
  obtain ⟨x, hx⟩ := ht.exists
  refine ⟨f x, ?_⟩
  filter_upwards [ht] with y hy
  refine tendsto_nhds_unique hy (hx.congr (fun i => ?_))
  exact constant_convolution hf h (φ i).contDiff_normed (φ i).hasCompactSupport_normed x y

/-- It suffices to check the weak derivatives in the directions of one
orthonormal basis. -/
theorem ae_const_of_basis {J : Type*} [Fintype J] (e : OrthonormalBasis J ℝ E)
    (hf : LocallyIntegrable f μ)
    (h : ∀ (i : J) (g : E → ℝ), ContDiff ℝ ∞ g → HasCompactSupport g →
      (∫ x, f x * Score.pd (e i) g x ∂μ) = 0) :
    ∃ c : ℝ, ∀ᵐ x ∂μ, f x = c := by
  apply ae_const hf
  intro v g hg hc
  have hv (x : E) :
      f x * Score.pd v g x = ∑ i, e.repr v i * (f x * Score.pd (e i) g x) := by
    unfold Score.pd
    conv_lhs => rw [← e.sum_repr v, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_left_comm]
  have hi (i : J) : Integrable (fun x => f x * Score.pd (e i) g x) μ :=
    hf.integrable_smul_right_of_hasCompactSupport
      (Score.smooth_pd hg (e i)).continuous (hc.fderiv_apply ℝ _)
  simp_rw [hv]
  rw [integral_finsetSum _ (fun i _ => (hi i).const_mul (e.repr v i))]
  simp only [integral_const_mul, h _ _ hg hc, mul_zero, Finset.sum_const_zero]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Dilate a fixed smooth bump to cover a compact set and to make all the
specified directional derivatives uniformly small. -/
theorem cutoff {J : Type*} [Fintype J] (e : J → E) {K : Set E}
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ x, |χ x| ≤ 1) ∧ (∀ x ∈ K, χ x = 1) ∧ (∀ i x, |Score.pd (e i) χ x| ≤ ε) := by
  let φ : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hφ : ContDiff ℝ ∞ φ := φ.contDiff
  choose B hB using fun i => (Score.smooth_pd hφ (e i)).continuous.bounded_above_of_compact_support
    (φ.hasCompactSupport.fderiv_apply ℝ (e i))
  obtain ⟨M,hM,hB'⟩ := (Set.finite_range B).isBounded.exists_pos_norm_le
  obtain ⟨R,hR,hR'⟩ := hK.isBounded.exists_pos_norm_le
  let δ := min (1/R) (ε/M)
  have hd : 0 < δ := lt_min (one_div_pos.mpr hR) (div_pos hε hM)
  refine ⟨fun x => φ (δ • x), hφ.comp (contDiff_id.const_smul δ),
    φ.hasCompactSupport.comp_smul hd.ne', fun x => ?_, fun x hx => ?_, fun i x => ?_⟩
  · rw [abs_of_nonneg φ.nonneg]
    exact φ.le_one
  · apply φ.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hd]
    exact (mul_le_mul_of_nonneg_left (hR' x hx) hd.le).trans
      ((le_div_iff₀ hR).mp (min_le_left _ _))
  · have hder := ((hφ.differentiable (by simp)) (δ • x)).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul δ)
    have he : Score.pd (e i) (fun y => φ (δ • y)) x = δ * Score.pd (e i) φ (δ • x) := by
      rw [Score.pd, show (fun y => φ (δ • y)) = ⇑φ ∘ (fun y => δ • y) from rfl, hder.fderiv]
      simp [Score.pd]
    have hbi : |Score.pd (e i) φ (δ • x)| ≤ M := (hB i _).trans
      ((Real.le_norm_self (B i)).trans (hB' _ (Set.mem_range_self i)))
    rw [he, abs_mul, abs_of_pos hd]
    exact (mul_le_mul_of_nonneg_left hbi hd.le).trans
      ((le_div_iff₀ hM).mp (min_le_right _ _))

end TIN.WeakConstant
