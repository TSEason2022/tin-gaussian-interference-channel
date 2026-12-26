import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Approximating observables in mean square

The test functions can be taken smooth with compact support for any locally
finite Borel observation law in finite dimension.
-/

namespace TIN.CompactDensity
open MeasureTheory
open scoped ContDiff RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]

theorem approx {f : E → ℝ} (hf : MemLp f 2 μ) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ (∫ x, (f x - g x)^2 ∂μ) ≤ ε := by
  let u := hf.toLp f
  have hd := Lp.dense_hasCompactSupport_contDiff (by simp : (2 : ENNReal) ≠ ⊤) u
  obtain ⟨v, ⟨g,hvg,cg,hg⟩, hv⟩ :=
    Metric.mem_closure_iff.mp hd _ (Real.sqrt_pos.mpr hε)
  refine ⟨g, hg, cg, ?_⟩
  rw [dist_eq_norm] at hv
  have hs := (Real.lt_sqrt (norm_nonneg _)).mp hv
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def] at hs
  refine le_of_eq_of_le (integral_congr_ae ?_) hs.le
  filter_upwards [Lp.coeFn_sub u v, hf.coeFn_toLp, hvg] with x hx hy hz
  rw [hx]
  simp only [u, hy, Pi.sub_apply, hz, RCLike.inner_apply, conj_trivial, sq]

end TIN.CompactDensity
