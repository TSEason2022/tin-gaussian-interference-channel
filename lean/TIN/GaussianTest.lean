import TIN.Score
import TIN.EntropyKL
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Gaussian averaging on compactly supported smooth tests

Differentiation with respect to the center passes through the Gaussian
integral by a uniform bound on the test derivative. The score identity
then follows from integration by parts with the standard Gaussian weight.
Both conclusions include zero and negative scales.
-/

namespace TIN.GaussianTest

noncomputable section

open MeasureTheory ProbabilityTheory Score
open scoped RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {f : E → ℝ}

/-- Average the translated test against a standard Gaussian. -/
def T (c : ℝ) (f : E → ℝ) (x : E) : ℝ := ∫ z, f (x + c • z) ∂stdGaussian E

theorem integrable_translate {F : Type*} [NormedAddCommGroup F] {g : E → F}
    (hg : Continuous g) (cg : HasCompactSupport g) (c : ℝ) (x : E) :
    Integrable (fun z => g (x + c • z)) (stdGaussian E) := by
  obtain ⟨C, hC⟩ := cg.exists_bound_of_continuous hg
  exact (integrable_const C).mono' (by fun_prop) (ae_of_all _ fun z => hC _)

/-- The Fréchet derivative of a Gaussian average is the average of derivatives. -/
theorem derivative (hf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f) (c : ℝ) (x : E) :
    HasFDerivAt (T c f) (∫ z, fderiv ℝ f (x + c • z) ∂stdGaussian E) x := by
  have hd := hf.continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := (cf.fderiv ℝ).exists_bound_of_continuous hd
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y z => f (y + c • z)) (F' := fun y z => fderiv ℝ f (y + c • z))
    (bound := fun _ => C) Filter.univ_mem
    (Filter.Eventually.of_forall fun y => (hf.continuous.comp
      (show Continuous (fun z : E => y + c • z) by fun_prop)).aestronglyMeasurable)
    (integrable_translate hf.continuous cf c x)
    ((hd.comp (show Continuous (fun z : E => x + c • z) by fun_prop)).aestronglyMeasurable)
    (ae_of_all _ fun z y _ => hC _) (integrable_const _) ?_
  refine ae_of_all _ fun z y _ => ?_
  exact ((hf.differentiable (by simp) (y + c • z)).hasFDerivAt).comp y
    ((hasFDerivAt_id (𝕜 := ℝ) y).add_const (c • z))

theorem pd_T (hf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f) (c : ℝ) (b : E) :
    pd b (T c f) = T c (pd b f) := by
  funext x
  rw [pd, (derivative hf cf c x).fderiv,
    ContinuousLinearMap.integral_apply
      (integrable_translate (hf.continuous_fderiv (by simp)) (cf.fderiv ℝ) c x)]
  rfl

/-- The smoothed test has derivatives of every order. -/
theorem smooth (hf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f) (c : ℝ) :
    ContDiff ℝ ∞ (T c f) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing f with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x =>
      (derivative hf cf c x).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    refine ⟨fun x => (derivative hf cf c x).differentiableAt, by simp, fun b => ?_⟩
    change ContDiff ℝ n (pd b (T c f))
    rw [pd_T hf cf]
    exact ih (smooth_pd hf b) (cf.fderiv_apply ℝ b)

/-- Gaussian integration by parts on the unscaled noise space. -/
theorem integration_by_parts (hf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f) (b : E) :
    (∫ z, pd b f z ∂stdGaussian E) = ∫ z, ⟪b,z⟫ * f z ∂stdGaussian E := by
  let V := fun z : E => (2 : ℝ)⁻¹ * ‖z‖ ^ 2
  have hV : ContDiff ℝ ∞ V := contDiff_const.mul (contDiff_id.norm_sq ℝ)
  have hv (z : E) : pd b V z = ⟪b,z⟫ := by
    unfold V
    rw [real_inner_comm, pd,
      ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul (2 : ℝ)⁻¹).fderiv]
    simp [two_smul]
    ring
  have hq : EntropyKL.quadratic (1 / (2 * 1)) = fun z : E => -V z := by
    funext z
    unfold EntropyKL.quadratic V
    ring
  have hgreen := green (μ := (volume : Measure E)) (f := fun _ => 1)
    hV contDiff_const hf cf b
  have hz : pd b (fun _ => 1) = 0 := by ext; simp [pd]
  simp only [pair, hz, Pi.zero_apply, one_mul, zero_mul, integral_zero] at hgreen
  have hmean : (∫ z, adj V b f z ∂stdGaussian E) = 0 := by
    rw [← KernelDPI.white_one, EntropyKL.white_eq_tilted one_pos, hq, integral_tilted]
    simp only [smul_eq_mul, mul_comm _ (adj _ _ _ _), ← mul_div_assoc, integral_div]
    rw [hgreen, zero_div]
  have hx : Integrable (fun z => ⟪b,z⟫ * f z) (stdGaussian E) :=
    ((continuous_const.inner continuous_id).mul hf.continuous).integrable_of_hasCompactSupport
      cf.mul_left
  have hd : Integrable (pd b f) (stdGaussian E) :=
    (smooth_pd hf b).continuous.integrable_of_hasCompactSupport (cf.fderiv_apply ℝ _)
  simp only [adj, hv, integral_sub hx hd, sub_eq_zero] at hmean
  exact hmean.symm

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem pd_translate (hf : ContDiff ℝ ∞ f) (c : ℝ) (x b z : E) :
    pd b (fun y => f (x + c • y)) z = c * pd b f (x + c • z) := by
  have h := ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul c).const_add x
  have hc := ((hf.differentiable (by simp) (x + c • z)).hasFDerivAt).comp z h
  change fderiv ℝ (f ∘ fun y => x + (c • (id : E → E)) y) z b = _
  rw [hc.fderiv]
  simp [pd]

/-- Stein's formula for the derivative with respect to the center. -/
theorem stein (hf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f) (c : ℝ) (x b : E) :
    c * pd b (T c f) x = ∫ z, ⟪b,z⟫ * f (x + c • z) ∂stdGaussian E := by
  by_cases hc : c = 0
  · have hi := (EntropyKL.stdGaussian_centered (E := E)).first
    have he := integral_inner (𝕜 := ℝ) hi b
    rw [integral_id_stdGaussian, inner_zero_right] at he
    simp [hc, integral_mul_const, he]
  have hg : ContDiff ℝ ∞ (fun z => f (x + c • z)) :=
    hf.comp (contDiff_const.add (contDiff_const.smul contDiff_id))
  have cg : HasCompactSupport (fun z => f (x + c • z)) :=
    cf.comp_homeomorph ((Homeomorph.smulOfNeZero c hc).trans (Homeomorph.addLeft x))
  rw [← integration_by_parts hg cg, pd_T hf cf, T]
  simp_rw [pd_translate hf c x b, integral_const_mul]

end
end TIN.GaussianTest
