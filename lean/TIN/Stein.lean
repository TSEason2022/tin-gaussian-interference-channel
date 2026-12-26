import TIN.NormMoments
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Two coordinate integration-by-parts identities for white Gaussian measure

For a unit vector e the signed term df - ⟪e,y⟫ f / W has integral zero
and first moment minus the integral of f. We require differentiability only
on lines in direction e. Square integrability of f and df suffices for the
products because the square of the coordinate is itself in L².
-/

namespace TIN.Stein

noncomputable section

open MeasureTheory Filter TIN.KernelDPI TIN.EntropyKL
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {W : ℝ} {e : E} {f df : E → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem weighted_derivative
    (hd : ∀ y, HasDerivAt (fun t : ℝ => f (y + t • e)) (df y) 0) (W : ℝ) (y : E) :
    HasLineDerivAt ℝ (fun x => Real.exp (quadratic (1/(2*W)) x) * f x)
      (Real.exp (quadratic (1/(2*W)) y) * (df y - ⟪e,y⟫/W * f y)) y e := by
  have hl := ((hasDerivAt_id' (0:ℝ)).smul_const e).const_add y
  have h := (hl.norm_sq.const_mul (-(1/(2*W)))).exp.mul (hd y)
  unfold HasLineDerivAt
  apply h.congr_deriv
  simp only [quadratic, zero_smul, one_smul, add_zero, real_inner_comm y e]
  ring

/-- The two identities use the test functions u=1 and u(y)=⟪e,y⟫. -/
private theorem weighted {u du : E → ℝ} (hW : 0 < W)
    (hd : ∀ y, HasDerivAt (fun t : ℝ => f (y + t • e)) (df y) 0)
    (hu : ∀ y, HasDerivAt (fun t : ℝ => u (y + t • e)) (du y) 0)
    (hi : Integrable (fun y => du y * f y) (white E W))
    (hj : Integrable (fun y => u y * (df y - ⟪e,y⟫/W * f y)) (white E W))
    (hk : Integrable (fun y => u y * f y) (white E W)) :
    (∫ y, u y * (df y - ⟪e,y⟫/W * f y) ∂white E W) = -(∫ y, du y * f y ∂white E W) := by
  let q := quadratic (E := E) (1/(2*W))
  let w : E → ℝ := fun y => Real.exp (q y)
  let F := fun y => w y * f y
  let D := fun y => w y * (df y - ⟪e,y⟫/W * f y)
  have hw : Integrable w volume := integrable_exp_quadratic (by positivity)
  rw [white_eq_tilted hW] at hi hj hk ⊢
  have hi' := (integrable_tilted_iff hw _).mp hi
  have hj' := (integrable_tilted_iff hw _).mp hj
  have hk' := (integrable_tilted_iff hw _).mp hk
  have hvol : (∫ y, u y * D y) = -(∫ y, du y * F y) := by
    apply integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (B := ContinuousLinearMap.mul ℝ ℝ) (f := u) (f' := du) (g := F) (g' := D) (v := e)
    · change Integrable (fun y => du y * (w y * f y)) volume
      simpa only [smul_eq_mul, mul_left_comm (du _) (w _)] using hi'
    · change Integrable (fun y => u y * (w y * (df y - ⟪e,y⟫/W * f y))) volume
      simpa only [smul_eq_mul, mul_left_comm (u _) (w _)] using hj'
    · change Integrable (fun y => u y * (w y * f y)) volume
      simpa only [smul_eq_mul, mul_left_comm (u _) (w _)] using hk'
    · exact fun y _ => hu y
    · exact fun y _ => weighted_derivative hd W y
  rw [integral_tilted, integral_tilted]
  simp only [smul_eq_mul, div_mul_eq_mul_div, integral_div]
  unfold D F w q at hvol
  simp only [mul_left_comm (u _) (Real.exp _), mul_left_comm (du _) (Real.exp _),
    div_mul_eq_mul_div] at hvol
  rw [hvol, neg_div]

/-- The coordinate and its square both have finite second moments. -/
theorem coordinates (hW : 0 < W) (he : ‖e‖ = 1) :
    MemLp (fun y => ⟪e,y⟫) 2 (white E W) ∧
    MemLp (fun y => ⟪e,y⟫^2) 2 (white E W) := by
  have hsq : MemLp (fun y => ⟪e,y⟫^2) 2 (white E W) := by
    apply (NormMoments.memLp_two (E := E) hW).mono' (by fun_prop)
    filter_upwards with y
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (by simpa only [he, one_mul] using norm_inner_le_norm (𝕜 := ℝ) e y) 2
  exact ⟨(memLp_two_iff_integrable_sq (by fun_prop)).mpr
    (hsq.integrable (by norm_num)), hsq⟩

/-- Integrability of both Stein expressions follows before using any
derivative assumption. -/
theorem first_integrable (hW : 0 < W) (he : ‖e‖ = 1)
    (hf : MemLp f 2 (white E W)) (hdf : MemLp df 2 (white E W)) :
    Integrable (fun y => df y - ⟪e,y⟫/W * f y) (white E W) := by
  simp only [div_mul_eq_mul_div]
  exact (hdf.integrable (by norm_num)).sub
    (((coordinates hW he).1.integrable_mul hf).div_const W)

theorem second_integrable (hW : 0 < W) (he : ‖e‖ = 1)
    (hf : MemLp f 2 (white E W)) (hdf : MemLp df 2 (white E W)) :
    Integrable (fun y => ⟪e,y⟫ * (df y - ⟪e,y⟫/W * f y)) (white E W) := by
  obtain ⟨h₁,h₂⟩ := coordinates hW he
  convert (h₁.integrable_mul hdf).sub ((h₂.integrable_mul hf).div_const W) using 1
  funext y
  simp only [Pi.mul_apply, Pi.sub_apply]
  ring

/-- Zero mean of the weighted derivative. -/
theorem first (hW : 0 < W) (he : ‖e‖ = 1)
    (hf : MemLp f 2 (white E W)) (hdf : MemLp df 2 (white E W))
    (hd : ∀ y, HasDerivAt (fun t : ℝ => f (y + t • e)) (df y) 0) :
    (∫ y, (df y - ⟪e,y⟫/W * f y) ∂white E W) = 0 := by
  have hi := first_integrable hW he hf hdf
  have h := weighted (u := fun _ => 1) (du := fun _ => 0) hW hd
    (fun _ => hasDerivAt_const _ _)
    (by simp) (by simpa only [one_mul] using hi)
    (by simpa only [one_mul] using hf.integrable (by norm_num))
  simpa using h

/-- The coordinate moment of the weighted derivative is minus the mean of f. -/
theorem second (hW : 0 < W) (he : ‖e‖ = 1)
    (hf : MemLp f 2 (white E W)) (hdf : MemLp df 2 (white E W))
    (hd : ∀ y, HasDerivAt (fun t : ℝ => f (y + t • e)) (df y) 0) :
    (∫ y, ⟪e,y⟫ * (df y - ⟪e,y⟫/W * f y) ∂white E W) =
      -(∫ y, f y ∂white E W) := by
  have hu (y : E) : HasDerivAt (fun t : ℝ => ⟪e,y + t • e⟫) 1 0 := by
    simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      he, one_pow, mul_one]
    exact (hasDerivAt_id' _).const_add _
  have hj := second_integrable hW he hf hdf
  have h := weighted (u := fun y => ⟪e,y⟫) (du := fun _ => 1) hW hd hu
    (by simpa only [one_mul] using hf.integrable (by norm_num)) hj
    ((coordinates hW he).1.integrable_mul hf)
  simpa only [one_mul] using h

end

end TIN.Stein
