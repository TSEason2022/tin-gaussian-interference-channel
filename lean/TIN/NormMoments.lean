import TIN.EntropyKL
import Mathlib.Probability.Moments.Tilted

/-!
# Squared norm of a white Gaussian block

An exponential tilt by t times the squared norm is again white Gaussian,
now of variance v/(1−2vt). Thus the first derivative of the cumulant
generating function is the known mean at that variance. Its derivative
at zero gives the exact variance of the squared norm in arbitrary dimension.
-/

namespace TIN.NormMoments

noncomputable section

open MeasureTheory ProbabilityTheory Filter TIN.KernelDPI TIN.EntropyKL
open scoped Topology NNReal ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {v t : ℝ}

theorem mean_norm_sq (hv : 0 < v) :
    (∫ x, ‖x‖ ^ 2 ∂white E v) = (Module.finrank ℝ E : ℝ) * v :=
  (white_matched hv).power

private theorem den_pos (hv : 0 < v) (ht : t < 1 / (2 * v)) :
    0 < 1 - 2 * v * t := by
  rw [lt_div_iff₀ (by positivity)] at ht
  rw [mul_comm _ t]
  exact sub_pos.mpr ht

/-- Tilting by the energy only changes the variance. -/
theorem tilt_norm_sq (hv : 0 < v) (ht : t < 1 / (2 * v)) :
    (white E v).tilted (fun x => t * ‖x‖ ^ 2) = white E (v / (1 - 2 * v * t)) := by
  have hd := den_pos hv ht
  have hq : 0 < 1 / (2 * v) := by positivity
  rw [white_eq_tilted hv, tilted_tilted (integrable_exp_quadratic hq),
    white_eq_tilted (div_pos hv hd)]
  congr 1
  funext x
  rw [Pi.add_apply, quadratic, quadratic]
  field_simp
  ring

theorem interior_norm_sq (hv : 0 < v) (ht : t < 1 / (2 * v)) :
    t ∈ interior (integrableExpSet (fun x : E => ‖x‖ ^ 2) (white E v)) := by
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [Iio_mem_nhds ht] with s hs
  change Integrable (fun x : E => Real.exp (s * ‖x‖ ^ 2)) (white E v)
  by_contra hn
  have he := tilt_norm_sq (E := E) hv (show s < 1 / (2 * v) from hs)
  rw [tilted_of_not_integrable (f := fun x : E => s * ‖x‖ ^ 2) hn] at he
  exact (NeZero.ne (white E _)) he.symm

theorem memLp_two (hv : 0 < v) : MemLp (fun x : E => ‖x‖ ^ 2) 2 (white E v) := by
  have h := interior_norm_sq (E := E) hv (by positivity : 0 < 1 / (2 * v))
  simpa using memLp_of_mem_interior_integrableExpSet h (2 : ℝ≥0)

/-- The derivative of the cumulant generating function at every admissible tilt. -/
theorem deriv_cgf_norm_sq (hv : 0 < v) (ht : t < 1 / (2 * v)) :
    deriv (cgf (fun x : E => ‖x‖ ^ 2) (white E v)) t =
      (Module.finrank ℝ E : ℝ) * (v / (1 - 2 * v * t)) := by
  rw [← integral_tilted_mul_self (interior_norm_sq hv ht), tilt_norm_sq hv ht,
    mean_norm_sq (div_pos hv (den_pos hv ht))]

theorem variance_norm_sq (hv : 0 < v) :
    variance (fun x : E => ‖x‖ ^ 2) (white E v) =
      2 * (Module.finrank ℝ E : ℝ) * v ^ 2 := by
  have h0 : 0 < 1 / (2 * v) := by positivity
  have he := variance_tilted_mul (interior_norm_sq (E := E) hv h0)
  rw [tilt_norm_sq hv h0, mul_zero, sub_zero, div_one, iteratedDeriv_succ, iteratedDeriv_one] at he
  have hnear : deriv (cgf (fun x : E => ‖x‖ ^ 2) (white E v)) =ᶠ[𝓝 0]
      fun t => (Module.finrank ℝ E : ℝ) * (v / (1 - 2 * v * t)) := by
    filter_upwards [Iio_mem_nhds h0] with t ht
    exact deriv_cgf_norm_sq hv ht
  have hd := (((hasDerivAt_const (0 : ℝ) v).div
    (((hasDerivAt_id' (0 : ℝ)).const_mul (2 * v)).const_sub 1)
      (by simp)).const_mul (Module.finrank ℝ E : ℝ))
  rw [he, hnear.deriv_eq]
  convert hd.deriv using 1
  simp
  ring

theorem centered_moment (hv : 0 < v) :
    (∫ x, (‖x‖ ^ 2 - (Module.finrank ℝ E : ℝ) * v) ^ 2 ∂white E v) =
      2 * (Module.finrank ℝ E : ℝ) * v ^ 2 := by
  rw [← variance_norm_sq hv, variance_eq_integral (by fun_prop), mean_norm_sq hv]

end

end TIN.NormMoments
