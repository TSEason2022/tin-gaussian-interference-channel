import TIN.EntropyKL

/-!
# Changing the variance in a white Gaussian reference

Finite KL at one strictly positive variance already implies a finite
second moment. Compare the log likelihoods at that variance and twice
that variance, bounding the negative part of the second log likelihood
by the reverse Radon–Nikodym derivative. All other strictly positive
variances then have finite KL, with an explicit affine correction in
the log normalizer and the precision.
-/

open MeasureTheory InformationTheory
open scoped ENNReal

namespace TIN.VarianceKL
noncomputable section

open KernelDPI EntropyKL

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ] {v w : ℝ}

variable (E) in
/-- The log normalizer of the centered white law of variance v. -/
def Z (v : ℝ) : ℝ := (Module.finrank ℝ E : ℝ) / 2 * Real.log (2 * Real.pi * v)

variable (E) in
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_Z : ContinuousOn (Z E) (Set.Ioi 0) := by
  unfold Z
  refine continuousOn_const.mul (ContinuousOn.log (by fun_prop) ?_)
  intro x hx
  have : 0 < x := hx
  positivity

omit [IsProbabilityMeasure μ] in
private theorem ac_volume (hv : 0 < v) (ha : μ ≪ white E v) : μ ≪ volume := by
  rw [white_eq_tilted hv] at ha
  exact ha.trans (tilted_absolutelyContinuous _ _)

omit [IsProbabilityMeasure μ] in
private theorem ac_white (hv : 0 < v) (ha : μ ≪ volume) : μ ≪ white E v := by
  rw [white_eq_tilted hv]
  exact ha.trans (absolutelyContinuous_tilted (integrable_exp_quadratic (by positivity)))

private theorem llr_white (hv : 0 < v) (ha : μ ≪ volume) :
    ∀ᵐ x ∂μ, llr μ (white E v) x =
      Z E v + ‖x‖ ^ 2 / 2 * (1 / v) + llr μ volume x := by
  have he := integrable_exp_quadratic (E := E) (by positivity : 0 < 1 / (2 * v))
  rw [white_eq_tilted hv]
  filter_upwards [llr_tilted_right ha he] with x hx
  rw [hx, normalizer hv, Real.log_rpow (by positivity), Z, quadratic]
  ring

theorem llr_change (hv : 0 < v) (hw : 0 < w) (ha : μ ≪ white E v) :
    ∀ᵐ x ∂μ, llr μ (white E w) x = llr μ (white E v) x +
      (Z E w - Z E v) + ‖x‖ ^ 2 / 2 * (1 / w - 1 / v) := by
  have h := ac_volume hv ha
  filter_upwards [llr_white hv h, llr_white hw h] with x hx hy
  rw [hx, hy]
  ring

/-- A finite divergence to a nondegenerate Gaussian forces the second
moment to be finite, without any prior moment assumption. -/
theorem second_moment (hv : 0 < v) (hf : klDiv μ (white E v) ≠ ∞) :
    Integrable (fun x => ‖x‖ ^ 2) μ := by
  obtain ⟨ha,hi⟩ := klDiv_ne_top_iff.mp hf
  have hw : 0 < 2 * v := by positivity
  have ha' := ac_white hw (ac_volume hv ha)
  have hr : Integrable (fun x => ((white E (2 * v)).rnDeriv μ x).toReal) μ :=
    Measure.integrable_toReal_rnDeriv
  have hu := ((hi.add (integrable_const (Z E (2 * v) - Z E v))).add hr).const_mul (4 * v)
  refine integrable_of_le_of_le (by fun_prop)
    (ae_of_all _ fun x => sq_nonneg _) ?_ (integrable_const (0 : ℝ)) hu
  filter_upwards [llr_change hv hw ha, neg_llr ha'] with x hx hy
  have hl : -llr μ (white E (2 * v)) x ≤ ((white E (2 * v)).rnDeriv μ x).toReal :=
    hy.trans_le (Real.log_le_self ENNReal.toReal_nonneg)
  calc
    ‖x‖ ^ 2 = (4 * v) * (llr μ (white E v) x + (Z E (2 * v) - Z E v) +
        -llr μ (white E (2 * v)) x) := by rw [hx]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_right hl _) (by positivity)

/-- Change of reference with the actual half-second-moment coefficient. -/
theorem change_exact (hv : 0 < v) (hf : klDiv μ (white E v) ≠ ∞) (hw : 0 < w) :
    klDiv μ (white E w) ≠ ∞ ∧
      (klDiv μ (white E w)).toReal = (klDiv μ (white E v)).toReal +
        (Z E w - Z E v) + ((∫ x, ‖x‖ ^ 2 ∂μ) / 2) * (1 / w - 1 / v) := by
  obtain ⟨ha,hi⟩ := klDiv_ne_top_iff.mp hf
  have ha' := ac_white hw (ac_volume hv ha)
  have he := llr_change hv hw ha
  have hq := ((second_moment hv hf).div_const 2).mul_const (1 / w - 1 / v)
  have hl : Integrable (fun x => llr μ (white E v) x + (Z E w - Z E v)) μ :=
    hi.add (integrable_const (Z E w - Z E v))
  refine ⟨klDiv_ne_top ha' ((hl.add hq).congr (Filter.EventuallyEq.symm he)), ?_⟩
  rw [toReal_klDiv_of_measure_eq ha' (by simp), toReal_klDiv_of_measure_eq ha (by simp),
    integral_congr_ae he, integral_add hl hq, integral_add hi (integrable_const _),
    integral_mul_const, integral_div]
  simp

/-- All positive variances share the same nonnegative coefficient. -/
theorem change (hv : 0 < v) (hf : klDiv μ (white E v) ≠ ∞) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w : ℝ, 0 < w → klDiv μ (white E w) ≠ ∞ ∧
      (klDiv μ (white E w)).toReal = (klDiv μ (white E v)).toReal +
        (Z E w - Z E v) + M * (1 / w - 1 / v) :=
  ⟨(∫ x, ‖x‖ ^ 2 ∂μ) / 2, div_nonneg (integral_nonneg fun _ => sq_nonneg _) (by positivity),
    fun _ hw => change_exact hv hf hw⟩

end
end TIN.VarianceKL
