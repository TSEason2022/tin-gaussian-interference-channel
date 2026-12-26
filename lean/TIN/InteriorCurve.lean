import TIN.HeatAnalytic
import TIN.HeatPrediction
import TIN.FiniteReceiver
import TIN.ScalarNormalize

/-!
# Interior differentiability of the physical deficit

No density or finite support is required of the input. At positive time,
reserve half the noise to produce a strictly positive starting density.
The local heat-flow calculation is then applied at the remaining time.
-/

namespace TIN.InteriorCurve
open MeasureTheory ProbabilityTheory InformationTheory Filter Topology Set
open KernelDPI HeatFlow HeatBoundary
open scoped ENNReal
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {t s P : ℝ}

/-- Prior convolved with the heat kernel. -/
def density (μ : Measure E) (t : ℝ) : E → ℝ := HeatPrediction.numerator μ (fun _ => 1) t

theorem density_meas (μ : Measure E) [SFinite μ] (t : ℝ) : Measurable (density μ t) := by
  have hm : StronglyMeasurable (Function.uncurry fun x y : E => gaussian t (x-y) * 1) := by
    dsimp [Function.uncurry, gaussian]
    exact Measurable.stronglyMeasurable (by fun_prop)
  exact (hm.integral_prod_right (ν := μ)).measurable

theorem density_int (μ : Measure E) [IsProbabilityMeasure μ] (ht : 0 < t) :
    Integrable (density μ t) :=
  HeatPrediction.numerator_integrable ht (integrable_const _)

theorem density_pos (μ : Measure E) [IsProbabilityMeasure μ] (ht : 0 < t) (x : E) :
    0 < density μ t x := by
  simp only [density, HeatPrediction.numerator, mul_one]
  have hi : Integrable (fun y => gaussian t (x-y)) μ :=
    (integrable_const (gaussian t (0:E))).mono' (by unfold gaussian; fun_prop)
      (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (gaussian_pos _ _).le]
        exact gaussian_le ht _)
  rw [integral_pos_iff_support_of_nonneg (fun _ => (gaussian_pos _ _).le) hi]
  have he : Function.support (fun y : E => gaussian t (x-y)) = univ :=
    Set.eq_univ_of_forall fun y => (gaussian_pos _ _).ne'
  rw [he, measure_univ]
  exact one_pos

theorem density_eq (μ : Measure E) [IsProbabilityMeasure μ] (ht : 0 < t) :
    law (density μ t) = μ ∗ white E t := by
  ext1 A hA
  have he := HeatPrediction.event ht (integrable_const (μ := μ) (1 : ℝ)) hA
  change (∫ _ in HeatPrediction.observe ⁻¹' A, (1:ℝ) ∂μ.prod (white E t)) =
    ∫ x in A, density μ t x at he
  rw [setIntegral_const, smul_eq_mul, mul_one] at he
  rw [law, withDensity_apply _ hA, ← ofReal_integral_eq_lintegral_ofReal
    (density_int μ ht).integrableOn (ae_of_all _ fun y => (density_pos μ ht y).le), ← he,
    ofReal_measureReal, Measure.conv, Measure.map_apply (by fun_prop) hA]
  rfl

private theorem finite_moment (hμ : Integrable (fun x => ‖x‖ ^ 2) μ) (ht : 0 < t) :
    Integrable (fun x => ‖x‖ ^ 2) (μ ∗ white E t) := by
  have h₁ : MemLp (fun x => x) 2 μ := (memLp_two_iff_integrable_sq_norm
    (by fun_prop)).mpr hμ
  have hz : MemLp (fun x => x) 2 (white E t) :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr (Padding.centered_white ht.le).second
  have h := (h₁.comp_fst (white E t)).add (hz.comp_snd μ)
  rw [Measure.conv, integrable_map_measure (by fun_prop) (by fun_prop)]
  exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h

theorem finite (hμ : Integrable (fun x => ‖x‖ ^ 2) μ) (ht : 0 < t) (hP : 0 ≤ P) :
    klDiv (μ ∗ white E t) (white E (P+t)) ≠ ∞ := by
  rw [← Padding.white_conv hP ht.le]
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (HeatLimit.independent μ (white E P) hμ (Padding.centered_white hP).second ht)

theorem heat (hμ : Integrable (fun x => ‖x‖ ^ 2) μ) (hP : 0 ≤ P) (hs : 0 < s) :
    DifferentiableAt ℝ (fun u => (klDiv (μ ∗ white E u) (white E (P+u))).toReal) s := by
  let B := stdOrthonormalBasis ℝ E
  let t := s/2
  have ht : 0 < t := half_pos hs
  have hv : 0 < P+t := add_pos_of_nonneg_of_pos hP ht
  let f := density μ t
  have hf : Integrable f := density_int μ ht
  have hm : Measurable f := density_meas μ t
  have hp : ∀ x, 0 < f x := density_pos μ ht
  have hw : law f = μ ∗ white E t := density_eq μ ht
  have hprob : IsProbabilityMeasure (law f) := by rw [hw]; infer_instance
  have h₂ := (weighted_iff hm hp (fun x => ‖x‖ ^ 2)).mp (by rw [hw]; exact finite_moment hμ ht)
  let Q := normal B (P+t) 0
  have hq : law (Q.p 0) = white E (P+t) := by
    unfold Q
    rw [normal_law B hv 0 le_rfl]
    simp
  have hprob' : IsProbabilityMeasure (law (Q.p 0)) := by rw [hq]; infer_instance
  have h₀ := (density_kl (g := Q.p 0) hm (fun y => (hp y).le)
    (by dsimp [Q,normal,gaussian]; fun_prop) (fun _ => gaussian_pos _ _) hprob hprob').1.mp
      (by rw [hw,hq]; exact finite hμ ht hP)
  have ha := HeatAnalytic.analytic_density B hf hm hp hprob h₂ hv 0 h₀
  have hst : 0 < s-t := by unfold t; linarith
  have hd := deBruijn (smooth_equation hf hp B) (normal_equation B hv.le 0) ha.regular hst
  have hd' := ((hd.comp s (h := fun u => u-t) ((hasDerivAt_id' s).sub_const t)).div_const
    (-2:ℝ)).differentiableAt
  refine hd'.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds (sub_pos.mp hst)] with u hu
  have hpos : 0 ≤ u-t := (sub_nonneg.mpr (le_of_lt hu))
  have he := (energy_kl B hf hm hp hprob hv 0 hpos).2
  rw [hw,hq, Measure.conv_assoc, Padding.white_conv ht.le hpos, Padding.white_conv hv.le hpos,
    add_sub_cancel, add_assoc, add_sub_cancel] at he
  simp only [Function.comp_apply,he]
  ring

theorem scaled (μ : Measure E) [IsProbabilityMeasure μ] (hs : 0 < s) :
    (μ ∗ white E s).map (fun x => Real.sqrt s⁻¹ • x) =
      noisy (Real.sqrt s⁻¹) μ := by
  have hmap : (μ ∗ white E s).map (fun x => Real.sqrt s⁻¹ • x) =
      μ.map (fun x => Real.sqrt s⁻¹ • x) ∗
      (white E s).map (fun x => Real.sqrt s⁻¹ • x) :=
    Measure.map_conv_continuousLinearMap (Real.sqrt s⁻¹ • ContinuousLinearMap.id ℝ E)
  rw [hmap, noisy, white, Measure.map_map (by fun_prop) (by fun_prop)]
  have he : (fun x : E => Real.sqrt s⁻¹ • x) ∘ (fun x => Real.sqrt s • x) = id := by
    funext x
    simp only [Function.comp_apply, smul_smul, ← Real.sqrt_mul (inv_pos.mpr hs).le,
      inv_mul_cancel₀ hs.ne', Real.sqrt_one, one_smul, id_eq]
  rw [he, Measure.map_id]

section Physical
open EntropyKL ScalarMMSE ScalarNormalize
variable {n : ℕ} {η : ℝ} {ρ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure ρ]

theorem value_eq (hP : 0 < P) (hx : Centered ρ P) (hη : η ∈ Ioo (0:ℝ) 1) :
    value ρ P η = (klDiv (ρ ∗ white _ (P/snr η)) (white _ (P+P/snr η))).toReal := by
  let s := P/snr η
  let g := Real.sqrt (s⁻¹)
  have hr : 0 < snr η := div_pos hη.1 (sub_pos.mpr hη.2)
  have hs : 0 < s := div_pos hP hr
  have hg : 0 < g := Real.sqrt_pos.mpr (inv_pos.mpr hs)
  have hg' : Real.sqrt (snr η / P) = g := by unfold g s; rw [inv_div]
  have hpow : g ^ 2 * P = snr η := by
    rw [← hg', Real.sq_sqrt (div_pos hr hP).le, div_mul_cancel₀ _ hP.ne']
  have hy := hx.noisy g
  rw [hpow] at hy
  have : IsProbabilityMeasure (noisy g ρ) := by unfold noisy; infer_instance
  have hy' : noisy g ρ ≤ volume := conv_le_volume _ stdGaussian_le_volume
  have hp' : 0 < 1 + snr η := by positivity
  have hd := (klDiv_matched hp' (hy.matched hp' hy')).2
  have hvr : g ^ 2 * (P+s) = 1 + snr η := by
    rw [mul_add, hpow, show g ^ 2 = s⁻¹ from Real.sq_sqrt (inv_pos.mpr hs).le,
      inv_mul_cancel₀ hs.ne', add_comm]
  have he := FiniteReceiver.kl_scale (ρ ∗ white _ s) hg.ne' (add_pos hP hs).le
  rw [hvr, scaled ρ hs] at he
  rw [← he, hd, value, hg', Deficits.h, entropy_stdGaussian, finrank_euclideanSpace_fin,
    Real.log_sqrt hp'.le]
  ring

/-- Differentiability on the open interval for every centered law at the
prescribed total power, irrespective of singularities and block correlations. -/
theorem interior (_hn : 0 < n) (hP : 0 < P) (hx : Centered ρ P) (hη : η ∈ Ioo (0:ℝ) 1) :
    DifferentiableAt ℝ (value ρ P) η := by
  have hr : 0 < snr η := div_pos hη.1 (sub_pos.mpr hη.2)
  have hd : DifferentiableAt ℝ snr η :=
    (hasDerivAt_id' η).differentiableAt.div ((hasDerivAt_id' η).const_sub 1).differentiableAt
      (sub_pos.mpr hη.2).ne'
  have hc : DifferentiableAt ℝ (fun y => P / snr y) η :=
    (hasDerivAt_const η P).differentiableAt.div hd hr.ne'
  have h := (heat hx.second hP.le (div_pos hP hr)).comp η (f := fun y => P / snr y) hc
  exact h.congr_of_eventuallyEq ((isOpen_Ioo.eventually_mem hη).mono fun _ hy =>
    value_eq hP hx hy)
end Physical

end
end TIN.InteriorCurve
