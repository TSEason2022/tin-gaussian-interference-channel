import TIN.CodeAchieve

/-!
# A likelihood score for arbitrary block input laws

The input laws need not have densities. The Gaussian disturbance and output
are equivalent to Lebesgue measure. Taking the exponential of a log density
gives an everywhere positive version, so the test is defined at every pair
of a proposed word and an observation.
-/

namespace TIN.BlockInfo

open MeasureTheory ProbabilityTheory PhysicalCode KernelDPI EntropyKL
open scoped ENNReal

noncomputable section

variable {n : ℕ}

/-- An everywhere positive version of the density for laws equivalent to volume. -/
def dens (ρ : Measure (Space n)) (x : Space n) : ℝ := Real.exp (llr ρ volume x)

theorem dens_pos (ρ : Measure (Space n)) (x : Space n) : 0 < dens ρ x := Real.exp_pos _

theorem dens_measurable (ρ : Measure (Space n)) : Measurable (dens ρ) :=
  (measurable_llr ρ volume).exp

variable (μ ν : Measure (Space n))

/-- Conditional output density at the proposed word, divided by the marginal
output density. The incoming cross gain is signed. -/
def score (g : ℝ) (z : Space n × Space n) : ℝ :=
  dens (noisy g ν) (z.2 - z.1) / dens (μ ∗ noisy g ν) z.2

theorem measurable (g : ℝ) : Measurable (score μ ν g) :=
  ((dens_measurable _).comp (measurable_snd.sub measurable_fst)).div
    ((dens_measurable _).comp measurable_snd)

theorem pos (g : ℝ) (z : Space n × Space n) : 0 < score μ ν g z :=
  div_pos (dens_pos _ _) (dens_pos _ _)

theorem log_score (g : ℝ) (z : Space n × Space n) :
    Real.log (score μ ν g z) = llr (noisy g ν) volume (z.2 - z.1) -
      llr (μ ∗ noisy g ν) volume z.2 := by
  rw [score, Real.log_div (dens_pos _ _).ne' (dens_pos _ _).ne', dens, dens,
    Real.log_exp, Real.log_exp]

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
theorem noise_law (g : ℝ) :
    (ν.prod (stdGaussian (Space n))).map (fun z => g • z.1 + z.2) = noisy g ν := by
  have he := Measure.map_prod_map ν (stdGaussian (Space n))
    (show Measurable (fun x : Space n => g • x) by fun_prop) measurable_id
  rw [Measure.map_id] at he
  rw [noisy, Measure.conv, he, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

omit [IsProbabilityMeasure μ] in
theorem output_law (g : ℝ) :
    (μ.prod (ν.prod (stdGaussian (Space n)))).map (CodeAchieve.received g) = μ ∗ noisy g ν := by
  have he := Measure.map_prod_map μ (ν.prod (stdGaussian (Space n))) measurable_id
    (show Measurable (fun z : Space n × Space n => g • z.1 + z.2) by fun_prop)
  rw [Measure.map_id] at he
  rw [← noise_law ν g, Measure.conv, he, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- Convolution by a probability law preserves equivalence to volume.
The reverse absolute continuity follows by translation invariance. -/
private theorem conv_reverse {ρ : Measure (Space n)} [IsProbabilityMeasure ρ]
    (hρ : volume ≪ ρ) : volume ≪ μ ∗ ρ := by
  have hv : μ ∗ (volume : Measure (Space n)) = volume :=
    (measurePreserving_snd.comp (measurePreserving_prod_add μ volume)).map_eq
  rw [← hv]
  exact ((Measure.AbsolutelyContinuous.rfl (μ := μ)).prod hρ).map
    (show Measurable (fun z : Space n × Space n => z.1 + z.2) by fun_prop)

theorem noise_ac (g : ℝ) :
    noisy g ν ≪ volume ∧ volume ≪ noisy g ν := by
  have : IsProbabilityMeasure (ν.map (fun y => g • y)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  refine ⟨(conv_le_volume _ stdGaussian_le_volume).absolutelyContinuous,
    conv_reverse _ ?_⟩
  rw [← white_one, white_eq_tilted one_pos]
  exact absolutelyContinuous_tilted (integrable_exp_quadratic (by positivity))

theorem output_ac (g : ℝ) :
    μ ∗ noisy g ν ≪ volume ∧ volume ≪ μ ∗ noisy g ν := by
  have : IsProbabilityMeasure (ν.map (fun y => g • y)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have : IsProbabilityMeasure (noisy g ν) := by unfold noisy; infer_instance
  exact ⟨(conv_le_volume μ (conv_le_volume _ stdGaussian_le_volume)).absolutelyContinuous,
    conv_reverse μ (noise_ac ν g).2⟩

private theorem dens_ae {ρ : Measure (Space n)} [IsProbabilityMeasure ρ]
    (hρ : ρ ≪ volume ∧ volume ≪ ρ) :
    (fun x => ENNReal.ofReal (dens ρ x)) =ᵐ[volume] ρ.rnDeriv volume := by
  filter_upwards [hρ.2.ae_le (Measure.rnDeriv_pos hρ.1),
    Measure.rnDeriv_ne_top ρ volume] with x hx ht
  rw [dens, llr, Real.exp_log (ENNReal.toReal_pos hx.ne' ht), ENNReal.ofReal_toReal ht]

private theorem mass {ρ : Measure (Space n)} [IsProbabilityMeasure ρ]
    (hρ : ρ ≪ volume ∧ volume ≪ ρ) :
    (∫⁻ x, ENNReal.ofReal (dens ρ x)) = 1 := by
  rw [lintegral_congr_ae (dens_ae hρ), Measure.lintegral_rnDeriv hρ.1, measure_univ]

theorem score_mass (g : ℝ) (x : Space n) :
    (∫⁻ y, ENNReal.ofReal (score μ ν g (x,y)) ∂(μ ∗ noisy g ν)) = 1 := by
  have : IsProbabilityMeasure (noisy g ν) := by
    rw [← noise_law ν g]
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hm : Measurable (fun y => ENNReal.ofReal (score μ ν g (x,y))) :=
    ((measurable μ ν g).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  rw [← lintegral_rnDeriv_mul (output_ac μ ν g).1 hm.aemeasurable,
    ← mass (noise_ac ν g),
    ← lintegral_sub_right_eq_self (fun y => ENNReal.ofReal (dens (noisy g ν) y)) x]
  refine lintegral_congr_ae ?_
  filter_upwards [dens_ae (output_ac μ ν g)] with y hy
  rw [← hy, ← ENNReal.ofReal_mul (dens_pos _ _).le, score,
    mul_div_cancel₀ _ (dens_pos _ _).ne']


/-- Against the marginal output law the score has integral one for every
fixed candidate word, with no distributional hypothesis on that word. -/
theorem moment (g : ℝ) (x : Space n) :
    Integrable (fun y => score μ ν g (x,y))
      ((μ.prod (ν.prod (stdGaussian (Space n)))).map (CodeAchieve.received g)) ∧
    (∫ y, score μ ν g (x,y) ∂((μ.prod (ν.prod (stdGaussian (Space n)))).map
      (CodeAchieve.received g))) = 1 := by
  rw [output_law μ ν g]
  have hm : Measurable (fun y => score μ ν g (x,y)) :=
    (measurable μ ν g).comp (measurable_const.prodMk measurable_id)
  have hp : 0 ≤ᵐ[μ ∗ noisy g ν] (fun y => score μ ν g (x,y)) :=
    ae_of_all _ fun y => (pos μ ν g (x,y)).le
  have he := score_mass μ ν g x
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable hp).mp
    (he ▸ ENNReal.one_ne_top), ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hp hm.aestronglyMeasurable, he, ENNReal.toReal_one]

end

end TIN.BlockInfo
