import TIN.AdditiveMI
import TIN.DecoderDPI
import TIN.BlockInfo

/-!
# Mean information density of the transmitted block

The desired and interfering input laws have finite second moments.
Neither law need have a density, be centered or factor across coordinates.
Averaging the log likelihood under the transmitted triple gives the
difference of the two differential entropies, equivalently the finite
mutual information of the desired word and its observation.
-/

namespace TIN.BlockMean

open MeasureTheory ProbabilityTheory InformationTheory
open PhysicalCode KernelDPI EntropyKL
open scoped ENNReal

noncomputable section

variable {n : ℕ} {μ ν : Measure (Space n)}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private theorem second_conv (hμ : Integrable (fun x => ‖x‖^2) μ)
    (hν : Integrable (fun y => ‖y‖^2) ν) :
    Integrable (fun z => ‖z‖^2) (μ ∗ ν) := by
  have hx : MemLp (fun x => x) 2 μ :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr hμ
  have hy : MemLp (fun y => y) 2 ν :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr hν
  have h := (hx.comp_fst ν).add (hy.comp_snd μ)
  rw [Measure.conv, integrable_map_measure (by fun_prop) (by fun_prop)]
  exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h

private theorem observations (hμ : Integrable (fun x => ‖x‖^2) μ)
    (hν : Integrable (fun y => ‖y‖^2) ν) (g : ℝ) :
    let V := noisy g ν
    let Y := μ ∗ V
    V ≪ volume ∧ Y ≪ volume ∧ Integrable (llr V volume) V ∧ Integrable (llr Y volume) Y := by
  have : IsProbabilityMeasure (noisy g ν) := by unfold noisy; infer_instance
  have hscaled : Integrable (fun x => ‖x‖^2) (ν.map (fun x => g • x)) := by
    rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    simpa only [Function.comp_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] using
      hν.const_mul (g^2)
  have hv : Integrable (fun x => ‖x‖^2) (noisy g ν) :=
    second_conv hscaled stdGaussian_centered.second
  have hV : noisy g ν ≤ volume := by
    unfold noisy
    exact conv_le_volume _ stdGaussian_le_volume
  have hY := conv_le_volume μ hV
  exact ⟨Measure.absolutelyContinuous_of_le hV, Measure.absolutelyContinuous_of_le hY,
    DecoderDPI.integrable_log_density hV hv,
    DecoderDPI.integrable_log_density hY (second_conv hμ hv)⟩

/-- Identification with the KL definition, including finiteness. -/
theorem mutualInfo_eq (hμ : Integrable (fun x => ‖x‖^2) μ)
    (hν : Integrable (fun y => ‖y‖^2) ν) (g : ℝ) :
    AdditiveMI.mutualInfo μ (noisy g ν) ≠ ∞ ∧
      (AdditiveMI.mutualInfo μ (noisy g ν)).toReal = entropy (μ ∗ noisy g ν) - entropy (noisy g ν) := by
  have : IsProbabilityMeasure (noisy g ν) := by unfold noisy; infer_instance
  obtain ⟨hv,hy,hvi,hyi⟩ := observations hμ hν g
  exact AdditiveMI.mutualInfo_eq hv hy hvi hyi

private theorem pull_log {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    (A : Ω → Space n) (ha : Measurable A) (hlaw : ρ.map A = ν)
    (hac : ν ≪ volume) (hi : Integrable (llr ν volume) ν) :
    Integrable (fun z => llr ν volume (A z)) ρ ∧
      (∫ z, llr ν volume (A z) ∂ρ) = -entropy ν := by
  have hm : MeasurePreserving A ρ ν := ⟨ha, hlaw⟩
  refine ⟨hm.integrable_comp_of_integrable hi, ?_⟩
  rw [DecoderDPI.entropy_eq_neg_llr hac, neg_neg,
    ← integral_map ha.aemeasurable (measurable_llr ν volume).aestronglyMeasurable, hlaw]

/-- The disturbance retains its law when the independent desired word
is present and then subtracted from the received vector. -/
theorem residual_law (μ ν : Measure (Space n)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (g : ℝ) :
    (μ.prod (ν.prod (stdGaussian (Space n)))).map
      (fun z => CodeAchieve.received g z - z.1) = noisy g ν := by
  let f := fun z : Space n × Space n => g • z.1 + z.2
  simp only [CodeAchieve.received, add_sub_cancel_left]
  change (μ.prod (ν.prod (stdGaussian (Space n)))).map (f ∘ Prod.snd) = _
  rw [← Measure.map_map (show Measurable f by unfold f; fun_prop) measurable_snd,
    Measure.map_snd_prod, measure_univ, one_smul]
  exact BlockInfo.noise_law ν g


/-- The true-pair score needs only an integrable logarithm. The score
itself is integrated under the independent-competitor law elsewhere. -/
theorem mean (hμ : Integrable (fun x => ‖x‖^2) μ)
    (hν : Integrable (fun x => ‖x‖^2) ν) (g : ℝ) :
    Integrable (fun t => Real.log (BlockInfo.score μ ν g (t.1, CodeAchieve.received g t)))
      (μ.prod (ν.prod (stdGaussian (Space n)))) ∧
    (∫ t, Real.log (BlockInfo.score μ ν g (t.1, CodeAchieve.received g t))
      ∂μ.prod (ν.prod (stdGaussian (Space n)))) = entropy (μ ∗ noisy g ν) - entropy (noisy g ν) := by
  have : IsProbabilityMeasure (noisy g ν) := by unfold noisy; infer_instance
  obtain ⟨hv,hy,hvi,hyi⟩ := observations hμ hν g
  obtain ⟨iv,ev⟩ := pull_log _ _ (by unfold CodeAchieve.received; fun_prop)
    (residual_law μ ν g) hv hvi
  obtain ⟨iy,ey⟩ := pull_log _ _ (by unfold CodeAchieve.received; fun_prop)
    (BlockInfo.output_law μ ν g) hy hyi
  simp only [BlockInfo.log_score]
  refine ⟨iv.sub iy, ?_⟩
  rw [integral_sub iv iy, ev, ey]
  ring

/-- In particular, the threshold in an information-density decoder uses
the mutual information per input block, in nats. -/
theorem mean_eq_mutualInfo (hμ : Integrable (fun x => ‖x‖^2) μ)
    (hν : Integrable (fun x => ‖x‖^2) ν) (g : ℝ) :
    (∫ t, Real.log (BlockInfo.score μ ν g (t.1, CodeAchieve.received g t))
      ∂μ.prod (ν.prod (stdGaussian (Space n)))) = (AdditiveMI.mutualInfo μ (noisy g ν)).toReal :=
  (mean hμ hν g).2.trans (mutualInfo_eq hμ hν g).2.symm

theorem entropy_difference_nonneg (hμ : Integrable (fun x => ‖x‖^2) μ)
    (hν : Integrable (fun x => ‖x‖^2) ν) (g : ℝ) :
    0 ≤ entropy (μ ∗ noisy g ν) - entropy (noisy g ν) := by
  rw [← (mutualInfo_eq hμ hν g).2]
  exact ENNReal.toReal_nonneg

end
end TIN.BlockMean
