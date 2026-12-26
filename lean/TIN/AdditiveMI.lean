import TIN.EntropyKL
import Mathlib.MeasureTheory.Group.Prod

/-!
# Mutual information for additive channels

With independent input and disturbance the joint law of the input and
output is obtained from their product by a shear. The reference measure
for this shear is the input law times Lebesgue measure. This works for
arbitrary, possibly singular input laws and needs no positivity assumption
on the output density outside its support.
-/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace TIN.AdditiveMI

open EntropyKL
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Joint distribution of the input and the sum of input and independent noise. -/
def joint (μ V : Measure E) : Measure (E × E) :=
  (μ.prod V).map (fun z : E × E ↦ (z.1, z.1 + z.2))

/-- Mutual information in nats, allowing infinity before proving finiteness. -/
def mutualInfo (μ V : Measure E) : ℝ≥0∞ :=
  klDiv (joint μ V) (μ.prod (μ ∗ V))

variable {μ V : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure V]

instance joint_prob : IsProbabilityMeasure (joint μ V) := by
  unfold joint
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

omit [IsProbabilityMeasure μ] in
theorem joint_fst : (joint μ V).map Prod.fst = μ := by
  rw [joint, Measure.map_map measurable_fst (by fun_prop)]
  exact measurePreserving_fst.map_eq

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure V] in
theorem joint_snd : (joint μ V).map Prod.snd = μ ∗ V := by
  rw [joint, Measure.map_map measurable_snd (by fun_prop)]
  rfl

/-- For equal first factors, only the second density appears. -/
private theorem prod_density (μ : Measure E) (hV : V ≪ volume) :
    μ.prod V = (μ.prod volume).withDensity (fun z ↦ V.rnDeriv volume z.2) := by
  rw [← prod_withDensity_right (Measure.measurable_rnDeriv _ _),
    Measure.withDensity_rnDeriv_eq _ _ hV]

private theorem prod_llr (μ : Measure E) [IsProbabilityMeasure μ] (hV : V ≪ volume) :
    llr (μ.prod V) (μ.prod volume) =ᵐ[μ.prod volume] fun z ↦ llr V volume z.2 := by
  rw [prod_density μ hV]
  filter_upwards [Measure.rnDeriv_withDensity (μ.prod volume)
    ((Measure.measurable_rnDeriv V volume).comp measurable_snd)] with z hz
  exact congrArg (fun u : ℝ≥0∞ ↦ Real.log u.toReal) hz

omit [IsProbabilityMeasure V] in
/-- Absolute continuity of the joint law with respect to input law times
volume, by translation invariance of volume. -/
theorem joint_ac (hV : V ≪ volume) :
    joint μ V ≪ μ.prod volume := by
  have he : MeasurableEmbedding (fun z : E × E ↦ (z.1, z.1 + z.2)) :=
    (MeasurableEquiv.shearAddRight E).measurableEmbedding
  have h := he.absolutelyContinuous_map ((Measure.AbsolutelyContinuous.rfl (μ := μ)).prod hV)
  rw [(measurePreserving_prod_add μ volume).map_eq] at h
  exact h

/-- The joint law gives zero mass to the set where the output density is
zero, by its second marginal. This handles possible density zeros without
assuming the output is equivalent to Lebesgue measure. -/
theorem joint_ac_prod (hV : V ≪ volume) (hY : μ ∗ V ≪ volume) :
    joint μ V ≪ μ.prod (μ ∗ V) := by
  have hpos : ∀ᵐ z ∂joint μ V, 0 < (μ ∗ V).rnDeriv volume z.2 := by
    have h := Measure.rnDeriv_pos hY
    rw [← joint_snd] at h
    simpa only [joint_snd] using ae_of_ae_map measurable_snd.aemeasurable h
  rw [prod_density μ hY, ← Measure.ae_le_iff_absolutelyContinuous]
  intro s hs
  change ∀ᵐ z ∂(μ.prod volume).withDensity (fun z ↦ (μ ∗ V).rnDeriv volume z.2), z ∈ s at hs
  rw [ae_withDensity_iff (by exact (Measure.measurable_rnDeriv _ _).comp measurable_snd)] at hs
  change ∀ᵐ z ∂joint μ V, z ∈ s
  filter_upwards [hpos, (joint_ac hV).ae_le hs] with z hz hs'
  exact hs' hz.ne'

/-- Factor the likelihood ratio through a common reference measure. -/
private theorem llr_diff {α : Type*} [MeasurableSpace α] {P Q R : Measure α}
    [SigmaFinite P] [SigmaFinite Q] [SigmaFinite R] (hp : P ≪ Q) (hq : Q ≪ R) :
    llr P Q =ᵐ[P] fun z ↦ llr P R z - llr Q R z := by
  filter_upwards [hp.ae_le (Measure.rnDeriv_mul_rnDeriv' (μ := P) hq),
    Measure.rnDeriv_pos hp, hp.ae_le (Measure.rnDeriv_pos hq),
    hp.ae_le (Measure.rnDeriv_ne_top P Q),
    (hp.trans hq).ae_le (Measure.rnDeriv_ne_top Q R)] with z he h1 h2 hf hg
  rw [Pi.mul_apply] at he
  simp only [llr, ← he, ENNReal.toReal_mul,
    Real.log_mul (ENNReal.toReal_pos h1.ne' hf).ne' (ENNReal.toReal_pos h2.ne' hg).ne',
    add_sub_cancel_right]

/-- The information density at the pair (x,x+v) is the log density of
the disturbance at v minus the log density of the output at x+v. -/
theorem information_density (hV : V ≪ volume) (hY : μ ∗ V ≪ volume) :
    (fun z : E × E ↦ llr (joint μ V) (μ.prod (μ ∗ V)) (z.1, z.1 + z.2)) =ᵐ[μ.prod V]
      fun z ↦ llr V volume z.2 - llr (μ ∗ V) volume (z.1 + z.2) := by
  let f := fun z : E × E ↦ (z.1, z.1 + z.2)
  have he : MeasurableEmbedding f := (MeasurableEquiv.shearAddRight E).measurableEmbedding
  have h := llr_diff (joint_ac_prod hV hY)
    ((Measure.AbsolutelyContinuous.rfl (μ := μ)).prod hY)
  have hv := ((Measure.AbsolutelyContinuous.rfl (μ := μ)).prod hV).ae_le (prod_llr μ hV)
  have hy := (joint_ac (μ := μ) hV).ae_le (prod_llr μ hY)
  have ht := he.rnDeriv_map (μ.prod V) (μ.prod volume)
  have hm : (μ.prod volume).map f = μ.prod volume := (measurePreserving_prod_add μ volume).map_eq
  rw [hm] at ht
  have ht' := ((Measure.AbsolutelyContinuous.rfl (μ := μ)).prod hV).ae_le ht
  filter_upwards [ae_of_ae_map he.measurable.aemeasurable h, hv,
    ae_of_ae_map he.measurable.aemeasurable hy, ht'] with z hz hzv hzy hzt
  have heq : llr (joint μ V) (μ.prod volume) (f z) = llr (μ.prod V) (μ.prod volume) z :=
    congrArg (fun u : ℝ≥0∞ ↦ Real.log u.toReal) hzt
  exact hz.trans (congrArg₂ (· - ·) (heq.trans hzv) hzy)

/-- Mutual information is finite and is the entropy increase under
convolution. No density or moment assumption is made on the input. -/
theorem mutualInfo_eq (hv : V ≪ volume) (hy : μ ∗ V ≪ volume)
    (hvi : Integrable (llr V volume) V)
    (hyi : Integrable (llr (μ ∗ V) volume) (μ ∗ V)) :
    mutualInfo μ V ≠ ∞ ∧ (mutualInfo μ V).toReal = entropy (μ ∗ V) - entropy V := by
  have he : MeasurableEmbedding (fun z : E × E ↦ (z.1, z.1 + z.2)) :=
    (MeasurableEquiv.shearAddRight E).measurableEmbedding
  have hs : MeasurePreserving (@Prod.snd E E) (μ.prod V) V := measurePreserving_snd
  have ha : MeasurePreserving (fun z : E × E ↦ z.1 + z.2) (μ.prod V) (μ ∗ V) :=
    ⟨by fun_prop, rfl⟩
  have hi : Integrable (fun z ↦ llr V volume z.2) (μ.prod V) :=
    (hs.integrable_comp hvi.aestronglyMeasurable).mpr hvi
  have hj : Integrable (fun z ↦ llr (μ ∗ V) volume (z.1 + z.2)) (μ.prod V) :=
    (ha.integrable_comp hyi.aestronglyMeasurable).mpr hyi
  have hac := joint_ac_prod hv hy
  have hd := information_density hv hy
  have hint : Integrable (llr (joint μ V) (μ.prod (μ ∗ V))) (joint μ V) :=
    he.integrable_map_iff.mpr ((hi.sub hj).congr hd.symm)
  refine ⟨klDiv_ne_top hac hint, ?_⟩
  have hs' : (∫ z, llr V volume z.2 ∂μ.prod V) = ∫ x, llr V volume x ∂V :=
    (integral_map hs.measurable.aemeasurable
      (f := llr V volume) (by rw [hs.map_eq]; exact hvi.aestronglyMeasurable)).symm.trans
        (by rw [hs.map_eq])
  have ha' : (∫ z, llr (μ ∗ V) volume (z.1 + z.2) ∂μ.prod V) =
      ∫ x, llr (μ ∗ V) volume x ∂(μ ∗ V) :=
    (integral_map ha.measurable.aemeasurable (f := llr (μ ∗ V) volume)
      hyi.aestronglyMeasurable).symm
  unfold mutualInfo entropy density
  rw [toReal_klDiv_of_measure_eq hac (by simp), integral_rnDeriv_mul_log hy,
    integral_rnDeriv_mul_log hv]
  conv_lhs => arg 1; unfold joint
  rw [he.integral_map, integral_congr_ae hd, integral_sub hi hj, hs', ha']
  ring

end
end TIN.AdditiveMI
