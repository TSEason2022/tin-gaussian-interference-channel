import TIN.HeatLimit
import TIN.HeatFlow

/-!
# The endpoints of de Bruijn's identity at the level of densities

Both initial laws are represented by Lebesgue densities. The reference
may have any center, which treats a conditional observation without the
need to recenter its derivatives. The same initial second-moment assumption
is used for every positive smoothing time.
-/

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology Set
open scoped ENNReal
namespace TIN.HeatBoundary
open KernelDPI HeatFlow
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {f : E → ℝ} {v s : ℝ}

def law (r : E → ℝ) : Measure E :=
  volume.withDensity fun y => ENNReal.ofReal (r y)

/-- The differential entropy functional agrees with the measure divergence
for Lebesgue densities. Integrability is needed exactly for finiteness. -/
theorem density_kl {r g : E → ℝ} (hr : Measurable r) (hn : ∀ y, 0 ≤ r y)
    (hg : Measurable g) (hp : ∀ y, 0 < g y)
    (hμ : IsProbabilityMeasure (law r)) (hν : IsProbabilityMeasure (law g)) :
    (klDiv (law r) (law g) ≠ ∞ ↔ Integrable (fun y => Variational.term (r y) (g y))) ∧
      (klDiv (law r) (law g)).toReal = Variational.kl volume r g := by
  have hr' : AEMeasurable (fun y => ENNReal.ofReal (r y)) volume := hr.ennreal_ofReal.aemeasurable
  have hg' : AEMeasurable (fun y => ENNReal.ofReal (g y)) volume := hg.ennreal_ofReal.aemeasurable
  have hg₀ : ∀ᵐ y ∂volume, ENNReal.ofReal (g y) ≠ 0 :=
    ae_of_all _ fun y => ENNReal.ofReal_ne_zero_iff.mpr (hp y)
  have hr₁ : ∀ᵐ y ∂volume, ENNReal.ofReal (r y) < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hac : law r ≪ law g :=
    (withDensity_absolutelyContinuous _ _).trans (withDensity_absolutelyContinuous' hg' hg₀)
  have he : (fun y => (ENNReal.ofReal (r y)).toReal • llr (law r) (law g) y)
      =ᵐ[volume] fun y => Variational.term (r y) (g y) := by
    filter_upwards [Measure.rnDeriv_withDensity_right (law r) volume hg' hg₀
      (ae_of_all _ fun _ => ENNReal.ofReal_ne_top), Measure.rnDeriv_withDensity₀ volume hr']
      with y h₁ h₂
    change (law r).rnDeriv (law g) y =
      (ENNReal.ofReal (g y))⁻¹ * (law r).rnDeriv volume y at h₁
    change (law r).rnDeriv volume y = ENNReal.ofReal (r y) at h₂
    rw [llr, h₁, h₂, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (hn y), ENNReal.toReal_ofReal (hp y).le, smul_eq_mul,
      ← div_eq_inv_mul, Variational.term]
  constructor
  · rw [klDiv_ne_top_iff, and_iff_right hac]
    have h := integrable_withDensity_iff_integrable_smul₀' hr' hr₁ (g := llr (law r) (law g))
    exact h.trans (integrable_congr he)
  · rw [toReal_klDiv_of_measure_eq hac (by simp)]
    exact (integral_withDensity_eq_integral_toReal_smul₀ hr' hr₁
      (llr (law r) (law g))).trans (integral_congr_ae he)

variable {ι : Type*} [Fintype ι] (B : OrthonormalBasis ι ℝ E)

theorem smooth_meas (hm : Measurable f) (s : ℝ) : Measurable ((smooth B f).p s) := by
  by_cases h : s = 0
  · simpa [smooth,h]
  simp only [smooth, h, ↓reduceIte, normal, zero_add]
  have hf : StronglyMeasurable (Function.uncurry fun x y : E => f y * gaussian s (x - y)) := by
    dsimp [Function.uncurry, gaussian]
    exact Measurable.stronglyMeasurable (by fun_prop)
  exact hf.integral_prod_right.measurable

theorem smooth_law (hf : Integrable f) (hp : ∀ y, 0 < f y) (hs : 0 ≤ s) :
    law ((smooth B f).p s) = law f ∗ white E s := by
  have : SFinite (law f) := by unfold law; infer_instance
  rcases hs.eq_or_lt with rfl | hs
  · simp [smooth, white, Measure.map_const]
  rw [law, law, white_density hs, conv_withDensity_eq_mlconvolution₀
    hf.aemeasurable.ennreal_ofReal (by unfold gaussian; fun_prop)]
  apply withDensity_congr_ae
  refine ae_of_all _ fun x => ?_
  have hi : Integrable (fun y => f y * gaussian s (x - y)) := by
    refine (hf.norm.mul_const (gaussian s (0 : E))).mono'
      (hf.aestronglyMeasurable.mul (by unfold gaussian; fun_prop)) (ae_of_all _ ?_)
    intro y
    rw [norm_mul, Real.norm_of_nonneg (gaussian_pos _ _).le]
    exact mul_le_mul_of_nonneg_left (gaussian_le hs _) (norm_nonneg _)
  simp only [smooth, ite_eq_right hs.ne', normal, zero_add, lconvolution_def]
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun y =>
    (mul_pos (hp y) (gaussian_pos _ _)).le)]
  apply lintegral_congr
  intro y
  rw [ENNReal.ofReal_mul (hp y).le, add_comm (-y) x, sub_eq_add_neg]

theorem normal_law (hv : 0 < v) (c : E) (hs : 0 ≤ s) :
    law ((normal B v c).p s) = (white E (v+s)).map (fun y => y + c) := by
  have hm : MeasurePreserving (fun y => y + c) (volume : Measure E) volume :=
    ⟨by fun_prop, Measure.IsAddRightInvariant.map_add_right_eq_self c⟩
  have he : MeasurableEmbedding (fun y : E => y + c) :=
    (MeasurableEquiv.addRight c).measurableEmbedding
  rw [law, white_density (add_pos_of_pos_of_nonneg hv hs)]
  ext1 t ht
  rw [Measure.map_apply hm.measurable ht, withDensity_apply _ (hm.measurable ht),
    withDensity_apply _ ht, ← hm.setLIntegral_comp_preimage_emb he
      (fun y => ENNReal.ofReal ((normal B v c).p s y)) t]
  simp only [normal, add_sub_cancel_right]

theorem normal_conv (hv : 0 < v) (c : E) (hs : 0 ≤ s) :
    law ((normal B v c).p s) = law ((normal B v c).p 0) ∗ white E s := by
  rw [normal_law B hv c hs, normal_law B hv c (le_refl 0), add_zero,
    ← Measure.conv_dirac, ← Measure.conv_dirac, Measure.conv_assoc,
    Measure.conv_comm (Measure.dirac c), ← Measure.conv_assoc, Padding.white_conv hv.le hs]

theorem energy_kl (hf : Integrable f) (hm : Measurable f) (hp : ∀ y, 0 < f y)
    (hprob : IsProbabilityMeasure (law f)) (hv : 0 < v) (c : E) (hs : 0 ≤ s) :
    let P := smooth B f
    let Q := normal B v c
    let D := klDiv (law f ∗ white E s) (law (Q.p 0) ∗ white E s)
    (D ≠ ∞ ↔ Integrable (fun y => Variational.term (P.p s y) (Q.p s y))) ∧
        energy P Q s = -(2 * D.toReal) := by
  dsimp only
  rw [← smooth_law B hf hp hs, ← normal_conv B hv c hs]
  have hr : ∀ y, 0 ≤ (smooth B f).p s y := by
    intro y
    rcases hs.eq_or_lt with rfl | h
    · simpa [smooth] using (hp y).le
    exact (smooth_positive hf hp B h y).le
  have hm₁ : IsProbabilityMeasure (law ((smooth B f).p s)) := by
    rw [smooth_law B hf hp hs]; infer_instance
  have hm₂ : IsProbabilityMeasure (law ((normal B v c).p s)) := by
    rw [normal_law B hv c hs]; infer_instance
  have h := density_kl (g := (normal B v c).p s) (smooth_meas B hm s) hr
    (by dsimp [normal, gaussian]; fun_prop) (fun _ => gaussian_pos _ _) hm₁ hm₂
  exact ⟨h.1, by rw [energy_eq, h.2]⟩

private theorem reference_moment (hv : 0 < v) (c : E) :
    Integrable (fun x => ‖x‖ ^ 2) (law ((normal B v c).p 0)) := by
  rw [normal_law B hv c (le_refl 0), add_zero, integrable_map_measure (by fun_prop) (by fun_prop)]
  have h₁ : MemLp (fun x => x) 2 (white E v) :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr (Padding.centered_white hv.le).second
  have h := h₁.add (memLp_const c)
  exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h

/-- Both limits of the energy derived directly from the two represented
laws. Only the initial entropy integral is used for the two limits. -/
theorem endpoints (hf : Integrable f) (hm : Measurable f) (hp : ∀ y, 0 < f y)
    (hprob : IsProbabilityMeasure (law f)) (hv : 0 < v) (c : E)
    (h₂ : Integrable (fun x => ‖x‖ ^ 2) (law f))
    (h₀ : Integrable (fun y =>
      Variational.term ((smooth B f).p 0 y) ((normal B v c).p 0 y))) :
    ContinuousWithinAt (energy (smooth B f) (normal B v c)) (Ici 0) 0 ∧
      Tendsto (energy (smooth B f) (normal B v c)) atTop (𝓝 0) := by
  let ν := law ((normal B v c).p 0)
  have : IsProbabilityMeasure ν := by
    unfold ν
    rw [normal_law B hv c (le_refl 0)]
    infer_instance
  have hzero : white E 0 = Measure.dirac 0 := by simp [white, Measure.map_const]
  have he := energy_kl B hf hm hp hprob hv c (le_refl 0)
  dsimp only at he
  rw [hzero, Measure.conv_dirac_zero, Measure.conv_dirac_zero] at he
  have hh : klDiv (law f) ν ≠ ∞ := he.1.mpr h₀
  constructor
  · have h := (ENNReal.tendsto_toReal hh).comp (HeatLimit.initial (law f) ν)
    rw [ContinuousWithinAt, he.2]
    refine ((h.const_mul 2).neg.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (energy_kl B hf hm hp hprob hv c hs).2.symm
  · have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (HeatLimit.final (law f) ν h₂ (reference_moment B hv c))
    have h' := (h.const_mul 2).neg
    rw [ENNReal.toReal_zero, mul_zero, neg_zero] at h'
    refine h'.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    exact (energy_kl B hf hm hp hprob hv c hs).2.symm

/-- Heat-flow identity for the Gaussian convolution of a strictly positive
density, under local regularity and conditional score identification. -/
theorem flow (hf : Integrable f) (hm : Measurable f) (hp : ∀ y, 0 < f y)
    (hprob : IsProbabilityMeasure (law f)) (hv : 0 < v) (c : E)
    (h₂ : Integrable (fun x => ‖x‖ ^ 2) (law f))
    (h : Regular (smooth B f) (normal B v c)) (A : ℝ → ι → E → ℝ)
    (hpred : ∀ s, 0 < s → ∀ᵐ x ∂volume, ∀ i,
      score (smooth B f) (normal B v c) s i x = v / (v + s) * A s i x) :
    Heat.Flow v (Variational.kl volume f ((normal B v c).p 0)) (squareMean (smooth B f) A) := by
  obtain ⟨hstart,hend⟩ := endpoints B hf hm hp hprob hv c h₂ (h.entropy 0 le_rfl)
  simpa only [smooth, ite_true] using
    flow_of_limits (smooth_equation hf hp B) (normal_equation B hv.le c)
      h hstart hend v A hpred

/-- Initial finiteness alone yields integrability of every subsequent
entropy integrand. This uses no pointwise tail bounds. -/
theorem entropy (hf : Integrable f) (hm : Measurable f) (hp : ∀ y, 0 < f y)
    (hprob : IsProbabilityMeasure (law f)) (hv : 0 < v) (c : E)
    (h₀ : Integrable (fun y => Variational.term (f y) ((normal B v c).p 0 y))) :
    ∀ s : ℝ, 0 ≤ s → Integrable (fun y =>
      Variational.term ((smooth B f).p s y) ((normal B v c).p s y)) := by
  have hν : IsProbabilityMeasure (law ((normal B v c).p 0)) := by
    rw [normal_law B hv c (le_refl 0)]
    infer_instance
  have hi := (density_kl (g := (normal B v c).p 0) hm (fun y => (hp y).le)
    (by dsimp [normal, gaussian]; fun_prop) (fun _ => gaussian_pos _ _) hprob hν).1.mpr h₀
  intro s hs
  exact (energy_kl B hf hm hp hprob hv c hs).1.mp
    (ne_top_of_le_ne_top hi (HeatLimit.contraction _ _ _))

/-- The initial gradient determines the smoothed score by integration
by parts. Neither endpoint estimate nor a score identity is an input. -/
theorem flow_of_gradient (hf : Integrable f) (hm : Measurable f) (hp : ∀ y, 0 < f y)
    (hprob : IsProbabilityMeasure (law f)) (hv : 0 < v) (c : E)
    (h₂ : Integrable (fun x => ‖x‖ ^ 2) (law f))
    (h : Regular (smooth B f) (normal B v c)) {df : ι → E → ℝ}
    (hd : ∀ i, Integrable (df i)) (hf' : ∀ i y, HasLineDerivAt ℝ f (df i y) y (B i)) :
    Heat.Flow v (Variational.kl volume f ((normal B v c).p 0))
      (squareMean (smooth B f) (prediction B f df v c)) := by
  apply flow B hf hm hp hprob hv c h₂ h
  exact fun _ hs => ae_of_all _ fun x i => score_prediction hf hp hd hf' hv hs c i x

theorem weighted_iff (hm : Measurable f) (hp : ∀ y, 0 < f y) (g : E → ℝ) :
    Integrable g (law f) ↔ Integrable (fun y => f y * g y) := by
  rw [law, integrable_withDensity_iff_integrable_smul₀' hm.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp _).le, smul_eq_mul]

/-- Finite second moment is preserved by Gaussian smoothing. -/
theorem weighted_integrable (hf : Integrable f) (hm : Measurable f) (hp : ∀ y, 0 < f y)
    (hprob : IsProbabilityMeasure (law f)) (h₂ : Integrable (fun y => f y * ‖y‖^2))
    {s : ℝ} (hs : 0 < s) :
    Integrable (fun x => (smooth B f).p s x * (1+‖x‖^2)) := by
  rw [← weighted_iff (smooth_meas B hm s) (smooth_positive hf hp B hs) (fun y => 1 + ‖y‖ ^ 2),
    smooth_law B hf hp hs.le]
  have h₁ : MemLp (fun x => x) 2 (law f) := (memLp_two_iff_integrable_sq_norm
    (by fun_prop)).mpr ((weighted_iff hm hp (fun x => ‖x‖ ^ 2)).mpr h₂)
  have hz : MemLp (fun x => x) 2 (white E s) :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr (Padding.centered_white hs.le).second
  have h := (h₁.comp_fst (white E s)).add (hz.comp_snd (law f))
  rw [Measure.conv, integrable_map_measure (by fun_prop) (by fun_prop)]
  exact (integrable_const _).add ((memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h)

end
end TIN.HeatBoundary
