import TIN.PartitionKL
import TIN.Padding
import TIN.LowerSC

/-!
# Endpoints for the Gaussian heat flow

At zero the upper and lower estimates come from data processing and joint
weak lower semicontinuity. At infinity a translated Gaussian coupling gives
an explicit bound by the initial mean-square separation divided by 2s.
-/

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology
open scoped ENNReal

namespace TIN.HeatLimit

open KernelDPI Endpoint
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

variable (E) in
private def addNoise (s : ℝ) : Kernel E E :=
  (Kernel.id ×ₖ Kernel.const E (white E s)).map (fun p => p.1 + p.2)

private theorem addNoise_comp (s : ℝ) : addNoise E s ∘ₘ μ = μ ∗ white E s := by
  rw [addNoise, ← Measure.map_comp _ _ (by fun_prop),
    ← Measure.compProd_eq_comp_prod, Measure.compProd_const]
  rfl

/-- Adding independent noise contracts KL even if the original KL is infinite. -/
theorem contraction (s : ℝ) :
    klDiv (μ ∗ white E s) (ν ∗ white E s) ≤ klDiv μ ν := by
  have : IsMarkovKernel (addNoise E s) := Kernel.IsMarkovKernel.map _ (by fun_prop)
  rw [← addNoise_comp, ← addNoise_comp]
  exact klDiv_comp_right_le _ _ _

def law (s : ℝ) : ProbabilityMeasure E := ⟨μ ∗ white E s, inferInstance⟩

private theorem law_map (s : ℝ) :
    law μ s = ProbabilityMeasure.map (⟨μ.prod (stdGaussian E), inferInstance⟩ : ProbabilityMeasure (E × E))
      (fun p => p.1 + Real.sqrt s • p.2) := by
  apply Subtype.ext
  change μ ∗ white E s = (μ.prod (stdGaussian E)).map (fun p => p.1 + Real.sqrt s • p.2)
  have he := Measure.map_prod_map μ (stdGaussian E) (measurable_id (α := E))
    (show Measurable (fun z : E => Real.sqrt s • z) by fun_prop)
  rw [Measure.map_id] at he
  rw [Measure.conv, white, he, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- Weak convergence from either side (negative variances are read as zero
by the square-root parametrization). -/
theorem weak : Tendsto (law μ) (𝓝 0) (𝓝 (⟨μ, inferInstance⟩ : ProbabilityMeasure E)) := by
  have h := weak_add_smul (⟨μ.prod (stdGaussian E), inferInstance⟩ : ProbabilityMeasure (E × E))
    measurable_fst measurable_snd (Real.continuous_sqrt.tendsto 0)
  have he : (ProbabilityMeasure.map (⟨μ.prod (stdGaussian E), inferInstance⟩ : ProbabilityMeasure (E × E))
      (fun p => p.1 + Real.sqrt 0 • p.2)) = ⟨μ, inferInstance⟩ := by
    apply Subtype.ext
    change (μ.prod (stdGaussian E)).map (fun p => p.1 + Real.sqrt 0 • p.2) = μ
    simp
  rw [he] at h
  exact h.congr' (Eventually.of_forall fun s => (law_map μ s).symm)

/-- Relative entropy is continuous at time zero along the pair of heat
flows in the extended topology, including a singular initial pair. -/
theorem initial :
    Tendsto (fun s => klDiv (μ ∗ white E s) (ν ∗ white E s)) (𝓝 0) (𝓝 (klDiv μ ν)) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
  · exact ((weak μ).prodMk_nhds (weak ν)).eventually (lowerSemicontinuous_D _ a ha)
  · exact Eventually.of_forall fun s => (contraction μ ν s).trans_lt hb

theorem initial_white {v : ℝ} (hv : 0 ≤ v) (hf : klDiv μ (white E v) ≠ ∞) :
    Tendsto (fun s => (klDiv (μ ∗ white E s) (white E (v+s))).toReal) (𝓝[≥] 0)
      (𝓝 (klDiv μ (white E v)).toReal) := by
  have h := (ENNReal.tendsto_toReal hf).comp (initial μ (white E v))
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [Function.comp_apply, Padding.white_conv hv (show 0 ≤ s from hs)]

private theorem conv_map {Ω : Type*} [MeasurableSpace Ω]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] {X : Ω → E} (hx : Measurable X)
    (s : ℝ) : ρ.map X ∗ white E s = (ρ.prod (white E s)).map (fun p => X p.1 + p.2) := by
  have h := Measure.map_prod_map ρ (white E s) hx (measurable_id (α := E))
  rw [Measure.map_id] at h
  rw [Measure.conv, h, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- Gaussian convolution of an arbitrary pair of coupled inputs. Singular
inputs are allowed. Only the difference has to be square integrable. -/
theorem coupling {Ω : Type*} [MeasurableSpace Ω]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] {X Y : Ω → E}
    (hx : Measurable X) (hy : Measurable Y)
    (hi : Integrable (fun x => ‖X x - Y x‖ ^ 2) ρ) {s : ℝ} (hs : 0 < s) :
    klDiv (ρ.map X ∗ white E s) (ρ.map Y ∗ white E s) ≤
      ENNReal.ofReal ((∫ x, ‖X x - Y x‖ ^ 2 ∂ρ) / (2 * s)) := by
  let κ := Kernel.const Ω (white E s)
  let W := (ρ.prod (white E s)).map (fun p => (Y p.1, p.2 + (X p.1 - Y p.1)))
  have hw := Padding.centered_white (E := E) hs.le
  have h := PartitionKL.grouped_cost_le (μ := ρ) κ hs hy
    (show Measurable (fun x => X x - Y x) by fun_prop) hi
    (ae_of_all _ fun x => Competitor.klDiv_shift hs hw.second hw.mean (X x - Y x))
  simp only [κ, Kernel.const_apply, Measure.compProd_const, klDiv_self, lintegral_zero,
    zero_add] at h
  have hf : W.fst = ρ.map Y := by
    have he : (ρ.prod (white E s)).map (fun p => Y p.1) = ρ.map Y := by
      change (ρ.prod (white E s)).map (Y ∘ Prod.fst) = _
      rw [← Measure.map_map hy measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
    unfold W
    rw [Measure.fst, Measure.map_map measurable_fst (by fun_prop)]
    exact he
  have ha : Measurable (fun p : E × E => p.1 + p.2) := by fun_prop
  have hm : W.map (fun p => p.1 + p.2) = ρ.map X ∗ white E s := by
    unfold W
    rw [Measure.map_map ha (by fun_prop), conv_map ρ hx s]
    congr 1
    funext p
    dsimp
    abel
  have h' := (klDiv_map_le W (W.fst.prod (white E s)) ha).trans h
  rw [hm, hf] at h'
  exact h'

/-- Independent coupling suffices when both laws have finite second moment. -/
theorem independent (hμ : Integrable (fun x => ‖x‖ ^ 2) μ)
    (hν : Integrable (fun x => ‖x‖ ^ 2) ν) {s : ℝ} (hs : 0 < s) :
    klDiv (μ ∗ white E s) (ν ∗ white E s) ≤
      ENNReal.ofReal ((∫ p, ‖p.1 - p.2‖ ^ 2 ∂(μ.prod ν)) / (2 * s)) := by
  have h₁ : MemLp (fun x => x) 2 μ :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr hμ
  have h₂ : MemLp (fun x => x) 2 ν :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr hν
  have h₃ := (h₁.comp_fst ν).sub (h₂.comp_snd μ)
  have h := coupling (μ.prod ν) measurable_fst measurable_snd
    ((memLp_two_iff_integrable_sq_norm h₃.aestronglyMeasurable).mp h₃) hs
  simpa only [Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, one_smul] using h

theorem final (hμ : Integrable (fun x => ‖x‖ ^ 2) μ)
    (hν : Integrable (fun x => ‖x‖ ^ 2) ν) :
    Tendsto (fun s => klDiv (μ ∗ white E s) (ν ∗ white E s)) atTop (𝓝 0) := by
  let a := (∫ p, ‖p.1 - p.2‖ ^ 2 ∂(μ.prod ν)) / 2
  have ht : Tendsto (fun s : ℝ => a / s) atTop (𝓝 0) := tendsto_id.const_div_atTop _
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using ENNReal.tendsto_ofReal ht :
      Tendsto (fun s => ENNReal.ofReal (a / s)) atTop (𝓝 0))
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  unfold a
  rw [← div_mul_eq_div_div]
  exact independent μ ν hμ hν hs

theorem final_white {v : ℝ} (hv : 0 ≤ v) (hμ : Integrable (fun x => ‖x‖ ^ 2) μ) :
    Tendsto (fun s => (klDiv (μ ∗ white E s) (white E (v+s))).toReal) atTop (𝓝 0) := by
  have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (final μ (white E v) hμ (Padding.centered_white hv).second)
  rw [ENNReal.toReal_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  simp only [Function.comp_apply, Padding.white_conv hv hs.le]

end
end TIN.HeatLimit
