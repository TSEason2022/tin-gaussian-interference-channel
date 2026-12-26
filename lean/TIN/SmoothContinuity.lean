import TIN.AdditiveMI
import TIN.DecoderDPI
import TIN.LowerSC
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-!
# Continuity of differential entropy after standard Gaussian smoothing

For arbitrary finite-second-moment inputs the two finite KL divergences
I(X; X+Z) and D(P_{X+Z} ‖ P_Z) sum to half the input second moment.
Each is lower semicontinuous in the weak topology of the input. Their
sum therefore controls both directions of the limit when second moments
converge. The input laws may be singular and need not be centered.
-/

namespace TIN.SmoothContinuity

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology
open EntropyKL AdditiveMI
open scoped ENNReal RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def second (μ : Measure E) : ℝ := ∫ x, ‖x‖ ^ 2 ∂μ

variable {μ : Measure E} [IsProbabilityMeasure μ]

theorem output_power (hi : Integrable (fun x : E => ‖x‖ ^ 2) μ) :
    Integrable (fun x => ‖x‖ ^ 2) (μ ∗ stdGaussian E) ∧
    second (μ ∗ stdGaussian E) = second μ + Module.finrank ℝ E := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hx : Integrable (fun x => x) μ :=
    ((memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr hi).integrable (by norm_num)
  have hz := stdGaussian_centered (E := E)
  have hc : Integrable (fun z : E × E => ⟪z.1, z.2⟫) (μ.prod (stdGaussian E)) :=
    (hx.norm.mul_prod hz.first.norm).mono' (by fun_prop)
      (ae_of_all _ fun z => norm_inner_le_norm _ _)
  have he : (∫ z : E × E, ⟪z.1, z.2⟫ ∂μ.prod (stdGaussian E)) = 0 := by
    rw [integral_prod _ hc]
    simp only [integral_inner hz.first, hz.mean, inner_zero_right, integral_zero]
  have hx' : Integrable (fun z : E × E => ‖z.1‖ ^ 2 + 2 * ⟪z.1, z.2⟫)
      (μ.prod (stdGaussian E)) := (hi.comp_fst _).add (hc.const_mul 2)
  unfold second
  rw [Measure.conv, integrable_map_measure (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, norm_add_sq_real]
  refine ⟨hx'.add (hz.second.comp_snd μ), ?_⟩
  rw [integral_add hx' (hz.second.comp_snd μ),
    integral_add (hi.comp_fst _) (hc.const_mul 2), integral_const_mul, he,
    integral_fun_fst (fun x : E => ‖x‖ ^ 2), integral_fun_snd (fun x : E => ‖x‖ ^ 2),
    hz.power]
  simp

theorem kl_gaussian (hle : μ ≤ volume) (hi : Integrable (fun x : E => ‖x‖ ^ 2) μ) :
    klDiv μ (stdGaussian E) ≠ ∞ ∧
    (klDiv μ (stdGaussian E)).toReal =
      (second μ - Module.finrank ℝ E) / 2 + standardEntropy (Module.finrank ℝ E) - entropy μ := by
  have ha := Measure.absolutelyContinuous_of_le hle
  have hq : Integrable (quadratic (1 / (2 * 1))) μ := hi.const_mul _
  have hh := DecoderDPI.integrable_log_density hle hi
  have he := integrable_exp_quadratic (E := E) (by norm_num : (0 : ℝ) < 1 / (2 * 1))
  have hac := ha.trans (absolutelyContinuous_tilted he)
  have : IsProbabilityMeasure ((volume : Measure E).tilted (quadratic (1 / (2 * 1)))) :=
    isProbabilityMeasure_tilted he
  rw [← KernelDPI.white_one]
  refine ⟨finite_of_le_volume hle one_pos hi, ?_⟩
  rw [white_eq_tilted one_pos, toReal_klDiv_of_measure_eq hac (by simp only [measure_univ]),
    integral_llr_tilted_right ha hq he hh, normalizer one_pos, ← integral_rnDeriv_mul_log ha,
    Real.log_rpow (by positivity), mul_one]
  unfold quadratic second entropy density standardEntropy
  rw [integral_const_mul, mul_one (2 * Real.pi)]
  ring

theorem split (hi : Integrable (fun x : E => ‖x‖ ^ 2) μ) :
    mutualInfo μ (stdGaussian E) ≠ ∞ ∧ klDiv (μ ∗ stdGaussian E) (stdGaussian E) ≠ ∞ ∧
    (mutualInfo μ (stdGaussian E)).toReal =
      entropy (μ ∗ stdGaussian E) - entropy (stdGaussian E) ∧
    (mutualInfo μ (stdGaussian E)).toReal +
      (klDiv (μ ∗ stdGaussian E) (stdGaussian E)).toReal = second μ / 2 := by
  obtain ⟨hy,hp⟩ := output_power hi
  have hv := stdGaussian_le_volume (E := E)
  have hl := conv_le_volume μ hv
  obtain ⟨hfin,hmi⟩ := mutualInfo_eq (μ := μ) (Measure.absolutelyContinuous_of_le hv)
    (Measure.absolutelyContinuous_of_le hl)
    (DecoderDPI.integrable_log_density hv stdGaussian_power.1)
    (DecoderDPI.integrable_log_density hl hy)
  obtain ⟨hfin',hk⟩ := kl_gaussian hl hy
  refine ⟨hfin,hfin',hmi,?_⟩
  rw [hk, hp, hmi, entropy_stdGaussian]
  ring

variable {ι : Type*} {L : Filter ι}

private theorem lower {F : Type*} [MeasurableSpace F] [TopologicalSpace F]
    [BorelSpace F] [TopologicalSpace.PseudoMetrizableSpace F]
    {P Q : ι → ProbabilityMeasure F} {p q : ProbabilityMeasure F}
    (hP : Tendsto P L (𝓝 p)) (hQ : Tendsto Q L (𝓝 q))
    (hf : ∀ i, Endpoint.D (P i, Q i) ≠ ∞) (hf' : Endpoint.D (p,q) ≠ ∞)
    {a : ℝ} (ha : a < (Endpoint.D (p,q)).toReal) :
    ∀ᶠ i in L, a < (Endpoint.D (P i, Q i)).toReal := by
  rcases lt_or_ge a 0 with hn|hn
  · exact Eventually.of_forall fun _ => hn.trans_le ENNReal.toReal_nonneg
  have ht := (hP.prodMk_nhds hQ).eventually
    (Endpoint.lowerSemicontinuous_D (p,q) _ ((ENNReal.ofReal_lt_iff_lt_toReal hn hf').mpr ha))
  exact ht.mono fun i hi => (ENNReal.ofReal_lt_iff_lt_toReal hn (hf i)).mp hi

/-- Weak convergence and convergence of second moments suffice. The joint
input-output laws and the two marginal products converge by continuity of
independent products and continuous pushforwards. -/
theorem entropy_of_weak {P : ι → ProbabilityMeasure E} {p : ProbabilityMeasure E}
    (hw : Tendsto P L (𝓝 p))
    (hi : ∀ i, Integrable (fun x : E => ‖x‖ ^ 2) (P i : Measure E))
    (hp : Integrable (fun x : E => ‖x‖ ^ 2) (p : Measure E))
    (hs : Tendsto (fun i => second (P i : Measure E)) L (𝓝 (second (p : Measure E)))) :
    Tendsto (fun i => entropy ((P i : Measure E) ∗ stdGaussian E)) L
      (𝓝 (entropy ((p : Measure E) ∗ stdGaussian E))) := by
  let z : ProbabilityMeasure E := ⟨stdGaussian E,inferInstance⟩
  let out := fun u : ProbabilityMeasure E => (u.prod z).map (fun q => q.1 + q.2)
  let pair := fun u : ProbabilityMeasure E => (u.prod z).map (fun q => (q.1,q.1 + q.2))
  have hprod : Tendsto (fun i => (P i).prod z) L (𝓝 (p.prod z)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
      (hw.prodMk_nhds tendsto_const_nhds)
  have ho : Tendsto (fun i => out (P i)) L (𝓝 (out p)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hprod
      (f := fun q => q.1 + q.2) (by fun_prop)
  have hj : Tendsto (fun i => pair (P i)) L (𝓝 (pair p)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hprod
      (f := fun q => (q.1, q.1 + q.2)) (by fun_prop)
  have hr : Tendsto (fun i => (P i).prod (out (P i))) L (𝓝 (p.prod (out p))) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hw.prodMk_nhds ho)
  let I := fun u : ProbabilityMeasure E => (mutualInfo (u : Measure E) (stdGaussian E)).toReal
  let D := fun u : ProbabilityMeasure E =>
    (klDiv ((u : Measure E) ∗ stdGaussian E) (stdGaussian E)).toReal
  have hm {a : ℝ} (ha : a < I p) : ∀ᶠ i in L, a < I (P i) :=
    lower hj hr (fun i => (split (hi i)).1) (split hp).1 ha
  have hd {a : ℝ} (ha : a < D p) : ∀ᶠ i in L, a < D (P i) :=
    lower ho (tendsto_const_nhds (x := z)) (fun i => (split (hi i)).2.1) (split hp).2.1 ha
  have hlim : Tendsto (fun i => I (P i) + D (P i)) L (𝓝 (I p + D p)) := by
    have he (i : ι) : I (P i) + D (P i) = second (P i : Measure E) / 2 := (split (hi i)).2.2.2
    have he' : I p + D p = second (p : Measure E) / 2 := (split hp).2.2.2
    simp_rw [he, he']
    exact hs.div_const 2
  have hI : Tendsto (fun i => I (P i)) L (𝓝 (I p)) := by
    refine tendsto_order.mpr ⟨fun _ ha => hm ha, fun b hb => ?_⟩
    obtain ⟨a,h₁,h₂⟩ := exists_between hb
    filter_upwards [hd (show D p - (a - I p) < D p by linarith),
      hlim.eventually (gt_mem_nhds (show I p + D p < I p + D p + (b-a) by linarith))]
      with i hdi hli
    linarith only [hdi,hli]
  have H := hI.add_const (entropy (stdGaussian E))
  have he (i : ι) : I (P i) + entropy (stdGaussian E) =
      entropy ((P i : Measure E) ∗ stdGaussian E) :=
    (eq_sub_iff_add_eq.mp (split (hi i)).2.2.1)
  have he' : I p + entropy (stdGaussian E) = entropy ((p : Measure E) ∗ stdGaussian E) :=
    (eq_sub_iff_add_eq.mp (split hp).2.2.1)
  simpa only [he, he'] using H

section MeanSquare

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
  {A : ι → Ω → E} {X : Ω → E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem integral_norm_sq (hX : MemLp X 2 ρ) :
    (∫ x, ‖X x‖ ^ 2 ∂ρ) = ‖hX.toLp X‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hX.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

/-- Convergence of the second moments follows from the common-space
mean-square error, without any assumption of centering. -/
theorem second_of_mse (ha : ∀ i, Measurable (A i)) (hx : Measurable X)
    (hA : ∀ i, MemLp (A i) 2 ρ) (hX : MemLp X 2 ρ)
    (hm : Tendsto (fun i => ∫ x, ‖A i x - X x‖ ^ 2 ∂ρ) L (𝓝 0)) :
    Tendsto (fun i => second (ρ.map (A i))) L (𝓝 (second (ρ.map X))) := by
  have ht : Tendsto (fun i => (hA i).toLp (A i)) L (𝓝 (hX.toLp X)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h := hm.sqrt
    rw [Real.sqrt_zero] at h
    refine h.congr' (Eventually.of_forall fun i => ?_)
    change Real.sqrt (∫ x, ‖(A i - X) x‖ ^ 2 ∂ρ) = _
    rw [integral_norm_sq ((hA i).sub hX), MemLp.toLp_sub, Real.sqrt_sq (norm_nonneg _)]
  have he (i : ι) : second (ρ.map (A i)) = ‖(hA i).toLp (A i)‖ ^ 2 := by
    rw [second, integral_map (ha i).aemeasurable (by fun_prop), integral_norm_sq (hA i)]
  have he' : second (ρ.map X) = ‖hX.toLp X‖ ^ 2 := by
    rw [second, integral_map hx.aemeasurable (by fun_prop), integral_norm_sq hX]
  simp_rw [he, he']
  exact ht.norm.pow 2

private theorem second_map_integrable (hx : Measurable X) (hX : MemLp X 2 ρ) :
    Integrable (fun x : E => ‖x‖ ^ 2) (ρ.map X) := by
  rw [integrable_map_measure (by fun_prop) hx.aemeasurable]
  exact (memLp_two_iff_integrable_sq_norm hX.aestronglyMeasurable).mp hX

variable [IsProbabilityMeasure ρ] [L.IsCountablyGenerated] [L.NeBot]

private theorem weak_of_input_mse (M : ProbabilityMeasure Ω)
    (ha : ∀ i, Measurable (A i)) (hA : ∀ i, MemLp (A i) 2 (M : Measure Ω))
    (hX : MemLp X 2 (M : Measure Ω))
    (hm : Tendsto (fun i => ∫ x, ‖A i x - X x‖ ^ 2 ∂(M : Measure Ω)) L (𝓝 0)) :
    Tendsto (fun i => M.map (A i)) L (𝓝 (M.map X)) := by
  simpa only [add_zero] using
    Endpoint.weak_of_mse M (Z := 0) ha measurable_const (fun i => (hA i).sub hX) hm

/-- L² convergence of the input implies convergence of the entropy after
adding an independent standard Gaussian vector. -/
theorem entropy_tendsto (ha : ∀ i, Measurable (A i)) (hx : Measurable X)
    (hA : ∀ i, MemLp (A i) 2 ρ) (hX : MemLp X 2 ρ)
    (hm : Tendsto (fun i => ∫ x, ‖A i x - X x‖ ^ 2 ∂ρ) L (𝓝 0)) :
    Tendsto (fun i => entropy (ρ.map (A i) ∗ stdGaussian E)) L
      (𝓝 (entropy (ρ.map X ∗ stdGaussian E))) := by
  let M : ProbabilityMeasure Ω := ⟨ρ, inferInstance⟩
  have hw := weak_of_input_mse M ha hA hX hm
  have h := entropy_of_weak hw
  simp only [ProbabilityMeasure.toMeasure_map] at h
  exact h (fun i => second_map_integrable (ha i) (hA i))
    (second_map_integrable hx hX) (second_of_mse ha hx hA hX hm)

end MeanSquare

end
end TIN.SmoothContinuity
