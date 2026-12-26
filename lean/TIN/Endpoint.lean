import TIN.Sharp
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Appendix A: limits of probability laws and costs

All KLs have values in the extended nonnegative reals. Every use of their
real values in an upper bound carries a finiteness check. Local weak lower
semicontinuity and a bounded-test Pinsker estimate are explicit inputs.
-/

namespace TIN.Endpoint

open MeasureTheory InformationTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction
noncomputable section

variable {ι E : Type*} {L : Filter ι} [MeasurableSpace E]

/-- Joint KL on two probability laws, with the value infinity allowed. -/
def D (p : ProbabilityMeasure E × ProbabilityMeasure E) : ℝ≥0∞ :=
  klDiv (p.1 : Measure E) (p.2 : Measure E)

section Weak

variable [TopologicalSpace E] [OpensMeasurableSpace E]
  {Y N G : ι → ProbabilityMeasure E} {P Q : ProbabilityMeasure E}

/-- A Pinsker bound for bounded continuous observables along this family. -/
def TestControl (L : Filter ι) (Y N : ι → ProbabilityMeasure E) : Prop :=
  ∀ f : E →ᵇ ℝ, ∃ C : ℝ, ∀ᶠ i in L,
    D (Y i, N i) ≠ ∞ →
    ‖(∫ x, f x ∂(Y i : Measure E)) - ∫ x, f x ∂(N i : Measure E)‖ ≤
      C * Real.sqrt (D (Y i, N i)).toReal

/-- Vanishing KL discrepancy transfers weak convergence via bounded tests. -/
theorem weak_of_kl (hN : Tendsto N L (𝓝 P)) (hpin : TestControl L Y N)
    (hfin : ∀ᶠ i in L, D (Y i, N i) ≠ ∞)
    (hD : Tendsto (fun i => (D (Y i, N i)).toReal) L (𝓝 0)) :
    Tendsto Y L (𝓝 P) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hN ⊢
  intro f
  obtain ⟨C, hC⟩ := hpin f
  have hd : Tendsto (fun i => (∫ x, f x ∂(Y i : Measure E)) -
      ∫ x, f x ∂(N i : Measure E)) L (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    have ht := hD.sqrt.const_mul C
    rw [Real.sqrt_zero, mul_zero] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ => norm_nonneg _) (hfin.mp hC)
  simpa using hd.add (hN f)

/-- A local lower semicontinuity hypothesis allows a moving positive
coefficient and a converging upper cost. Finiteness at the limit follows. -/
theorem weighted_limit [L.NeBot] {w U : ι → ℝ} {a C : ℝ}
    (ha : 0 < a) (hC : 0 ≤ C) (hw : Tendsto w L (𝓝 a)) (hU : Tendsto U L (𝓝 C))
    (hY : Tendsto Y L (𝓝 P)) (hG : Tendsto G L (𝓝 Q))
    (hlsc : LowerSemicontinuousAt D (P, Q))
    (hcost : ∀ᶠ i in L, D (Y i, G i) ≠ ∞ ∧ w i * (D (Y i, G i)).toReal ≤ U i) :
    D (P, Q) ≠ ∞ ∧ a * (D (P, Q)).toReal ≤ C := by
  have hbound : ∀ᶠ i in L, D (Y i, G i) ≤ ENNReal.ofReal (U i / w i) := by
    filter_upwards [hcost, hw.eventually (lt_mem_nhds ha)] with i hi hiw
    have hb := (le_div_iff₀' hiw).mpr hi.2
    exact (ENNReal.le_ofReal_iff_toReal_le hi.1 (ENNReal.toReal_nonneg.trans hb)).mpr hb
  have hlu := ENNReal.tendsto_ofReal (hU.div hw ha.ne')
  have he : D (P, Q) ≤ ENNReal.ofReal (C / a) := by
    by_contra! h
    obtain ⟨b, hb, hb'⟩ := exists_between h
    have hlo : ∀ᶠ i in L, b < D (Y i, G i) := (hY.prodMk_nhds hG).eventually (hlsc b hb')
    obtain ⟨i, hi, hi', hi''⟩ := (hlo.and (hbound.and (hlu.eventually (gt_mem_nhds hb)))).exists
    exact (lt_irrefl b) (hi.trans (hi'.trans_lt hi''))
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top he
  exact ⟨hf, (le_div_iff₀' ha).mp
    ((ENNReal.le_ofReal_iff_toReal_le hf (div_nonneg hC ha.le)).mp he)⟩

/-- Weak convergence of a family of pushforwards follows by dominated
convergence on bounded test functions, with no uniform moment bound. -/
theorem weak_map {Ω : Type*} [MeasurableSpace Ω] [L.IsCountablyGenerated]
    (M : ProbabilityMeasure Ω) {X : ι → Ω → E} {Z : Ω → E}
    (hX : ∀ i, Measurable (X i)) (hZ : Measurable Z)
    (hlim : ∀ᵐ x ∂(M : Measure Ω), Tendsto (fun i => X i x) L (𝓝 (Z x))) :
    Tendsto (fun i => M.map (X i)) L (𝓝 (M.map Z)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  simp only [ProbabilityMeasure.toMeasure_map,
    integral_map (hZ.aemeasurable) f.continuous.aestronglyMeasurable,
    integral_map (hX _).aemeasurable f.continuous.aestronglyMeasurable]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖f‖)
    (Eventually.of_forall fun i => (f.continuous.measurable.comp (hX i)).aestronglyMeasurable)
    (Eventually.of_forall fun _ => ae_of_all _ fun _ => f.norm_coe_le_norm _)
    (integrable_const _) ?_
  exact hlim.mono fun x hx => (f.continuous.tendsto _).comp hx

end Weak

section Endpoint

open TIN.Sharp

variable [Add E]

/-- Addition sends a joint law of input and noise to its output law. -/
def output (J : ProbabilityMeasure (E × E)) : ProbabilityMeasure E :=
  J.map (fun p => p.1 + p.2)

/-- For joint laws J and R of the input and residual, the vanishing
KL discrepancy of the outputs follows from addition DPI and the diverging
weight. The cost is controlled by its initial value using antitonicity. -/
theorem output_kl_zero [MeasurableAdd₂ E]
    {τ : ℝ} {μ V : ℝ → ℝ} {J R : ℝ → ProbabilityMeasure (E × E)}
    (hτ : τ < 1) (hμ : Tendsto μ (𝓝[<] 1) atTop)
    (hV : AntitoneOn V (Set.Ico τ 1))
    (hcost : ∀ t ∈ Set.Ico τ 1, D (J t, R t) ≠ ∞ ∧ μ t * (D (J t, R t)).toReal ≤ V t) :
    (∀ᶠ t in 𝓝[<] (1 : ℝ), D (output (J t), output (R t)) ≠ ∞) ∧
    Tendsto (fun t => (D (output (J t), output (R t))).toReal) (𝓝[<] 1) (𝓝 0) := by
  have hproc (t : ℝ) : D (output (J t), output (R t)) ≤ D (J t, R t) :=
    klDiv_map_le (J t : Measure (E × E)) (R t : Measure (E × E))
      (g := fun p => p.1 + p.2) (measurable_fst.add measurable_snd)
  constructor
  · filter_upwards [Ico_mem_nhdsLT hτ] with t ht
    exact ne_top_of_le_ne_top (hcost t ht).1 (hproc t)
  · have hub : Tendsto (fun t => V τ / μ t) (𝓝[<] 1) (𝓝 0) := tendsto_const_nhds.div_atTop hμ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
      (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_
    filter_upwards [Ico_mem_nhdsLT hτ, hμ.eventually (eventually_gt_atTop 0)] with t ht hμt
    exact (ENNReal.toReal_mono (hcost t ht).1 (hproc t)).trans
      ((le_div_iff₀' hμt).mpr ((hcost t ht).2.trans (hV ⟨le_rfl, hτ⟩ ht ht.1)))

/-- Finite-input endpoint in Appendix A. The two KL terms and their
coefficients realize the interpolated value. The convergence inputs refer
only to the unoptimized and Gaussian reference laws. -/
theorem endpoint [MeasurableAdd₂ E] [TopologicalSpace E] [OpensMeasurableSpace E] {τ a m : ℝ} {K V : ℝ → ℝ}
    {J R : ℝ → ProbabilityMeasure (E × E)} {G : ℝ → ProbabilityMeasure E}
    {P Q : ProbabilityMeasure E}
    (hm : 0 < m) (hτ : 0 < τ) (hτ1 : τ < 1) (ha : 1 ≤ a)
    (hK : ∀ t ∈ Set.Ico τ 1, 0 < K t ∧ weight τ a t * H m t (K t) = a * h0 m)
    (hV : AntitoneOn V (Set.Ico τ 1))
    (hcost : ∀ t ∈ Set.Ico τ 1, D (output (J t), G t) ≠ ∞ ∧ D (J t, R t) ≠ ∞ ∧
      V t = weight τ a t * (D (output (J t), G t)).toReal +
        weight τ a t * K t * (D (J t, R t)).toReal)
    (hpin : TestControl (𝓝[<] (1 : ℝ)) (fun t => output (J t)) (fun t => output (R t)))
    (hN : Tendsto (fun t => output (R t)) (𝓝[<] 1) (𝓝 P))
    (hG : Tendsto G (𝓝[<] 1) (𝓝 Q)) (hlsc : LowerSemicontinuousAt D (P, Q)) :
    D (P, Q) ≠ ∞ ∧ a * (D (P, Q)).toReal ≤ V τ := by
  have hw (t : ℝ) (ht : t ∈ Set.Ico τ 1) := weight_pos hτ1 ht.1 ha
  have hμ := (interpolation_limits hm hτ hτ1 ha hK).1
  have hvan := output_kl_zero (J := J) (R := R) hτ1 hμ hV (by
    intro t ht
    refine ⟨(hcost t ht).2.1, ?_⟩
    rw [(hcost t ht).2.2]
    exact le_add_of_nonneg_left (mul_nonneg (hw t ht).le ENNReal.toReal_nonneg))
  have hY := weak_of_kl hN hpin hvan.1 hvan.2
  have hbound (t : ℝ) (ht : t ∈ Set.Ico τ 1) :
      weight τ a t * (D (output (J t), G t)).toReal ≤ V τ := by
    apply le_trans _ (hV ⟨le_rfl, hτ1⟩ ht ht.1)
    rw [(hcost t ht).2.2]
    exact le_add_of_nonneg_right
      (mul_nonneg (mul_pos (hw t ht) (hK t ht).1).le ENNReal.toReal_nonneg)
  have ht : τ ∈ Set.Ico τ 1 := ⟨le_rfl, hτ1⟩
  have hinit := (mul_nonneg (hw τ ht).le ENNReal.toReal_nonneg).trans (hbound τ ht)
  have hwlim : Tendsto (weight τ a) (𝓝[<] 1) (𝓝 a) := by
    have hc : ContinuousAt (weight τ a) 1 :=
      continuousAt_const.add
        (((continuousAt_id.sub continuousAt_const).div_const _).mul continuousAt_const)
    have hh := hc.tendsto
    rw [(weight_endpoints hτ1 a).2] at hh
    exact tendsto_nhdsWithin_of_tendsto_nhds hh
  refine weighted_limit (zero_lt_one.trans_le ha) hinit hwlim tendsto_const_nhds hY hG hlsc ?_
  filter_upwards [Ico_mem_nhdsLT hτ1] with t ht'
  exact ⟨(hcost t ht').1, hbound t ht'⟩

end Endpoint

section Approximation

variable {Ω : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  [BorelSpace E] [SecondCountableTopology E]

/-- Weak convergence of X + cZ as the coefficient tends to its limit.
This covers both the additive observation and the reference law (X = 0). -/
theorem weak_add_smul [NormedSpace ℝ E] [L.IsCountablyGenerated]
    (M : ProbabilityMeasure Ω) {X Z : Ω → E} (hX : Measurable X) (hZ : Measurable Z)
    {c : ι → ℝ} {b : ℝ} (hc : Tendsto c L (𝓝 b)) :
    Tendsto (fun i => M.map (fun x => X x + c i • Z x)) L
      (𝓝 (M.map (fun x => X x + b • Z x))) := by
  refine weak_map M (fun _ => by fun_prop) (by fun_prop) ?_
  exact ae_of_all _ fun x => tendsto_const_nhds.add (hc.smul tendsto_const_nhds)

/-- Both weak limits needed by `endpoint`, realized with the same input and
noise. These limits hold for any fixed noise law, in particular Gaussian. -/
theorem reference_limits [NormedSpace ℝ E]
    (M : ProbabilityMeasure Ω) {X Z : Ω → E} (hX : Measurable X) (hZ : Measurable Z)
    (m : ℝ) :
    Tendsto (fun t : ℝ => M.map (fun x => X x + Real.sqrt t • Z x))
      (𝓝[<] 1) (𝓝 (M.map (X + Z))) ∧
    Tendsto (fun t : ℝ => M.map (fun x => Real.sqrt (m + t) • Z x))
      (𝓝[<] 1) (𝓝 (M.map (fun x => Real.sqrt (1 + m) • Z x))) := by
  have hid : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  constructor
  · simpa only [Real.sqrt_one, one_smul, Pi.add_def] using weak_add_smul M hX hZ hid.sqrt
  · simpa only [zero_add, add_comm m (1 : ℝ)] using
      weak_add_smul M (X := fun _ => 0) measurable_const hZ (hid.const_add m).sqrt

/-- Common noise cancels in the mean-square distance. The resulting weak
convergence follows in Mathlib by convergence in probability. -/
theorem weak_of_mse [L.IsCountablyGenerated] [L.NeBot]
    (M : ProbabilityMeasure Ω) {A : ι → Ω → E} {X Z : Ω → E}
    (hA : ∀ i, Measurable (A i)) (hZ : Measurable Z)
    (h₂ : ∀ i, MemLp (A i - X) 2 (M : Measure Ω))
    (hlim : Tendsto (fun i => ∫ x, ‖A i x - X x‖ ^ 2 ∂(M : Measure Ω)) L (𝓝 0)) :
    Tendsto (fun i => M.map (A i + Z)) L (𝓝 (M.map (X + Z))) := by
  have he : Tendsto (fun i => eLpNorm ((A i + Z) - (X + Z)) 2 (M : Measure Ω)) L (𝓝 0) := by
    have hl := ENNReal.tendsto_ofReal hlim.sqrt
    simp only [Real.sqrt_zero, ENNReal.ofReal_zero] at hl
    refine hl.congr' (Eventually.of_forall fun i => ?_)
    dsimp only
    rw [add_sub_add_right_eq_sub, MemLp.eLpNorm_eq_integral_rpow_norm
      (by norm_num) (by norm_num) (h₂ i)]
    simp [Real.sqrt_eq_rpow]
  have him := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) he
  exact (him.tendstoInDistribution (fun i => ((hA i).add hZ).aemeasurable)).tendsto

/-- Passage from finite approximations to the original input. The output
cost is unchanged. Conditional convexity and the change of Gaussian mean
are isolated as the inequality hchange. -/
theorem arbitrary_input [L.IsCountablyGenerated] [L.NeBot]
    (M : ProbabilityMeasure Ω) {A : ι → Ω → E} {X Z : Ω → E} {Q : ProbabilityMeasure E}
    (hA : ∀ i, Measurable (A i)) (hZ : Measurable Z)
    (h₂ : ∀ i, MemLp (A i - X) 2 (M : Measure Ω))
    (hlim : Tendsto (fun i => ∫ x, ‖A i x - X x‖ ^ 2 ∂(M : Measure Ω)) L (𝓝 0))
    {a k τ out cond : ℝ} {cost : ι → ℝ}
    (ha : 0 < a) (hk : 0 ≤ k) (hτ : 0 < τ) (hout : 0 ≤ out) (hc : 0 ≤ cond)
    (hfinite : ∀ i, D (M.map (A i + Z), Q) ≠ ∞ ∧
      a * (D (M.map (A i + Z), Q)).toReal ≤ out + k * cost i)
    (hchange : ∀ i, cost i ≤ cond + (∫ x, ‖A i x - X x‖ ^ 2 ∂(M : Measure Ω)) / (2 * τ))
    (hlsc : LowerSemicontinuousAt D (M.map (X + Z), Q)) :
    D (M.map (X + Z), Q) ≠ ∞ ∧ a * (D (M.map (X + Z), Q)).toReal ≤ out + k * cond := by
  have hweak := weak_of_mse M hA hZ h₂ hlim
  have hd : 0 < 2 * τ := by positivity
  have hpen := (((hlim.div tendsto_const_nhds hd.ne').const_add cond).const_mul k).const_add out
  rw [zero_div, add_zero] at hpen
  refine weighted_limit ha (add_nonneg hout (mul_nonneg hk hc)) tendsto_const_nhds hpen
    hweak tendsto_const_nhds hlsc (Eventually.of_forall fun i => ?_)
  exact ⟨(hfinite i).1, (hfinite i).2.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hchange i) hk))⟩

end Approximation

end
end TIN.Endpoint
