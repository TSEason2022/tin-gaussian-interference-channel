import TIN.Endpoint
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Joint weak lower semicontinuity of relative entropy

For finite measures on a normal Borel space with weakly regular sum, KL
is the supremum of bounded continuous tests of the form
`∫ f dμ + ∫ (1-exp f) dν`. Indicators handle singular pairs. Fatou's lemma
for truncated log densities handles a possibly infinite log moment.
The bounded continuous reduction uses L¹ approximation for μ+ν. On a
pseudometrizable Borel space regularity is automatic for finite measures.
-/

open MeasureTheory InformationTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace TIN.Endpoint
noncomputable section

variable {E : Type*} [MeasurableSpace E] {μ ν : Measure E}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- The affine lower tests of the extended KL divergence. -/
def dual (μ ν : Measure E) (f : E → ℝ) : ℝ :=
  (∫ x, f x ∂μ) + ∫ x, 1 - Real.exp (f x) ∂ν

private def cost (r u : ℝ) := r * u + (1 - Real.exp u)

private theorem fenchel {r : ℝ} (hr : 0 ≤ r) (u : ℝ) :
    cost r u ≤ klFun r := by
  unfold cost klFun
  rcases hr.eq_or_lt with h | h
  · subst r
    simp [show 0 ≤ Real.exp u from (Real.exp_pos u).le]
  have hb := Real.add_one_le_exp (u - Real.log r)
  rw [Real.exp_sub, Real.exp_log h, le_div_iff₀ h] at hb
  linarith

private theorem eval_dual {f : E → ℝ} {M : ℝ} (ha : μ ≪ ν) (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ M) :
    Integrable (fun x => cost (μ.rnDeriv ν x).toReal (f x)) ν ∧
    dual μ ν f = ∫ x, cost (μ.rnDeriv ν x).toReal (f x) ∂ν := by
  have h₁ := (Measure.integrable_toReal_rnDeriv (μ := μ) (ν := ν)).mul_bdd
    hf.aestronglyMeasurable (ae_of_all ν hb)
  have he : Integrable (fun x => Real.exp (f x)) ν := by
    refine Integrable.of_bound hf.exp.aestronglyMeasurable (Real.exp M) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hb x))
  have h₂ : Integrable (fun x => 1 - Real.exp (f x)) ν := (integrable_const (μ := ν) (1 : ℝ)).sub he
  refine ⟨h₁.add h₂, ?_⟩
  unfold cost dual
  rw [integral_add h₁ h₂, integral_toReal_rnDeriv_mul ha]

/-- A finite test gives a lower bound even when KL is infinite. -/
theorem dual_le_klDiv {f : E → ℝ} {M : ℝ} (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ M) :
    ENNReal.ofReal (dual μ ν f) ≤ klDiv μ ν := by
  by_cases h : klDiv μ ν = ∞
  · exact h.symm ▸ le_top
  obtain ⟨ha, hll⟩ := klDiv_ne_top_iff.mp h
  obtain ⟨hint, he⟩ := eval_dual ha hf hb
  rw [he, klDiv_eq_integral_klFun, ite_eq_left ⟨ha,hll⟩]
  exact ENNReal.ofReal_le_ofReal (integral_mono hint
    ((integrable_klFun_rnDeriv_iff ha).mpr hll) fun _ => fenchel ENNReal.toReal_nonneg _)

/-- Truncate the log density away from its zero set. At zero, send the test
to minus infinity. The pointwise variational payoff stays nonnegative. -/
private def truncLog (n : ℕ) (r : ℝ) :=
  if r = 0 then -(n : ℝ) else if |Real.log r| ≤ n then Real.log r else 0

private theorem trunc_bdd (n : ℕ) (r : ℝ) : ‖truncLog n r‖ ≤ n := by
  rw [Real.norm_eq_abs, truncLog]
  split_ifs <;> simp_all

private theorem trunc_nonneg (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ cost r (truncLog n r) := by
  unfold truncLog cost
  split_ifs with h h'
  · subst r
    simp
  · have hp := hr.lt_of_ne (Ne.symm h)
    rw [Real.exp_log hp]
    simpa [klFun, add_sub_assoc] using klFun_nonneg hr
  · simp

private theorem trunc_limit {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun n : ℕ => cost r (truncLog n r)) atTop (𝓝 (klFun r)) := by
  rcases hr.eq_or_lt with h | h
  · subst r
    have ht := Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    simpa [Function.comp_def, cost, truncLog, klFun] using ht.const_sub 1
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |Real.log r|)]
    with n hn
  simp [truncLog, h.ne', hn, cost, Real.exp_log h, klFun, add_sub_assoc]

private theorem trunc_meas (n : ℕ) : Measurable (truncLog n) := by
  unfold truncLog
  exact Measurable.ite (measurableSet_singleton (0 : ℝ)) measurable_const
    (Measurable.ite (measurableSet_le (continuous_abs.measurable.comp measurable_id.log) measurable_const)
      measurable_id.log measurable_const)

omit [IsFiniteMeasure ν] in
/-- Uniform control of the bounded measurable tests implies absolute continuity,
by testing positive multiples of indicators of null sets. -/
private theorem ac_of_dual {C : ℝ}
    (h : ∀ (f : E → ℝ) (M : ℝ), Measurable f → (∀ x, ‖f x‖ ≤ M) → dual μ ν f ≤ C) :
    μ ≪ ν := by
  refine Measure.AbsolutelyContinuous.mk ?_
  intro s hs hz
  by_contra hn
  have hp : 0 < μ.real s := ENNReal.toReal_pos hn (measure_ne_top μ s)
  let a := (C+1) / μ.real s
  let f := s.indicator (fun _ => a)
  have hfm : Measurable f := measurable_const.indicator hs
  have hb : ∀ x, ‖f x‖ ≤ ‖a‖ := by
    intro x
    by_cases hx : x ∈ s <;> simp [f,hx]
  have hzero : (fun x => 1 - Real.exp (f x)) =ᵐ[ν] (fun _ => (0:ℝ)) := by
    filter_upwards [show ∀ᵐ x ∂ν, x ∉ s by simpa [ae_iff] using hz] with x hx
    simp [f,hx]
  have h' := h f _ hfm hb
  rw [dual, integral_congr_ae hzero, integral_zero, add_zero] at h'
  unfold f at h'
  rw [integral_indicator_const a hs, smul_eq_mul, show μ.real s * a = C+1 from
    mul_div_cancel₀ _ hp.ne'] at h'
  linarith

/-- Fatou's lemma recovers KL from bounded tests, including infinite KL. -/
theorem klDiv_le_of_dual {C : ℝ}
    (h : ∀ (f : E → ℝ) (M : ℝ), Measurable f → (∀ x, ‖f x‖ ≤ M) → dual μ ν f ≤ C) :
    klDiv μ ν ≤ ENNReal.ofReal C := by
  have ha := ac_of_dual h
  let r := fun x => (μ.rnDeriv ν x).toReal
  have hr : Measurable r := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  let f := fun n : ℕ => fun x => truncLog n (r x)
  have hf (n : ℕ) : Measurable (f n) := (trunc_meas n).comp hr
  let G := fun n x => ENNReal.ofReal (cost (r x) (f n x))
  have hm (n : ℕ) : Measurable (G n) :=
    ((hr.mul (hf n)).add (measurable_const.sub (hf n).exp)).ennreal_ofReal
  have H (x : E) : liminf (fun n => G n x) atTop = ENNReal.ofReal (klFun (r x)) :=
    (ENNReal.tendsto_ofReal (trunc_limit (r := r x) ENNReal.toReal_nonneg)).liminf_eq
  rw [klDiv_eq_lintegral_klFun_of_ac ha]
  change (∫⁻ x, ENNReal.ofReal (klFun (r x)) ∂ν) ≤ _
  simp_rw [← H]
  refine (lintegral_liminf_le hm).trans ?_
  refine liminf_le_of_le (h := ?_)
  intro b hb
  obtain ⟨n, hn⟩ := hb.exists
  have hbn x := trunc_bdd n (r x)
  obtain ⟨hi, he⟩ := eval_dual ha (hf n) hbn
  have hu := h (f n) n (hf n) hbn
  rw [he] at hu
  have hen := ENNReal.ofReal_le_ofReal hu
  rw [ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun x => trunc_nonneg n ENNReal.toReal_nonneg)] at hen
  exact hn.trans hen

variable [TopologicalSpace E]

private def clipUpper (g : E →ᵇ ℝ) (M : ℝ) : E →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => min (g x) M)
    (g.continuous.min continuous_const) (max ‖g‖ ‖M‖) fun x => by
      rcases le_total (g x) M with h | h
      · rw [min_eq_left h]
        exact (g.norm_coe_le_norm x).trans (le_max_left _ _)
      · rw [min_eq_right h]
        exact le_max_right _ _

private def penalty (g : E →ᵇ ℝ) : E →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => 1 - Real.exp (g x))
    (continuous_const.sub (Real.continuous_exp.comp g.continuous)) (1 + Real.exp ‖g‖) fun x => by
      apply (norm_sub_le _ _).trans
      rw [norm_one, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact add_le_add le_rfl (Real.exp_le_exp.mpr ((le_abs_self _).trans (g.norm_coe_le_norm x)))

private theorem exp_clip (u v M : ℝ) :
    Real.exp (min v M) - Real.exp u ≤ Real.exp M * ‖u-v‖ := by
  let a := min v M
  have h := Real.add_one_le_exp (u-a)
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)] at h
  calc
    _ ≤ Real.exp a * (a-u) := by change Real.exp a - _ ≤ _; linarith
    _ ≤ Real.exp a * ‖u-v‖ := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact (sub_le_sub (min_le_left v M) (le_refl u)).trans (le_abs_self _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (min_le_right _ _)) (norm_nonneg _)

variable [BorelSpace E]

/-- Bounded continuous tests approximate the dual value from below.
Only an upper clipping is needed, because the exponential penalty has
a bounded derivative on the entire negative half-line. -/
private theorem dual_approx [NormalSpace E] [(μ+ν).WeaklyRegular]
    {f : E → ℝ} {M ε : ℝ} (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ M) (hε : 0 < ε) :
    ∃ g : E →ᵇ ℝ, dual μ ν f ≤ dual μ ν g + ε := by
  have he : 0 < 1 + Real.exp M := by positivity
  have hi : Integrable f (μ+ν) :=
    Integrable.of_bound hf.aestronglyMeasurable M (ae_of_all _ hb)
  obtain ⟨g, hg, hi'⟩ := hi.exists_boundedContinuous_integral_sub_le (div_pos hε he)
  let u := clipUpper g M
  refine ⟨u, ?_⟩
  let d := fun x => ‖f x - g x‖
  have hd : Integrable d (μ+ν) := (hi.sub hi').norm
  have hdμ := hd.mono_measure (show μ ≤ μ+ν from Measure.le_add_right le_rfl)
  have hdν := hd.mono_measure (show ν ≤ μ+ν from Measure.le_add_left le_rfl)
  have hμ : (∫ x, f x ∂μ) ≤ (∫ x, u x ∂μ) + ∫ x, d x ∂μ := by
    rw [← integral_add (u.integrable μ) hdμ]
    apply integral_mono (hi.mono_measure (Measure.le_add_right le_rfl))
      ((u.integrable μ).add hdμ)
    intro x
    change f x ≤ min (g x) M + ‖f x - g x‖
    rw [← min_add_add_right, le_min_iff]
    exact ⟨by linarith only [le_abs_self (f x - g x), Real.norm_eq_abs (f x - g x)],
      le_add_of_le_of_nonneg ((le_abs_self _).trans (hb x)) (norm_nonneg _)⟩
  have hν : (∫ x, 1 - Real.exp (f x) ∂ν) ≤
      (∫ x, penalty u x ∂ν) + Real.exp M * ∫ x, d x ∂ν := by
    have hiν : Integrable (fun x => Real.exp (f x)) ν := by
      refine Integrable.of_bound hf.exp.aestronglyMeasurable (Real.exp M) (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hb x))
    rw [← integral_const_mul, ← integral_add ((penalty u).integrable ν) (hdν.const_mul _)]
    apply integral_mono ((integrable_const _).sub hiν)
      (((penalty u).integrable ν).add (hdν.const_mul _))
    intro x
    change 1 - Real.exp (f x) ≤
      1 - Real.exp (min (g x) M) + Real.exp M * ‖f x - g x‖
    linarith only [exp_clip (f x) (g x) M]
  have hd₀ : ∀ᵐ x ∂(μ+ν), 0 ≤ d x := ae_of_all _ fun x => norm_nonneg _
  have hA := (integral_mono_measure (Measure.le_add_right (le_refl μ)) hd₀ hd).trans hg
  have hB := (integral_mono_measure (Measure.le_add_left (le_refl ν)) hd₀ hd).trans hg
  have hc := add_le_add hA (mul_le_mul_of_nonneg_left hB (Real.exp_pos M).le)
  rw [← one_add_mul, mul_div_cancel₀ _ he.ne'] at hc
  change _ ≤ (∫ x, u x ∂μ) + (∫ x, penalty u x ∂ν) + ε
  unfold dual
  linarith only [hμ,hν,hc]

/-- Exact dual bound for all finite Borel measures on a normal space with
weakly regular sum. No absolute continuity or finiteness of KL is assumed. -/
theorem klDiv_le_of_continuous_dual [NormalSpace E] [(μ+ν).WeaklyRegular]
    {C : ℝ} (h : ∀ g : E →ᵇ ℝ, dual μ ν g ≤ C) :
    klDiv μ ν ≤ ENNReal.ofReal C := by
  apply klDiv_le_of_dual
  intro f M hf hb
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨g, hg⟩ := dual_approx (μ := μ) (ν := ν) hf hb hε
  exact hg.trans (add_le_add (h g) le_rfl)

/-- Variational characterization of KL for bounded continuous tests. -/
theorem klDiv_eq_iSup_dual [NormalSpace E] [(μ+ν).WeaklyRegular] :
    klDiv μ ν = ⨆ g : E →ᵇ ℝ, ENNReal.ofReal (dual μ ν g) := by
  apply le_antisymm
  · generalize hs : (⨆ g : E →ᵇ ℝ, ENNReal.ofReal (dual μ ν g)) = a
    by_cases ha : a = ∞
    · rw [ha]; exact le_top
    have hh (g : E →ᵇ ℝ) : dual μ ν g ≤ a.toReal := by
      rw [← ENNReal.ofReal_le_iff_le_toReal ha, ← hs]
      exact le_iSup (fun g : E →ᵇ ℝ => ENNReal.ofReal (dual μ ν g)) g
    simpa only [ENNReal.ofReal_toReal ha] using klDiv_le_of_continuous_dual hh
  · exact iSup_le fun g => dual_le_klDiv g.continuous.measurable g.norm_coe_le_norm

private theorem continuous_dual (g : E →ᵇ ℝ) :
    Continuous (fun p : ProbabilityMeasure E × ProbabilityMeasure E =>
      dual (p.1 : Measure E) (p.2 : Measure E) g) :=
  ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).comp continuous_fst).add
    ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction (penalty g)).comp
      continuous_snd)

/-- KL is jointly lower semicontinuous in the weak topology. The conclusion
also holds at singular pairs, and the value of KL may be infinite. -/
theorem lowerSemicontinuous_D [TopologicalSpace.PseudoMetrizableSpace E] :
    LowerSemicontinuous (D (E := E)) := by
  intro p a ha
  unfold D at ha
  rw [gt_iff_lt, klDiv_eq_iSup_dual, lt_iSup_iff] at ha
  obtain ⟨g, hg⟩ := ha
  have hc := (ENNReal.continuous_ofReal.comp (continuous_dual g)).continuousAt (x := p)
  filter_upwards [hc.eventually (lt_mem_nhds hg)] with u hu
  exact lt_of_lt_of_le hu (dual_le_klDiv g.continuous.measurable g.norm_coe_le_norm)

end
end TIN.Endpoint
