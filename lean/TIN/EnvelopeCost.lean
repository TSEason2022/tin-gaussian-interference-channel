import TIN.Envelope
import TIN.FiniteCost
import TIN.VarianceKL

/-!
# Regularity of the finite-input Gaussian minimum

The reference variance enters each KL divergence as the sum of a
normalizing term and a multiple of the inverse variance. Nonnegativity
at twice the current variance controls this multiple by the divergence
at the current variance. This gives a lower bound uniform in the competing
laws. A fixed optimizer supplies the matching continuous upper bound.
-/

namespace TIN.EnvelopeCost

open Set Filter Topology MeasureTheory InformationTheory KernelDPI FiniteCost Sharp
open scoped ENNReal

noncomputable section

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {α : ι → ℝ} {x : ι → E} {m τ a : ℝ} {K : ℝ → ℝ} {Q : ℝ → ι → Measure E}

def value (α : ι → ℝ) (x : ι → E) (m τ a : ℝ) (K : ℝ → ℝ)
    (Q : ℝ → ι → Measure E) (t : ℝ) :=
  (measureCost α x (weight τ a t) (K t) (m + t) t (Q t)).toReal

def Optimal (α : ι → ℝ) (x : ι → E) (m τ a : ℝ) (K : ℝ → ℝ)
    (Q : ℝ → ι → Measure E) : Prop :=
  ∀ t ∈ Ico τ 1, Admissible x (Q t) ∧
    measureCost α x (weight τ a t) (K t) (m + t) t (Q t) ≠ ⊤ ∧
    ∀ U, Admissible x U →
      measureCost α x (weight τ a t) (K t) (m + t) t (Q t) ≤
      measureCost α x (weight τ a t) (K t) (m + t) t U

private def Profile (Z : ℝ → ℝ) (D : ℝ → ℝ≥0∞) : Prop :=
  (∀ v : ℝ, 0 < v → D v ≠ ∞) ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ v w : ℝ, 0 < v → 0 < w →
    (D w).toReal = (D v).toReal + (Z w - Z v) + M * (1 / w - 1 / v)

variable {Z : ℝ → ℝ} {D : ℝ → ℝ≥0∞} {v w : ℝ}

private theorem profile_of_change
    (h : ∃ M : ℝ, 0 ≤ M ∧ ∀ w : ℝ, 0 < w → D w ≠ ∞ ∧
      (D w).toReal = (D v).toReal + (Z w - Z v) + M * (1 / w - 1 / v)) :
    Profile Z D := by
  obtain ⟨M, hM, he⟩ := h
  refine ⟨fun w hw => (he w hw).1, M, hM, fun u w hu hw => ?_⟩
  linarith only [(he w hw).2, (he u hu).2]

private theorem average_profile {T : ι → ℝ → ℝ≥0∞}
    (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1) (hT : ∀ i, Profile Z (T i)) :
    Profile Z (fun v => ∑ i, ENNReal.ofReal (α i) * T i v) := by
  have hf (v : ℝ) (hv : 0 < v) (i : ι) (_ : i ∈ Finset.univ) :
      ENNReal.ofReal (α i) * T i v ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((hT i).1 v hv)
  choose M hM he using fun i => (hT i).2
  refine ⟨fun v hv => ENNReal.sum_ne_top.mpr (hf v hv), ∑ i, α i * M i,
    Finset.sum_nonneg (fun i _ => mul_nonneg (hα i).le (hM i)), ?_⟩
  intro v w hv hw
  rw [ENNReal.toReal_sum (hf w hw), ENNReal.toReal_sum (hf v hv), Finset.sum_mul,
    show Z w - Z v = ∑ i, α i * (Z w - Z v) by rw [← Finset.sum_mul, hs, one_mul],
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hα i).le, he i v w hv hw]
    ring

private def errorScale (v w : ℝ) := 2 * v * |1 / w - 1 / v|

private def offset (Z : ℝ → ℝ) (v w : ℝ) :=
  Z w - Z v - errorScale v w * (Z (2 * v) - Z v)

/-- Nonnegativity at twice the reference variance removes the unknown
second moment from the comparison. -/
private theorem Profile.lower (h : Profile Z D) (hv : 0 < v) (hw : 0 < w) :
    (1 - errorScale v w) * (D v).toReal + offset Z v w ≤ (D w).toReal := by
  obtain ⟨_, M, hM, he⟩ := h
  have hmoment : M ≤ 2 * v * ((D v).toReal + (Z (2 * v) - Z v)) := by
    have hn := ENNReal.toReal_nonneg (a := D (2 * v))
    rw [he v (2 * v) hv (by positivity)] at hn
    field_simp at hn
    linarith only [hn]
  rw [he v w hv hw]
  unfold offset errorScale
  linarith only [mul_le_mul_of_nonneg_right hmoment (abs_nonneg (1 / w - 1 / v)),
    mul_le_mul_of_nonneg_left (neg_abs_le (1 / w - 1 / v)) hM]

private theorem Profile.continuous (h : Profile Z D) (hz : ContinuousOn Z (Ioi 0)) :
    ContinuousOn (fun w => (D w).toReal) (Ioi 0) := by
  obtain ⟨_, M, _, he⟩ := h
  have hc : ContinuousOn (fun w : ℝ => (1 : ℝ) / w) (Ioi 0) :=
    continuousOn_const.div continuousOn_id (fun _ hw => ne_of_gt hw)
  exact ((continuousOn_const.add (hz.sub continuousOn_const)).add
    (continuousOn_const.mul (hc.sub continuousOn_const))).congr
      (fun w hw => he 1 w one_pos hw)

/-- Divergences of one fixed family as functions of the reference variance. -/
def out (α : ι → ℝ) (U : ι → Measure E) (w : ℝ) :=
  klDiv (∑ i, ENNReal.ofReal (α i) • U i) (white E w)

def noise (α : ι → ℝ) (x : ι → E) (U : ι → Measure E) (w : ℝ) :=
  ∑ i, ENNReal.ofReal (α i) * klDiv ((U i).map (fun y => y - x i)) (white E w)

variable {U : ι → Measure E} {t s : ℝ}

private theorem finite_of_scaled {c : ℝ} {d : ℝ≥0∞} (hc : 0 < c)
    (h : ENNReal.ofReal c * d ≠ ∞) : d ≠ ∞ := by
  intro hd
  exact h (hd.symm ▸ ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hc))

private def Profiles (α : ι → ℝ) (x : ι → E) (U : ι → Measure E) :=
  Profile (VarianceKL.Z E) (out α U) ∧ Profile (VarianceKL.Z E) (noise α x U)

private theorem profiles (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
    {b k : ℝ} (hb : 0 < b) (hk : 0 < k) (hv : 0 < v) (ht : 0 < t)
    (had : Admissible x U) (hf : measureCost α x b k v t U ≠ ∞) :
    Profiles α x U := by
  obtain ⟨hf₁, hf₂⟩ := ENNReal.add_ne_top.mp hf
  have hi : ∀ i, IsProbabilityMeasure (U i) := fun i => (had i).1
  have hU : IsProbabilityMeasure (∑ i, ENNReal.ofReal (α i) • U i) := by
    constructor
    simp only [sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (hα i).le), hs, ENNReal.ofReal_one]
  constructor
  · exact profile_of_change (v := v) (VarianceKL.change hv (finite_of_scaled hb hf₁))
  · have hfi := ENNReal.sum_ne_top.mp (finite_of_scaled (mul_pos hb hk) hf₂)
    refine average_profile (T := fun i w =>
      klDiv ((U i).map (fun y => y - x i)) (white E w)) hα hs (fun i => ?_)
    have : IsProbabilityMeasure ((U i).map (fun y => y - x i)) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
    exact profile_of_change (v := t)
      (VarianceKL.change ht (finite_of_scaled (hα i) (hfi i (Finset.mem_univ i))))

omit [BorelSpace E] in
private theorem Profiles.split (h : Profiles α x U) {b k : ℝ}
    (hb : 0 < b) (hk : 0 < k) (hv : 0 < v) (ht : 0 < t) :
    measureCost α x b k v t U ≠ ∞ ∧ (measureCost α x b k v t U).toReal =
      b * (out α U v).toReal + b * k * (noise α x U t).toReal := by
  have h₁ := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := b)) (h.1.1 v hv)
  have h₂ := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := b*k)) (h.2.1 t ht)
  refine ⟨ENNReal.add_ne_top.mpr ⟨h₁, h₂⟩, ?_⟩
  change (ENNReal.ofReal b * out α U v + ENNReal.ofReal (b*k) * noise α x U t).toReal = _
  rw [ENNReal.toReal_add h₁ h₂, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hb.le, ENNReal.toReal_ofReal (mul_pos hb hk).le]

private def rel (b c v w : ℝ) := c * (1 - errorScale v w) / b

private theorem rel_self {b : ℝ} (hb : 0 < b) (v : ℝ) : rel b b v v = 1 := by
  simp [rel, errorScale, hb.ne']

private theorem offset_self (Z : ℝ → ℝ) (v : ℝ) : offset Z v v = 0 := by simp [offset, errorScale]

private theorem Profile.weighted (h : Profile Z D) {b c r : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hv : 0 < v) (hw : 0 < w) (hr : r ≤ rel b c v w) :
    r * (b * (D v).toReal) + c * offset Z v w ≤ c * (D w).toReal := by
  have hr' := (le_div_iff₀ hb).mp hr
  linarith only [mul_le_mul_of_nonneg_right hr' (ENNReal.toReal_nonneg (a := D v)),
    mul_le_mul_of_nonneg_left (h.lower hv hw) hc.le]

private theorem rel_cont {b : ℝ} {c u : ℝ → ℝ} {S : Set ℝ}
    (hc : ContinuousWithinAt c S t) (hu : ContinuousWithinAt u S t) (hu' : 0 < u t) :
    ContinuousWithinAt (fun s => rel b (c s) v (u s)) S t := by
  exact (hc.mul (continuousWithinAt_const.sub (continuousWithinAt_const.mul
    (((continuousWithinAt_const.div hu hu'.ne').sub continuousWithinAt_const).abs)))).div_const b

private theorem offset_cont {u : ℝ → ℝ} {S : Set ℝ} (hc : ContinuousOn Z (Ioi 0))
    (hu : ContinuousWithinAt u S t) (hu' : 0 < u t) :
    ContinuousWithinAt (fun s => offset Z v (u s)) S t := by
  have hZ : ContinuousWithinAt (fun s => Z (u s)) S t :=
    ((hc _ hu').continuousAt (Ioi_mem_nhds hu')).comp_continuousWithinAt hu
  exact (hZ.sub continuousWithinAt_const).sub ((continuousWithinAt_const.mul
    ((continuousWithinAt_const.div hu hu'.ne').sub continuousWithinAt_const).abs).mul
      continuousWithinAt_const)

private def rate (m τ a : ℝ) (K : ℝ → ℝ) (t s : ℝ) :=
  min (rel (weight τ a t) (weight τ a s) (m + t) (m + s))
    (rel (Heat.mu τ a K t) (Heat.mu τ a K s) t s)

private def correction (Z : ℝ → ℝ) (m τ a : ℝ) (K : ℝ → ℝ) (t s : ℝ) :=
  weight τ a s * offset Z (m + t) (m + s) + Heat.mu τ a K s * offset Z t s

private theorem rate_correction (hm : 0 < m) (ht : 0 < t) (hb : 0 < weight τ a t)
    (hk : 0 < K t) (hz : ContinuousOn Z (Ioi 0)) {S : Set ℝ} (hK : ContinuousWithinAt K S t) :
    rate m τ a K t t = 1 ∧ correction Z m τ a K t t = 0 ∧
    ContinuousWithinAt (rate m τ a K t) S t ∧
    ContinuousWithinAt (correction Z m τ a K t) S t := by
  have hμ : 0 < Heat.mu τ a K t := mul_pos hb hk
  have hw : ContinuousWithinAt (weight τ a) S t :=
    (Heat.weight_deriv τ a t).continuousAt.continuousWithinAt
  have hμ' : ContinuousWithinAt (Heat.mu τ a K) S t := hw.mul hK
  have hup : ContinuousWithinAt (fun s => m + s) S t :=
    continuousWithinAt_const.add continuousWithinAt_id
  refine ⟨by simp [rate, rel_self hb, rel_self hμ],
    by simp [correction, offset_self], ?_, ?_⟩
  · exact (rel_cont hw hup (add_pos hm ht)).min (rel_cont hμ' continuousWithinAt_id ht)
  · exact (hw.mul (offset_cont hz hup (add_pos hm ht))).add
      (hμ'.mul (offset_cont hz continuousWithinAt_id ht))

section Regularity

variable (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
    (hm : 0 < m) (hτ : 0 < τ) (hτ1 : τ < 1) (ha : 1 ≤ a)
    (he : ∀ y ∈ Ico τ 1, 0 < K y ∧ weight τ a y * H m y (K y) = a * h0 m)
    (hopt : Optimal α x m τ a K Q)

include hα hs hm hτ hτ1 ha he hopt

private theorem opt_profiles (ht : t ∈ Ico τ 1) : Profiles α x (Q t) :=
  profiles hα hs (weight_pos hτ1 ht.1 ha) (he t ht).1 (add_pos hm (hτ.trans_le ht.1))
    (hτ.trans_le ht.1) (hopt t ht).1 (hopt t ht).2.1

/-- Fix the minimizing laws at time t. Their costs at all other times
are finite upper bounds on the corresponding optimal values. -/
theorem frozen (ht : t ∈ Ico τ 1) :
    value α x m τ a K Q t =
      weight τ a t * (out α (Q t) (m+t)).toReal + Heat.mu τ a K t * (noise α x (Q t) t).toReal ∧
    ∀ s ∈ Ico τ 1, value α x m τ a K Q s ≤
      weight τ a s * (out α (Q t) (m+s)).toReal + Heat.mu τ a K s * (noise α x (Q t) s).toReal := by
  have hp := opt_profiles hα hs hm hτ hτ1 ha he hopt ht
  refine ⟨(hp.split (weight_pos hτ1 ht.1 ha) (he t ht).1 (add_pos hm (hτ.trans_le ht.1))
    (hτ.trans_le ht.1)).2, fun s hs' => ?_⟩
  have hs₀ := hτ.trans_le hs'.1
  have hf := hp.split (weight_pos hτ1 hs'.1 ha) (he s hs').1 (add_pos hm hs₀) hs₀
  exact ((ENNReal.toReal_le_toReal (hopt s hs').2.1 hf.1).mpr
    ((hopt s hs').2.2 _ (hopt t ht).1)).trans_eq hf.2

/-- Reverse the time labels in the frozen estimate. The resulting
minorant depends on the value at t, with no moments of the optimizer
at s left to estimate. -/
private theorem compare (ht : t ∈ Ico τ 1) (hs' : s ∈ Ico τ 1)
    (hr : 0 ≤ rate m τ a K t s) :
    rate m τ a K t s * value α x m τ a K Q t +
      correction (VarianceKL.Z E) m τ a K t s ≤ value α x m τ a K Q s := by
  have hp := opt_profiles hα hs hm hτ hτ1 ha he hopt hs'
  obtain ⟨hval, hcmp⟩ := frozen hα hs hm hτ hτ1 ha he hopt hs'
  have ht₀ := hτ.trans_le ht.1
  have hs₀ := hτ.trans_le hs'.1
  have hb := weight_pos hτ1 ht.1 ha
  have hc := weight_pos hτ1 hs'.1 ha
  have hμt : 0 < Heat.mu τ a K t := mul_pos hb (he t ht).1
  have hμs : 0 < Heat.mu τ a K s := mul_pos hc (he s hs').1
  have h₁ := hp.1.weighted (r := rate m τ a K t s)
    hb hc (add_pos hm ht₀) (add_pos hm hs₀) (min_le_left _ _)
  have h₂ := hp.2.weighted (r := rate m τ a K t s) hμt hμs ht₀ hs₀ (min_le_right _ _)
  unfold correction
  rw [hval]
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_left (hcmp t ht) hr]

/-- Regularity of the actual minimum. In particular, no compactness or
continuity of the selected family of minimizing measures is assumed. -/
theorem continuous_value : ContinuousOn (value α x m τ a K Q) (Ico τ 1) := by
  rw [continuousOn_iff_lower_upperSemicontinuousOn]
  have hc := (interpolation_smooth hm hτ ha he).continuousOn
  have hz := VarianceKL.continuous_Z E
  constructor
  · apply Envelope.lower_of_support
    intro t ht c hct
    obtain ⟨hr, hδ, hcr, hcδ⟩ := rate_correction hm (hτ.trans_le ht.1)
      (weight_pos hτ1 ht.1 ha) (he t ht).1 hz (hc t ht)
    refine ⟨fun s => rate m τ a K t s * value α x m τ a K Q t +
      correction (VarianceKL.Z E) m τ a K t s,
      (hcr.mul continuousWithinAt_const).add hcδ, by simpa [hr, hδ] using hct, ?_⟩
    filter_upwards [self_mem_nhdsWithin, hcr.eventually (lt_mem_nhds
      (show 0 < rate m τ a K t t by rw [hr]; exact one_pos))] with s hs' hs₁
    exact compare hα hs hm hτ hτ1 ha he hopt ht hs' hs₁.le
  · intro t ht c hct
    obtain ⟨heq, hle⟩ := frozen hα hs hm hτ hτ1 ha he hopt ht
    have hp := opt_profiles hα hs hm hτ hτ1 ha he hopt ht
    have ht₀ := hτ.trans_le ht.1
    have hw : ContinuousWithinAt (weight τ a) (Ico τ 1) t :=
      (Heat.weight_deriv τ a t).continuousAt.continuousWithinAt
    have hμ : ContinuousWithinAt (Heat.mu τ a K) (Ico τ 1) t := hw.mul (hc t ht)
    have h₁ := ((hp.1.continuous hz) (m + t) (add_pos hm ht₀)).continuousAt
      (Ioi_mem_nhds (add_pos hm ht₀))
    have h₂ := ((hp.2.continuous hz) t ht₀).continuousAt (Ioi_mem_nhds ht₀)
    have hU : ContinuousWithinAt (fun s => weight τ a s * (out α (Q t) (m + s)).toReal +
        Heat.mu τ a K s * (noise α x (Q t) s).toReal) (Ico τ 1) t :=
      (hw.mul (h₁.comp_continuousWithinAt
        (continuousWithinAt_const.add continuousWithinAt_id))).add (hμ.mul h₂.continuousWithinAt)
    rw [heq] at hct
    filter_upwards [self_mem_nhdsWithin, hU.upperSemicontinuousWithinAt c hct] with u hu hu'
    exact lt_of_le_of_lt (hle u hu) hu'

/-- The two inputs to the envelope argument, including the initial time. -/
theorem regularity :
    LowerSemicontinuousOn (value α x m τ a K Q) (Ico τ 1) ∧
    Envelope.Initial (value α x m τ a K Q) τ := by
  have hc := continuous_value hα hs hm hτ hτ1 ha he hopt
  exact ⟨hc.lowerSemicontinuousOn, value α x m τ a K Q, rfl,
    Eventually.of_forall (fun _ => le_rfl),
    (hc τ ⟨le_rfl, hτ1⟩).mono_of_mem_nhdsWithin (Ico_mem_nhdsGT hτ1)⟩

end Regularity

end

end TIN.EnvelopeCost
