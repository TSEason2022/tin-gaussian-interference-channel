import TIN.Transition
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Balancing the two normalized margins at the logarithmic endpoint

We use the affine coefficient in Appendix B. Direct differentiation of
each numerator gives the same slope. Strict positivity then holds on
a whole right neighborhood of s = 1. The endpoint is specified by
its exact equation, without assuming existence or uniqueness of roots.
-/

namespace TIN.BalanceMargins

noncomputable section

open TIN.TwoLevels TIN.Transition Filter
open scoped Topology

def q (m t : ℝ) := t / (1 + m)

def weight (m t s : ℝ) :=
  alpha (ratio m (q m t)) - (m + t) / (1 + m) ^ 2 * (s - 1)

def delta₁ (m t s : ℝ) :=
  margin m (q m t) s 1 (first (ratio m (q m t)) (weight m t s))

def delta₂ (m t s : ℝ) :=
  margin m (q m t) s s (weight m t s)

variable {m t : ℝ}

theorem q_mul (hm : 0 < m) (t : ℝ) : q m t * (m + 1) = t := by
  rw [q, add_comm m 1, div_mul_cancel₀ _ (by positivity : 1 + m ≠ 0)]

theorem ratio_eq (hm : 0 < m) (t : ℝ) :
    ratio m (q m t) = (1 + m) / (m + t) := by
  rw [ratio, add_comm 1 m, q_mul hm, add_comm m 1]

theorem weight_at_one (hm : 0 < m) (t : ℝ) :
    weight m t 1 = (1 - t) / (1 + m) := by
  rw [weight, sub_self, mul_zero, sub_zero]
  exact alpha_ratio hm t

theorem first_at_one (hm : 0 < m) (ht : 0 < t) :
    first (ratio m (q m t)) (weight m t 1) = (1 - t) / (1 + m) := by
  rw [first, ratio_eq hm, weight_at_one hm t]
  field_simp
  ring

theorem weight_deriv (m t : ℝ) :
    HasDerivAt (weight m t) (-((m + t) / (1 + m) ^ 2)) 1 := by
  simpa using! ((hasDerivAt_const (1 : ℝ) (alpha (ratio m (q m t)))).sub
    (((hasDerivAt_id' (1 : ℝ)).sub_const 1).const_mul ((m + t) / (1 + m) ^ 2)))

private theorem slope_identity (hm : 0 < m) (ht : 0 < t) (hroot : Psi m t = 0) :
    M' m t * q m t - M' m 1 * ((2 - t) / (1 + m)) =
      N m t / ((1 + m) * (m + t)) := by
  rw [← slope_on_boundary hm ht hroot, Gamma', a_one hm, mul_one, q]
  ring

/-- Both rows have the same value and slope if the derivative of
the argument v plus that of the reference variance is (2−t)/(1+m). -/
private theorem balanced_row (hm : 0 < m) (ht : 0 < t) (hroot : Psi m t = 0)
    {L θ : ℝ → ℝ} {l' θ' : ℝ}
    (hL : L 1 = (1 - t) / (1 + m)) (hθ : θ 1 = 1)
    (hLd : HasDerivAt L l' 1) (hθd : HasDerivAt θ θ' 1)
    (hbal : l' * (m + 1) + 1 / (1 + m) + θ' = (2 - t) / (1 + m)) :
    margin m (q m t) 1 (θ 1) (L 1) = 0 ∧
    HasDerivAt (fun s => margin m (q m t) s (θ s) (L s))
      (N m t / ((1 + m) * (m + t) ^ 2)) 1 := by
  let τ := fun s => q m t * (m + s)
  let V := fun s => (q m t + L s) * (m + s)
  have hτ : τ 1 = t := q_mul hm t
  have hadd : q m t + L 1 = 1 / (1 + m) := by rw [hL, q]; ring
  have hV : V 1 = 1 := by
    unfold V
    rw [hadd, add_comm m 1, one_div_mul_cancel (by positivity : 1 + m ≠ 0)]
  have hτd : HasDerivAt τ (q m t) 1 := by
    simpa using! (((hasDerivAt_id' (1 : ℝ)).const_add m).const_mul (q m t))
  have hVd : HasDerivAt V (l' * (m + 1) + 1 / (1 + m)) 1 := by
    simpa only [hadd, mul_one] using!
      (hLd.const_add (q m t)).mul ((hasDerivAt_id' (1 : ℝ)).const_add m)
  let num := fun s => M m (τ s) - M m (V s) - M m (θ s)
  have hnum : num 1 = 0 := by
    unfold num
    rw [hτ, hV, hθ]
    unfold Psi at hroot
    linarith only [hroot]
  have hd : HasDerivAt num (N m t / ((1 + m) * (m + t))) 1 := by
    have h₁ := (M_deriv hm (show 0 < τ 1 by rwa [hτ])).comp 1 hτd
    have h₂ := (M_deriv hm (show 0 < V 1 by rw [hV]; exact zero_lt_one)).comp 1 hVd
    have h₃ := (M_deriv hm (show 0 < θ 1 by rw [hθ]; exact zero_lt_one)).comp 1 hθd
    have h := (h₁.sub h₂).sub h₃
    rw [hτ, hV, hθ, sub_sub (M' m t * q m t), ← mul_add, hbal, slope_identity hm ht hroot] at h
    exact h
  constructor
  · change num 1 / (m + τ 1) = 0
    rw [hnum, zero_div]
  · have h := hd.div (hτd.const_add m) (by rw [hτ]; positivity)
    rw [hnum, hτ, zero_mul, sub_zero] at h
    convert h using 1
    · rfl
    · field_simp

/-- Both margins vanish and their derivatives agree at the endpoint. -/
theorem balance (hm : 0 < m) (ht : 0 < t) (hroot : Psi m t = 0) :
    (delta₁ m t 1 = 0 ∧
      HasDerivAt (delta₁ m t) (N m t / ((1 + m) * (m + t) ^ 2)) 1) ∧
    (delta₂ m t 1 = 0 ∧
      HasDerivAt (delta₂ m t) (N m t / ((1 + m) * (m + t) ^ 2)) 1) := by
  have hd := weight_deriv m t
  constructor
  · have hd₁ := (hd.const_sub 1).const_mul (ratio m (q m t) - 1)
    refine balanced_row hm ht hroot (L := fun s => first (ratio m (q m t)) (weight m t s))
      (θ := fun _ => 1) (first_at_one hm ht) rfl hd₁
      (hasDerivAt_const (1 : ℝ) (1 : ℝ)) ?_
    rw [ratio_eq hm]
    field_simp
    ring
  · refine balanced_row hm ht hroot (L := weight m t) (θ := fun s => s)
      (weight_at_one hm t) rfl hd (hasDerivAt_id' (1 : ℝ)) ?_
    field_simp
    ring

private theorem right_positive {f : ℝ → ℝ} {d : ℝ} (h0 : f 1 = 0)
    (hd : HasDerivAt f d 1) (hpos : 0 < d) :
    ∀ᶠ s : ℝ in 𝓝[>] 1, 0 < f s := by
  have h := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  filter_upwards [eventually_mem_nhdsWithin, h.eventually_const_lt hpos]
    with s hs hsl
  have hlt := (slope_pos_iff_of_le (show 1 < s from hs).le).mp hsl
  rwa [h0] at hlt

/-- Positive N implies strict two-level feasibility throughout a right
neighborhood of the logarithmic endpoint in the noise variable s.
The coefficient path is the explicit affine function in Appendix B. -/
theorem eventually_strict (hm : 0 < m) (ht : 0 < t) (ht1 : t < 1)
    (hroot : Psi m t = 0) (hN : 0 < N m t) :
    ∀ᶠ s : ℝ in 𝓝[>] 1, 1 < s ∧ q m t * (m + s) < 1 ∧
      0 < weight m t s ∧ weight m t s < 1 ∧
      0 < delta₁ m t s ∧ 0 < delta₂ m t s := by
  obtain ⟨⟨h₁, hd₁⟩, ⟨h₂, hd₂⟩⟩ := balance hm ht hroot
  have hd : 0 < N m t / ((1 + m) * (m + t) ^ 2) := by positivity
  have hw : Tendsto (weight m t) (𝓝[>] 1) (𝓝 ((1 - t) / (1 + m))) := by
    rw [← weight_at_one hm t]
    exact (weight_deriv m t).continuousAt.continuousWithinAt
  have hτ : Tendsto (fun s : ℝ => q m t * (m + s)) (𝓝[>] 1) (𝓝 t) := by
    have h : ContinuousAt (fun s : ℝ => q m t * (m + s)) 1 :=
      continuousAt_const.mul (continuousAt_const.add continuousAt_id)
    simpa only [ContinuousWithinAt, q_mul hm] using
      h.continuousWithinAt (s := Set.Ioi 1)
  have hw0 : 0 < (1 - t) / (1 + m) :=
    div_pos (sub_pos.mpr ht1) (add_pos zero_lt_one hm)
  have hw1 : (1 - t) / (1 + m) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  filter_upwards [eventually_mem_nhdsWithin, hτ.eventually_lt_const ht1,
    hw.eventually_const_lt hw0, hw.eventually_lt_const hw1,
    right_positive h₁ hd₁ hd, right_positive h₂ hd₂ hd]
    with s hs htau hw' hw'' hfirst hsecond
  exact ⟨hs, htau, hw', hw'', hfirst, hsecond⟩

/-- A witness for the original two-level test satisfying both strict margins. -/
theorem exists_strict (hm : 0 < m) (ht : 0 < t) (ht1 : t < 1)
    (hroot : Psi m t = 0) (hN : 0 < N m t) :
    ∃ s L₂ : ℝ, 1 < s ∧ q m t * (m + s) < 1 ∧
      admissible m (q m t) s L₂ ∧
      0 < margin m (q m t) s 1 (first (ratio m (q m t)) L₂) ∧
      0 < margin m (q m t) s s L₂ := by
  obtain ⟨s, hs, hτ, hL, hL', h₁, h₂⟩ :=
    (eventually_strict hm ht ht1 hroot hN).exists
  exact ⟨s, weight m t s, hs, hτ, ⟨hL, hL', h₁.le, h₂.le⟩, h₁, h₂⟩

private theorem q_continuous (hm : 0 < m) (t : ℝ) : ContinuousAt (q m) t :=
  continuousAt_id.div continuousAt_const (add_pos zero_lt_one hm).ne'

/-- Vary t at fixed m, s and target variance. The coefficient may depend on t. -/
private theorem margin_continuous (hm : 0 < m) (ht : 0 < t) {s : ℝ} (hs : 0 < s)
    (θ : ℝ) {L : ℝ → ℝ} (hL : ContinuousAt L t) (hL0 : 0 < L t) :
    ContinuousAt (fun r => margin m (q m r) s θ (L r)) t := by
  have hq := q_continuous hm t
  have hq0 : 0 < q m t := div_pos ht (add_pos zero_lt_one hm)
  have hτ : ContinuousAt (fun r => q m r * (m + s)) t := hq.mul continuousAt_const
  have hv : ContinuousAt (fun r => (q m r + L r) * (m + s)) t :=
    (hq.add hL).mul continuousAt_const
  have h₁ := (M_deriv hm (mul_pos hq0 (add_pos hm hs))).continuousAt.comp (f := fun r => q m r * (m + s)) hτ
  have h₂ := (M_deriv hm (mul_pos (add_pos hq0 hL0) (add_pos hm hs))).continuousAt.comp (f := fun r => (q m r + L r) * (m + s)) hv
  have hd : ContinuousAt (fun r => m + q m r * (m + s)) t := continuousAt_const.add hτ
  have hn := (h₁.sub h₂).sub (continuousAt_const (y := M m θ))
  exact hn.div hd (add_pos hm (mul_pos hq0 (add_pos hm hs))).ne'

/-- A single fixed pair s, L₂ works at every t' just above the root.
The first coefficient is always recomputed at the new channel. -/
theorem eventually_beyond (hm : 0 < m) (ht : 0 < t) (ht1 : t < 1)
    (hroot : Psi m t = 0) (hN : 0 < N m t) :
    ∃ s L₂ : ℝ, 1 < s ∧ ∀ᶠ r : ℝ in 𝓝[>] t, t < r ∧ r < 1 ∧
      Psi m r < 0 ∧ q m r * (m + s) < 1 ∧ admissible m (q m r) s L₂ ∧
      0 < margin m (q m r) s 1 (first (ratio m (q m r)) L₂) ∧
      0 < margin m (q m r) s s L₂ := by
  obtain ⟨s, L₂, hs, hτ, ha, h₁, h₂⟩ := exists_strict hm ht ht1 hroot hN
  have hs0 := zero_lt_one.trans hs
  have hq := q_continuous hm t
  have hq0 : 0 < q m t := div_pos ht (add_pos zero_lt_one hm)
  have hx : ContinuousAt (fun r => ratio m (q m r)) t :=
    continuousAt_const.div (continuousAt_const.add (hq.mul continuousAt_const))
      (add_pos hm (mul_pos hq0 (add_pos zero_lt_one hm))).ne'
  have hL : ContinuousAt (fun r => first (ratio m (q m r)) L₂) t :=
    (hx.sub continuousAt_const).mul continuousAt_const
  have hL0 : 0 < first (ratio m (q m t)) L₂ :=
    mul_pos (sub_pos.mpr (ratio_gt_one hm hq0 hs.le hτ)) (sub_pos.mpr ha.2.1)
  have hc₁ := margin_continuous hm ht hs0 1 hL hL0
  have hc₂ := margin_continuous hm ht hs0 s (L := fun _ => L₂) continuousAt_const ha.1
  have hct : ContinuousAt (fun r => q m r * (m + s)) t := hq.mul continuousAt_const
  refine ⟨s, L₂, hs, ?_⟩
  filter_upwards [eventually_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (eventually_lt_nhds ht1), eventually_nhdsWithin_of_eventually_nhds
    (hct.eventually_lt_const hτ), eventually_nhdsWithin_of_eventually_nhds
    (hc₁.eventually_const_lt h₁), eventually_nhdsWithin_of_eventually_nhds
    (hc₂.eventually_const_lt h₂)] with r hr hr1 hτ' h₁' h₂'
  change t < r at hr
  have hneg : Psi m r < 0 := by
    have hanti := M_strictAntiOn hm (Set.mem_Ioi.mpr ht)
      (Set.mem_Ioi.mpr (ht.trans hr)) hr
    unfold Psi at hroot ⊢
    linarith only [hanti, hroot]
  exact ⟨hr, hr1, hneg, hτ', ⟨ha.1, ha.2.1, h₁'.le, h₂'.le⟩, h₁', h₂'⟩

end

end TIN.BalanceMargins
