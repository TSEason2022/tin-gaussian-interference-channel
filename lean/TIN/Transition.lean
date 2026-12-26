import TIN.TwoLevels
import TIN.Sharp

/-!
# A comparison-coefficient independent bound for two noise levels

The derivative variable is the second noise variance s. We hold m and t fixed,
put q = t / (1 + m), and use the margins of `TIN.TwoLevels`. The comparison
test restricts q (m+s) < 1. The scalar bound and its derivative extend to
all s > 0. These are scalar implications, with no assertion about capacity.
-/

namespace TIN.Transition

open TIN.TwoLevels

noncomputable section

/-- Weighted mean of the two variance arguments at the second noise level. -/
def a (m s : ℝ) : ℝ := (m + s) / (1 + m)

/-- The upper bound after applying convexity, written in terms of m, t, s. -/
def Gamma (m t s : ℝ) : ℝ :=
  M m (t * a m s) - M m (a m s) - (1 - (1 - t) / (1 + m)) * M m 1 -
    (1 - t) / (1 + m) * M m s

/-- The logarithmic margin in the coordinates of the transition appendix. -/
def Psi (m t : ℝ) : ℝ := M m t - 2 * M m 1

/-- The numerator controlling the initial slope on the logarithmic boundary. -/
def N (m t : ℝ) : ℝ :=
  (1 - t) * m * (m - 2 * Real.log (1 + m)) + t * m * Real.log (1 + m) -
    t ^ 2 * (m - Real.log (1 + m))

/-- Derivative of M in its variance argument. -/
def M' (m v : ℝ) : ℝ := Real.log (1 + m / v) - m / v

/-- The scalar expression for the first derivative of Γ. -/
def Gamma' (m t s : ℝ) : ℝ :=
  (t * M' m (t * a m s) - M' m (a m s) - (1 - t) * M' m s) / (1 + m)

variable {m t q s L₂ : ℝ}

theorem a_one (hm : 0 < m) : a m 1 = 1 := by
  rw [a, add_comm m 1, div_self (add_pos zero_lt_one hm).ne']

theorem Gamma_one (hm : 0 < m) (t : ℝ) : Gamma m t 1 = Psi m t := by
  rw [Gamma, a_one hm, mul_one, Psi]
  ring

theorem a_pos (hm : 0 < m) (hs : 0 < s) : 0 < a m s :=
  div_pos (add_pos hm hs) (add_pos zero_lt_one hm)

theorem a_deriv (m s : ℝ) : HasDerivAt (a m) (1 / (1 + m)) s :=
  ((hasDerivAt_id' s).const_add m).div_const (1 + m)

theorem M_deriv (hm : 0 < m) (hs : 0 < s) : HasDerivAt (M m) (M' m s) s :=
  TIN.Sharp.M_deriv hm hs

/-- Chain rule with the actual logarithmic function M. -/
theorem Gamma_deriv (hm : 0 < m) (ht : 0 < t) (hs : 0 < s) :
    HasDerivAt (Gamma m t) (Gamma' m t s) s := by
  have ha := a_deriv m s
  have h₁ := (M_deriv hm (mul_pos ht (a_pos hm hs))).comp s (ha.const_mul t)
  have h₂ := (M_deriv hm (a_pos hm hs)).comp s ha
  have h₃ := (M_deriv hm hs).const_mul ((1 - t) / (1 + m))
  have h := (((h₁.sub h₂).sub_const ((1 - (1 - t) / (1 + m)) * M m 1)).sub h₃)
  have he : Gamma' m t s = M' m (t * a m s) * (t * (1 / (1 + m))) -
      M' m (a m s) * (1 / (1 + m)) - (1 - t) / (1 + m) * M' m s := by
    unfold Gamma'
    ring
  rw [he]
  exact h

/-- The slope formula before imposing Ψ = 0. -/
theorem Gamma_slope (hm : 0 < m) (ht : 0 < t) :
    (1 + m) * (m + t) * Gamma' m t 1 - t * Psi m t = N m t := by
  rw [Gamma', a_one hm, mul_one, Psi, N]
  simp only [M, M', div_one]
  field_simp
  ring

/-- The identity also holds with the actual derivative operator. -/
theorem deriv_Gamma_one (hm : 0 < m) (ht : 0 < t) :
    (1 + m) * (m + t) * deriv (Gamma m t) 1 - t * Psi m t = N m t := by
  rw [(Gamma_deriv hm ht zero_lt_one).deriv, Gamma_slope hm ht]

/-- Restriction of the slope identity to the logarithmic boundary. -/
theorem slope_on_boundary (hm : 0 < m) (ht : 0 < t) (hb : Psi m t = 0) :
    Gamma' m t 1 = N m t / ((1 + m) * (m + t)) := by
  have h := Gamma_slope hm ht
  rw [hb, mul_zero, sub_zero] at h
  exact (eq_div_iff (mul_pos (add_pos zero_lt_one hm) (add_pos hm ht)).ne').mpr
    ((mul_comm _ _).trans h)

/-- The ratio x stays above one for fixed m > 0, 0 < t < 1, even if the
second level s lies outside the range allowed by the comparison test. -/
theorem ratio_gt (hm : 0 < m) (ht : 0 < t) (ht1 : t < 1) :
    1 < ratio m (t / (1 + m)) := by
  have hB := add_pos zero_lt_one hm
  apply ratio_gt_one hm (div_pos ht hB) (s := 1) le_rfl
  rw [add_comm m 1, div_mul_cancel₀ _ hB.ne']
  exact ht1

/-- Relate the mixing weight of (49) to the parameters of Γ. -/
theorem alpha_ratio (hm : 0 < m) (t : ℝ) :
    alpha (ratio m (t / (1 + m))) = (1 - t) / (1 + m) := by
  rw [alpha, ratio, div_mul_cancel₀ _ (add_pos zero_lt_one hm).ne']
  field_simp
  ring

/-- The weighted mean is independent of both comparison coefficients. -/
theorem weighted_mean (hm : 0 < m) (ht : 0 < t) (ht1 : t < 1) (s L₂ : ℝ) :
    let q := t / (1 + m)
    let x := ratio m q
    (1 - alpha x) * ((q + first x L₂) * (m + s)) +
      alpha x * ((q + L₂) * (m + s)) = a m s := by
  let q := t / (1 + m)
  let x := ratio m q
  have hx : 1 < x := ratio_gt hm ht ht1
  have ha : alpha x = (1 - t) / (1 + m) := alpha_ratio hm t
  calc
    _ = (q + ((1 - alpha x) * first x L₂ + alpha x * L₂)) * (m + s) := by ring
    _ = a m s := by
      rw [(weights hx L₂).2, ha]
      unfold q a
      ring

/-- Jensen's inequality for the two positive variance arguments. -/
theorem convex_mean (hm : 0 < m) (ht : 0 < t) (ht1 : t < 1) (hs : 0 < s)
    (hL : 0 < L₂) (hL1 : L₂ < 1) :
    let q := t / (1 + m)
    let x := ratio m q
    M m (a m s) ≤ (1 - alpha x) * M m ((q + first x L₂) * (m + s)) +
      alpha x * M m ((q + L₂) * (m + s)) := by
  let q := t / (1 + m)
  let x := ratio m q
  have hx : 1 < x := ratio_gt hm ht ht1
  have hq : 0 < q := div_pos ht (add_pos zero_lt_one hm)
  have hfirst : 0 < first x L₂ := mul_pos (sub_pos.mpr hx) (sub_pos.mpr hL1)
  have hv₁ := mul_pos (add_pos hq hfirst) (add_pos hm hs)
  have hv₂ := mul_pos (add_pos hq hL) (add_pos hm hs)
  obtain ⟨hα, hα1⟩ := alpha_mem hx
  have hcv : ConvexOn ℝ (Set.Ioi 0) (M m) := (TIN.Sharp.M_strictConvexOn hm).convexOn
  have hj := hcv.2 (Set.mem_Ioi.mpr hv₁) (Set.mem_Ioi.mpr hv₂)
    (sub_nonneg.mpr hα1.le) hα.le (sub_add_cancel 1 (alpha x))
  rw [← weighted_mean hm ht ht1 s L₂]
  exact hj

/-- Clear the positive denominator of the margin. -/
theorem scaled_margin (hm : 0 < m) (hq : 0 < q) (hs : 0 < s) (θ L : ℝ) :
    (m + q * (m + s)) * margin m q s θ L =
      M m (q * (m + s)) - M m ((q + L) * (m + s)) - M m θ := by
  rw [margin, mul_div_cancel₀ _ (add_pos hm (mul_pos hq (add_pos hm hs))).ne']

/-- The coefficient-independent upper bound in the transition appendix.
The weight L₂ is arbitrary at the level s under consideration. -/
theorem jensen (hm : 0 < m) (ht : 0 < t) (ht1 : t < 1) (hs : 0 < s)
    (hL : 0 < L₂) (hL1 : L₂ < 1) :
    let q := t / (1 + m)
    let x := ratio m q
    (m + q * (m + s)) *
      ((1 - alpha x) * margin m q s 1 (first x L₂) + alpha x * margin m q s s L₂) ≤
      Gamma m t s := by
  let q := t / (1 + m)
  let x := ratio m q
  have hq : 0 < q := div_pos ht (add_pos zero_lt_one hm)
  have hα : alpha x = (1 - t) / (1 + m) := alpha_ratio hm t
  have hτ : t * a m s = q * (m + s) := by unfold a q; ring
  have hG : Gamma m t s = M m (q * (m + s)) - M m (a m s) -
      (1 - alpha x) * M m 1 - alpha x * M m s := by rw [Gamma, hα, hτ]
  have hj := convex_mean hm ht ht1 hs hL hL1
  calc
    _ = (1 - alpha x) * ((m + q * (m + s)) * margin m q s 1 (first x L₂)) +
        alpha x * ((m + q * (m + s)) * margin m q s s L₂) := by ring
    _ ≤ Gamma m t s := by
      rw [scaled_margin hm hq hs, scaled_margin hm hq hs, hG]
      linarith only [hj]

/-- Feasibility forces a nonnegative bound. In particular no restriction on
how the weight varies with the second noise level is needed. -/
theorem Gamma_nonneg (hm : 0 < m) (ht : 0 < t) (ht1 : t < 1) (hs : 1 ≤ s)
    (h : admissible m (t / (1 + m)) s L₂) : 0 ≤ Gamma m t s := by
  obtain ⟨hL, hL1, h₁, h₂⟩ := h
  obtain ⟨ha, hb⟩ := alpha_mem (ratio_gt hm ht ht1)
  have hs0 := zero_lt_one.trans_le hs
  have hq := div_pos ht (add_pos zero_lt_one hm)
  have hR := add_pos hm (mul_pos hq (add_pos hm hs0))
  exact (mul_nonneg hR.le (add_nonneg (mul_nonneg (sub_nonneg.mpr hb.le) h₁)
    (mul_nonneg ha.le h₂))).trans (jensen hm ht ht1 hs0 hL hL1)

/-- A single negative upper bound excludes every pair of coefficients at s. -/
theorem Gamma_neg_excludes (hm : 0 < m) (ht : 0 < t) (ht1 : t < 1) (hs : 1 ≤ s)
    (h : Gamma m t s < 0) : ¬ ∃ L₂, admissible m (t / (1 + m)) s L₂ := by
  rintro ⟨L₂, hL⟩
  exact h.not_ge (Gamma_nonneg hm ht ht1 hs hL)

/-- A negative bound on the half-line excludes the full two-level search.
This conclusion holds even if the upper cutoff on s is dropped. -/
theorem Gamma_excludes_all (hm : 0 < m) (ht : 0 < t) (ht1 : t < 1)
    (h : ∀ s, 1 ≤ s → Gamma m t s < 0) :
    ¬ ∃ s L₂, 1 ≤ s ∧ admissible m (t / (1 + m)) s L₂ := by
  rintro ⟨s, L₂, hs, hL⟩
  exact Gamma_neg_excludes hm ht ht1 hs (h s hs) ⟨L₂, hL⟩

/-- Strict feasibility forces a strictly positive bound. -/
theorem Gamma_pos (hm : 0 < m) (ht : 0 < t) (ht1 : t < 1) (hs : 1 ≤ s)
    (hL : 0 < L₂) (hL1 : L₂ < 1)
    (h₁ : 0 < margin m (t / (1 + m)) s 1 (first (ratio m (t / (1 + m))) L₂))
    (h₂ : 0 < margin m (t / (1 + m)) s s L₂) : 0 < Gamma m t s := by
  obtain ⟨ha, hb⟩ := alpha_mem (ratio_gt hm ht ht1)
  have hs0 := zero_lt_one.trans_le hs
  have hq := div_pos ht (add_pos zero_lt_one hm)
  have hR := add_pos hm (mul_pos hq (add_pos hm hs0))
  exact (mul_pos hR (add_pos (mul_pos (sub_pos.mpr hb) h₁) (mul_pos ha h₂))).trans_le
    (jensen hm ht ht1 hs0 hL hL1)

/-- Channel-coordinate version with t = q (1 + m), omitting the cutoff
q (m + s) < 1 from the search to give a stronger exclusion. -/
theorem channel_exclusion (hm : 0 < m) (hq : 0 < q) (ht1 : q * (1 + m) < 1)
    (h : ∀ s, 1 ≤ s → Gamma m (q * (1 + m)) s < 0) :
    ¬ ∃ s L₂, 1 ≤ s ∧ admissible m q s L₂ := by
  have hB := add_pos zero_lt_one hm
  have he := Gamma_excludes_all hm (mul_pos hq hB) ht1 h
  rwa [mul_div_cancel_right₀ _ hB.ne'] at he

end

end TIN.Transition
