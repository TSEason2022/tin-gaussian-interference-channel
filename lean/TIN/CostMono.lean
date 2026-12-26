import TIN.Transition
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Monotonicity of the first comparison in Appendix C

The coefficient L below is L₂. Its increase decreases L₁. The strictly
decreasing quantity is the numerator of the first margin, R_s δ₁.
For the margin itself we transfer the sign across the positive denominators.
-/

namespace TIN.CostMono
noncomputable section

open TIN.TwoLevels TIN.Transition Set

variable {m q s L s' L' : ℝ}

/-- The derivative of v M'(v) equals M(v)/(m+v). -/
theorem weighted_deriv {v : ℝ} (hm : 0 < m) (hv : 0 < v) :
    HasDerivAt (fun x => x * M' m x) (M m v / (m + v)) v := by
  convert (hasDerivAt_id' v).mul (TIN.Sharp.M_second_deriv hm hv) using 1
  · rfl
  · unfold M
    field_simp
    ring

theorem weighted_strictMono (hm : 0 < m) :
    StrictMonoOn (fun x => x * M' m x) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun _ hx => (weighted_deriv hm hx).continuousAt.continuousWithinAt)
  rw [interior_Ioi]
  intro x hx
  rw [(weighted_deriv hm hx).deriv]
  exact div_pos (M_pos hm hx) (add_pos hm hx)

/-- The comparison gain at v=m+s, with the first coefficient K held fixed. -/
def gain (m q K v : ℝ) := M m (q*v) - M m ((q+K)*v)

theorem gain_strictAnti {K : ℝ} (hm : 0 < m) (hq : 0 < q) (hK : 0 < K) :
    StrictAntiOn (gain m q K) (Ioi 0) := by
  have hd (v : ℝ) (hv : 0 < v) :
      HasDerivAt (gain m q K) (M' m (q*v) * q - M' m ((q+K)*v) * (q+K)) v := by
    have h₁ := (M_deriv hm (mul_pos hq hv)).comp v ((hasDerivAt_id' v).const_mul q)
    have h₂ := (M_deriv hm (mul_pos (add_pos hq hK) hv)).comp v
      ((hasDerivAt_id' v).const_mul (q+K))
    simpa only [mul_one] using! h₁.sub h₂
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun v hv => (hd v hv).continuousAt.continuousWithinAt)
  rw [interior_Ioi]
  intro v hv
  change 0 < v at hv
  rw [(hd v hv).deriv, sub_neg, ← mul_lt_mul_iff_left₀ hv]
  have hi := weighted_strictMono hm (mem_Ioi.mpr (mul_pos hq hv))
    (mem_Ioi.mpr (mul_pos (add_pos hq hK) hv))
    (mul_lt_mul_of_pos_right (lt_add_of_pos_right q hK) hv)
  linarith only [hi]

/-- R_s times the first margin. -/
def numerator (m q s L : ℝ) :=
  (m + q*(m+s)) * margin m q s 1 (first (ratio m q) L)

theorem numerator_eq (hm : 0 < m) (hq : 0 < q) (hs : 0 < s) (L : ℝ) :
    numerator m q s L = gain m q (first (ratio m q) L) (m+s) - M m 1 :=
  scaled_margin hm hq hs 1 _

/-- Strict cost of increasing the auxiliary noise variance. -/
theorem cost_s (hm : 0 < m) (hq : 0 < q) (hx : 1 < ratio m q) (hL : L < 1) :
    StrictAntiOn (fun s => numerator m q s L) (Ioi 0) := by
  intro u hu v hv huv
  change numerator m q v L < numerator m q u L
  rw [numerator_eq hm hq hv, numerator_eq hm hq hu]
  have hK : 0 < first (ratio m q) L := mul_pos (sub_pos.mpr hx) (sub_pos.mpr hL)
  exact sub_lt_sub_right (gain_strictAnti hm hq hK (mem_Ioi.mpr (add_pos hm hu))
    (mem_Ioi.mpr (add_pos hm hv)) (add_lt_add_right huv m)) _

/-- Strict cost of increasing L₂. The endpoint L₂=0 is allowed. -/
theorem cost_L (hm : 0 < m) (hq : 0 < q) (hx : 1 < ratio m q) (hs : 0 < s) :
    StrictAntiOn (numerator m q s) (Iic 1) := by
  intro u _ v hv huv
  have hvK : 0 ≤ first (ratio m q) v :=
    mul_nonneg (sub_nonneg.mpr hx.le) (sub_nonneg.mpr hv)
  have hK : first (ratio m q) v < first (ratio m q) u :=
    mul_lt_mul_of_pos_left (sub_lt_sub_left huv 1) (sub_pos.mpr hx)
  have h₁ := mul_pos (add_pos_of_pos_of_nonneg hq hvK) (add_pos hm hs)
  have h₂ := mul_lt_mul_of_pos_right (add_lt_add_right hK q) (add_pos hm hs)
  rw [numerator_eq hm hq hs, numerator_eq hm hq hs, gain, gain]
  exact sub_lt_sub_right (sub_lt_sub_left (M_strictAntiOn hm h₁ (h₁.trans h₂) h₂) _) _

theorem numerator_nonneg_iff (hm : 0 < m) (hq : 0 < q) (hs : 0 < s) (L : ℝ) :
    0 ≤ numerator m q s L ↔ 0 ≤ margin m q s 1 (first (ratio m q) L) :=
  mul_nonneg_iff_of_pos_left (add_pos hm (mul_pos hq (add_pos hm hs)))

/-- Decreasing either search parameter preserves a nonnegative first margin. -/
theorem relax (hm : 0 < m) (hq : 0 < q) (hs' : 1 ≤ s') (hs : s' ≤ s)
    (hτ : q * (m + s) < 1) (_hL' : 0 ≤ L') (hL : L' ≤ L) (hL1 : L < 1)
    (h : 0 ≤ margin m q s 1 (first (ratio m q) L)) :
    0 ≤ margin m q s' 1 (first (ratio m q) L') := by
  have h0 := zero_lt_one.trans_le hs'
  have hx := ratio_gt_one hm hq (hs'.trans hs) hτ
  apply (numerator_nonneg_iff hm hq h0 L').mp
  exact ((numerator_nonneg_iff hm hq (h0.trans_le hs) L).mpr h).trans
    (((cost_s hm hq hx hL1).antitoneOn h0 (h0.trans_le hs) hs).trans
      ((cost_L hm hq hx h0).antitoneOn (mem_Iic.mpr (hL.trans hL1.le))
        (mem_Iic.mpr hL1.le) hL))

/-- If one of the reductions is strict, even a zero first margin becomes positive. -/
theorem relax_strict (hm : 0 < m) (hq : 0 < q) (hs' : 1 ≤ s') (hs : s' ≤ s)
    (hτ : q * (m + s) < 1) (_hL' : 0 ≤ L') (hL : L' ≤ L) (hL1 : L < 1)
    (h : 0 ≤ margin m q s 1 (first (ratio m q) L)) (hstrict : s' < s ∨ L' < L) :
    0 < margin m q s' 1 (first (ratio m q) L') := by
  have h0 := zero_lt_one.trans_le hs'
  have hx := ratio_gt_one hm hq (hs'.trans hs) hτ
  have hv := (numerator_nonneg_iff hm hq (h0.trans_le hs) L).mpr h
  have hw : numerator m q s L < numerator m q s' L' := by
    rcases hstrict with hss | hLL
    · exact (cost_s hm hq hx hL1 h0 (h0.trans_le hs) hss).trans_le
        ((cost_L hm hq hx h0).antitoneOn (mem_Iic.mpr (hL.trans hL1.le))
          (mem_Iic.mpr hL1.le) hL)
    · exact ((cost_s hm hq hx hL1).antitoneOn h0 (h0.trans_le hs) hs).trans_lt
        (cost_L hm hq hx h0 (mem_Iic.mpr (hL.trans hL1.le)) (mem_Iic.mpr hL1.le) hLL)
  exact pos_of_mul_pos_right (hv.trans_lt hw) (add_pos hm (mul_pos hq (add_pos hm h0))).le

/-! ## Lowering power at fixed s and L₂

We compare R_s δ₁ / m. First freeze K = L₁ at its high-power value.
Then recompute K at the lower power, which can only improve the margin.
The bounds are uniform over every s in the test domain.
-/

private theorem log_small (hm : 30 ≤ m) : Real.log (1+m) ≤ m/6 := by
  have hm0 : 0 < m := by linarith
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  have h := Real.quadratic_le_exp_of_nonneg (show 0 ≤ m/12 by positivity)
  have hb : 1 + m/6 ≤ Real.exp (m/12) := by
    nlinarith only [h, mul_nonneg hm0.le (show 0 ≤ m-24 by linarith)]
  rw [show m/6 = m/12 + m/12 by ring, Real.exp_add]
  refine le_trans ?_ (mul_self_le_mul_self (by positivity) hb)
  nlinarith only [mul_nonneg hm0.le (show 0 ≤ m-24 by linarith)]

private theorem log_large {t : ℝ} (ht : 1/2 ≤ t) :
    Real.log (1+t) ≤ 5*t/6 := by
  have ht0 : 0 < t := by linarith
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  have h := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 5*t/6 by positivity)
  nlinarith only [h, mul_nonneg ht0.le (show 0 ≤ 25*t-12 by linarith)]

private theorem moving_deriv (hm : 0 < m) (hq : 0 < q) (hs : 0 < s) :
    HasDerivAt (fun x => M x (q*(x+s)) / x)
      ((s*m/(m+s) - s*q*Real.log (1 + m/(q*(m+s)))) / m^2) m := by
  have hid := hasDerivAt_id' m
  have hv := (hid.add_const s).const_mul q
  have hl := ((hid.div hv (by dsimp; positivity)).const_add 1).log
    (by dsimp; positivity)
  convert ((((hid.add hv).mul hl).sub hid).div hid hm.ne') using 1
  · rfl
  · dsimp
    field_simp
    ring

private theorem target_deriv (hm : 0 < m) :
    HasDerivAt (fun x => M x 1 / x) ((m - Real.log (1+m))/m^2) m := by
  have hid := hasDerivAt_id' m
  have hl := (hid.const_add 1).log (by dsimp; positivity)
  simp only [M, div_one]
  convert ((((hid.add_const 1).mul hl).sub hid).div hid hm.ne') using 1
  dsimp
  field_simp
  ring

private def frozen (q s K m : ℝ) := M m (q*(m+s))/m - M m ((q+K)*(m+s))/m - M m 1/m

private theorem frozen_deriv {K : ℝ} (hm : 0 < m) (hq : 0 < q)
    (hs : 0 < s) (hK : 0 < q + K) :
    HasDerivAt (frozen q s K)
      ((s*(q+K)*Real.log (1+m/((q+K)*(m+s))) - s*q*Real.log (1+m/(q*(m+s))) -
        m + Real.log (1+m))/m^2) m := by
  convert ((moving_deriv hm hq hs).sub (moving_deriv hm hK hs)).sub
    (target_deriv hm) using 1
  · rfl
  · ring

private theorem frozen_neg {K : ℝ} (hm : 30 ≤ m) (hq : 0 < q) (hs : 0 < s)
    (hK : 0 < q + K) (hbound : (q+K)*(m+s) ≤ 2*m) :
    deriv (frozen q s K) m < 0 := by
  have hm0 : 0 < m := by linarith
  have ht : 1/2 ≤ m/((q+K)*(m+s)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hbound]
  have hlog := mul_le_mul_of_nonneg_left (log_large ht) (mul_pos hs hK).le
  have hlog' : s*(q+K)*(5*(m/((q+K)*(m+s)))/6) ≤ 5*m/6 := by
    field_simp
    linarith only [hm0]
  have h0 := mul_pos (mul_pos hs hq) (Real.log_pos
    (lt_add_of_pos_right 1 (div_pos hm0 (mul_pos hq (add_pos hm0 hs)))))
  rw [(frozen_deriv hm0 hq hs hK).deriv]
  exact div_neg_of_neg_of_pos (by linarith only [hlog, hlog', h0, log_small hm])
    (sq_pos_of_pos hm0)

variable {n : ℝ}

private theorem frozen_down {K : ℝ} (hn : 30 ≤ n) (hnm : n < m)
    (hq : 0 < q) (hs : 0 < s) (hK : 0 < q + K) (hbound : (q+K)*(m+s) ≤ 2*n) :
    frozen q s K m < frozen q s K n := by
  have hn0 : 0 < n := by linarith
  have hf : StrictAntiOn (frozen q s K) (Icc n m) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc n m)
      (fun _ hx => (frozen_deriv (hn0.trans_le hx.1) hq hs hK).continuousAt.continuousWithinAt)
    intro x hx
    obtain ⟨hl, hu⟩ := mem_Icc.mp (interior_subset hx)
    apply frozen_neg (hn.trans hl) hq hs hK
    apply le_trans (mul_le_mul_of_nonneg_left (add_le_add_left hu s) hK.le)
    exact hbound.trans (by linarith only [hl])
  exact hf (left_mem_Icc.mpr hnm.le) (right_mem_Icc.mpr hnm.le) hnm

private theorem coefficient_bound (hm : 0 < m) (hq : 0 < q) (hs : 1 ≤ s)
    (hτ : q*(m+s) < 1) (hL : 0 ≤ L) :
    q + first (ratio m q) L ≤ 1/m := by
  have hx := ratio_gt_one hm hq hs hτ
  have ht : q*(1+m) < 1 := by
    linarith only [hτ, mul_le_mul_of_nonneg_left hs hq.le]
  have he : ratio m q - 1 = (1-q*(1+m))/(m+q*(1+m)) := by
    unfold ratio
    field_simp
    ring
  have h : first (ratio m q) L ≤ ratio m q - 1 := by
    unfold first
    exact mul_le_of_le_one_right (sub_nonneg.mpr hx.le) (sub_le_self 1 hL)
  rw [he] at h
  have hh := h.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr ht.le) hm
    (le_add_of_nonneg_right (mul_pos hq (add_pos zero_lt_one hm)).le))
  apply le_trans (add_le_add_right hh q)
  field_simp
  linarith only [hq]

/-- At fixed q, s, L₂ the normalized numerator R_s δ₁ / m strictly decreases
with interference power in the stated range. In small-gain coordinates,
q n² is the square of the smaller scaled power c = g³ P. -/
theorem cost_power (hn : 30 ≤ n) (hnm : n < m) (hq : 0 < q) (hscale : 1/2 ≤ q*n^2)
    (hs : 1 ≤ s) (hτ : q*(m+s) < 1) (hL : 0 ≤ L) (hL1 : L < 1) :
    numerator m q s L / m < numerator n q s L / n := by
  have hn0 : 0 < n := by linarith
  have hm := hn0.trans hnm
  have hs0 := zero_lt_one.trans_le hs
  have hK := mul_pos (sub_pos.mpr (ratio_gt_one hm hq hs hτ)) (sub_pos.mpr hL1)
  have hz : 0 < q + first (ratio m q) L := add_pos hq hK
  have hb : (q + first (ratio m q) L)*(m+s) ≤ 2*n := by
    apply le_trans (mul_le_mul_of_nonneg_right (coefficient_bound hm hq hs hτ hL)
      (add_pos hm hs0).le)
    rw [one_div, inv_mul_le_iff₀ hm]
    apply (mul_le_mul_iff_right₀ hq).mp
    linarith only [hτ, hscale, mul_le_mul_of_nonneg_left hnm.le (mul_pos hq hn0).le]
  have hx : ratio m q < ratio n q := by
    rw [ratio, ratio, div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [hnm]
  have hK' : first (ratio m q) L < first (ratio n q) L :=
    mul_lt_mul_of_pos_right (sub_lt_sub_right hx 1) (sub_pos.mpr hL1)
  have hlt := mul_lt_mul_of_pos_right (add_lt_add_right hK' q) (add_pos hn0 hs0)
  have hp := mul_pos hz (add_pos hn0 hs0)
  have hi := M_strictAntiOn hn0 hp (hp.trans hlt) hlt
  rw [numerator_eq hm hq hs0, numerator_eq hn0 hq hs0]
  simp only [gain, sub_div]
  exact (frozen_down hn hnm hq hs0 hz hb).trans
    (sub_lt_sub_right (sub_lt_sub_left (div_lt_div_of_pos_right hi hn0) _) _)

/-- In particular a nonnegative first margin becomes positive when power
falls strictly, with both search parameters unchanged. -/
theorem relax_power_strict (hn : 30 ≤ n) (hnm : n < m) (hq : 0 < q)
    (hscale : 1/2 ≤ q*n^2) (hs : 1 ≤ s) (hτ : q*(m+s) < 1) (hL : 0 ≤ L) (hL1 : L < 1)
    (h : 0 ≤ margin m q s 1 (first (ratio m q) L)) :
    0 < margin n q s 1 (first (ratio n q) L) := by
  have hn0 : 0 < n := by linarith
  have hm := hn0.trans hnm
  have hs0 := zero_lt_one.trans_le hs
  have h₁ := div_nonneg ((numerator_nonneg_iff hm hq hs0 L).mpr h) hm.le
  have h₂ := h₁.trans_lt (cost_power hn hnm hq hscale hs hτ hL hL1)
  rw [lt_div_iff₀ hn0, zero_mul] at h₂
  exact pos_of_mul_pos_right h₂
    (add_pos hn0 (mul_pos hq (add_pos hn0 hs0))).le

/-- Physical powers. The small-gain range and the lower bound on scaled
power suffice uniformly over all auxiliary levels allowed by the test. -/
theorem power_down {P P' g : ℝ} (hg : 0 < g) (hg' : g ≤ 1/40) (hP : P' < P)
    (hc : Real.exp (1/2) / 2 ≤ g^3*P') (hs : 1 ≤ s) (hτ : g^2*(g^2*P+s) < 1)
    (hL : 0 ≤ L) (hL1 : L < 1)
    (h : 0 ≤ margin (g^2*P) (g^2) s 1 (first (ratio (g^2*P) (g^2)) L)) :
    0 < margin (g^2*P') (g^2) s 1 (first (ratio (g^2*P') (g^2)) L) := by
  have hmin : 3/4 ≤ g^3*P' := by
    linarith only [hc, Real.add_one_le_exp (1/2)]
  have hn : 30 ≤ g^2*P' := by
    apply (mul_le_mul_iff_right₀ hg).mp
    linarith only [hmin, hg']
  have hscale : 1/2 ≤ g^2*(g^2*P')^2 := by
    rw [show g^2*(g^2*P')^2 = (g^3*P')^2 by ring]
    linarith only [pow_le_pow_left₀ (show (0:ℝ) ≤ 3/4 by norm_num) hmin 2]
  exact relax_power_strict hn (mul_lt_mul_of_pos_left hP (sq_pos_of_pos hg))
    (sq_pos_of_pos hg) hscale hs hτ hL hL1 h

end
end TIN.CostMono
