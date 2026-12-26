import TIN.Cost

/-!
# The logarithmic scales in the two-level expansion

For positive cross-gain magnitudes tending to zero, the small parameter
r = √(g Λ) satisfies r² = g Λ. In particular, the square of g Λ² / r
is g Λ³. This reduces the remainder estimate to the usual comparison
between powers and logarithms at zero.
-/

namespace TIN.Cost

open Filter Real TwoLevels
open scoped Topology
noncomputable section

/-- The logarithm in Appendix C diverges to positive infinity. -/
theorem scale_log_top : Tendsto Λ (𝓝[>] 0) atTop := by
  unfold Λ
  simpa only [one_div, Function.comp_def] using
    (Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)))

/-- Every fixed integer power of Λ is o(1/g). -/
theorem scale_log_power (n : ℕ) :
    Tendsto (fun g => g * Λ g ^ n) (𝓝[>] 0) (𝓝 0) := by
  have hlim := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (n : ℝ)
    (show (-1:ℝ) < 0 by norm_num)).tendsto_div_nhds_zero
  refine hlim.congr' ?_
  filter_upwards [Icc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with g hg
  rw [Real.rpow_natCast, Real.rpow_neg_one, div_inv_eq_mul,
    abs_of_nonpos (Real.log_nonpos hg.1 hg.2), Λ, one_div, Real.log_inv, mul_comm]

/-- All denominators used below are eventually positive. -/
theorem scale_pos_sq :
    ∀ᶠ g : ℝ in 𝓝[>] 0, 0 < g ∧ 0 < Λ g ∧ 0 < r g ∧ r g ^ 2 = g * Λ g := by
  filter_upwards [eventually_mem_nhdsWithin, scale_log_top.eventually (eventually_gt_atTop 0)]
    with g hg hl
  change 0 < g at hg
  exact ⟨hg, hl, Real.sqrt_pos.2 (mul_pos hg hl), Real.sq_sqrt (mul_pos hg hl).le⟩

/-- The scale estimates as right-hand limits, before passing to sequences. -/
theorem scale_right_limits :
    Tendsto r (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun g => g * Λ g ^ 2 / r g) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun g => g / r g ^ 2) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun g => g / r g) (𝓝[>] 0) (𝓝 0) := by
  have hr : Tendsto r (𝓝[>] 0) (𝓝 0) := by
    unfold r
    simpa only [pow_one, Real.sqrt_zero] using (scale_log_power 1).sqrt
  have hsq : Tendsto (fun g => g / r g ^ 2) (𝓝[>] 0) (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp scale_log_top).congr' ?_
    filter_upwards [scale_pos_sq] with g h
    rw [Function.comp_apply, h.2.2.2, ← one_div, div_mul_eq_div_div, div_self h.1.ne']
  refine ⟨hr, ?_, hsq, ?_⟩
  · have ht := (scale_log_power 3).sqrt
    rw [Real.sqrt_zero] at ht
    refine ht.congr' ?_
    filter_upwards [scale_pos_sq] with g ⟨hg, hl, hr', he⟩
    have hpow : g * Λ g ^ 3 = (r g * Λ g) ^ 2 := by rw [mul_pow, he]; ring
    rw [hpow, Real.sqrt_sq (mul_pos hr' hl).le, eq_div_iff hr'.ne']
    rw [show r g * Λ g * r g = r g ^ 2 * Λ g by ring, he]
    ring
  · have ht := hsq.mul hr
    rw [mul_zero] at ht
    refine ht.congr' ?_
    filter_upwards [scale_pos_sq] with g ⟨_, _, hr', _⟩
    field_simp

/-- Sequence form of the scale estimates used in both margin expansions. -/
theorem scale_limits {g : ℕ → ℝ} (hg : Tendsto g atTop (𝓝[>] 0)) :
    Tendsto (fun i => r (g i)) atTop (𝓝 0) ∧
    Tendsto (fun i => g i * Λ (g i) ^ 2 / r (g i)) atTop (𝓝 0) ∧
    Tendsto (fun i => g i / r (g i)^2) atTop (𝓝 0) ∧
    Tendsto (fun i => g i / r (g i)) atTop (𝓝 0) ∧
    (∀ᶠ i in atTop, 0 < g i ∧ 0 < r (g i) ∧ r (g i)^2 = g i * Λ (g i)) := by
  obtain ⟨hr, he, hsq, hdiv⟩ := scale_right_limits
  refine ⟨hr.comp hg, he.comp hg, hsq.comp hg, hdiv.comp hg, ?_⟩
  filter_upwards [hg.eventually scale_pos_sq] with i hi
  exact ⟨hi.1, hi.2.2⟩

/-- The definition of h in terms of r is exactly the scale in Appendix C. -/
theorem scale_h_eq {g : ℝ} (hg : 0 < g) :
    h g = g ^ ((3:ℝ)/2) * Real.sqrt (Λ g) := by
  rw [h, r, Real.sqrt_mul hg.le, show (3:ℝ)/2 = 1 + 1/2 by norm_num,
    Real.rpow_add hg, Real.rpow_one, ← Real.sqrt_eq_rpow, mul_assoc]

/-- The quadratic logarithmic remainder vanishes on division by h. -/
theorem scale_remainder :
    Tendsto (fun g => g ^ 2 * Λ g ^ 2 / h g) (𝓝[>] 0) (𝓝 0) := by
  refine scale_right_limits.2.1.congr' ?_
  filter_upwards [scale_pos_sq] with g ⟨hg, _, hr, _⟩
  unfold h
  field_simp

end

end TIN.Cost
