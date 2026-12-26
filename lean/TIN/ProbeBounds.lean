import TIN.Crossover

/-!
# Quantitative margins at the two transition probes

Reduce the logarithm of 1 + m at 2 and that of 1 + m/t at 4.
Three terms of the odd-power expansion, an explicit remainder and
certified bounds for log 2 suffice for the four strict inequalities.
-/

namespace TIN.ProbeBounds
noncomputable section

open Transition TwoLevels

private theorem log_bound {z k : ℝ} (hk : 0 < k) (hz : k < z) :
    let r := (z-k)/(z+k)
    |1/2 * (Real.log z - Real.log k) - (r + r^3/3 + r^5/5)| ≤ r^7/(1-r^2) := by
  let r := (z-k)/(z+k)
  have hz0 := hk.trans hz
  have hr : 0 < r := div_pos (sub_pos.mpr hz) (by positivity)
  have hr' : r < 1 := (div_lt_one (by positivity : 0 < z+k)).mpr (by linarith)
  have he : (1+r)/(1-r) = z/k := by
    rw [div_eq_div_iff (sub_pos.mpr hr').ne' hk.ne']
    unfold r
    field_simp
    ring
  have h := Real.sum_range_sub_log_div_le (show |r| < 1 by rwa [abs_of_pos hr]) 3
  rw [abs_of_pos hr, he, Real.log_div hz0.ne' hk.ne'] at h
  norm_num [Finset.sum_range_succ] at h
  exact h

set_option maxHeartbeats 800000 in
theorem lower_probe :
    Psi 1.14394 0.374133 < -(1/10^8) ∧ N 1.14394 0.374133 < -(1/10^8) := by
  have h₁ := abs_le.mp (log_bound (show (0:ℝ) < 2 by norm_num)
    (show (2:ℝ) < 1+1.14394 by norm_num))
  have h₂ := abs_le.mp (log_bound (show (0:ℝ) < 4 by norm_num)
    (show (4:ℝ) < 1+1.14394/0.374133 by norm_num))
  rw [Real.log_four_eq] at h₂
  norm_num [Psi, M, N] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, Real.log_two_gt_d9, Real.log_two_lt_d9]

set_option maxHeartbeats 800000 in
theorem upper_probe :
    1/10^7 < Psi 1.14395 0.374132 ∧ 1/10^7 < N 1.14395 0.374132 := by
  have h₁ := abs_le.mp (log_bound (show (0:ℝ) < 2 by norm_num)
    (show (2:ℝ) < 1+1.14395 by norm_num))
  have h₂ := abs_le.mp (log_bound (show (0:ℝ) < 4 by norm_num)
    (show (4:ℝ) < 1+1.14395/0.374132 by norm_num))
  rw [Real.log_four_eq] at h₂
  norm_num [Psi, M, N] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, Real.log_two_gt_d9, Real.log_two_lt_d9]

end
end TIN.ProbeBounds
