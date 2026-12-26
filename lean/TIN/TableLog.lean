import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rational certificates for the logarithms in the gain table

For x ≥ 2^k, the range-reduced argument r lies in [0,1). The truncated
series is a lower bound, and the upper bound includes a geometric tail.
For rational x both tests therefore use only exact rational arithmetic.
-/

namespace TIN.TableLog
noncomputable section

def poly (r : ℝ) := r + r^3/3 + r^5/5 + r^7/7 + r^9/9 + r^11/11 + r^13/13

def lower (k : ℕ) (x : ℝ) :=
  let r := (x - 2^k) / (x + 2^k)
  (k : ℝ) * 0.6931471803 + 2 * poly r

def upper (k : ℕ) (x : ℝ) :=
  let r := (x - 2^k) / (x + 2^k)
  (k : ℝ) * 0.6931471808 + 2 * (poly r + r^15/(1-r^2))

private theorem bounds {x : ℝ} (k : ℕ) (hk : (2:ℝ)^k ≤ x) :
    lower k x ≤ Real.log x ∧ Real.log x ≤ upper k x := by
  have hp : (0:ℝ) < 2^k := by positivity
  have hx := hp.trans_le hk
  let r := (x - 2^k) / (x + 2^k)
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hk) (add_pos hx hp).le
  have hr1 : r < 1 := (div_lt_one (add_pos hx hp)).mpr (by linarith only [hp])
  have he : (1+r)/(1-r) = x/2^k := by
    rw [div_eq_div_iff (sub_pos.mpr hr1).ne' hp.ne']
    unfold r
    field_simp
    ring
  have lo := Real.sum_range_le_log_div hr hr1 7
  have hi := Real.log_div_le_sum_range_add hr hr1 7
  rw [he, Real.log_div hx.ne' hp.ne', Real.log_pow] at lo hi
  norm_num [Finset.sum_range_succ] at lo hi
  change poly r ≤ 1/2 * (Real.log x - k * Real.log 2) at lo
  change 1/2 * (Real.log x - k * Real.log 2) ≤ poly r + r^15/(1-r^2) at hi
  change (k:ℝ) * 0.6931471803 + 2 * poly r ≤ Real.log x ∧
    Real.log x ≤ (k:ℝ) * 0.6931471808 + 2 * (poly r + r^15/(1-r^2))
  constructor
  · linarith only [lo, mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) k)]
  · linarith only [hi, mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) k)]

theorem log_lower {x l : ℝ} (k : ℕ) (hk : (2:ℝ)^k ≤ x) (h : l ≤ lower k x) :
    l ≤ Real.log x := h.trans (bounds k hk).1

theorem log_upper {x u : ℝ} (k : ℕ) (hk : (2:ℝ)^k ≤ x) (h : upper k x ≤ u) :
    Real.log x ≤ u := (bounds k hk).2.trans h

end
end TIN.TableLog
