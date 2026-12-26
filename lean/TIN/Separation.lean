import TIN.Tangent
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The two path examples exclude all choices of the two levels

The estimates in the separation appendix are strict inequalities on real
logarithms. We bound each logarithm near a rational reference point built
from 2, 3 and 5. The four-term Taylor remainder and the reference bounds
are theorems of mathlib. No numerical oracle or sampling in s is needed.
-/

namespace TIN.Separation

noncomputable section

open TIN.Tangent TIN.Transition TIN.TwoLevels

private theorem log_bounds (x b : ℝ) (hx : 0 < x) (hb : 0 < b)
    (h : |1 - x / b| < 1) :
    let y := 1 - x / b
    let p := y + y ^ 2 / 2 + y ^ 3 / 3 + y ^ 4 / 4
    let e := |y| ^ 5 / (1 - |y|)
    (-e) ≤ p + (Real.log x - Real.log b) ∧ p + (Real.log x - Real.log b) ≤ e := by
  have ht := Real.abs_log_sub_add_sum_range_le h 4
  rw [sub_sub_cancel, Real.log_div hx.ne' hb.ne'] at ht
  norm_num [Finset.sum_range_succ] at ht
  exact abs_le.mp ht

private theorem one_upper :
    Real.log (233790969 / 133790969) < 5581489 / 10000000 := by
  have h := (log_bounds (233790969 / 133790969) (3^2/5)
    (by norm_num) (by norm_num) (by norm_num)).2
  rw [Real.log_div (show (3:ℝ)^2 ≠ 0 by norm_num) (by norm_num), Real.log_pow] at h
  norm_num at h
  linarith [Real.log_three_lt_d9, Real.log_five_gt_d9]

private theorem one_lower :
    2911084 / 10000000 < Real.log (133790969 / 100000000) := by
  have h := (log_bounds (133790969 / 100000000) (4/3)
    (by norm_num) (by norm_num) (by norm_num)).1
  rw [Real.log_div (show (4:ℝ) ≠ 0 by norm_num) (by norm_num), Real.log_four_eq] at h
  norm_num at h
  linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]

/-- At the first marked point the tangent is taken at s=1. -/
theorem one_bounds :
    let q := ((5813:ℝ)/10000)^2
    let m := q * 1
    let t := q * (1+m)
    1 < inflection m t ∧ Gamma' m t 1 < -9/1000 ∧
    Gamma m t 1 + (1-1)*Gamma' m t 1 < -1/10000 := by
  norm_num [inflection, Gamma, Gamma', a, M, M']
  constructor <;> linarith only [one_upper, one_lower]

private theorem ten_upper :
    Real.log (129600041 / 29600041) < 1476678 / 1000000 := by
  have h := (log_bounds (129600041 / 29600041) (3^2/2)
    (by norm_num) (by norm_num) (by norm_num)).2
  rw [Real.log_div (show (3:ℝ)^2 ≠ 0 by norm_num) (by norm_num), Real.log_pow] at h
  norm_num at h
  linarith [Real.log_three_lt_d9, Real.log_two_gt_d9]

private theorem ten_lower_a :
    794521 / 1000000 < Real.log (655162017201681 / 296000410000000) := by
  have h := (log_bounds (655162017201681 / 296000410000000) (3^2/4)
    (by norm_num) (by norm_num) (by norm_num)).1
  rw [Real.log_div (show (3:ℝ)^2 ≠ 0 by norm_num) (by norm_num),
    Real.log_pow, Real.log_four_eq] at h
  norm_num at h
  linarith [Real.log_three_gt_d9, Real.log_two_lt_d9]

private theorem ten_lower_one :
    900162 / 1000000 < Real.log (24600041 / 10000000) := by
  have h := (log_bounds (24600041 / 10000000) (5/2)
    (by norm_num) (by norm_num) (by norm_num)).1
  rw [Real.log_div (show (5:ℝ) ≠ 0 by norm_num) (by norm_num)] at h
  norm_num at h
  linarith [Real.log_five_gt_d9, Real.log_two_lt_d9]

private theorem ten_lower_s :
    679725 / 1000000 < Real.log (29600041 / 15000000) := by
  have h := (log_bounds (29600041 / 15000000) 2
    (by norm_num) (by norm_num) (by norm_num)).1
  norm_num at h
  linarith [Real.log_two_gt_d9]

/-- At the second marked point the tangent is taken at s=3/2. -/
theorem ten_bounds :
    let q := ((3821:ℝ)/10000)^2
    let m := q * 10
    let t := q * (1+m)
    3/2 < inflection m t ∧ Gamma' m t (3/2) < -30/1000 ∧
    Gamma m t (3/2) + (1-3/2)*Gamma' m t (3/2) < -8/1000 := by
  norm_num [inflection, Gamma, Gamma', a, M, M']
  constructor <;> linarith only [ten_upper, ten_lower_a, ten_lower_one, ten_lower_s]

/-- In the physical coordinates q=g² and m=qP, a negative-slope tangent
whose value at one is negative excludes all second levels and coefficients. -/
private theorem exclude {m q x : ℝ} (hm : 0 < m) (hq : 0 < q) (ht : q * (1+m) < 1)
    (hx : 1 ≤ x) (hbefore : x < inflection m (q * (1+m)))
    (hd : Gamma' m (q * (1+m)) x < 0)
    (hl : Gamma m (q * (1+m)) x + (1-x) * Gamma' m (q * (1+m)) x < 0) :
    ¬ ∃ s L₂, 1 ≤ s ∧ admissible m q s L₂ := by
  have hB : 0 < 1+m := by positivity
  have h := tangent_no_admissible hm (mul_pos hq hB) ht hx hbefore hd hl
  rwa [mul_div_cancel_right₀ q hB.ne'] at h

/-- No two-level parameters work for P=1 and g=0.5813. -/
theorem one_no_admissible :
    let q := ((5813:ℝ)/10000)^2
    ¬ ∃ s L₂, 1 ≤ s ∧ admissible (q * 1) q s L₂ := by
  obtain ⟨hbefore, hd, hl⟩ := one_bounds
  apply exclude (x := 1) (by norm_num) (by norm_num) (by norm_num)
    le_rfl hbefore (hd.trans (by norm_num)) (hl.trans (by norm_num))

/-- No two-level parameters work for P=10 and g=0.3821. -/
theorem ten_no_admissible :
    let q := ((3821:ℝ)/10000)^2
    ¬ ∃ s L₂, 1 ≤ s ∧ admissible (q * 10) q s L₂ := by
  obtain ⟨hbefore, hd, hl⟩ := ten_bounds
  apply exclude (x := 3/2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hbefore (hd.trans (by norm_num)) (hl.trans (by norm_num))

end

end TIN.Separation
