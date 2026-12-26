import TIN.Coordinates
import TIN.TableLog
import Mathlib.Algebra.Order.Round

/-!
# The asymmetric slack example in the paper, lines 673–681

For powers 3 and 1 and cross-gain magnitudes 1/2, keep the first normalized
weight equal to 1 and vary the second weight. All logarithm bounds use
rational arithmetic and the remainder estimates of TableLog.
-/

namespace TIN.AsymmetricSlack
noncomputable section
open Weights Coordinates

/-- Compute the four parameters from the physical powers and squared gains. -/
theorem parameters :
    let q := ((1:ℝ)/2)^2
    signalFraction 3 q 1 = 12/17 ∧ signalFraction 1 q 3 = 4/11 ∧
    gainRatio q q 3 1 = 17/28 ∧ gainRatio q q 1 3 = 11/20 := by
  norm_num [signalFraction, gainRatio, TimeDivision.noisePower]

/-- Right side minus left side of the first normalized comparison, with r₁ = 1. -/
def rx₁ (r₂ : ℝ) : ℝ :=
  phi (12/17) - (phi ((11/20) * (12/17) / r₂) + 1 * phi ((17/28) * (12/17)))

/-- Right side minus left side of the second normalized comparison, with r₁ = 1. -/
def rx₂ (r₂ : ℝ) : ℝ :=
  phi (4/11) - (phi ((17/28) * (4/11) / 1) + r₂ * phi ((11/20) * (4/11)))

private def lo (k : ℕ) (x : ℝ) := TableLog.lower k (1 - x)⁻¹ / x - 1
private def hi (k : ℕ) (x : ℝ) := TableLog.upper k (1 - x)⁻¹ / x - 1

private theorem enclose {x : ℝ} (k : ℕ) (hx : 0 < x) (hk : (2:ℝ)^k ≤ (1 - x)⁻¹) :
    lo k x ≤ phi x ∧ phi x ≤ hi k x := by
  have hl := TableLog.log_lower k hk le_rfl
  have hu := TableLog.log_upper k hk le_rfl
  rw [Real.log_inv] at hl hu
  rw [phi, ite_eq_right hx.ne']
  exact ⟨sub_le_sub (div_le_div_of_nonneg_right hl hx.le) le_rfl,
    sub_le_sub (div_le_div_of_nonneg_right hu hx.le) le_rfl⟩

private theorem check {p u w r a b : ℝ} (k : ℕ)
    (hp : 0 < p) (hu : 0 < u) (hw : 0 < w) (hr : 0 ≤ r)
    (hk : (2:ℝ)^k ≤ (1-p)⁻¹) (hu' : (2:ℝ)^0 ≤ (1-u)⁻¹) (hw' : (2:ℝ)^0 ≤ (1-w)⁻¹)
    (ha : a < lo k p - (hi 0 u + r * hi 0 w))
    (hb : hi k p - (lo 0 u + r * lo 0 w) < b) :
    a < phi p - (phi u + r * phi w) ∧ phi p - (phi u + r * phi w) < b := by
  have h₁ := enclose k hp hk
  have h₂ := enclose 0 hu hu'
  have h₃ := enclose 0 hw hw'
  exact ⟨ha.trans_le (sub_le_sub h₁.1 (add_le_add h₂.2 (mul_le_mul_of_nonneg_left h₃.2 hr))),
    lt_of_le_of_lt (sub_le_sub h₁.2 (add_le_add h₂.1 (mul_le_mul_of_nonneg_left h₃.1 hr))) hb⟩

set_option maxHeartbeats 2600000 in
/-- Strict rational bounds on the four unrounded slacks, in table order. -/
theorem bounds :
    (0.16216498 < rx₁ 1 ∧ rx₁ 1 < 0.16216503) ∧
    (-0.00266964 < rx₂ 1 ∧ rx₂ 1 < -0.00266960) ∧
    (0.13034353 < rx₁ (12/13) ∧ rx₁ (12/13) < 0.13034359) ∧
    (0.00623173 < rx₂ (12/13) ∧ rx₂ (12/13) < 0.00623177) := by
  unfold rx₁ rx₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply check 1 <;> norm_num [lo, hi, TableLog.lower, TableLog.upper, TableLog.poly]
  · apply check 0 <;> norm_num [lo, hi, TableLog.lower, TableLog.upper, TableLog.poly]
  · apply check 1 <;> norm_num [lo, hi, TableLog.lower, TableLog.upper, TableLog.poly]
  · apply check 0 <;> norm_num [lo, hi, TableLog.lower, TableLog.upper, TableLog.poly]

/-- The exact nearest integers in millionths. Both rounding ties are excluded. -/
theorem roundings :
    round (1000000 * rx₁ 1) = 162165 ∧ round (1000000 * rx₂ 1) = -2670 ∧
    round (1000000 * rx₁ (12/13)) = 130344 ∧
    round (1000000 * rx₂ (12/13)) = 6232 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := bounds
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [round_eq_iff, Set.mem_Ico] <;>
    norm_num <;> constructor <;> linarith

/-- The reduction in r₂ leaves the first slack positive and repairs the second. -/
theorem signs :
    0 < rx₁ (12/13) ∧ rx₁ (12/13) < rx₁ 1 ∧ rx₂ 1 < 0 ∧ 0 < rx₂ (12/13) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := bounds
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- The equal weights fail, while the modified weights satisfy both normalized
inequalities and both open lower constraints on the weights. -/
theorem weights :
    ¬ normalized (12/17) (4/11) (17/28) (11/20) 1 1 ∧
    normalized (12/17) (4/11) (17/28) (11/20) 1 (12/13) := by
  obtain ⟨ha, _, hb, hc⟩ := signs
  exact ⟨fun h => hb.not_ge (sub_nonneg.mpr h.2.2.2.2.2),
    by norm_num, le_rfl, by norm_num, by norm_num,
    (sub_pos.mp ha).le, (sub_pos.mp hc).le⟩

theorem channel_test : Test ((1/2)^2) ((1/2)^2) 3 1 := by
  obtain ⟨hp₁, hp₂, hz₁, hz₂⟩ := parameters
  refine ⟨by norm_num, by norm_num, 1, 12/13, ?_⟩
  rw [hp₁, hp₂, hz₁, hz₂]
  exact weights.2

end
end TIN.AsymmetricSlack
