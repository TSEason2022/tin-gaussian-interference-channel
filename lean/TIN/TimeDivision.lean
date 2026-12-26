import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Time division and the quarter disk

We compare the real-valued rate formulas in nats per use. The two inputs to
`noisePower` describe the interfering transmitter, so that for example
`B₁ = noisePower q₂ P₂`. The `q`'s are squared outgoing gains, with either
sign allowed for each underlying gain. The results concern these formulas
and power allocations. Gaussian coding and the capacity converse are separate.
-/

namespace TIN.TimeDivision

noncomputable section

/-- Disturbance variance at the opposite receiver. -/
def noisePower (q P : ℝ) : ℝ := 1 + q * P

/-- Full-power Gaussian TIN sum rate. -/
def tinRate (q₁ q₂ P₁ P₂ : ℝ) : ℝ :=
  Real.log ((P₁ + noisePower q₂ P₂) / noisePower q₂ P₂) / 2 +
  Real.log ((P₂ + noisePower q₁ P₁) / noisePower q₁ P₁) / 2

/-- Time-division sum rate at common active power `P₁ + P₂`. -/
def tdRate (P₁ P₂ : ℝ) : ℝ := Real.log (1 + P₁ + P₂) / 2

variable {q₁ q₂ P₁ P₂ u₁ u₂ : ℝ}

/-- The two fractions add to one, respect the average powers exactly and
give the displayed time-division rate under single-user Gaussian rates. -/
theorem td_allocation (h₁ : 0 < P₁) (h₂ : 0 < P₂) :
    let S := P₁ + P₂
    let a := P₁ / S
    let b := P₂ / S
    0 < a ∧ 0 < b ∧ a + b = 1 ∧ a * S = P₁ ∧ b * S = P₂ ∧
      a * (Real.log (1 + S) / 2) + b * (Real.log (1 + S) / 2) = tdRate P₁ P₂ := by
  have hS := add_pos h₁ h₂
  have hab : P₁ / (P₁ + P₂) + P₂ / (P₁ + P₂) = 1 := by
    rw [← add_div, div_self hS.ne']
  refine ⟨div_pos h₁ hS, div_pos h₂ hS, hab, div_mul_cancel₀ _ hS.ne',
    div_mul_cancel₀ _ hS.ne', ?_⟩
  dsimp [tdRate]
  rw [← add_mul, hab, one_mul, add_assoc]

/-- The cleared polynomial form of (34) holds for all real arguments. -/
theorem td_polynomial (q₁ q₂ P₁ P₂ : ℝ) :
    let B₁ := noisePower q₂ P₂
    let B₂ := noisePower q₁ P₁
    (P₁ + B₁) * (P₂ + B₂) =
      (1 + P₁ + P₂) * (B₁ * B₂) + (1 - (q₁ * B₁ + q₂ * B₂)) * (P₁ * P₂) := by
  dsimp [noisePower]
  ring

/-- Equation (34), including zero cross gains and zero powers. -/
theorem exp_two_tin_rate (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂)
    (h₁ : 0 ≤ P₁) (h₂ : 0 ≤ P₂) :
    let B₁ := noisePower q₂ P₂
    let B₂ := noisePower q₁ P₁
    Real.exp (2 * tinRate q₁ q₂ P₁ P₂) =
      1 + P₁ + P₂ + (1 - (q₁ * B₁ + q₂ * B₂)) * (P₁ * P₂ / (B₁ * B₂)) := by
  have hB₁ : 0 < noisePower q₂ P₂ := by unfold noisePower; positivity
  have hB₂ : 0 < noisePower q₁ P₁ := by unfold noisePower; positivity
  dsimp [tinRate]
  rw [mul_add, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.exp_add,
    Real.exp_log (by positivity), Real.exp_log (by positivity),
    div_mul_div_comm, td_polynomial q₁ q₂ P₁ P₂]
  rw [add_div, mul_div_cancel_right₀ _ (mul_pos hB₁ hB₂).ne', mul_div_assoc]

/-- For positive powers, time division strictly beats TIN exactly when
`t₁ + t₂ > 1`, with `tᵢ = qᵢ Bᵢ`. -/
theorem strict_td_gain_iff (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂)
    (h₁ : 0 < P₁) (h₂ : 0 < P₂) :
    tinRate q₁ q₂ P₁ P₂ < tdRate P₁ P₂ ↔
      1 < q₁ * noisePower q₂ P₂ + q₂ * noisePower q₁ P₁ := by
  have hk : 0 < P₁ * P₂ / (noisePower q₂ P₂ * noisePower q₁ P₁) := by
    unfold noisePower
    positivity
  rw [← mul_lt_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2), ← Real.exp_lt_exp,
    exp_two_tin_rate hq₁ hq₂ h₁.le h₂.le, tdRate,
    mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.exp_log (by positivity),
    add_lt_iff_neg_left, ← sub_neg (a := 1), ← mul_lt_mul_iff_left₀ hk (b := 1 - _), zero_mul]

/-- On either coordinate axis the criterion depends only on the nonzero gain. -/
theorem axis_strict_td_gain_iff (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂)
    (h₁ : 0 < P₁) (h₂ : 0 < P₂) (axis : q₁ = 0 ∨ q₂ = 0) :
    tinRate q₁ q₂ P₁ P₂ < tdRate P₁ P₂ ↔ 1 < q₁ + q₂ := by
  rw [strict_td_gain_iff hq₁ hq₂ h₁ h₂]
  rcases axis with h | h <;> simp [h, noisePower]

/-- Actual reduced parameters, positive powers and nonnegative squared gains.
The square roots represent the absolute values of the cross gains. -/
structure Compatible (u₁ u₂ q₁ q₂ P₁ P₂ : ℝ) : Prop where
  hq₁ : 0 ≤ q₁
  hq₂ : 0 ≤ q₂
  hP₁ : 0 < P₁
  hP₂ : 0 < P₂
  red₁ : Real.sqrt q₁ * noisePower q₂ P₂ = u₁
  red₂ : Real.sqrt q₂ * noisePower q₁ P₁ = u₂

/-- Inverse parameterization with independently prescribed disturbance powers. -/
theorem inverse_channel {B₁ B₂ : ℝ} (hu₁ : 0 < u₁) (hu₂ : 0 < u₂)
    (h₁ : 1 < B₁) (h₂ : 1 < B₂) :
    let q₁ := u₁ ^ 2 / B₁ ^ 2
    let q₂ := u₂ ^ 2 / B₂ ^ 2
    let P₁ := (B₂ - 1) / q₁
    let P₂ := (B₁ - 1) / q₂
    Compatible u₁ u₂ q₁ q₂ P₁ P₂ ∧
      noisePower q₂ P₂ = B₁ ∧ noisePower q₁ P₁ = B₂ := by
  have hB₁ := zero_lt_one.trans h₁
  have hB₂ := zero_lt_one.trans h₂
  have hq₁ : 0 < u₁ ^ 2 / B₁ ^ 2 := by positivity
  have hq₂ : 0 < u₂ ^ 2 / B₂ ^ 2 := by positivity
  have e₁ : noisePower (u₂ ^ 2 / B₂ ^ 2) ((B₁ - 1) / (u₂ ^ 2 / B₂ ^ 2)) = B₁ := by
    rw [noisePower, mul_div_cancel₀ _ hq₂.ne', add_sub_cancel]
  have e₂ : noisePower (u₁ ^ 2 / B₁ ^ 2) ((B₂ - 1) / (u₁ ^ 2 / B₁ ^ 2)) = B₂ := by
    rw [noisePower, mul_div_cancel₀ _ hq₁.ne', add_sub_cancel]
  refine ⟨⟨hq₁.le, hq₂.le, div_pos (sub_pos.mpr h₂) hq₁, div_pos (sub_pos.mpr h₁) hq₂,
    ?_, ?_⟩, e₁, e₂⟩
  · rw [e₁, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hu₁.le, Real.sqrt_sq hB₁.le,
      div_mul_cancel₀ _ hB₁.ne']
  · rw [e₂, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hu₂.le, Real.sqrt_sq hB₂.le,
      div_mul_cancel₀ _ hB₂.ne']

/-- At every positive point outside the closed quarter disk, choose equal
disturbance powers equal to the radius. This gives an explicit strict gain. -/
theorem outside_disk_witness (hu₁ : 0 < u₁) (hu₂ : 0 < u₂)
    (hout : 1 < u₁ ^ 2 + u₂ ^ 2) :
    let B := Real.sqrt (u₁ ^ 2 + u₂ ^ 2)
    let q₁ := u₁ ^ 2 / B ^ 2
    let q₂ := u₂ ^ 2 / B ^ 2
    let P₁ := (B - 1) / q₁
    let P₂ := (B - 1) / q₂
    Compatible u₁ u₂ q₁ q₂ P₁ P₂ ∧ tinRate q₁ q₂ P₁ P₂ < tdRate P₁ P₂ := by
  let B := Real.sqrt (u₁ ^ 2 + u₂ ^ 2)
  have hB : 1 < B := by simpa [B] using Real.sqrt_lt_sqrt zero_le_one hout
  have eB : B ^ 2 = u₁ ^ 2 + u₂ ^ 2 := Real.sq_sqrt (by positivity)
  obtain ⟨hc, e₁, e₂⟩ := inverse_channel hu₁ hu₂ hB hB
  refine ⟨hc, (strict_td_gain_iff hc.hq₁ hc.hq₂ hc.hP₁ hc.hP₂).mpr ?_⟩
  rw [e₁, e₂, ← add_mul, ← add_div, ← eB, div_self (sq_pos_of_pos (zero_lt_one.trans hB)).ne',
    one_mul]
  exact hB

/-- For any channel, each `tᵢ` is at most the square of its reduced parameter. -/
private theorem t_le_reduced_sq {q B : ℝ} (hq : 0 ≤ q) (hB : 1 ≤ B) :
    q * B ≤ (Real.sqrt q * B) ^ 2 := by
  rw [mul_pow, Real.sq_sqrt hq, sq, ← mul_assoc]
  exact le_mul_of_one_le_right (mul_nonneg hq (zero_le_one.trans hB)) hB

/-- A nonnegative reduced pair admits a compatible channel with a strictly
larger time-division rate if and only if it lies outside the closed quarter
disk. This includes both axes. The comparison is only between these rates. -/
theorem exists_strict_td_gain_iff (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) :
    (∃ q₁ q₂ P₁ P₂ : ℝ, Compatible u₁ u₂ q₁ q₂ P₁ P₂ ∧
      tinRate q₁ q₂ P₁ P₂ < tdRate P₁ P₂) ↔ 1 < u₁ ^ 2 + u₂ ^ 2 := by
  constructor
  · rintro ⟨q₁, q₂, P₁, P₂, hc, hg⟩
    have ht := (strict_td_gain_iff hc.hq₁ hc.hq₂ hc.hP₁ hc.hP₂).mp hg
    have hB₁ : 1 ≤ noisePower q₂ P₂ := le_add_of_nonneg_right (mul_nonneg hc.hq₂ hc.hP₂.le)
    have hB₂ : 1 ≤ noisePower q₁ P₁ := le_add_of_nonneg_right (mul_nonneg hc.hq₁ hc.hP₁.le)
    rw [← hc.red₁, ← hc.red₂]
    exact ht.trans_le (add_le_add (t_le_reduced_sq hc.hq₁ hB₁) (t_le_reduced_sq hc.hq₂ hB₂))
  · intro hout
    by_cases axis : u₁ = 0 ∨ u₂ = 0
    · have hz : u₁ ^ 2 = 0 ∨ u₂ ^ 2 = 0 := by
        rcases axis with h | h <;> simp [h]
      refine ⟨u₁ ^ 2, u₂ ^ 2, 1, 1, ⟨sq_nonneg _, sq_nonneg _, one_pos, one_pos, ?_, ?_⟩,
        (axis_strict_td_gain_iff (sq_nonneg _) (sq_nonneg _) one_pos one_pos hz).mpr hout⟩
      · rw [Real.sqrt_sq hu₁]
        rcases axis with h | h <;> simp [noisePower, h]
      · rw [Real.sqrt_sq hu₂]
        rcases axis with h | h <;> simp [noisePower, h]
    · have hp₁ := lt_of_le_of_ne hu₁ (Ne.symm (fun h => axis (Or.inl h)))
      have hp₂ := lt_of_le_of_ne hu₂ (Ne.symm (fun h => axis (Or.inr h)))
      exact ⟨_, _, _, _, outside_disk_witness hp₁ hp₂ hout⟩

end
end TIN.TimeDivision
