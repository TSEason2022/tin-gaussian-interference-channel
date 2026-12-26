import TIN.TimeDivision
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Testing the supporting plane on a coordinate axis

The squared gains are indexed by transmitter. We take user 1 to be the
user switched off on the test axis. The hypothesis `Supports` is precisely
the affine upper bound in (35). The rate is doubled and measured in nats.
-/

namespace TIN.Support

noncomputable section

/-- Disturbance power at the receiver opposite the transmitter with gain
squared `q` and power `P`. Thus `B₂ = B q₁ P₁`. -/
def B (q P : ℝ) : ℝ := 1 + q * P

/-- Twice the full-power Gaussian TIN sum rate. -/
def twiceRate (q₁ q₂ P₁ P₂ : ℝ) : ℝ :=
  Real.log ((P₁ + B q₂ P₂) / B q₂ P₂) + Real.log ((P₂ + B q₁ P₁) / B q₁ P₁)

/-- The first slope in (35). Interchange both users to obtain the second. -/
def slope (q₁ q₂ P₁ P₂ : ℝ) : ℝ :=
  1 / (P₁ + B q₂ P₂) - q₁ * P₂ / (B q₁ P₁ * (P₂ + B q₁ P₁))

/-- The supporting plane condition on the whole nonnegative quadrant. -/
def Supports (q₁ q₂ P₁ P₂ : ℝ) : Prop :=
  ∀ Q₁ Q₂ : ℝ, 0 ≤ Q₁ → 0 ≤ Q₂ →
    twiceRate q₁ q₂ Q₁ Q₂ ≤ twiceRate q₁ q₂ P₁ P₂ +
      slope q₁ q₂ P₁ P₂ * (Q₁ - P₁) + slope q₂ q₁ P₂ P₁ * (Q₂ - P₂)

variable {q₁ q₂ P₁ P₂ : ℝ}

/-- The strict bound on a single slope follows from `t₁ < 1`. -/
theorem slope_bounds (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (h₁ : 0 < P₁) (h₂ : 0 < P₂) (ht : q₁ * B q₂ P₂ < 1) :
    0 < slope q₁ q₂ P₁ P₂ ∧ slope q₁ q₂ P₁ P₂ < 1 := by
  have hB₁ : 1 < B q₂ P₂ := by unfold B; exact lt_add_of_pos_right _ (by positivity)
  have hB₂ : 0 < B q₁ P₁ := by unfold B; positivity
  have hS₁ : 1 < P₁ + B q₂ P₂ := by linarith
  have hS₁' : 0 < P₁ + B q₂ P₂ := zero_lt_one.trans hS₁
  have ht' : q₁ * (P₁ + B q₂ P₂) < B q₁ P₁ := by
    rw [mul_add, show B q₁ P₁ = 1 + q₁ * P₁ from rfl]
    linarith
  unfold slope
  constructor
  · rw [sub_pos, div_lt_div_iff₀ (by positivity) hS₁', one_mul, mul_right_comm]
    exact (mul_lt_mul_of_pos_right ht' h₂).trans
      (mul_lt_mul_of_pos_left (lt_add_of_pos_right _ hB₂) hB₂)
  · exact (sub_lt_self _ (by positivity)).trans ((div_lt_iff₀ hS₁').mpr (by simpa))

/-- Swapping both users leaves the sum rate unchanged. -/
theorem twiceRate_swap (q₁ q₂ P₁ P₂ : ℝ) :
    twiceRate q₁ q₂ P₁ P₂ = twiceRate q₂ q₁ P₂ P₁ := by
  unfold twiceRate
  exact add_comm _ _

/-- Conversion between doubled and ordinary TIN rates. -/
theorem twiceRate_eq (q₁ q₂ P₁ P₂ : ℝ) :
    twiceRate q₁ q₂ P₁ P₂ = 2 * TimeDivision.tinRate q₁ q₂ P₁ P₂ := by
  unfold twiceRate B TimeDivision.tinRate TimeDivision.noisePower
  ring

/-- On the second axis, twice the rate is the single-user logarithm.
For physical channels the disturbance power is positive. The identity
also holds for Lean's totalized logarithm when that power is zero. -/
theorem rate_on_axis (q₁ q₂ Q : ℝ) :
    twiceRate q₁ q₂ 0 Q = Real.log (1 + Q) := by
  have h0 : B q₁ 0 = 1 := by simp [B]
  by_cases h : B q₂ Q = 0
  · simp [twiceRate, h0, h, add_comm Q 1]
  · simp [twiceRate, h0, div_self h, add_comm Q 1]

/-- The maximizing axis power is nonnegative and achieves the affine
penalty optimum, by applying `log z ≤ z - 1` at `z = d (1 + Q)`. -/
theorem axis_maximizer {d : ℝ} (hd : 0 < d) (hd' : d < 1) :
    let A := 1 / d - 1
    0 ≤ A ∧ ∀ Q : ℝ, 0 ≤ Q →
      Real.log (1 + Q) - d * Q ≤ Real.log (1 + A) - d * A := by
  intro A
  have hA : 1 + A = 1 / d := by unfold A; ring
  have hmul : d * A = 1 - d := by unfold A; rw [mul_sub, mul_div_cancel₀ _ hd.ne', mul_one]
  refine ⟨sub_nonneg.mpr ((le_div_iff₀ hd).mpr (by simpa using hd'.le)), ?_⟩
  intro Q hQ
  have h := Real.log_le_sub_one_of_pos (show 0 < d * (1 + Q) by positivity)
  rw [Real.log_mul hd.ne' (by positivity)] at h
  rw [hA, one_div, Real.log_inv, hmul]
  linarith

/-- Evaluate (35) at the maximizing power on the second axis. -/
theorem support_log_upper (hs : Supports q₁ q₂ P₁ P₂)
    (hd : 0 < slope q₂ q₁ P₂ P₁) (hd' : slope q₂ q₁ P₂ P₁ < 1) :
    let d₁ := slope q₁ q₂ P₁ P₂
    let d₂ := slope q₂ q₁ P₂ P₁
    (-Real.log (Real.exp (twiceRate q₁ q₂ P₁ P₂) * d₂)) ≤
      1 - d₂ - (d₁ * P₁ + d₂ * P₂) := by
  intro d₁ d₂
  let A := 1 / d₂ - 1
  have ha : 0 ≤ A := (axis_maximizer hd hd').1
  have h := hs 0 A le_rfl ha
  have hA : 1 + A = 1 / d₂ := by unfold A; ring
  have hmul : d₂ * A = 1 - d₂ := by unfold A; rw [mul_sub, mul_div_cancel₀ _ hd.ne', mul_one]
  rw [rate_on_axis q₁ q₂ A, hA, one_div, Real.log_inv] at h
  rw [Real.log_mul (Real.exp_pos _).ne' hd.ne', Real.log_exp]
  change -Real.log d₂ ≤ _ + d₁ * (0 - P₁) + d₂ * (A - P₂) at h
  linarith

/-- Exact deficit in the supporting-plane upper bound relative to π₁. -/
theorem support_margin (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (h₁ : 0 < P₁) (h₂ : 0 < P₂) :
    let d₁ := slope q₁ q₂ P₁ P₂
    let d₂ := slope q₂ q₁ P₂ P₁
    1 - d₂ - (d₁ * P₁ + d₂ * P₂) =
      1 - 1 / B q₁ P₁ - P₁ * (1 - q₂) / (B q₂ P₂ * (P₁ + B q₂ P₂)) := by
  have hB₁ : 0 < B q₂ P₂ := by unfold B; positivity
  have hB₂ : 0 < B q₁ P₁ := by unfold B; positivity
  dsimp [slope]
  field_simp
  unfold B
  ring

/-- Express the exponential times the second slope in terms of π₁, t₂ and u₁². -/
theorem exp_rate_mul_slope (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (h₁ : 0 < P₁) (h₂ : 0 < P₂) :
    let x := 1 - 1 / B q₁ P₁
    Real.exp (twiceRate q₁ q₂ P₁ P₂) * slope q₂ q₁ P₂ P₁ =
      1 - x + x * (1 - q₂ * B q₁ P₁) / (q₁ * B q₂ P₂ ^ 2) := by
  have hB₁ : 0 < B q₂ P₂ := by unfold B; positivity
  have hB₂ : 0 < B q₁ P₁ := by unfold B; positivity
  dsimp [twiceRate, slope]
  rw [Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by positivity)]
  field_simp
  unfold B
  ring

/-- The strict upper bound required by (35), after substituting the reduced
parameters. Only the upper bound on t₂ is needed to test the second axis. -/
theorem support_axis_log_lt (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (h₁ : 0 < P₁) (h₂ : 0 < P₂) (ht : q₂ * B q₁ P₁ < 1)
    (hs : Supports q₁ q₂ P₁ P₂) :
    let x := 1 - 1 / B q₁ P₁
    (-Real.log (1 - x + x * (1 - q₂ * B q₁ P₁) / (q₁ * B q₂ P₂ ^ 2))) < x := by
  intro x
  obtain ⟨hd, hd'⟩ := slope_bounds hq₂ hq₁ h₂ h₁ ht
  have h := support_log_upper hs hd hd'
  dsimp only at h
  rw [exp_rate_mul_slope hq₁ hq₂ h₁ h₂, support_margin hq₁ hq₂ h₁ h₂] at h
  have hB₂ : 1 < B q₁ P₁ := by unfold B; exact lt_add_of_pos_right _ (by positivity)
  have hB₁ : 0 < B q₂ P₂ := by unfold B; positivity
  have ht' := sub_pos.mpr ((lt_mul_of_one_lt_right hq₂ hB₂).trans ht)
  exact h.trans_lt (sub_lt_self x (by positivity))

/-! ## The supporting plane and two-mode time sharing -/

open Filter
open scoped Topology

/-- An exact two-mode power allocation giving a strictly larger TIN sum
rate. The variables Q and Y are the powers in the two modes. -/
def Improvable (q₁ q₂ P₁ P₂ : ℝ) : Prop :=
  ∃ ε Q₁ Q₂ Y₁ Y₂ : ℝ, 0 < ε ∧ ε < 1 ∧
    0 ≤ Q₁ ∧ 0 ≤ Q₂ ∧ 0 ≤ Y₁ ∧ 0 ≤ Y₂ ∧
    ε * Q₁ + (1 - ε) * Y₁ = P₁ ∧ ε * Q₂ + (1 - ε) * Y₂ = P₂ ∧
    twiceRate q₁ q₂ P₁ P₂ <
      ε * twiceRate q₁ q₂ Q₁ Q₂ + (1 - ε) * twiceRate q₁ q₂ Y₁ Y₂

/-- Exchange the users in both modes of a strict improvement. -/
theorem Improvable.swap (h : Improvable q₁ q₂ P₁ P₂) :
    Improvable q₂ q₁ P₂ P₁ := by
  obtain ⟨ε, Q₁, Q₂, Y₁, Y₂, he, he', hQ₁, hQ₂, hY₁, hY₂, hp₁, hp₂, hg⟩ := h
  refine ⟨ε, Q₂, Q₁, Y₂, Y₁, he, he', hQ₂, hQ₁, hY₂, hY₁, hp₂, hp₁, ?_⟩
  simp only [twiceRate_swap q₂ q₁]
  exact hg

/-- A strict gain under orthogonal time division gives an improving
two-mode time share, with common active power P₁ + P₂. -/
theorem of_td (h₁ : 0 < P₁) (h₂ : 0 < P₂)
    (hg : TimeDivision.tinRate q₁ q₂ P₁ P₂ < TimeDivision.tdRate P₁ P₂) :
    Improvable q₁ q₂ P₁ P₂ := by
  let S := P₁ + P₂
  let a := P₁ / S
  let b := P₂ / S
  have hS : 0 < S := add_pos h₁ h₂
  obtain ⟨ha, hb, hab, hap, hbp, hr⟩ := TimeDivision.td_allocation h₁ h₂
  have hb' : 1 - a = b := by unfold a b S; linarith
  have ha' : a < 1 := sub_pos.mp (by rw [hb']; exact hb)
  refine ⟨a, S, 0, 0, S, ha, ha', hS.le, le_rfl, le_rfl, hS.le, ?_, ?_, ?_⟩
  · rw [mul_zero, add_zero]
    exact hap
  · rw [mul_zero, zero_add, hb']
    exact hbp
  · rw [twiceRate_eq, twiceRate_swap q₁ q₂ S 0, rate_on_axis, rate_on_axis, hb']
    unfold a b S
    linarith only [hg, hr]

/-- Power in the second mode, chosen to preserve the budget. -/
def residual (P Q ε : ℝ) : ℝ := (P - ε * Q) / (1 - ε)

/-- Twice the time-shared rate, as a function of the first mode's fraction. -/
def mixedRate (q₁ q₂ P₁ P₂ Q₁ Q₂ ε : ℝ) : ℝ :=
  ε * twiceRate q₁ q₂ Q₁ Q₂ + (1 - ε) *
    twiceRate q₁ q₂ (residual P₁ Q₁ ε) (residual P₂ Q₂ ε)

@[simp] theorem residual_zero (P Q : ℝ) : residual P Q 0 = P := by
  simp [residual]

theorem residual_budget (P Q : ℝ) {ε : ℝ} (he : ε < 1) :
    ε * Q + (1 - ε) * residual P Q ε = P := by
  rw [residual, mul_div_cancel₀ _ (sub_pos.mpr he).ne', add_sub_cancel]

theorem residual_deriv (P Q : ℝ) : HasDerivAt (residual P Q) (P - Q) 0 := by
  have h := hasDerivAt_id' (0 : ℝ)
  convert ((h.mul_const Q).const_sub P).div (h.const_sub 1) (by simp) using 1
  · rfl
  simp
  ring

/-- Differentiate a single user's rate along a pair of power paths. -/
private theorem user_deriv {X Y : ℝ → ℝ} {a b q : ℝ}
    (hX : HasDerivAt X a 0) (hY : HasDerivAt Y b 0)
    (hB : 0 < B q (Y 0)) (hS : 0 < X 0 + B q (Y 0)) :
    HasDerivAt (fun ε => Real.log ((X ε + B q (Y ε)) / B q (Y ε)))
      (a / (X 0 + B q (Y 0)) - q * X 0 * b / (B q (Y 0) * (X 0 + B q (Y 0)))) 0 := by
  have hd : HasDerivAt (fun ε => B q (Y ε)) (q * b) 0 := (hY.const_mul q).const_add 1
  convert ((hX.add hd).div hd hB.ne').log (div_ne_zero hS.ne' hB.ne') using 1
  simp only [Pi.div_apply, Pi.add_apply]
  field_simp
  ring

/-- The first variation at zero is the signed gap above the affine plane. -/
theorem mixedRate_deriv (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂)
    (h₁ : 0 < P₁) (h₂ : 0 < P₂) (Q₁ Q₂ : ℝ) :
    HasDerivAt (mixedRate q₁ q₂ P₁ P₂ Q₁ Q₂)
      (twiceRate q₁ q₂ Q₁ Q₂ - (twiceRate q₁ q₂ P₁ P₂ +
        slope q₁ q₂ P₁ P₂ * (Q₁ - P₁) + slope q₂ q₁ P₂ P₁ * (Q₂ - P₂))) 0 := by
  have hB₁ : 0 < B q₂ (residual P₂ Q₂ 0) := by rw [residual_zero, B]; positivity
  have hB₂ : 0 < B q₁ (residual P₁ Q₁ 0) := by rw [residual_zero, B]; positivity
  have hr₁ := residual_deriv P₁ Q₁
  have hr₂ := residual_deriv P₂ Q₂
  have hu₁ := user_deriv hr₁ hr₂ hB₁ (add_pos (by simpa using h₁) hB₁)
  have hu₂ := user_deriv hr₂ hr₁ hB₂ (add_pos (by simpa using h₂) hB₂)
  have h := hasDerivAt_id' (0 : ℝ)
  convert (h.mul_const (twiceRate q₁ q₂ Q₁ Q₂)).add
    ((h.const_sub 1).mul (hu₁.add hu₂)) using 1
  · rfl
  simp only [Pi.add_apply, residual_zero, twiceRate, slope]
  ring

/-- Every strict violation of (35) improves the rate for *all* sufficiently
small positive first-mode fractions, with positive second-mode powers. -/
theorem eventually_improves (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂)
    (h₁ : 0 < P₁) (h₂ : 0 < P₂) {Q₁ Q₂ : ℝ}
    (hv : twiceRate q₁ q₂ P₁ P₂ + slope q₁ q₂ P₁ P₂ * (Q₁ - P₁) +
        slope q₂ q₁ P₂ P₁ * (Q₂ - P₂) < twiceRate q₁ q₂ Q₁ Q₂) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < 1 ∧
      0 < residual P₁ Q₁ ε ∧ 0 < residual P₂ Q₂ ε ∧
      twiceRate q₁ q₂ P₁ P₂ < mixedRate q₁ q₂ P₁ P₂ Q₁ Q₂ ε := by
  have hd := mixedRate_deriv hq₁ hq₂ h₁ h₂ Q₁ Q₂
  have hg := hd.tendsto_slope_zero_right.eventually_const_lt (sub_pos.mpr hv)
  have he : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hp {P : ℝ} (Q : ℝ) (hP : 0 < P) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < residual P Q ε := by
    have hr := (residual_deriv P Q).continuousAt.tendsto
    rw [residual_zero] at hr
    exact (tendsto_nhdsWithin_of_tendsto_nhds hr).eventually_const_lt hP
  filter_upwards [eventually_mem_nhdsWithin, he.eventually_lt_const zero_lt_one,
    hp Q₁ h₁, hp Q₂ h₂, hg] with ε hε hε' hY₁ hY₂ hgap
  change 0 < ε at hε
  refine ⟨hε, hε', hY₁, hY₂, ?_⟩
  have hzero : mixedRate q₁ q₂ P₁ P₂ Q₁ Q₂ 0 = twiceRate q₁ q₂ P₁ P₂ := by
    simp [mixedRate]
  rw [zero_add, smul_eq_mul, hzero] at hgap
  exact sub_pos.mp (pos_of_mul_pos_right hgap (inv_nonneg.mpr hε.le))

/-- Extract one feasible two-mode allocation from a strict violation. -/
theorem violation_improves (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂)
    (h₁ : 0 < P₁) (h₂ : 0 < P₂) {Q₁ Q₂ : ℝ} (hQ₁ : 0 ≤ Q₁) (hQ₂ : 0 ≤ Q₂)
    (hv : twiceRate q₁ q₂ P₁ P₂ + slope q₁ q₂ P₁ P₂ * (Q₁ - P₁) +
        slope q₂ q₁ P₂ P₁ * (Q₂ - P₂) < twiceRate q₁ q₂ Q₁ Q₂) :
    Improvable q₁ q₂ P₁ P₂ := by
  obtain ⟨ε, he, he', hY₁, hY₂, hg⟩ := (eventually_improves hq₁ hq₂ h₁ h₂ hv).exists
  exact ⟨ε, Q₁, Q₂, _, _, he, he', hQ₁, hQ₂, hY₁.le, hY₂.le,
    residual_budget _ _ he', residual_budget _ _ he', hg⟩

/-- For positive budgets, (35) is equivalent to absence of an improving
two-mode time share at those exact average powers. This is a statement
about the rate formula, independent of a coding theorem. -/
theorem supports_iff_not_improvable (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂)
    (h₁ : 0 < P₁) (h₂ : 0 < P₂) :
    Supports q₁ q₂ P₁ P₂ ↔ ¬ Improvable q₁ q₂ P₁ P₂ := by
  constructor
  · rintro hs ⟨ε, Q₁, Q₂, Y₁, Y₂, he, he', hQ₁, hQ₂, hY₁, hY₂, hp₁, hp₂, hg⟩
    have hQ := mul_le_mul_of_nonneg_left (hs Q₁ Q₂ hQ₁ hQ₂) he.le
    have hY := mul_le_mul_of_nonneg_left (hs Y₁ Y₂ hY₁ hY₂) (sub_nonneg.mpr he'.le)
    have hb₁ := congrArg (fun p => slope q₁ q₂ P₁ P₂ * p) hp₁
    have hb₂ := congrArg (fun p => slope q₂ q₁ P₂ P₁ * p) hp₂
    linarith only [hQ, hY, hb₁, hb₂, hg]
  · intro h Q₁ Q₂ hQ₁ hQ₂
    exact le_of_not_gt fun hv => h (violation_improves hq₁ hq₂ h₁ h₂ hQ₁ hQ₂ hv)

/-- An explicit violation on the second axis, in the form supplied by
`TIN.Exclusion.axis_support_violation`, yields a strict time-sharing gain. -/
theorem axis_violation_improves (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (h₁ : 0 < P₁) (h₂ : 0 < P₂)
    (hv : ∃ Q : ℝ, 0 < Q ∧
      twiceRate q₁ q₂ P₁ P₂ + slope q₁ q₂ P₁ P₂ * (0 - P₁) +
        slope q₂ q₁ P₂ P₁ * (Q - P₂) < Real.log (1 + Q)) :
    Improvable q₁ q₂ P₁ P₂ := by
  obtain ⟨Q, hQ, hg⟩ := hv
  rw [← rate_on_axis q₁ q₂ Q] at hg
  exact violation_improves hq₁.le hq₂.le h₁ h₂ le_rfl hQ.le hg

end

end TIN.Support
