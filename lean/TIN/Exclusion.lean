import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exclusion beyond the reduced-parameter boundary

The roles of the two users are ordered so that `uᵢ² ≥ exp 1` and `uⱼ² ≥ 1`.
Rates use natural logarithms. The statements concern real-valued rate
formulas. Their operational coding interpretation is separate.
-/

namespace TIN.Exclusion

open Real

/-- The quadratic through the endpoints, tangent at zero, lies strictly
below `exp (-x)` in the open unit interval. Multiplication by `exp x`
reduces the proof to the sign of a linear factor in the derivative. -/
theorem quadratic_lt_exp_neg {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    1 - x + x ^ 2 / exp 1 < exp (-x) := by
  let f (y : ℝ) := exp y * (1 - y + y ^ 2 / exp 1)
  let f' (y : ℝ) := exp y * y / exp 1 * (y + 2 - exp 1)
  have hd (y : ℝ) : HasDerivAt f (f' y) y := by
    have h := hasDerivAt_id' y
    convert (Real.hasDerivAt_exp y).mul
      ((h.const_sub 1).add ((h.pow 2).div_const (exp 1))) using 1
    dsimp [f']
    field_simp
    ring
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun y => (hd y).continuousAt
  have h0 : f 0 = 1 := by simp [f]
  have h1 : f 1 = 1 := by simp [f, (exp_pos 1).ne']
  rw [exp_neg, ← one_div, lt_div_iff₀ (exp_pos x), mul_comm]
  change f x < 1
  rcases le_or_gt (x + 2) (exp 1) with hl | hr
  · obtain ⟨c, ⟨hc0, hcx⟩, he⟩ :=
      exists_hasDerivAt_eq_slope f f' hx hc.continuousOn (fun y _ => hd y)
    have hn : f' c < 0 := mul_neg_of_pos_of_neg (by positivity) (by linarith)
    rw [he, h0, sub_zero, div_lt_iff₀ hx] at hn
    linarith
  · obtain ⟨c, ⟨hxc, _⟩, he⟩ :=
      exists_hasDerivAt_eq_slope f f' hx' hc.continuousOn (fun y _ => hd y)
    have hc0 : 0 < c := hx.trans hxc
    have hp : 0 < f' c := mul_pos (by positivity) (by linarith)
    rw [he, h1, lt_div_iff₀ (sub_pos.mpr hx')] at hp
    linarith

/-- The strict logarithmic inequality on the excluded side, including the
corner `uᵢ² = exp 1`, `tⱼ = 1 - πᵢ`. Here `U = uᵢ²` and `x = πᵢ`. -/
theorem axis_log_gap {x t U : ℝ} (hx : 0 < x) (hx' : x < 1)
    (ht : 1 - x ≤ t) (ht' : t ≤ 1) (hU : exp 1 ≤ U) :
    x < -log (1 - x + x * (1 - t) / U) := by
  have hu : 0 < U := (exp_pos 1).trans_le hU
  have hn : 0 ≤ x * (1 - t) := mul_nonneg hx.le (sub_nonneg.mpr ht')
  have hp := add_pos_of_pos_of_nonneg (sub_pos.mpr hx') (div_nonneg hn hu.le)
  rw [lt_neg, Real.log_lt_iff_lt_exp hp]
  refine lt_of_le_of_lt (add_le_add_right ?_ _) (quadratic_lt_exp_neg hx hx')
  calc
    x * (1 - t) / U ≤ x * (1 - t) / exp 1 :=
      div_le_div_of_nonneg_left hn (exp_pos 1) hU
    _ ≤ x ^ 2 / exp 1 := by
      apply div_le_div_of_nonneg_right _ (exp_pos 1).le
      rw [sq]
      exact mul_le_mul_of_nonneg_left (by linarith) hx.le

/-- For twice the nominal rate `R`, slope `d` on the second axis, and
`c = d₁P₁ + d₂P₂`, the support inequality fails at `Q = 1/d - 1`. -/
theorem axis_witness {R c d x : ℝ} (hd : 0 < d) (hd' : d < 1)
    (hc : 1 - d - c ≤ x) (hg : x < -log (exp R * d)) :
    0 < d⁻¹ - 1 ∧ R - c + d * (d⁻¹ - 1) < log (1 + (d⁻¹ - 1)) := by
  rw [log_mul (exp_pos R).ne' hd.ne', log_exp] at hg
  rw [show 1 + (d⁻¹ - 1) = d⁻¹ by ring, log_inv, mul_sub, mul_inv_cancel₀ hd.ne']
  exact ⟨sub_pos.mpr (one_lt_inv₀ hd |>.mpr hd'), by linarith⟩

/-- A nonpositive slope cannot majorize the logarithm on the half-line. -/
theorem nonpos_slope_witness {d : ℝ} (hd : d ≤ 0) (a : ℝ) :
    ∃ Q : ℝ, 0 < Q ∧ a + d * Q < log (1 + Q) := by
  have h := log_lt_log (exp_pos a) (lt_add_of_pos_left _ zero_lt_one)
  rw [log_exp] at h
  exact ⟨exp a, exp_pos a, lt_of_le_of_lt
    (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hd (exp_pos a).le)) h⟩

/-- The second axis violates the support plane when `u₁² ≥ exp 1` and
`u₂² ≥ 1`, including the corner. The slopes are for *twice* the sum rate.
For `t₂ ≤ 1` we use the quadratic bound. For `t₂ > 1` we can violate
the same plane directly using `log A ≤ A - 1`, without time division. -/
theorem axis_support_violation {q₁ q₂ P₁ P₂ B₁ B₂ : ℝ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂)
    (hb₁ : B₁ = 1 + q₂ * P₂) (hb₂ : B₂ = 1 + q₁ * P₁)
    (hu₁ : exp 1 ≤ q₁ * B₁ ^ 2) (hu₂ : 1 ≤ q₂ * B₂ ^ 2) :
    let S₁ := P₁ + B₁
    let S₂ := P₂ + B₂
    let d₁ := 1 / S₁ - q₁ * P₂ / (B₂ * S₂)
    let d₂ := 1 / S₂ - q₂ * P₁ / (B₁ * S₁)
    ∃ Q : ℝ, 0 < Q ∧
      log (S₁ / B₁) + log (S₂ / B₂) + d₁ * (0 - P₁) + d₂ * (Q - P₂) <
        log (1 + Q) := by
  intro S₁ S₂ d₁ d₂
  let R := log (S₁ / B₁) + log (S₂ / B₂)
  let x := 1 - 1 / B₂
  have hB₁ : 0 < B₁ := by rw [hb₁]; positivity
  have hB₂' : 1 < B₂ := by rw [hb₂]; exact lt_add_of_pos_right _ (mul_pos hq₁ hP₁)
  have hB₂ : 0 < B₂ := zero_lt_one.trans hB₂'
  have hS₁ : 0 < S₁ := add_pos hP₁ hB₁
  have hS₂' : 1 < S₂ := hB₂'.trans (lt_add_of_pos_left _ hP₂)
  have hS₂ : 0 < S₂ := zero_lt_one.trans hS₂'
  have hx : 0 < x := sub_pos.mpr ((div_lt_iff₀ hB₂).mpr (by simpa using hB₂'))
  have hx' : x < 1 := sub_lt_self _ (one_div_pos.mpr hB₂)
  have ht' : 1 - x ≤ q₂ * B₂ := by
    rw [show 1 - x = 1 / B₂ by dsimp [x]; ring, div_le_iff₀ hB₂, mul_assoc, ← sq]
    exact hu₂
  have he : exp R * d₂ =
      1 - x + x * (1 - q₂ * B₂) / (q₁ * B₁ ^ 2) := by
    rw [show exp R = S₁ / B₁ * (S₂ / B₂) by
      unfold R
      rw [exp_add, exp_log (by positivity), exp_log (by positivity)]]
    dsimp [d₂, x]
    field_simp
    dsimp [S₁, S₂]
    rw [hb₁, hb₂]
    ring
  rcases le_or_gt d₂ 0 with hd₂ | hd₂
  · obtain ⟨Q, hQ, hfail⟩ := nonpos_slope_witness hd₂ (R - (d₁ * P₁ + d₂ * P₂))
    refine ⟨Q, hQ, ?_⟩
    change R + d₁ * (0 - P₁) + d₂ * (Q - P₂) < _
    linarith only [hfail]
  have hd₂' : d₂ < 1 :=
    lt_trans (sub_lt_self _ (by positivity : 0 < q₂ * P₁ / (B₁ * S₁)))
      ((div_lt_iff₀ hS₂).mpr (by simpa using hS₂'))
  let c := d₁ * P₁ + d₂ * P₂
  have hc : 1 - d₂ - c = x - P₁ * (1 - q₂) / (B₁ * S₁) := by
    dsimp [c, d₁, d₂, x]
    field_simp
    dsimp [S₁, S₂]
    rw [hb₁, hb₂]
    ring
  have hg : 1 - d₂ - c < -log (exp R * d₂) := by
    rcases le_or_gt (q₂ * B₂) 1 with ht | ht
    · have hq₂' : q₂ < 1 := lt_of_lt_of_le (lt_mul_of_one_lt_right hq₂ hB₂') ht
      rw [hc, he]
      exact lt_trans (sub_lt_self _ (div_pos (mul_pos hP₁ (sub_pos.mpr hq₂'))
        (mul_pos hB₁ hS₁))) (axis_log_gap hx hx' ht' ht hu₁)
    · have hgap : 1 - exp R * d₂ - (1 - d₂ - c) =
          P₁ * (P₁ * (q₂ * B₂ - 1) + B₁ * (B₂ - 1)) / (B₂ * B₁ ^ 2 * S₁) := by
        rw [hc, he]
        dsimp [x]
        field_simp
        dsimp [S₁]
        rw [hb₂]
        ring
      have hpos : 0 < 1 - exp R * d₂ - (1 - d₂ - c) := by
        rw [hgap]
        have := sub_pos.mpr ht
        have := sub_pos.mpr hB₂'
        positivity
      linarith only [hpos, log_le_sub_one_of_pos (mul_pos (exp_pos R) hd₂)]
  obtain ⟨hQ, hfail⟩ := axis_witness hd₂ hd₂' le_rfl hg
  dsimp [c] at hfail
  refine ⟨_, hQ, ?_⟩
  change R + d₁ * (0 - P₁) + d₂ * (d₂⁻¹ - 1 - P₂) < _
  linarith only [hfail]

/-- In the excluded region one of the two orders of the squared
parameters meets the hypotheses of the axis test. Both boundaries
are closed. -/
theorem ordered_squared_bounds {u₁ u₂ : ℝ}
    (hmin : 1 ≤ min u₁ u₂) (hmax : √(exp 1) ≤ max u₁ u₂) :
    (exp 1 ≤ u₁ ^ 2 ∧ 1 ≤ u₂ ^ 2) ∨ (exp 1 ≤ u₂ ^ 2 ∧ 1 ≤ u₁ ^ 2) := by
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp hmin
  rcases le_max_iff.mp hmax with h | h
  · exact Or.inl ⟨(Real.sqrt_le_iff.mp h).2, (one_le_sq_iff₀ (zero_le_one.trans h₂)).2 h₂⟩
  · exact Or.inr ⟨(Real.sqrt_le_iff.mp h).2, (one_le_sq_iff₀ (zero_le_one.trans h₁)).2 h₁⟩

/-- Convert the two reduced-parameter tests into squared-gain form for
any compatible channel, deriving strict positivity of both gains. -/
theorem ordered_gain_bounds {u₁ u₂ q₁ q₂ B₁ B₂ : ℝ}
    (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂)
    (hr₁ : √q₁ * B₁ = u₁) (hr₂ : √q₂ * B₂ = u₂)
    (hmin : 1 ≤ min u₁ u₂) (hmax : √(exp 1) ≤ max u₁ u₂) :
    0 < q₁ ∧ 0 < q₂ ∧
      ((exp 1 ≤ q₁ * B₁ ^ 2 ∧ 1 ≤ q₂ * B₂ ^ 2) ∨
        (exp 1 ≤ q₂ * B₂ ^ 2 ∧ 1 ≤ q₁ * B₁ ^ 2)) := by
  have hu := ordered_squared_bounds hmin hmax
  rw [← hr₁, ← hr₂, mul_pow, mul_pow, Real.sq_sqrt hq₁, Real.sq_sqrt hq₂] at hu
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp hmin
  refine ⟨lt_of_le_of_ne hq₁ ?_, lt_of_le_of_ne hq₂ ?_, hu⟩
  · intro hz
    rw [← hr₁, ← hz] at h₁
    exact (not_le.mpr (zero_lt_one : (0 : ℝ) < 1)) (by simpa using h₁)
  · intro hz
    rw [← hr₂, ← hz] at h₂
    exact (not_le.mpr (zero_lt_one : (0 : ℝ) < 1)) (by simpa using h₂)

end TIN.Exclusion
