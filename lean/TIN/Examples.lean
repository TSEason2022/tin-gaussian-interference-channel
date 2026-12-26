import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric examples from the introduction and conclusion

The arguments concern the scalar rate formulas and the logarithmic test (9).
The gains here are magnitudes, so these calculations apply to either choice of
signs. No operational assertion about sum capacity is part of this file.
-/

namespace TIN.Examples

noncomputable section

/-- Disturbance power at either receiver. -/
def B (P g : ℝ) : ℝ := 1 + g ^ 2 * P

/-- The pair in (4) for a symmetric channel with cross-gain magnitude g. -/
def reducedPair (P g : ℝ) : ℝ × ℝ := (g * B P g, g * B P g)

/-- The symmetric full-power TIN rate and equal time-division rate in nats. -/
def tin (P g : ℝ) : ℝ := Real.log ((P + B P g) / B P g)

def td (P : ℝ) : ℝ := Real.log (1 + 2 * P) / 2

/-- The sufficient condition in (9), without any capacity conclusion. -/
def logTest (P g : ℝ) : Prop :=
  2 * B P g * Real.log (B P g) - B P g + 1 ≤
    g ^ 2 * (P + B P g) * Real.log (1 + P / B P g)

/-- Both rows in (6) have the same reduced pair. -/
theorem same_reduced_pair :
    B (9/8) (2/3) = 3/2 ∧ B 100 (1/5) = 5 ∧
    reducedPair (9/8) (2/3) = (1, 1) ∧ reducedPair 100 (1/5) = (1, 1) := by
  norm_num [B, reducedPair]

/-- The common pair lies outside the disk in (5a) but satisfies (5b)
through its second disjunct. -/
theorem unit_pair_classification :
    (1:ℝ) < 1^2 + 1^2 ∧ ¬ min (1:ℝ) 1 < 1 ∧
    max (1:ℝ) 1 < Real.sqrt (Real.exp 1) := by
  have hs := Real.sq_sqrt (Real.exp_pos 1).le
  have hp := Real.sqrt_nonneg (Real.exp 1)
  norm_num
  nlinarith [Real.exp_one_gt_two]

/-- Time division beats TIN precisely when the two symmetric t's sum to more
than one. This is a comparison of the two explicit formulas. -/
theorem td_better_iff {P g : ℝ} (hP : 0 < P) :
    tin P g < td P ↔ 1 < 2 * (g ^ 2 * B P g) := by
  have hb : 0 < B P g := by unfold B; positivity
  have hlog := Real.log_pow ((P + B P g) / B P g) 2
  norm_num only [Nat.cast_ofNat] at hlog
  have hrat : 0 < (P + B P g) / B P g := by positivity
  rw [tin, td, lt_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm, ← hlog,
    Real.log_lt_log_iff (pow_pos hrat 2) (by positivity), div_pow, div_lt_iff₀ (by positivity)]
  have heq : (1 + 2*P) * B P g ^ 2 - (P + B P g)^2 =
      P ^ 2 * (2 * (g ^ 2 * B P g) - 1) := by unfold B; ring
  rw [← sub_pos, heq, mul_pos_iff_of_pos_left (pow_pos hP 2), sub_pos]

/-- The two rate entries of channel I in (6), with their strict ordering. -/
theorem channel_I_rates :
    tin (9/8) (2/3) = Real.log (7/4) ∧ td (9/8) = Real.log (13/4) / 2 ∧
    tin (9/8) (2/3) < td (9/8) := by
  refine ⟨?_, ?_, (td_better_iff (by norm_num)).2 ?_⟩ <;> norm_num [tin, td, B]

/-- The two rate entries of channel II in (6), with the reverse ordering. -/
theorem channel_II_rates :
    tin 100 (1/5) = Real.log 21 ∧ td 100 = Real.log 201 / 2 ∧
    td 100 < tin 100 (1/5) := by
  have h := Real.log_lt_log (show (0 : ℝ) < 201 by norm_num)
    (show (201 : ℝ) < 21 ^ 2 by norm_num)
  rw [Real.log_pow] at h
  norm_num [tin, td, B] at h ⊢
  linarith

/-- On channel II the left side of the earlier test is 6/5, but (9) holds. -/
theorem channel_II_improvement :
    (1/5 : ℝ)^2 * B 100 (1/5) * (B 100 (1/5) + 1) = 6/5 ∧ logTest 100 (1/5) := by
  have h := Real.log_lt_log (show (0 : ℝ) < 4 * 5 by norm_num)
    (show (4 : ℝ) * 5 < 21 by norm_num)
  rw [Real.log_mul (by norm_num) (by norm_num), Real.log_four_eq] at h
  norm_num [logTest, B]
  linarith [Real.log_two_gt_d9, Real.log_five_lt_d9]

/-! ## Rational tests for failure of (9)

Use the tangent bound for log at x/a and b/y. Choosing a and b with prime
factors 2, 3, 5 reduces the calculation to the corresponding mathlib bounds.
-/

private theorem log_diff {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    Real.log x - Real.log a ≤ x/a - 1 := by
  rw [← Real.log_div hx.ne' ha.ne']
  exact Real.log_le_sub_one_of_pos (div_pos hx ha)

private theorem fails_of_tangents {P g : ℝ} (a b : ℝ)
    (hP : 0 < P) (ha : 0 < a) (hb : 0 < b)
    (h : g ^ 2 * (P + B P g) * (Real.log a + (1 + P / B P g)/a - 1) <
      2 * B P g * (Real.log b + 1 - b / B P g) - B P g + 1) :
    ¬ logTest P g := by
  have hB : 0 < B P g := by unfold B; positivity
  have hu := log_diff (show 0 < 1 + P / B P g by positivity) ha
  have hl := log_diff hb hB
  apply not_le.mpr
  calc
    _ ≤ g ^ 2 * (P + B P g) * (Real.log a + (1 + P / B P g)/a - 1) :=
      mul_le_mul_of_nonneg_left (by linarith only [hu]) (by positivity)
    _ < _ := h
    _ ≤ _ := by
      have := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2 * B P g by positivity)
      linarith only [this]

/-- Channel I also fails the scalar logarithmic condition. -/
theorem channel_I_fails : ¬ logTest (9/8) (2/3) := by
  apply fails_of_tangents 2 (3/2) (by norm_num) (by norm_num) (by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num)]
  norm_num [B]
  linarith [Real.log_two_lt_d9, Real.log_three_gt_d9]

/-- The first path example in Table I fails (9). -/
theorem path_one_fails : ¬ logTest 1 (5813/10000) := by
  apply fails_of_tangents (3^7 / (2*5^4)) (4/3) (by norm_num) (by norm_num) (by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow,
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow,
    Real.log_div (by norm_num) (by norm_num), Real.log_four_eq]
  norm_num [B]
  linarith [Real.log_two_gt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9]

/-- The second path example in Table I and the conclusion fails (9). -/
theorem path_ten_fails : ¬ logTest 10 (3821/10000) := by
  apply fails_of_tangents 5 (5/2) (by norm_num) (by norm_num) (by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num)]
  norm_num [B]
  linarith [Real.log_two_lt_d9, Real.log_five_gt_d9]

/-- All three two-level examples in Table I fail (9). -/
theorem two_level_examples_fail :
    ¬ logTest 100 (20970/100000) ∧ ¬ logTest 1000 (10655/100000) ∧
    ¬ logTest 10000 (5192/100000) := by
  refine ⟨?_, ?_, ?_⟩
  · apply fails_of_tangents (4*5) (3^3/5) (by norm_num) (by norm_num) (by norm_num)
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_four_eq,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    norm_num [B]
    linarith [Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_five_lt_d9]
  · apply fails_of_tangents (3^4) (5^2/2) (by norm_num) (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    norm_num [B]
    linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9]
  · apply fails_of_tangents (2^3 * 3^2 * 5) (3^3) (by norm_num) (by norm_num) (by norm_num)
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow, Real.log_pow]
    norm_num [B]
    linarith [Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_five_lt_d9]

/-! ## Reconstructing the channel in the conclusion -/

/-- At every diagonal point above the disk, the stated reconstruction has
positive power and the same reduced pair. The sum of the two t's exceeds one. -/
theorem diagonal_reconstruction {u : ℝ} (hu : 1 / Real.sqrt 2 < u) :
    let g' := 1 / Real.sqrt 2
    let P' := 2 * (Real.sqrt 2 * u - 1)
    0 < P' ∧ reducedPair P' g' = (u,u) ∧
    2 * (g' ^ 2 * B P' g') = Real.sqrt 2 * u ∧
    1 < Real.sqrt 2 * u ∧ tin P' g' < td P' := by
  intro g' P'
  have hs : 0 < Real.sqrt 2 := by positivity
  have hs2 : g' ^ 2 = 1/2 := by
    rw [show g' = 1 / Real.sqrt 2 from rfl, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hlarge : 1 < Real.sqrt 2 * u := by
    rw [mul_comm]
    exact (div_lt_iff₀ hs).mp hu
  have hP : 0 < P' := mul_pos (by norm_num) (sub_pos.mpr hlarge)
  have hB : B P' g' = Real.sqrt 2 * u := by
    unfold B
    rw [hs2]
    dsimp [P']
    ring
  have hpair : g' * B P' g' = u := by
    rw [hB, ← mul_assoc, show g' = 1 / Real.sqrt 2 from rfl, one_div,
      inv_mul_cancel₀ hs.ne', one_mul]
  have ht : 2 * (g' ^ 2 * B P' g') = Real.sqrt 2 * u := by rw [hs2, hB]; ring
  exact ⟨hP, by simp only [reducedPair, hpair], ht, hlarge,
    (td_better_iff hP).mpr (by rwa [ht])⟩

/-- The last example has the very same reduced pair as the marked point
(P,g)=(10,0.3821), but its time-division rate strictly exceeds its TIN rate. -/
theorem closing_pair :
    let g := (3821 : ℝ) / 10000
    let u := g * (1 + 10 * g ^ 2)
    let g' := 1 / Real.sqrt 2
    let P' := 2 * (Real.sqrt 2 * u - 1)
    g' < u ∧ 0 < P' ∧ reducedPair 10 g = reducedPair P' g' ∧
    2 * (g' ^ 2 * B P' g') = Real.sqrt 2 * u ∧
    1 < Real.sqrt 2 * u ∧ tin P' g' < td P' := by
  intro g u g' P'
  have hs : 0 < Real.sqrt 2 := by positivity
  have hbound : 4/3 < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have hu : 1 / Real.sqrt 2 < u := by
    refine lt_trans ?_ (show (3:ℝ)/4 < u by norm_num [u, g])
    rw [div_lt_iff₀ hs]
    linarith
  obtain ⟨hp, hpair, ht, hlarge, htd⟩ := diagonal_reconstruction hu
  refine ⟨hu, hp, ?_, ht, hlarge, htd⟩
  exact (show reducedPair 10 g = (u,u) by norm_num [reducedPair, B, u, g]).trans hpair.symm

end

end TIN.Examples
