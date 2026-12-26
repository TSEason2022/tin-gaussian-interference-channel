import TIN.TimeDivision
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith

/-!
# Integer codebook sizes and rate backoff

Rounding upward preserves the rate lower bound. For false alarms one
counts only unused words, so the exponential upper bound is exact even
when the requested rate is nonpositive.
-/

namespace TIN.MessageCount

open Real Filter
open scoped Topology
noncomputable section

def count (R : ℝ) (n : ℕ) : ℕ := ⌈exp (n * R)⌉₊

theorem count_pos (R : ℝ) (n : ℕ) : 0 < count R n :=
  Nat.ceil_pos.mpr (exp_pos _)

theorem rate_lower (R : ℝ) (n : ℕ) : n * R ≤ log (count R n) := by
  simpa only [count, log_exp] using log_le_log (exp_pos (n * R)) (Nat.le_ceil (exp (n * R)))

theorem unused (R : ℝ) (n : ℕ) :
    ((count R n - 1 : ℕ) : ℝ) < exp (n * R) := by
  rw [Nat.cast_sub (count_pos R n), Nat.cast_one, sub_lt_iff_lt_add]
  exact Nat.ceil_lt_add_one (exp_pos _).le

theorem false_limit {R T : ℝ} (h : R < T) :
    Tendsto (fun n : ℕ => ((count R n - 1 : ℕ) : ℝ) * (1 / exp (n * T)))
      atTop (𝓝 0) := by
  have ht := tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (sub_pos.mpr h))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => mul_nonneg (Nat.cast_nonneg _) (one_div_nonneg.mpr (exp_pos _).le)) ?_
  intro n
  change ((count R n - 1 : ℕ) : ℝ) * (1 / exp (n * T)) ≤ exp (-((n : ℝ) * (T - R)))
  rw [show -((n : ℝ) * (T - R)) = (n : ℝ) * R - n * T by ring, exp_sub, ← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right (unused R n).le (exp_pos _).le

/-- Reducing the other transmitter's power can only help. At disturbance
variance at least one, losing b units of signal power costs at most b/2
nats per use. -/
theorem rate_backoff {P p z w : ℝ}
    (hp : 0 < p) (hpP : p ≤ P) (hw : 1 ≤ w) (hwz : w ≤ z) :
    log ((P + z) / z) / 2 - (P - p) / 2 ≤ log (1 + p / w) / 2 := by
  have hw' : 0 < w := zero_lt_one.trans_le hw
  have hz : 0 < z := hw'.trans_le hwz
  have hpz := add_pos hp hz
  have hPz := add_pos (hp.trans_le hpP) hz
  have hb : (P + z) / (p + z) - 1 ≤ P - p := by
    rw [sub_le_iff_le_add, div_le_iff₀ hpz]
    have h1 : 1 ≤ p + z := (hw.trans hwz).trans (le_add_of_nonneg_left hp.le)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hpP) (sub_nonneg.mpr h1)]
  have hl := (log_le_sub_one_of_pos (div_pos hPz hpz)).trans hb
  have hi : log ((p + z) / z) ≤ log (1 + p / w) := by
    apply log_le_log (div_pos hpz hz)
    rw [add_div, div_self hz.ne', add_comm]
    exact add_le_add_right (div_le_div_of_nonneg_left hp.le hw' hwz) _
  rw [log_div hPz.ne' hpz.ne'] at hl
  rw [log_div hpz.ne' hz.ne'] at hi
  rw [log_div hPz.ne' hz.ne']
  linarith only [hl, hi]

/-- The same pair of positive reduced powers works at all sufficiently
large block lengths. Both likelihood thresholds are strictly below the
respective Gaussian rates. -/
theorem exists_counts {P Q ε : ℝ} (hp : 0 < P) (hq : 0 < Q) (he : 0 < ε)
    (g₁ g₂ : ℝ) :
    ∃ p q δ : ℝ, 0 < p ∧ 0 < q ∧ p < P ∧ q < Q ∧ 0 < δ ∧
      ∀ᶠ n : ℕ in atTop, ∃ M N : ℕ, 0 < M ∧ 0 < N ∧
        TimeDivision.tinRate (g₁ ^ 2) (g₂ ^ 2) P Q - ε ≤
          (Real.log M + Real.log N) / n ∧
        ((M - 1 : ℕ) : ℝ) *
          (1 / Real.exp ((n : ℝ) * (Real.log (1 + p / (1 + g₂ ^ 2 * q)) / 2 - δ))) ≤ ε / 8 ∧
        ((N - 1 : ℕ) : ℝ) *
          (1 / Real.exp ((n : ℝ) * (Real.log (1 + q / (1 + g₁ ^ 2 * p)) / 2 - δ))) ≤ ε / 8 := by
  let b := min (min (P / 2) (Q / 2)) (ε / 2)
  let p := P - b
  let q := Q - b
  let δ := ε / 8
  have hb : 0 < b := lt_min (lt_min (half_pos hp) (half_pos hq)) (half_pos he)
  have hP : b ≤ P / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hQ : b ≤ Q / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hε : b ≤ ε / 2 := min_le_right _ _
  have hp' : 0 < p := sub_pos.mpr (hP.trans_lt (half_lt_self hp))
  have hq' : 0 < q := sub_pos.mpr (hQ.trans_lt (half_lt_self hq))
  have hpp : p < P := sub_lt_self P hb
  have hqq : q < Q := sub_lt_self Q hb
  have hd : 0 < δ := by unfold δ; positivity
  let T := log (1 + p / (1 + g₂ ^ 2 * q)) / 2 - δ
  let U := log (1 + q / (1 + g₁ ^ 2 * p)) / 2 - δ
  have hr : TimeDivision.tinRate (g₁ ^ 2) (g₂ ^ 2) P Q - ε ≤ (T - δ) + (U - δ) := by
    have h₁ := rate_backoff hp' hpp.le
      (le_add_of_nonneg_right (mul_nonneg (sq_nonneg g₂) hq'.le))
      (add_le_add_right (mul_le_mul_of_nonneg_left hqq.le (sq_nonneg g₂)) _)
    have h₂ := rate_backoff hq' hqq.le
      (le_add_of_nonneg_right (mul_nonneg (sq_nonneg g₁) hp'.le))
      (add_le_add_right (mul_le_mul_of_nonneg_left hpp.le (sq_nonneg g₁)) _)
    unfold TimeDivision.tinRate TimeDivision.noisePower T U δ
    dsimp [p, q] at h₁ h₂ ⊢
    linarith only [h₁, h₂, hε]
  refine ⟨p, q, δ, hp', hq', hpp, hqq, hd, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    (false_limit (sub_lt_self T hd)).eventually_lt_const hd,
    (false_limit (sub_lt_self U hd)).eventually_lt_const hd] with n hn h₁ h₂
  refine ⟨count (T - δ) n, count (U - δ) n, count_pos .., count_pos .., ?_, h₁.le, h₂.le⟩
  apply hr.trans
  rw [le_div_iff₀ (Nat.cast_pos.mpr hn : 0 < (n : ℝ)), mul_comm, mul_add]
  exact add_le_add (rate_lower _ n) (rate_lower _ n)

end
end TIN.MessageCount
