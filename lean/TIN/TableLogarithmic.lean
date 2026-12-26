import TIN.TableGaussian

/-!
# Six-decimal rounding of the logarithmic thresholds

We evaluate the original logarithmic margin at the two half-unit
endpoints around each printed gain. The range reduction uses the
nearest powers of two for S/B and B separately. The six odd terms
and the geometric remainder come from TableGaussian.log_near.
The strict signs and uniqueness exclude both rounding ties.
-/

namespace TIN.TableLogarithmic
noncomputable section
open Logarithmic FixedPower TableGaussian

/-- The lower or upper endpoint for log z, for sign −1 or +1. -/
private def bound (z : ℝ) (j : ℕ) (b sign : ℝ) : ℝ :=
  let r := (z - 2^j) / (z + 2^j)
  j * b + 2 * ((r + r^3/3 + r^5/5 + r^7/7 + r^9/9 + r^11/11) +
    sign * (|r|^13 / (1 - r^2)))

private def lo (z : ℝ) (j : ℕ) := bound z j 0.6931471803 (-1)
private def hi (z : ℝ) (j : ℕ) := bound z j 0.6931471808 1

private theorem bounds {z : ℝ} (hz : 0 < z) (j : ℕ) :
    lo z j ≤ Real.log z ∧ Real.log z ≤ hi z j := by
  have h := log_near hz (j : ℤ)
  simp only [zpow_natCast,Int.cast_natCast] at h
  obtain ⟨hl,hu⟩ := abs_le.mp h
  have h₁ := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) j)
  have h₂ := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) j)
  unfold lo hi bound
  dsimp only
  constructor
  · linarith only [hl,h₁]
  · linarith only [hu,h₂]

/-- Range-reduced rational tests of the margin at a gain g. -/
private def lower (P g : ℝ) (i j : ℕ) : ℝ :=
  let q := g^2
  q * S P q * lo (S P q / B P q) i - 2 * B P q * hi (B P q) j + B P q - 1

private def upper (P g : ℝ) (i j : ℕ) : ℝ :=
  let q := g^2
  q * S P q * hi (S P q / B P q) i - 2 * B P q * lo (B P q) j + B P q - 1

private theorem enclose {P g : ℝ} (hp : 0 < P) (hg : 0 < g) (i j : ℕ) :
    lower P g i j ≤ F P (g^2) ∧ F P (g^2) ≤ upper P g i j := by
  have hb := B_pos hp (sq_pos_of_pos hg)
  have hs : 0 < S P (g^2) := add_pos hp hb
  have h₁ := bounds (div_pos hs hb) i
  have h₂ := bounds hb j
  have hq := mul_nonneg (sq_nonneg g) hs.le
  have hB : 0 ≤ 2 * B P (g^2) := by positivity
  unfold lower upper F
  constructor
  · exact sub_le_sub (add_le_add (sub_le_sub (mul_le_mul_of_nonneg_left h₁.1 hq)
      (mul_le_mul_of_nonneg_left h₂.2 hB)) le_rfl) le_rfl
  · exact sub_le_sub (add_le_add (sub_le_sub (mul_le_mul_of_nonneg_left h₁.2 hq)
      (mul_le_mul_of_nonneg_left h₂.1 hB)) le_rfl) le_rfl

private theorem rounded {P d : ℝ} (hp : 0 < P) (hd : 0 < d - 1/2000000)
    (i j : ℕ) (hl : 0 < lower P (d - 1/2000000) i j)
    (hu : upper P (d + 1/2000000) i j < 0) :
    Rounded (fun g => F P (g^2)) d := by
  obtain ⟨_,h,_⟩ := logarithmic_squared hp
  exact rounded_of_signs h.gain hd (hl.trans_le (enclose hp hd i j).1)
    ((enclose hp (by linarith : 0 < d + 1/2000000) i j).2.trans_lt hu)

set_option maxHeartbeats 2000000 in
theorem row_1 : Rounded (fun g => F 1 (g^2)) 0.581035 := by
  refine rounded (by norm_num) (by norm_num) 1 0 ?_ ?_ <;>
    norm_num [lower, upper, S, B, lo, hi, bound]

set_option maxHeartbeats 2000000 in
theorem row_10 : Rounded (fun g => F 10 (g^2)) 0.380067 := by
  refine rounded (by norm_num) (by norm_num) 2 1 ?_ ?_ <;>
    norm_num [lower, upper, S, B, lo, hi, bound]

set_option maxHeartbeats 2000000 in
theorem row_100 : Rounded (fun g => F 100 (g^2)) 0.209350 := by
  refine rounded (by norm_num) (by norm_num) 4 2 ?_ ?_ <;>
    norm_num [lower, upper, S, B, lo, hi, bound]

set_option maxHeartbeats 2000000 in
theorem row_1000 : Rounded (fun g => F 1000 (g^2)) 0.106329 := by
  refine rounded (by norm_num) (by norm_num) 6 4 ?_ ?_ <;>
    norm_num [lower, upper, S, B, lo, hi, bound]

set_option maxHeartbeats 2000000 in
theorem row_10000 : Rounded (fun g => F 10000 (g^2)) 0.051829 := by
  refine rounded (by norm_num) (by norm_num) 8 5 ?_ ?_ <;>
    norm_num [lower, upper, S, B, lo, hi, bound]

/-- Table I, the five logarithmic thresholds and their rounding intervals. -/
theorem table :
    Rounded (fun g => F 1 (g^2)) 0.581035 ∧
    Rounded (fun g => F 10 (g^2)) 0.380067 ∧
    Rounded (fun g => F 100 (g^2)) 0.209350 ∧
    Rounded (fun g => F 1000 (g^2)) 0.106329 ∧
    Rounded (fun g => F 10000 (g^2)) 0.051829 :=
  ⟨row_1, row_10, row_100, row_1000, row_10000⟩

/-- The gain is the endpoint of the entire logarithmic interval.
The integer k records the gain in millionths. -/
def Entry (P : ℝ) (k : ℤ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ F P (r^2) = 0 ∧
    (∀ g : ℝ, 0 ≤ g → (logarithmic P g ↔ g ≤ r)) ∧ round (1000000 * r) = k

private theorem entry {P d : ℝ} {k : ℤ} (hp : 0 < P)
    (h : Rounded (fun g => F P (g^2)) d) (hk : (k : ℝ) = 1000000 * d) :
    Entry P k := by
  obtain ⟨r, _, hr, _, _, hc, _, ht, _⟩ := thresholds hp
  exact ⟨r,hr,hc.zero,ht,h.round_eq hr hc.zero k hk⟩

/-- The five displayed nearest integers after multiplying each threshold by 10⁶. -/
theorem roundings :
    Entry 1 581035 ∧ Entry 10 380067 ∧ Entry 100 209350 ∧
      Entry 1000 106329 ∧ Entry 10000 51829 :=
  ⟨entry (by norm_num) row_1 (by norm_num),
    entry (by norm_num) row_10 (by norm_num),
    entry (by norm_num) row_100 (by norm_num),
    entry (by norm_num) row_1000 (by norm_num),
    entry (by norm_num) row_10000 (by norm_num)⟩

end
end TIN.TableLogarithmic

