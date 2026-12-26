import Mathlib.Algebra.Order.Round
import TIN.FixedPower
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Six-decimal enclosures for the Gaussian upper bounds

The margin J takes the squared gain as its argument. We bracket the positive
gain itself between exact half-unit endpoints. Each logarithm is reduced by
a power of two and bounded by six terms with a rigorous remainder.
-/

namespace TIN.TableGaussian
open TIN.FixedPower TIN.Gaussian

/-- A unique positive crossing with the strict signs on either side, in
the open rounding interval of radius half a unit in the sixth decimal. -/
def Rounded (f : ℝ → ℝ) (d : ℝ) : Prop :=
  ∃ g : ℝ, Crossing f g ∧ d - 1/2000000 < g ∧ g < d + 1/2000000

theorem rounded_of_signs {f : ℝ → ℝ} {r d : ℝ} (h : Crossing f r)
    (hd : 0 < d - 1/2000000) (hl : 0 < f (d - 1/2000000))
    (hu : f (d + 1/2000000) < 0) : Rounded f d := by
  refine ⟨r, h, ((h.test hd).mp hl.le).lt_of_ne ?_, ?_⟩
  · exact fun he => hl.ne' (he.symm ▸ h.zero)
  · exact lt_of_not_ge fun he => hu.not_ge ((h.test (by linarith)).mpr he)

/-- A signed argument permits the nearest power of two on either side of z. -/
theorem log_near {z : ℝ} (hz : 0 < z) (k : ℤ) :
    let r := (z - 2^k)/(z + 2^k)
    |1/2 * (Real.log z - (k : ℝ) * Real.log 2) -
      (r + r^3/3 + r^5/5 + r^7/7 + r^9/9 + r^11/11)| ≤ |r|^13/(1-r^2) := by
  let r := (z - 2^k)/(z + 2^k)
  have hk : 0 < (2 : ℝ)^k := by positivity
  have hsum : 0 < z + 2^k := add_pos hz hk
  have hr : |r| < 1 := abs_lt.mpr
    ⟨(lt_div_iff₀ hsum).mpr (by linarith), (div_lt_iff₀ hsum).mpr (by linarith)⟩
  have he : (1+r)/(1-r) = z/2^k := by
    rw [div_eq_div_iff (sub_pos.mpr (abs_lt.mp hr).2).ne' hk.ne']
    unfold r
    field_simp
    ring
  have h := Real.sum_range_sub_log_div_le hr 6
  rw [he, Real.log_div hz.ne' hk.ne', Real.log_zpow] at h
  norm_num [Finset.sum_range_succ] at h
  exact h

variable {f : ℝ → ℝ} {d g : ℝ}

theorem Rounded.unique (h : Rounded f d) : ∃! g : ℝ, 0 < g ∧ f g = 0 := by
  obtain ⟨_, hc, _⟩ := h
  exact hc.unique

theorem Rounded.interval (h : Rounded f d) (hg : 0 < g) (hz : f g = 0) :
    d - 1/2000000 < g ∧ g < d + 1/2000000 := by
  obtain ⟨r, hc, hl, hu⟩ := h
  have he : g = r := hc.unique.unique ⟨hg,hz⟩ ⟨hc.pos,hc.zero⟩
  exact he.symm ▸ And.intro hl hu

theorem Rounded.round_eq (h : Rounded f d) (hg : 0 < g) (hz : f g = 0)
    (k : ℤ) (hk : (k : ℝ) = 1000000 * d) : round (1000000 * g) = k := by
  obtain ⟨hl,hu⟩ := h.interval hg hz
  rw [round_eq_iff, Set.mem_Ico]
  constructor <;> linarith only [hl,hu,hk]

noncomputable section

private def approx (r : ℝ) := r + r^3/3 + r^5/5 + r^7/7 + r^9/9 + r^11/11

private def lower (z : ℝ) (k : ℤ) :=
  let r := (z - 2^k)/(z + 2^k)
  k * 0.6931471808 + 2 * (approx r - |r|^13/(1-r^2))

private def upper (z : ℝ) (k : ℤ) :=
  let r := (z - 2^k)/(z + 2^k)
  k * 0.6931471803 + 2 * (approx r + |r|^13/(1-r^2))

private theorem log_bounds {z : ℝ} (hz : 0 < z) {k : ℤ} (hk : k ≤ 0) :
    lower z k ≤ Real.log z ∧ Real.log z ≤ upper z k := by
  have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast hk
  obtain ⟨hl,hu⟩ := abs_le.mp (log_near hz k)
  unfold lower upper approx
  constructor
  · linarith only [hl, mul_le_mul_of_nonpos_left Real.log_two_lt_d9.le hk']
  · linarith only [hu, mul_le_mul_of_nonpos_left Real.log_two_gt_d9.le hk']

private def margin (P g : ℝ) (k : ℤ) (logBound : ℝ → ℤ → ℝ) :=
  let q := g ^ 2
  1 + logBound (S P q / B P q ^ 3) k - (1 + 2 * P) / (B P q * S P q)

private theorem margin_bounds {P : ℝ} (hP : 0 < P) (g : ℝ) {k : ℤ} (hk : k ≤ 0) :
    margin P g k lower ≤ J P (g ^ 2) ∧ J P (g ^ 2) ≤ margin P g k upper := by
  have h := log_bounds (show 0 < S P (g^2) / B P (g^2) ^ 3 by unfold S B; positivity) hk
  exact ⟨shift h.1, shift h.2⟩
where
  shift {l u : ℝ} (h : l ≤ u) :
      1 + l - (1 + 2 * P) / (B P (g^2) * S P (g^2)) ≤
      1 + u - (1 + 2 * P) / (B P (g^2) * S P (g^2)) := by gcongr

private theorem certify {P d : ℝ} (hP : 0 < P) (k : ℤ) (hk : k ≤ 0)
    (hd : 0 < d - 1/2000000)
    (hl : 0 < margin P (d - 1/2000000) k lower)
    (hu : margin P (d + 1/2000000) k upper < 0) :
    Rounded (fun g => J P (g^2)) d := by
  obtain ⟨r, hc, _⟩ := gaussian_squared hP
  exact rounded_of_signs hc.gain hd (hl.trans_le (margin_bounds hP _ hk).1)
    ((margin_bounds hP _ hk).2.trans_lt hu)

set_option maxHeartbeats 1000000 in
theorem row_1 : Rounded (fun g => J 1 (g^2)) 0.601799 := by
  apply certify (by norm_num) 0 <;> norm_num [margin, lower, upper, approx, S, B]

set_option maxHeartbeats 1000000 in
theorem row_10 : Rounded (fun g => J 10 (g^2)) 0.404201 := by
  apply certify (by norm_num) (-1) <;> norm_num [margin, lower, upper, approx, S, B]

set_option maxHeartbeats 1000000 in
theorem row_100 : Rounded (fun g => J 100 (g^2)) 0.222176 := by
  apply certify (by norm_num) (-1) <;> norm_num [margin, lower, upper, approx, S, B]

set_option maxHeartbeats 1000000 in
theorem row_1000 : Rounded (fun g => J 1000 (g^2)) 0.111100 := by
  apply certify (by norm_num) (-1) <;> norm_num [margin, lower, upper, approx, S, B]

set_option maxHeartbeats 1000000 in
theorem row_10000 : Rounded (fun g => J 10000 (g^2)) 0.053315 := by
  apply certify (by norm_num) (-1) <;> norm_num [margin, lower, upper, approx, S, B]

/-- All five positive roots are unique; their enclosures use strict
half-unit bounds, so no convention about ties is needed. -/
theorem table :
    Rounded (fun g => J 1 (g^2)) 0.601799 ∧
    Rounded (fun g => J 10 (g^2)) 0.404201 ∧
    Rounded (fun g => J 100 (g^2)) 0.222176 ∧
    Rounded (fun g => J 1000 (g^2)) 0.111100 ∧
    Rounded (fun g => J 10000 (g^2)) 0.053315 :=
  ⟨row_1, row_10, row_100, row_1000, row_10000⟩

/-- The rounded number is the endpoint of the full interval of gains
for which the Gaussian diagonal power-allocation inequality holds. -/
def Entry (P : ℝ) (k : ℤ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ J P (r^2) = 0 ∧
    (∀ g : ℝ, 0 ≤ g → (0 ≤ J P (g^2) ↔ g ≤ r)) ∧
    (∀ g : ℝ, 0 ≤ g → (DiagonalBound P (g^2) ↔ g ≤ r)) ∧
    round (1000000 * r) = k

private theorem entry {P d : ℝ} {k : ℤ} (hp : 0 < P)
    (h : Rounded (fun g => J P (g^2)) d) (hk : (k : ℝ) = 1000000 * d) :
    Entry P k := by
  obtain ⟨_,r,_,_,_,_,hc,_,ht⟩ := thresholds hp
  exact ⟨r,hc.pos,hc.zero,ht,fun g hg => (diagonal_bound_iff hp (sq_nonneg g)).trans (ht g hg),
    h.round_eq hc.pos hc.zero k hk⟩

/-- The last numerical column, in millionths of the gain magnitude. -/
theorem roundings :
    Entry 1 601799 ∧ Entry 10 404201 ∧ Entry 100 222176 ∧
      Entry 1000 111100 ∧ Entry 10000 53315 :=
  ⟨entry (by norm_num) row_1 (by norm_num),
   entry (by norm_num) row_10 (by norm_num),
   entry (by norm_num) row_100 (by norm_num),
   entry (by norm_num) row_1000 (by norm_num),
   entry (by norm_num) row_10000 (by norm_num)⟩

set_option maxHeartbeats 1000000 in
/-- The additional power in the supplementary certificate, outside Table I. -/
theorem supplementary_tenth : Rounded (fun g => J 0.1 (g^2)) 0.690723 := by
  apply certify (by norm_num) 0 <;> norm_num [margin, lower, upper, approx, S, B]

end
end TIN.TableGaussian
