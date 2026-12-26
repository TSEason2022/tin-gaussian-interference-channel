import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The logarithmic condition in the symmetric case

This file proves the real-variable reduction of the test (16)–(17) to (9)
through (18). Here both users have power `P` and squared cross gain `q`.
The arguments concern the scalar tests themselves. No hypothesis about
entropy inequalities or the capacity of a channel is used.
-/

namespace TIN.Logarithmic

noncomputable section

/-- The function in (15), including its value at zero. -/
def phi (v : ℝ) : ℝ := if v = 0 then 0 else -Real.log (1 - v) / v - 1

@[simp] theorem phi_zero : phi 0 = 0 := by simp [phi]

/-- The expansion in (15), reindexed so the first term is v/2. -/
theorem phi_hasSum {v : ℝ} (hv : 0 ≤ v) (hv1 : v < 1) :
    HasSum (fun n : ℕ => v ^ (n + 1) / ((n : ℝ) + 2)) (phi v) := by
  rcases hv.eq_or_lt with h | h
  · subst v
    simp [hasSum_zero]
  have hsum : HasSum (fun n : ℕ => v ^ n / ((n : ℝ) + 1)) (-Real.log (1 - v) / v) := by
    have habs : |v| < 1 := by rwa [abs_of_nonneg hv]
    refine ((Real.hasSum_pow_div_log_of_abs_lt_one habs).div_const v).congr_fun ?_
    intro n
    rw [pow_succ, div_right_comm, mul_div_cancel_right₀ _ h.ne']
  have htail := (hasSum_nat_add_iff' 1).mpr hsum
  simpa [phi, h.ne', add_assoc, one_add_one_eq_two] using htail

/-- Strict increase follows from the linear term and the nondecreasing tail. -/
theorem phi_strictMonoOn : StrictMonoOn phi (Set.Ico 0 1) := by
  intro x hx y hy hxy
  refine hasSum_lt (i := 0) ?_ ?_ (phi_hasSum hx.1 hx.2) (phi_hasSum hy.1 hy.2)
  · intro n
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx.1 hxy.le _) (by positivity)
  · simpa using div_lt_div_of_pos_right hxy (show (0 : ℝ) < 2 by positivity)

theorem phi_pos {v : ℝ} (hv : 0 < v) (hv1 : v < 1) : 0 < phi v := by
  rw [← phi_zero]
  exact phi_strictMonoOn ⟨le_rfl, zero_lt_one⟩ ⟨hv.le, hv1⟩ hv


/-- The cap (16) at identical input fractions and ratios. -/
def cap (p z : ℝ) : ℝ :=
  min 1 ((phi p - phi (z * p)) / phi (z * p))

/-- The complete symmetric instance of the test preceding and including (17). -/
def comparison (p z : ℝ) : Prop :=
  z < 1 ∧ z < cap p z ∧ phi (z * p / cap p z) + phi (z * p) ≤ phi p

/-- The two-term inequality forces a strict ordering of the fractions. -/
theorem fractions_lt {p r : ℝ} (hp : 0 < p) (hp1 : p < 1) (hr : 0 < r) (hr1 : r < 1)
    (h : 2 * phi r ≤ phi p) : r < p := by
  by_contra! hle
  have hm := phi_strictMonoOn.monotoneOn ⟨hp.le, hp1⟩ ⟨hr.le, hr1⟩ hle
  linarith [phi_pos hr hr1]

/-- Conversely, the cap is exactly one whenever the two-term inequality holds. -/
theorem cap_eq_one {p z : ℝ} (hp : 0 < p) (hz : 0 < z) (hzp : z * p < 1)
    (h : 2 * phi (z * p) ≤ phi p) : cap p z = 1 := by
  apply min_eq_left
  rw [one_le_div (phi_pos (mul_pos hz hp) hzp)]
  linarith

/-- Equivalence of (16)–(17) and the two-term test. Both signal fractions
lie in (0,1). We do not assume that their ratio is below one. -/
theorem comparison_iff {p z : ℝ} (hp : 0 < p) (hp1 : p < 1) (hz : 0 < z)
    (hzp : z * p < 1) : comparison p z ↔ 2 * phi (z * p) ≤ phi p := by
  have hpos : 0 < z * p := mul_pos hz hp
  constructor
  · rintro ⟨_, hzc, htest⟩
    have hc := hz.trans hzc
    have hle : z * p ≤ z * p / cap p z := by
      rw [le_div_iff₀ hc]
      exact mul_le_of_le_one_right hpos.le (min_le_left _ _)
    have hlt : z * p / cap p z < p := by
      rw [div_lt_iff₀ hc, mul_comm p]
      exact mul_lt_mul_of_pos_right hzc hp
    have hm := phi_strictMonoOn.monotoneOn ⟨hpos.le, hzp⟩
      ⟨hpos.le.trans hle, hlt.trans hp1⟩ hle
    linarith
  · intro htest
    have hlt := fractions_lt hp hp1 hpos hzp htest
    have hz1 : z < 1 := by
      apply (mul_lt_mul_iff_left₀ hp).mp
      simpa using hlt
    unfold comparison
    rw [cap_eq_one hp hz hzp htest, div_one]
    exact ⟨hz1, hz1, by linarith⟩


/-- The scaled logarithmic form, also used in the definition of M. -/
theorem scaled_phi {m v : ℝ} (hm : 0 < m) (hv : 0 < v) :
    m * phi (m / (m + v)) = (m + v) * Real.log ((m + v) / v) - m := by
  have hden : 0 < m + v := add_pos hm hv
  have harg : 1 - m / (m + v) = ((m + v) / v)⁻¹ := by
    rw [inv_div]
    field_simp
    ring
  rw [phi, ite_eq_right (div_pos hm hden).ne', harg, Real.log_inv, neg_neg]
  field_simp

/-- Disturbance power and output power at symmetric input power P and squared gain q. -/
def B (P q : ℝ) : ℝ := 1 + q * P

def S (P q : ℝ) : ℝ := P + B P q

theorem B_pos {P q : ℝ} (hP : 0 < P) (hq : 0 < q) : 0 < B P q :=
  add_pos zero_lt_one (mul_pos hq hP)

theorem S_pos {P q : ℝ} (hP : 0 < P) (hq : 0 < q) : 0 < S P q :=
  add_pos hP (B_pos hP hq)

/-- Both fractions are in the domain of (15). -/
theorem fractions_mem {P q : ℝ} (hP : 0 < P) (hq : 0 < q) :
    P / S P q ∈ Set.Ioo (0 : ℝ) 1 ∧ q * P / B P q ∈ Set.Ioo (0 : ℝ) 1 := by
  have hB := B_pos hP hq
  have hS := S_pos hP hq
  refine ⟨⟨div_pos hP hS, (div_lt_one hS).mpr ?_⟩,
          ⟨div_pos (mul_pos hq hP) hB, (div_lt_one hB).mpr ?_⟩⟩
  · exact lt_add_of_pos_right _ hB
  · exact lt_add_of_pos_left _ zero_lt_one

/-- The product z p is the disturbance fraction π. -/
theorem ratio_mul_fraction {P q : ℝ} (hP : 0 < P) (hq : 0 < q) :
    q * S P q / B P q * (P / S P q) = q * P / B P q := by
  have hS := S_pos hP hq
  have hB := B_pos hP hq
  field_simp

/-- The logarithmic margin on the left in (18). -/
def F (P q : ℝ) : ℝ :=
  q * S P q * Real.log (S P q / B P q) - 2 * B P q * Real.log (B P q) + B P q - 1

/-- Equation (18), with both fractions evaluated at the actual powers. -/
theorem phi_identity {P q : ℝ} (hP : 0 < P) (hq : 0 < q) :
    F P q = q * P * (phi (P / S P q) - 2 * phi (q * P / B P q)) := by
  have ha : P * phi (P / S P q) = S P q * Real.log (S P q / B P q) - P :=
    scaled_phi hP (B_pos hP hq)
  have hb : q * P * phi (q * P / B P q) = B P q * Real.log (B P q) - q * P := by
    simpa only [B, add_comm (q * P) 1, div_one] using scaled_phi (mul_pos hq hP) zero_lt_one
  unfold F
  linarith only [congrArg (fun x : ℝ => q * x) ha, hb, show B P q = 1 + q * P from rfl]

/-- The sign of (18) is exactly the symmetric two-term test. -/
theorem F_nonneg_iff {P q : ℝ} (hP : 0 < P) (hq : 0 < q) :
    0 ≤ F P q ↔ 2 * phi (q * P / B P q) ≤ phi (P / S P q) := by
  rw [phi_identity hP hq, mul_nonneg_iff_of_pos_left (mul_pos hq hP), sub_nonneg]

/-- The exact scalar test in (16)–(17) specialized to the physical fractions. -/
theorem comparison_iff_F {P q : ℝ} (hP : 0 < P) (hq : 0 < q) :
    comparison (P / S P q) (q * S P q / B P q) ↔ 0 ≤ F P q := by
  obtain ⟨hp, hr⟩ := fractions_mem hP hq
  have hz := div_pos (mul_pos hq (S_pos hP hq)) (B_pos hP hq)
  have he := ratio_mul_fraction hP hq
  rw [comparison_iff hp.1 hp.2 hz (he.trans_lt hr.2), he, F_nonneg_iff hP hq]

/-- The inequality in (9), with the magnitude g rather than its square. -/
def logarithmic (P g : ℝ) : Prop :=
  2 * B P (g ^ 2) * Real.log (B P (g ^ 2)) - B P (g ^ 2) + 1 ≤
    g ^ 2 * (P + B P (g ^ 2)) * Real.log (1 + P / B P (g ^ 2))

/-- The margin in (18) is nonnegative exactly under (9), including g = 0. -/
theorem F_iff_logarithmic {P : ℝ} (hP : 0 < P) (g : ℝ) :
    0 ≤ F P (g ^ 2) ↔ logarithmic P g := by
  have hB : 0 < B P (g ^ 2) := by unfold B; positivity
  have harg : 1 + P / B P (g ^ 2) = S P (g ^ 2) / B P (g ^ 2) := by
    rw [S, add_div, div_self hB.ne', add_comm]
  unfold logarithmic F
  rw [harg]
  unfold S
  constructor <;> intro h <;> linarith only [h]

/-- Main reduction (16)–(17) ⇔ (9). Nonzero g is required for the
denominator in (16), exactly as in the statement of the weighted test. -/
theorem symmetric_specialization {P g : ℝ} (hP : 0 < P) (hg : g ≠ 0) :
    comparison (P / S P (g ^ 2)) (g ^ 2 * S P (g ^ 2) / B P (g ^ 2)) ↔
      logarithmic P g :=
  (comparison_iff_F hP (sq_pos_of_ne_zero hg)).trans (F_iff_logarithmic hP g)

/-- The claimed strict consequence of (9) is valid even at zero gain. -/
theorem logarithmic_implies_qB_lt_one {P g : ℝ} (hP : 0 < P) (h : logarithmic P g) :
    g ^ 2 * B P (g ^ 2) < 1 := by
  by_cases hg : g = 0
  · simp [hg]
  have hq := sq_pos_of_ne_zero hg
  have hz := ((symmetric_specialization hP hg).mpr h).1
  rw [div_lt_one (B_pos hP hq), S, mul_add] at hz
  linarith only [hz, show B P (g ^ 2) = 1 + g ^ 2 * P from rfl]

end

end TIN.Logarithmic
