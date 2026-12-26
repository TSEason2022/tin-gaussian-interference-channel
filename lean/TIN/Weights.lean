import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Eliminating the normalized weights

This file concerns the scalar inequalities only. The analytical ingredients for
the paper's logarithmic function are derived from the convergent power series.
No entropy comparison or coding theorem is assumed or proved here.
-/

namespace TIN.Weights

open Finset

noncomputable section

/-- The paper's function on the positive unit interval, extended by zero at zero. -/
def phi (v : ℝ) : ℝ := if v = 0 then 0 else -Real.log (1 - v) / v - 1

/-- Term indexed by n = k − 1 in the positive power series for φ. -/
private def term (x : ℝ) (n : ℕ) : ℝ := x ^ (n + 1) / ((n : ℝ) + 2)

private lemma term_mul (d x : ℝ) (n : ℕ) :
    term (d * x) n = d ^ (n + 1) * term x n := by
  rw [term, term, mul_pow, mul_div_assoc]

private lemma hasSum_term {v : ℝ} (hv : 0 < v) (hv' : v < 1) :
    HasSum (term v) (phi v) := by
  have hs : HasSum (fun n : ℕ => v ^ n / ((n : ℝ) + 1)) (-Real.log (1 - v) / v) := by
    have h := Real.hasSum_pow_div_log_of_abs_lt_one (show |v| < 1 by rwa [abs_of_pos hv])
    refine (h.div_const v).congr_fun fun n => ?_
    rw [pow_succ, div_right_comm, mul_div_cancel_right₀ _ hv.ne']
  unfold term
  simpa [phi, hv.ne', add_assoc, one_add_one_eq_two] using (hasSum_nat_add_iff' 1).mpr hs

theorem phi_pos {v : ℝ} (hv : 0 < v) (hv' : v < 1) : 0 < phi v := by
  have h := Real.log_lt_sub_one_of_pos (sub_pos.mpr hv') (by linarith)
  simp only [phi, hv.ne', ↓reduceIte]
  rw [sub_pos, lt_div_iff₀ hv]
  linarith

/-- The convexity consequence needed below, proved term by term. -/
theorem phi_scale {v d : ℝ} (hv : 0 < v) (hv' : v < 1) (hd : 0 < d) (hd' : d ≤ 1) :
    phi (d * v) ≤ d * phi v := by
  have hdv := (mul_le_of_le_one_left hv.le hd').trans_lt hv'
  refine hasSum_le ?_ (hasSum_term (mul_pos hd hv) hdv) ((hasSum_term hv hv').mul_left d)
  intro i
  rw [term_mul]
  have hpow : d ^ (i + 1) ≤ d := by
    simpa using pow_le_pow_of_le_one hd.le hd' (Nat.succ_le_succ (Nat.zero_le i))
  exact mul_le_mul_of_nonneg_right hpow (by unfold term; positivity)

/-- Weighted covariance of two decreasing sequences is nonnegative.
We use the form without division so that the empty partial sum is allowed. -/
private lemma covariance (s : Finset ℕ) (w a b : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ha : Antitone a) (hb : Antitone b) :
    (∑ i ∈ s, a i * w i) * (∑ i ∈ s, b i * w i) ≤
    (∑ i ∈ s, a i * (b i * w i)) * (∑ i ∈ s, w i) := by
  have h : ∀ i j, a i * w i * (b j * w j) + b i * w i * (a j * w j) ≤
      a i * (b i * w i) * w j + w i * (a j * (b j * w j)) := by
    intro i j
    have hdiff : 0 ≤ (a i - a j) * (b i - b j) := by
      rcases le_total i j with hij | hji
      · exact mul_nonneg (sub_nonneg.mpr (ha hij)) (sub_nonneg.mpr (hb hij))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (ha hji))
          (sub_nonpos.mpr (hb hji))
    linarith only [mul_nonneg hdiff (mul_nonneg (hw i) (hw j))]
  have hsum := Finset.sum_le_sum (s := s) fun i _ =>
    Finset.sum_le_sum (s := s) fun j _ => h i j
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hsum
  linarith only [hsum]

/-- The ratio property for ordered signal fractions, including equality. -/
theorem phi_ratio {x y z : ℝ} (hy : 0 < y) (hyx : y ≤ x) (hx : x < 1)
    (hz : 0 < z) (hz' : z < 1) :
    phi (z * x) / phi x ≤ phi (z * y) / phi y := by
  have hx0 := hy.trans_le hyx
  have hy1 := hyx.trans_lt hx
  have hzx := (mul_lt_of_lt_one_left hx0 hz').trans hx
  have hzy := (mul_lt_of_lt_one_left hy hz').trans hy1
  rw [div_le_div_iff₀ (phi_pos hx0 hx) (phi_pos hy hy1)]
  apply le_of_tendsto_of_tendsto'
    ((hasSum_term (mul_pos hz hx0) hzx).tendsto_sum_nat.mul (hasSum_term hy hy1).tendsto_sum_nat)
    ((hasSum_term (mul_pos hz hy) hzy).tendsto_sum_nat.mul (hasSum_term hx0 hx).tendsto_sum_nat)
  intro n
  let q := y / x
  have hq : 0 < q := div_pos hy hx0
  have hq' : q ≤ 1 := (div_le_one hx0).mpr hyx
  have hqmul : q * x = y := div_mul_cancel₀ y hx0.ne'
  have h := covariance (range n) (term x) (fun i => z ^ (i + 1)) (fun i => q ^ (i + 1))
    (fun _ => by unfold term; positivity)
    (fun _ _ hij => pow_le_pow_of_le_one hz.le hz'.le (Nat.succ_le_succ hij))
    (fun _ _ hij => pow_le_pow_of_le_one hq.le hq' (Nat.succ_le_succ hij))
  simp only [← term_mul, hqmul] at h
  exact h


/-- The normalized pair of inequalities (29), including both weight intervals. -/
def normalized (p₁ p₂ z₁ z₂ r₁ r₂ : ℝ) : Prop :=
  z₁ < r₁ ∧ r₁ ≤ 1 ∧ z₂ < r₂ ∧ r₂ ≤ 1 ∧
  phi (z₂ * p₁ / r₂) + r₁ * phi (z₁ * p₁) ≤ phi p₁ ∧
  phi (z₁ * p₂ / r₁) + r₂ * phi (z₂ * p₂) ≤ phi p₂

/-- The cap on the second weight, equation (16). -/
def cap (p₂ z₁ z₂ : ℝ) : ℝ :=
  min 1 ((phi p₂ - phi (z₁ * p₂)) / phi (z₂ * p₂))

/-- The test (17), with its domain restrictions. -/
def closedTest (p₁ p₂ z₁ z₂ : ℝ) : Prop :=
  z₁ < 1 ∧ z₂ < 1 ∧ z₂ < cap p₂ z₁ z₂ ∧
  phi (z₂ * p₁ / cap p₂ z₁ z₂) + phi (z₁ * p₁) ≤ phi p₁

/-- Factorization behind (30), with every division taken at a positive weight. -/
theorem elimination_identity {χ₁ χ₂ r : ℝ} (hr : 0 < r) :
    (1 - χ₁) * (1 - χ₂) - (1 - r * χ₁) * (1 - χ₂ / r) =
      (1 - r) * (χ₂ / r - χ₁) := by
  field_simp
  ring

/-- Algebraic step of (30) after applying the scaling inequality at the second row. -/
theorem elimination_bound {χ₁ χ₂ r δ : ℝ} (hx : 0 ≤ χ₁) (hxy : χ₁ ≤ χ₂) (hy : χ₂ < 1)
    (hr : 0 < r) (hr' : r ≤ 1) (hδ : δ ≤ (1 - χ₂ / r) / (1 - χ₂)) :
    δ ≤ 1 ∧ δ * (1 - r * χ₁) ≤ 1 - χ₁ := by
  have hden := sub_pos.mpr hy
  have hdiv : χ₂ ≤ χ₂ / r := (le_div_iff₀ hr).mpr (mul_le_of_le_one_right (hx.trans hxy) hr')
  have hleft := sub_nonneg.mpr ((mul_le_of_le_one_left hx hr').trans (hxy.trans hy.le))
  constructor
  · exact hδ.trans ((div_le_one hden).mpr (sub_le_sub_left hdiv 1))
  apply le_of_mul_le_mul_right _ hden
  calc
    δ * (1 - r * χ₁) * (1 - χ₂) = δ * (1 - χ₂) * (1 - r * χ₁) := by ring
    _ ≤ (1 - χ₂ / r) * (1 - r * χ₁) :=
      mul_le_mul_of_nonneg_right ((le_div_iff₀ hden).mp hδ) hleft
    _ ≤ (1 - χ₁) * (1 - χ₂) := by
      rw [mul_comm (1 - χ₂ / r), ← sub_nonneg, elimination_identity hr]
      exact mul_nonneg (sub_nonneg.mpr hr') (sub_nonneg.mpr (hxy.trans hdiv))

private lemma scaled_fraction {p z r : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hz : 0 < z) (hzr : z < r) : 0 < z * p / r ∧ z * p / r < 1 := by
  have hr := hz.trans hzr
  exact ⟨div_pos (mul_pos hz hp) hr,
    (div_lt_one hr).mpr ((mul_lt_of_lt_one_right hz hp').trans hzr)⟩

/-- The second row supplies the upper bound on δ when the cap is strictly below one. -/
private lemma delta_upper {p z u r s : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hz : 0 < z) (hzr : z < r) (hr : r ≤ 1)
    (hcap : cap p z u < 1)
    (hrow : phi (z * p / r) + s * phi (u * p) ≤ phi p) :
    s / cap p z u ≤ (1 - phi (z * p) / phi p / r) / (1 - phi (z * p) / phi p) := by
  have hr0 := hz.trans hzr
  have hp0 := phi_pos hp hp'
  have hdiff : phi (z * p) < phi p :=
    (phi_scale hp hp' hz (hzr.le.trans hr)).trans_lt
      (mul_lt_of_lt_one_left hp0 (hzr.trans_le hr))
  have hden := sub_pos.mpr hdiff
  have hcap' : cap p z u = (phi p - phi (z * p)) / phi (u * p) := by
    have h := (min_lt_iff.mp hcap).resolve_left (lt_irrefl _)
    exact min_eq_right h.le
  obtain ⟨hv, hv'⟩ := scaled_fraction hp hp' hz hzr
  have hs := phi_scale hv hv' hr0 hr
  rw [mul_div_cancel₀ _ hr0.ne'] at hs
  have ht : phi (z * p) / r + s * phi (u * p) ≤ phi p := by
    have h := (div_le_iff₀ hr0).mpr (hs.trans_eq (mul_comm _ _))
    exact (add_le_add_left h _).trans hrow
  rw [hcap', div_div_eq_mul_div]
  apply (le_div_iff₀ (sub_pos.mpr ((div_lt_one hp0).mpr hdiff))).mpr
  rw [show 1 - phi (z * p) / phi p = (phi p - phi (z * p)) / phi p by
    rw [sub_div, div_self hp0.ne'], ← mul_div_assoc, div_mul_cancel₀ _ hden.ne',
    div_right_comm (phi (z * p))]
  rw [le_sub_iff_add_le', ← add_div, div_le_one hp0]
  exact ht


/-- At cap one, the second row at weights (1,1) implies the first row. -/
private lemma both_full {p₁ p₂ z₁ z₂ : ℝ}
    (h₂ : 0 < p₂) (hord : p₂ ≤ p₁) (h₁ : p₁ < 1)
    (hz₁ : 0 < z₁) (hz₁' : z₁ < 1) (hz₂ : 0 < z₂) (hz₂' : z₂ < 1)
    (hc : cap p₂ z₁ z₂ = 1) :
    phi (z₂ * p₁) + phi (z₁ * p₁) ≤ phi p₁ := by
  have h₂' := hord.trans_lt h₁
  have hf₁ := phi_pos (h₂.trans_le hord) h₁
  have hf₂ := phi_pos h₂ h₂'
  have hpos := phi_pos (mul_pos hz₂ h₂) ((mul_lt_of_lt_one_left h₂ hz₂').trans h₂')
  have h : 1 ≤ (phi p₂ - phi (z₁ * p₂)) / phi (z₂ * p₂) :=
    hc.symm.le.trans (min_le_right _ _)
  have hr := add_le_add (phi_ratio h₂ hord h₁ hz₂ hz₂') (phi_ratio h₂ hord h₁ hz₁ hz₁')
  rw [← add_div, ← add_div] at hr
  exact (div_le_one hf₁).mp (hr.trans ((div_le_one hf₂).mpr
    (le_sub_iff_add_le.mp ((one_le_div hpos).mp h))))

/-- From arbitrary feasible weights to (16)–(17). In particular, every feasible
second weight lies below the cap, even when the first weight is not saturated. -/
theorem eliminate {p₁ p₂ z₁ z₂ r₁ r₂ : ℝ}
    (h₂ : 0 < p₂) (hord : p₂ ≤ p₁) (h₁ : p₁ < 1)
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂)
    (h : normalized p₁ p₂ z₁ z₂ r₁ r₂) :
    r₂ ≤ cap p₂ z₁ z₂ ∧ closedTest p₁ p₂ z₁ z₂ := by
  obtain ⟨hr₁, hr₁', hr₂, hr₂', hrow₁, hrow₂⟩ := h
  have hz₁' := hr₁.trans_le hr₁'
  have hz₂' := hr₂.trans_le hr₂'
  have h₁₀ := h₂.trans_le hord
  have h₂₁ := hord.trans_lt h₁
  have hf₁ := phi_pos h₁₀ h₁
  have hf₂ := phi_pos h₂ h₂₁
  have hpos := phi_pos (mul_pos hz₂ h₂) ((mul_lt_of_lt_one_left h₂ hz₂').trans h₂₁)
  have hdif := (phi_scale h₂ h₂₁ hz₁ hz₁'.le).trans_lt (mul_lt_of_lt_one_left hf₂ hz₁')
  have hcap : 0 < cap p₂ z₁ z₂ := lt_min zero_lt_one (div_pos (sub_pos.mpr hdif) hpos)
  rcases (show cap p₂ z₁ z₂ ≤ 1 from min_le_left _ _).eq_or_lt with hc | hc
  · refine ⟨hr₂'.trans hc.ge, hz₁', hz₂', hz₂'.trans_eq hc.symm, ?_⟩
    rw [hc, div_one]
    exact both_full h₂ hord h₁ hz₁ hz₁' hz₂ hz₂' hc
  have hχ₁ := div_pos (phi_pos (mul_pos hz₁ h₁₀) ((mul_lt_of_lt_one_left h₁₀ hz₁').trans h₁)) hf₁
  have hχ₂ := (div_lt_one hf₂).mpr hdif
  have hχ := phi_ratio h₂ hord h₁ hz₁ hz₁'
  have hδ := delta_upper h₂ h₂₁ hz₁ hr₁ hr₁' hc hrow₂
  obtain ⟨hd, hbalance⟩ := elimination_bound hχ₁.le hχ hχ₂ (hz₁.trans hr₁) hr₁' hδ
  have hr₂c := (div_le_one hcap).mp hd
  refine ⟨hr₂c, hz₁', hz₂', hr₂.trans_le hr₂c, ?_⟩
  obtain ⟨hv, hv'⟩ := scaled_fraction h₁₀ h₁ hz₂ hr₂
  have hd0 := div_pos (hz₂.trans hr₂) hcap
  have hs := phi_scale hv hv' hd0 hd
  rw [div_mul_eq_mul_div, mul_div_cancel₀ _ (hz₂.trans hr₂).ne'] at hs
  have hrow : phi (z₂ * p₁ / r₂) / phi p₁ ≤ 1 - r₁ * (phi (z₁ * p₁) / phi p₁) := by
    rw [le_sub_iff_add_le, ← mul_div_assoc, ← add_div, div_le_one hf₁]
    exact hrow₁
  have hfinal := (div_le_div_of_nonneg_right hs hf₁.le).trans
    (by rw [mul_div_assoc]; exact (mul_le_mul_of_nonneg_left hrow hd0.le).trans hbalance :
      r₂ / cap p₂ z₁ z₂ * phi (z₂ * p₁ / r₂) / phi p₁ ≤ 1 - phi (z₁ * p₁) / phi p₁)
  rwa [le_sub_iff_add_le, ← add_div, div_le_one hf₁] at hfinal

/-- The test constructs explicit feasible weights (1, cap). -/
theorem canonical {p₁ p₂ z₁ z₂ : ℝ}
    (h₂ : 0 < p₂) (h₂' : p₂ < 1) (hz₂ : 0 < z₂)
    (h : closedTest p₁ p₂ z₁ z₂) :
    normalized p₁ p₂ z₁ z₂ 1 (cap p₂ z₁ z₂) := by
  obtain ⟨hz₁', hz₂', hcap, hfirst⟩ := h
  have hpos := phi_pos (mul_pos hz₂ h₂) ((mul_lt_of_lt_one_left h₂ hz₂').trans h₂')
  refine ⟨hz₁', le_rfl, hcap, min_le_left _ _, by rwa [one_mul], ?_⟩
  rw [div_one, ← le_sub_iff_add_le', ← le_div_iff₀ hpos]
  exact min_le_right _ _

/-- Equivalence of existence in (29) and the closed test (16)–(17), for the
explicit logarithmic φ of (15). No shape assumptions on φ are needed. -/
theorem normalized_iff {p₁ p₂ z₁ z₂ : ℝ}
    (h₂ : 0 < p₂) (hord : p₂ ≤ p₁) (h₁ : p₁ < 1)
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) :
    (∃ r₁ r₂, normalized p₁ p₂ z₁ z₂ r₁ r₂) ↔ closedTest p₁ p₂ z₁ z₂ := by
  constructor
  · rintro ⟨r₁, r₂, h⟩
    exact (eliminate h₂ hord h₁ hz₁ hz₂ h).2
  · intro h
    exact ⟨1, cap p₂ z₁ z₂, canonical h₂ (hord.trans_lt h₁) hz₂ h⟩


/-- The bound (28) on a single row, with π written as z p. -/
def rowBound (p z b : ℝ) : ℝ :=
  min (1 / z) ((phi p - phi (p / (1 + b))) / (z * phi (z * p)))

/-- Two scalar bounds (28) together with the cross-coefficient constraints.
The positive b's are the regime in which the single-row bound applies.
The inequalities imply zᵢ < 1 whenever zᵢ > 0. -/
def coefficients (p₁ p₂ z₁ z₂ a₁ a₂ b₁ b₂ : ℝ) : Prop :=
  0 < b₁ ∧ 0 < b₂ ∧ 1 + b₂ ≤ a₁ ∧ 1 + b₁ ≤ a₂ ∧
  a₁ ≤ rowBound p₁ z₁ b₁ ∧ a₂ ≤ rowBound p₂ z₂ b₂

/-- Express the admissible a's in terms of the normalized weight z a. -/
theorem rowBound_iff {p z a b : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hz : 0 < z) (hz' : z < 1) :
    a ≤ rowBound p z b ↔
      z * a ≤ 1 ∧ phi (p / (1 + b)) + (z * a) * phi (z * p) ≤ phi p := by
  have hφ := phi_pos (mul_pos hz hp) ((mul_lt_of_lt_one_left hp hz').trans hp')
  rw [rowBound, le_min_iff, le_div_iff₀ hz, le_div_iff₀ (mul_pos hz hφ),
    mul_comm a z, le_sub_iff_add_le', ← mul_assoc a z, mul_comm a z]

/-- Decreasing aᵢ to 1 + bⱼ and normalizing gives (29). -/
theorem normalize {p₁ p₂ z₁ z₂ a₁ a₂ b₁ b₂ : ℝ}
    (hp₁ : 0 < p₁) (hp₁' : p₁ < 1) (hp₂ : 0 < p₂) (hp₂' : p₂ < 1)
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂)
    (h : coefficients p₁ p₂ z₁ z₂ a₁ a₂ b₁ b₂) :
    normalized p₁ p₂ z₁ z₂ (z₁ * (1 + b₂)) (z₂ * (1 + b₁)) := by
  obtain ⟨hb₁, hb₂, ha₁, ha₂, hw₁, hw₂⟩ := h
  have h₁ := ha₁.trans hw₁
  have h₂ := ha₂.trans hw₂
  have hz₁' : z₁ < 1 := by
    have t : 1 < 1 / z₁ := (lt_add_of_pos_right _ hb₂).trans_le (h₁.trans (min_le_left _ _))
    exact (one_lt_div hz₁).mp t
  have hz₂' : z₂ < 1 := by
    have t : 1 < 1 / z₂ := (lt_add_of_pos_right _ hb₁).trans_le (h₂.trans (min_le_left _ _))
    exact (one_lt_div hz₂).mp t
  obtain ⟨hu₁, hv₁⟩ := (rowBound_iff hp₁ hp₁' hz₁ hz₁').mp h₁
  obtain ⟨hu₂, hv₂⟩ := (rowBound_iff hp₂ hp₂' hz₂ hz₂').mp h₂
  refine ⟨lt_mul_of_one_lt_right hz₁ (lt_add_of_pos_right _ hb₂), hu₁,
    lt_mul_of_one_lt_right hz₂ (lt_add_of_pos_right _ hb₁), hu₂, ?_, ?_⟩
  · rwa [mul_div_mul_left _ _ hz₂.ne']
  · rwa [mul_div_mul_left _ _ hz₁.ne']

/-- Every feasible pair in (29) gives explicit coefficients in (28). -/
theorem recover {p₁ p₂ z₁ z₂ r₁ r₂ : ℝ}
    (hp₁ : 0 < p₁) (hp₁' : p₁ < 1) (hp₂ : 0 < p₂) (hp₂' : p₂ < 1)
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂)
    (h : normalized p₁ p₂ z₁ z₂ r₁ r₂) :
    coefficients p₁ p₂ z₁ z₂ (r₁ / z₁) (r₂ / z₂) (r₂ / z₂ - 1) (r₁ / z₁ - 1) := by
  obtain ⟨hr₁, hr₁', hr₂, hr₂', hrow₁, hrow₂⟩ := h
  refine ⟨sub_pos.mpr ((one_lt_div hz₂).mpr hr₂),
    sub_pos.mpr ((one_lt_div hz₁).mpr hr₁), by linarith, by linarith, ?_, ?_⟩
  · rw [rowBound_iff hp₁ hp₁' hz₁ (hr₁.trans_le hr₁'), mul_div_cancel₀ _ hz₁.ne',
      add_sub_cancel, div_div_eq_mul_div, mul_comm p₁ z₂]
    exact ⟨hr₁', hrow₁⟩
  · rw [rowBound_iff hp₂ hp₂' hz₂ (hr₂.trans_le hr₂'), mul_div_cancel₀ _ hz₂.ne',
      add_sub_cancel, div_div_eq_mul_div, mul_comm p₂ z₁]
    exact ⟨hr₂', hrow₂⟩

/-- From the two single-row scalar bounds (28) all the way to (16)–(17).
The forward implication derives the two strict gain-ratio restrictions.
The reverse implication takes a₁ = 1/z₁ and a₂ = cap/z₂. -/
theorem coefficients_iff {p₁ p₂ z₁ z₂ : ℝ}
    (h₂ : 0 < p₂) (hord : p₂ ≤ p₁) (h₁ : p₁ < 1)
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) :
    (∃ a₁ a₂ b₁ b₂, coefficients p₁ p₂ z₁ z₂ a₁ a₂ b₁ b₂) ↔
      closedTest p₁ p₂ z₁ z₂ := by
  have hp₁ := h₂.trans_le hord
  have hp₂' := hord.trans_lt h₁
  constructor
  · rintro ⟨a₁, a₂, b₁, b₂, h⟩
    exact (eliminate h₂ hord h₁ hz₁ hz₂ (normalize hp₁ h₁ h₂ hp₂' hz₁ hz₂ h)).2
  · intro h
    exact ⟨_, _, _, _, recover hp₁ h₁ h₂ hp₂' hz₁ hz₂ (canonical h₂ hp₂' hz₂ h)⟩

end

end TIN.Weights
