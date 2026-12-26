import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar part of the sharp entropy comparison

We prove the integral in (21), the logarithmic bridge (22), the deterministic affine test in
(24)–(25), and the Gaussian reference variance calculation.  The
nonnegative scalar `d` below represents the remaining divergence in
(25).  Passage to arbitrary random inputs requires additional analytic
arguments.  No entropy identity or variational principle is postulated.
-/

namespace TIN.Sharp

noncomputable section

/-- The function in (20) as a function of the noise variance. -/
def M (m v : ℝ) : ℝ := (m + v) * Real.log (1 + m / v) - m

/-- Twice the reference cost per coordinate at zero input. -/
def h0 (m : ℝ) : ℝ := Real.log (1 + m) - m / (1 + m)

/-- Twice the optimized weighted cost per coordinate at zero input. -/
def H (m t k : ℝ) : ℝ :=
  (1 + k) * Real.log (1 + m / (t + t / k)) - k * Real.log (1 + m / t)

/-- The reference variance in (25). -/
def v0 (m t k : ℝ) : ℝ := (1 + k) / (1 / (m + t) + k / t)

/-- The scalar Gaussian divergence function used in (27). -/
def psi (v : ℝ) : ℝ := v - 1 - Real.log v

variable {m t k a : ℝ}

theorem bridge_reference (hm : 0 < m) : (1 + m) * h0 m = M m 1 := by
  unfold h0 M
  rw [div_one, mul_sub, mul_div_cancel₀ _ (by positivity : (1 + m) ≠ 0)]
  ring

/-- Second identity in (22). -/
theorem bridge_weighted (hm : 0 < m) (ht : 0 < t) (hk : 0 < k) :
    (m + t) * H m t k = M m t - M m (t + k * (m + t)) := by
  have hlog : Real.log (1 + m / t) = Real.log (1 + m / (t + t / k)) +
      Real.log (1 + m / (t + k * (m + t))) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  unfold H M
  rw [hlog]
  ring

/-- Both equalities in (22), with the same parameter conventions as the paper. -/
theorem bridge (hm : 0 < m) (ht : 0 < t) (hk : 0 < k) :
    (1 + m) * h0 m = M m 1 ∧
    (m + t) * H m t k = M m t - M m (t + k * (m + t)) :=
  ⟨bridge_reference hm, bridge_weighted hm ht hk⟩

/-- An affine inequality on the whole nonnegative half-line is equivalent
to its intercept and slope inequalities. The test point in the forward
direction avoids a limit at infinity. -/
theorem affine_test {b c d : ℝ} :
    (∀ e : ℝ, 0 ≤ e → a + b * e ≤ c + d * e) ↔ a ≤ c ∧ b ≤ d := by
  constructor
  · intro h
    have hac : a ≤ c := by simpa using h 0 le_rfl
    refine ⟨hac, ?_⟩
    by_contra! hdb
    have hb : 0 < b - d := sub_pos.mpr hdb
    have hq := h ((c - a + 1) / (b - d)) (div_nonneg (by linarith) hb.le)
    have he := mul_div_cancel₀ (c - a + 1) hb.ne'
    linarith
  · rintro ⟨hac, hbd⟩ e he
    exact add_le_add hac (mul_le_mul_of_nonneg_right hbd he)

/-- Scalar conditions (24). Here `a` is the multiplier λ. -/
def scalarTest (m t k a : ℝ) : Prop :=
  a ≤ (1 + m) / (m + t) ∧ a * h0 m ≤ H m t k

/-- For any fixed positive dimension, requiring (25) with zero residual
divergence at every squared norm `e` yields exactly (24). -/
theorem zero_residual_iff (hm : 0 < m) (ht : 0 < t) {n : ℕ} (hn : 0 < n) :
    (∀ e : ℝ, 0 ≤ e →
      a * (n / 2 * h0 m + e / (2 * (1 + m))) ≤
        n / 2 * H m t k + e / (2 * (m + t))) ↔ scalarTest m t k a := by
  have hcoef : 0 < (n : ℝ) / 2 := by positivity
  have hr : 0 < m + t := by positivity
  have hs : 0 < 1 + m := by positivity
  have haff :
      (∀ e : ℝ, 0 ≤ e →
        a * (n / 2 * h0 m + e / (2 * (1 + m))) ≤
          n / 2 * H m t k + e / (2 * (m + t))) ↔
      (∀ e : ℝ, 0 ≤ e →
        n / 2 * (a * h0 m) + (a / (2 * (1 + m))) * e ≤
          n / 2 * H m t k + (1 / (2 * (m + t))) * e) := by
    apply forall_congr'
    intro e
    ring_nf
  rw [haff, affine_test, mul_le_mul_iff_right₀ hcoef, and_comm]
  unfold scalarTest
  rw [div_le_div_iff₀ (by positivity) (by positivity), le_div_iff₀ hr]
  exact and_congr_left fun _ => by constructor <;> intro h <;> linarith

/-- Deterministic affine test (25) with arbitrary nonnegative residual
`d`. Necessity uses only `d = 0`, and sufficiency uses `d ≥ 0`. -/
theorem deterministic_iff (hm : 0 < m) (ht : 0 < t) (hk : 0 < k)
    {n : ℕ} (hn : 0 < n) :
    (∀ e d : ℝ, 0 ≤ e → 0 ≤ d →
      a * (n / 2 * h0 m + e / (2 * (1 + m))) ≤
        (1 + k) * d + n / 2 * H m t k + e / (2 * (m + t))) ↔
    scalarTest m t k a := by
  rw [← zero_residual_iff hm ht hn]
  constructor
  · intro h e he
    simpa using h e 0 he le_rfl
  · intro h e d he hd
    have hres : 0 ≤ (1 + k) * d := by positivity
    linarith [h e he]

theorem psi_nonneg {v : ℝ} (hv : 0 < v) : 0 ≤ psi v :=
  sub_nonneg.mpr (Real.log_le_sub_one_of_pos hv)

theorem psi_pos {v : ℝ} (hv : 0 < v) (hne : v ≠ 1) : 0 < psi v :=
  sub_pos.mpr (Real.log_lt_sub_one_of_pos hv hne)

@[simp] theorem psi_one : psi 1 = 0 := by simp [psi]

theorem psi_reference (hm : 0 < m) : psi (1 / (1 + m)) = h0 m := by
  unfold psi h0
  rw [one_div, Real.log_inv]
  field_simp
  ring

theorem h0_pos (hm : 0 < m) : 0 < h0 m := by
  rw [← psi_reference hm]
  exact psi_pos (by positivity) (ne_of_lt ((div_lt_one (by positivity)).mpr (by linarith)))

/-- The Gaussian optimizer is strictly between the two reference variances. -/
theorem v0_between (hm : 0 < m) (ht : 0 < t) (hk : 0 < k) :
    t < v0 m t k ∧ v0 m t k < m + t := by
  have hr : 0 < m + t := by positivity
  have hd : 0 < 1 / (m + t) + k / t := by positivity
  unfold v0
  rw [lt_div_iff₀ hd, div_lt_iff₀ hd]
  constructor
  · field_simp
    linarith
  · field_simp
    nlinarith

theorem output_ratio (hm : 0 < m) (ht : 0 < t) (hk : 0 < k) :
    (m + t) / v0 m t k = 1 + m / (t + t / k) := by
  unfold v0
  field_simp
  ring

/-- Scalar Gaussian form of the change of reference in (25), with
the normalizing constants retained. -/
theorem gaussian_split (hm : 0 < m) (ht : 0 < t) (hk : 0 < k)
    {v : ℝ} (hv : 0 < v) :
    psi (v / (m + t)) + k * psi (v / t) =
      (1 + k) * psi (v / v0 m t k) + H m t k := by
  have hopt : 0 < v0 m t k := ht.trans (v0_between hm ht hk).1
  have hlin : v / (m + t) + k * (v / t) = (1 + k) * (v / v0 m t k) := by
    unfold v0
    field_simp
  have hnoise : Real.log (v / t) =
      Real.log (v / (m + t)) + Real.log (1 + m / t) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  have href : Real.log (v / v0 m t k) =
      Real.log (v / (m + t)) + Real.log (1 + m / (t + t / k)) := by
    rw [← output_ratio hm ht hk, ← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  unfold psi H
  rw [hnoise, href]
  linarith only [hlin]

theorem gaussian_minimum (hm : 0 < m) (ht : 0 < t) (hk : 0 < k) :
    psi (v0 m t k / (m + t)) + k * psi (v0 m t k / t) = H m t k := by
  have hopt : 0 < v0 m t k := ht.trans (v0_between hm ht hk).1
  rw [gaussian_split hm ht hk hopt, div_self hopt.ne', psi_one, mul_zero, zero_add]

theorem H_pos (hm : 0 < m) (ht : 0 < t) (hk : 0 < k) : 0 < H m t k := by
  have hopt : 0 < v0 m t k := ht.trans (v0_between hm ht hk).1
  have hlt := (div_lt_one (by positivity)).mpr (v0_between hm ht hk).2
  rw [← gaussian_minimum hm ht hk]
  exact add_pos_of_pos_of_nonneg (psi_pos (by positivity) hlt.ne)
    (mul_nonneg hk.le (psi_nonneg (by positivity)))

/-- Taking the signal variance zero in (27) detects precisely the
intercept inequality. A lower bound on the variance up to t is harmless. -/
theorem zero_signal_iff (hm : 0 < m) (ht : 0 < t) (hk : 0 < k)
    {q : ℝ} (hq : 0 < q) (hqt : q ≤ t) :
    (∀ v : ℝ, q ≤ v →
      a * psi (1 / (1 + m)) ≤ psi (v / (m + t)) + k * psi (v / t)) ↔
      a * h0 m ≤ H m t k := by
  rw [psi_reference hm]
  constructor
  · intro h
    rw [← gaussian_minimum hm ht hk]
    exact h _ (hqt.trans (v0_between hm ht hk).1.le)
  · intro h v hv
    have hv' := hq.trans_le hv
    have hopt : 0 < v0 m t k := ht.trans (v0_between hm ht hk).1
    rw [gaussian_split hm ht hk hv']
    exact h.trans (le_add_of_nonneg_left
      (mul_nonneg (by positivity) (psi_nonneg (by positivity))))

/-- The part of divergence to a centered white Gaussian which depends
on the reference variance, plus a fixed offset. Here n is the dimension,
u the total second moment, and c the entropy less (n/2) log(2π).
All three are real parameters in this algebraic identity. -/
def normalCost (n u c v : ℝ) : ℝ := n / 2 * Real.log v + u / (2 * v) - c

/-- Full scalar change of reference in the first line of (25).
Adding a deterministic vector of squared norm e to a centered noise
increases its second moment from u to u+e, preserving the offset c. -/
theorem cost_split (hm : 0 < m) (ht : 0 < t) (hk : 0 < k) (n u e c : ℝ) :
    normalCost n (u + e) c (m + t) + k * normalCost n u c t =
      (1 + k) * normalCost n u c (v0 m t k) + n / 2 * H m t k +
        e / (2 * (m + t)) := by
  have hopt : 0 < v0 m t k := ht.trans (v0_between hm ht hk).1
  have hr : 0 < m + t := by positivity
  have hlog : H m t k =
      Real.log (m + t) + k * Real.log t - (1 + k) * Real.log (v0 m t k) := by
    unfold H
    rw [← output_ratio hm ht hk, show 1 + m / t = (m + t) / t by field_simp; ring,
      Real.log_div hr.ne' hopt.ne', Real.log_div hr.ne' ht.ne']
    ring
  have hlin : (u + e) / (2 * (m + t)) + k * (u / (2 * t)) =
      (1 + k) * (u / (2 * v0 m t k)) + e / (2 * (m + t)) := by
    unfold v0
    field_simp
    ring
  unfold normalCost
  rw [hlog]
  linarith only [hlin]

/-- Second line of (25), for a shifted unit Gaussian. -/
theorem cost_reference (hm : 0 < m) (n e : ℝ) :
    normalCost n (n + e) (n / 2) (1 + m) =
      n / 2 * h0 m + e / (2 * (1 + m)) := by
  unfold normalCost h0
  field_simp
  ring

theorem M_pos (hm : 0 < m) (ht : 0 < t) : 0 < M m t := by
  have heq : M m t = (m + t) * h0 (m / t) := by
    unfold M h0
    field_simp
    ring
  rw [heq]
  exact mul_pos (by positivity) (h0_pos (div_pos hm ht))

/-- Monotonicity of (20) follows from the bridge and strict positivity
of the optimized Gaussian cost, without a differentiation argument. -/
theorem M_strictAntiOn (hm : 0 < m) : StrictAntiOn (M m) (Set.Ioi 0) := by
  intro x hx y _ hxy
  change 0 < x at hx
  have hr : 0 < m + x := by positivity
  have hk : 0 < (y - x) / (m + x) := div_pos (sub_pos.mpr hxy) hr
  have h := bridge_weighted hm hx hk
  rw [div_mul_cancel₀ _ hr.ne', add_sub_cancel] at h
  exact sub_pos.mp (h ▸ mul_pos hr (H_pos hm hx hk) : 0 < M m x - M m y)

/-- The gap from the supporting line of M at t is itself a positive
multiple of a scalar Gaussian divergence. -/
theorem tangent_gap (hm : 0 < m) (ht : 0 < t) {v : ℝ} (hv : 0 < v) :
    M m v - M m t - (Real.log (1 + m / t) - m / t) * (v - t) =
      (m + v) * psi ((1 + m / t) / (1 + m / v)) := by
  unfold M psi
  rw [Real.log_div (by positivity) (by positivity)]
  have hlin : (m + v) * ((1 + m / t) / (1 + m / v) - 1) = m / t * (v - t) := by
    field_simp
    ring
  linarith only [hlin]

theorem tangent_lt (hm : 0 < m) (ht : 0 < t) {v : ℝ} (hv : 0 < v) (hne : t ≠ v) :
    M m t + (Real.log (1 + m / t) - m / t) * (v - t) < M m v := by
  have hrat : (1 + m / t) / (1 + m / v) ≠ 1 := by
    intro h
    have he := add_left_cancel ((div_eq_one_iff_eq (by positivity)).mp h)
    have hc := (div_eq_div_iff ht.ne' hv.ne').mp he
    exact hne (mul_left_cancel₀ hm.ne' hc.symm)
  rw [← sub_pos, ← sub_sub, tangent_gap hm ht hv]
  exact mul_pos (by positivity) (psi_pos (by positivity) hrat)

theorem M_strictConvexOn (hm : 0 < m) : StrictConvexOn ℝ (Set.Ioi 0) (M m) := by
  refine ⟨convex_Ioi 0, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  change 0 < x at hx
  change 0 < y at hy
  simp only [smul_eq_mul]
  let t := a * x + b * y
  have ht : 0 < t := by unfold t; positivity
  have htx : t ≠ x := by
    intro h
    apply hxy
    apply mul_left_cancel₀ hb.ne'
    unfold t at h
    linarith only [h, congrArg (· * x) hab]
  have hty : t ≠ y := by
    intro h
    apply hxy
    apply mul_left_cancel₀ ha.ne'
    unfold t at h
    linarith only [h, congrArg (· * y) hab]
  have h := add_lt_add (mul_lt_mul_of_pos_left (tangent_lt hm ht hx htx) ha)
    (mul_lt_mul_of_pos_left (tangent_lt hm ht hy hty) hb)
  let d := Real.log (1 + m / t) - m / t
  change a * (M m t + d * (x - t)) + b * (M m t + d * (y - t)) < _ at h
  change M m t < _
  have hev : a * (M m t + d * (x - t)) + b * (M m t + d * (y - t)) = M m t := by
    calc
      _ = (a + b) * M m t + d * ((a * x + b * y) - (a + b) * t) := by ring
      _ = M m t := by rw [hab, one_mul, one_mul]; unfold t; ring
  exact hev ▸ h

/-! ## Interpolation algebra in Appendix A -/

/-- The weight a(t) in the interpolation, with \`a\` denoting its endpoint λ. -/
def weight (τ a t : ℝ) : ℝ := 1 + (t - τ) / (1 - τ) * (a - 1)

/-- Constant derivative of the affine weight. -/
def weightSlope (τ a : ℝ) : ℝ := (a - 1) / (1 - τ)

theorem weight_endpoints {τ : ℝ} (hτ : τ < 1) (a : ℝ) :
    weight τ a τ = 1 ∧ weight τ a 1 = a := by
  unfold weight
  rw [sub_self, zero_div, zero_mul, add_zero, div_self (sub_pos.mpr hτ).ne', one_mul]
  exact ⟨rfl, by ring⟩

theorem weight_slope_identity {τ : ℝ} (hτ : τ < 1) (a m t : ℝ) :
    weightSlope τ a * (m + t) - weight τ a t =
      (a * (m + τ) - (1 + m)) / (1 - τ) := by
  have hpos := sub_pos.mpr hτ
  unfold weightSlope weight
  field_simp
  ring

theorem weight_slope_sign {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1)
    (hm : 0 < m) (ha : a ≤ (1 + m) / (m + τ)) (t : ℝ) :
    weightSlope τ a * (m + t) - weight τ a t ≤ 0 := by
  rw [weight_slope_identity hτ1]
  exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ((le_div_iff₀ (by positivity)).mp ha)) (sub_nonneg.mpr hτ1.le)

/-- The input-independent coefficient of the conditional score norm. -/
def zeta (a' μ' a μ k κR κt : ℝ) : ℝ :=
  a' * k ^ 2 * κR + μ' * κt - a * k ^ 2 - μ

/-- Nonvanishing of the squared score norm at the zero input. -/
theorem zero_input_score_pos (hm : 0 < m) (ht : 0 < t) (hk : 0 < k)
    {n : ℕ} (hn : 0 < n) : 0 < (n : ℝ) * v0 m t k * (1 / t - 1 / v0 m t k) ^ 2 := by
  have hopt := (v0_between hm ht hk).1
  exact mul_pos (mul_pos (by positivity) (ht.trans hopt))
    (pow_pos (sub_pos.mpr (one_div_lt_one_div_of_lt ht hopt)) _)

/-- Scalar last step of Appendix A. The differential identity, score
decomposition, entropy bounds, and equality at zero are explicit
hypotheses. This theorem does not assume any sign for the derivative. -/
theorem derivative_nonpos (hm : 0 < m) (ht : 0 < t) (hk : 0 < k)
    {n : ℕ} (hn : 0 < n) {a' μ' μ κR κt B G F Dout Dc V' : ℝ}
    (ha' : 0 ≤ a') (hμ' : 0 ≤ μ') (hB : 0 ≤ B)
    (hslope : a' * (m + t) - a ≤ 0)
    (hder : 2 * V' = 2 * a' * Dout + 2 * μ' * Dc - a * F - μ * G)
    (hstation : F = B + k ^ 2 * G)
    (hout : 2 * Dout ≤ (m + t) * B + k ^ 2 * κR * G)
    (hc : 2 * Dc ≤ κt * G)
    (hzero : 0 = zeta a' μ' a μ k κR κt *
      ((n : ℝ) * v0 m t k * (1 / t - 1 / v0 m t k) ^ 2)) :
    V' ≤ 0 := by
  have hz := (mul_eq_zero.mp hzero.symm).resolve_right (zero_input_score_pos hm ht hk hn).ne'
  have hbound : 2 * V' ≤
      (a' * (m + t) - a) * B + zeta a' μ' a μ k κR κt * G := by
    rw [hder, hstation]
    unfold zeta
    linarith only [mul_le_mul_of_nonneg_left hout ha', mul_le_mul_of_nonneg_left hc hμ']
  rw [hz, zero_mul, add_zero] at hbound
  linarith only [hbound.trans (mul_nonpos_of_nonpos_of_nonneg hslope hB)]

/-! ## Analytic representations in (20) and (21) -/

private theorem log_ratio_deriv {x u : ℝ} (hx : 0 ≤ x) (hu : 0 < u) :
    HasDerivAt (fun y : ℝ => Real.log (1 + y / u)) (1 / (x + u)) x := by
  have h := (((hasDerivAt_id' x).div_const u).const_add 1).log
    (by dsimp; positivity)
  rw [show 1 / (x + u) = (1 / u) / (1 + x / u) by field_simp; ring]
  exact h

theorem H_deriv {x : ℝ} (hx : 0 ≤ x) (ht : 0 < t) (hk : 0 < k) :
    HasDerivAt (fun y => H y t k) (x / ((x + t) * (x + t + t / k))) x := by
  have h₁ := (log_ratio_deriv hx (show 0 < t + t / k by positivity)).const_mul (1 + k)
  have h₂ := (log_ratio_deriv hx ht).const_mul k
  have he : (1 + k) * (1 / (x + (t + t / k))) - k * (1 / (x + t)) =
      x / ((x + t) * (x + t + t / k)) := by
    rw [← add_assoc]
    field_simp
    ring
  rw [← he]
  exact h₁.sub h₂

/-- Integral formula (21), including the zero endpoint. -/
theorem H_integral (hm : 0 ≤ m) (ht : 0 < t) (hk : 0 < k) :
    H m t k = ∫ x in (0 : ℝ)..m, x / ((x + t) * (x + t + t / k)) := by
  have h0' : H 0 t k = 0 := by simp [H]
  have hx : ∀ x ∈ Set.uIcc 0 m, 0 ≤ x := by
    rw [Set.uIcc_of_le hm]
    exact fun _ h => h.1
  have hcont : ContinuousOn (fun x => x / ((x + t) * (x + t + t / k))) (Set.uIcc 0 m) := by
    apply ContinuousOn.div
    · exact continuousOn_id
    · exact (continuous_id.add continuous_const).continuousOn.mul
        ((continuous_id.add continuous_const).add continuous_const).continuousOn
    · intro x h
      have := hx x h
      change (x + t) * (x + t + t / k) ≠ 0
      positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => H x t k)
    (fun x h => H_deriv (hx x h) ht hk) hcont.intervalIntegrable, h0', sub_zero]

/-- The diagonal kernel when the two interpolation variables equal one. -/
theorem h0_integral (hm : 0 ≤ m) :
    h0 m = ∫ x in (0 : ℝ)..m, x / ((x + 1) * (x + 1)) := by
  have hx : ∀ x ∈ Set.uIcc 0 m, 0 ≤ x := by
    rw [Set.uIcc_of_le hm]
    exact fun _ h => h.1
  have hcont : ContinuousOn (fun x : ℝ => x / ((x + 1) * (x + 1))) (Set.uIcc 0 m) := by
    apply ContinuousOn.div
    · exact continuousOn_id
    · exact (continuous_id.add continuous_const).continuousOn.mul
        (continuous_id.add continuous_const).continuousOn
    · intro x h
      have := hx x h
      change (x + 1) * (x + 1) ≠ 0
      positivity
  have hder : ∀ x ∈ Set.uIcc 0 m, HasDerivAt h0 (x / ((x + 1) * (x + 1))) x := by
    intro x h
    have := hx x h
    have hu := (hasDerivAt_id' x).const_add 1
    have hp : 1 + x ≠ 0 := by positivity
    have hd := (hu.log hp).sub ((hasDerivAt_id' x).div hu hp)
    have he : x / ((x + 1) * (x + 1)) = 1 / (1 + x) -
        (1 * (1 + x) - x * 1) / (1 + x) ^ 2 := by field_simp; ring
    rw [he]
    exact hd
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable,
    show h0 0 = 0 by simp [h0], sub_zero]

/-- Differentiating with respect to the noise variance in (20). -/
theorem M_deriv (hm : 0 < m) (ht : 0 < t) :
    HasDerivAt (M m) (Real.log (1 + m / t) - m / t) t := by
  have h := (((hasDerivAt_const t m).div (hasDerivAt_id' t) ht.ne').const_add 1).log
    (by dsimp; positivity)
  have hd := (((hasDerivAt_id' t).const_add m).mul h).sub_const m
  have he : Real.log (1 + m / t) - m / t =
      1 * Real.log (1 + m / t) +
        (m + t) * (((0 * t - m * 1) / t ^ 2) / (1 + m / t)) := by
    field_simp
    ring
  rw [he]
  exact hd

/-- Second derivative from the display following (20). -/
theorem M_second_deriv (hm : 0 < m) (ht : 0 < t) :
    HasDerivAt (fun v => Real.log (1 + m / v) - m / v)
      (m ^ 2 / (t ^ 2 * (m + t))) t := by
  have h := (hasDerivAt_const t m).div (hasDerivAt_id' t) ht.ne'
  have hd := ((h.const_add 1).log (by dsimp; positivity)).sub h
  have he : m ^ 2 / (t ^ 2 * (m + t)) =
      ((0 * t - m * 1) / t ^ 2) / (1 + m / t) - (0 * t - m * 1) / t ^ 2 := by
    field_simp
    ring
  rw [he]
  exact hd

/-- The rescaling of (21) used when the target variance is θ. -/
theorem H_rescale {θ : ℝ} (hθ : 0 < θ) (ht : 0 < t) (hk : 0 < k) (m : ℝ) :
    H (m / θ) (t / θ) k = H m t k := by
  unfold H
  have h₁ : m / θ / (t / θ + t / θ / k) = m / (t + t / k) := by
    field_simp
  have h₂ : m / θ / (t / θ) = m / t := by field_simp
  rw [h₁, h₂]

/-! ## Existence and uniqueness for the constant-intercept interpolation -/

/-- A direct upper bound used to obtain a finite bracket for the inverse
of M. -/
theorem M_upper (hm : 0 < m) (ht : 0 < t) : M m t ≤ m ^ 2 / t := by
  have hlog : Real.log (1 + m / t) ≤ m / t := by
    simpa using Real.log_le_sub_one_of_pos (show 0 < 1 + m / t by positivity)
  calc
    _ ≤ (m + t) * (m / t) - m :=
      sub_le_sub (mul_le_mul_of_nonneg_left hlog (by positivity)) le_rfl
    _ = _ := by field_simp; ring

theorem H_strictMonoOn (hm : 0 < m) (ht : 0 < t) :
    StrictMonoOn (H m t) (Set.Ioi 0) := by
  intro j hj k hk h
  change 0 < j at hj
  change 0 < k at hk
  have hr : 0 < m + t := by positivity
  have hM : M m (t + k * (m + t)) < M m (t + j * (m + t)) :=
    M_strictAntiOn hm (by exact Set.mem_Ioi.mpr (by positivity))
      (by exact Set.mem_Ioi.mpr (by positivity))
      (add_lt_add_right (mul_lt_mul_of_pos_right h hr) t)
  rw [← mul_lt_mul_iff_right₀ hr, bridge_weighted hm ht hj, bridge_weighted hm ht hk]
  exact sub_lt_sub_left hM _

/-- Every target strictly between 0 and M(t)/(m+t) is reached once.
We solve for the shifted variance v=t+k(m+t) on a compact interval. -/
theorem H_existsUnique (hm : 0 < m) (ht : 0 < t) {y : ℝ}
    (hy : 0 < y) (hu : (m + t) * y < M m t) :
    ∃! k : ℝ, 0 < k ∧ H m t k = y := by
  let d := M m t - (m + t) * y
  have hd : 0 < d := sub_pos.mpr hu
  have hdt : d < M m t := sub_lt_self _ (by positivity)
  let b := t + m ^ 2 / d
  have hb : t < b := lt_add_of_pos_right _ (by positivity)
  have hb0 : 0 < b := ht.trans hb
  have hbd : M m b < d := by
    apply (M_upper hm hb0).trans_lt
    rw [div_lt_iff₀ hb0, mul_comm d, ← div_lt_iff₀ hd]
    exact lt_add_of_pos_left _ ht
  have hc : ContinuousOn (M m) (Set.Icc t b) :=
    fun v hv => (M_deriv hm (ht.trans_le hv.1)).continuousAt.continuousWithinAt
  obtain ⟨v, hv, he⟩ := intermediate_value_Icc' hb.le hc
    (show d ∈ Set.Icc (M m b) (M m t) from ⟨hbd.le, hdt.le⟩)
  have htv : t < v := hv.1.lt_of_ne (by intro h; rw [← h] at he; exact hdt.ne he.symm)
  let k := (v - t) / (m + t)
  have hr : 0 < m + t := by positivity
  have hk : 0 < k := div_pos (sub_pos.mpr htv) hr
  have hkval : H m t k = y := by
    apply mul_left_cancel₀ hr.ne'
    rw [bridge_weighted hm ht hk, show t + k * (m + t) = v by
      unfold k; rw [div_mul_cancel₀ _ hr.ne', add_sub_cancel], he]
    exact sub_sub_cancel _ _
  refine ⟨k, ⟨hk, hkval⟩, ?_⟩
  rintro j ⟨hj, hjval⟩
  exact (H_strictMonoOn hm ht).injOn hj hk (hjval.trans hkval.symm)

theorem weight_pos {τ : ℝ} (hτ : τ < 1) (hτt : τ ≤ t) (ha : 1 ≤ a) :
    0 < weight τ a t :=
  add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (div_nonneg (sub_nonneg.mpr hτt) (sub_nonneg.mpr hτ.le)) (sub_nonneg.mpr ha))

/-- For each interpolation time t, the coefficient k is uniquely
determined by preservation of the intercept. -/
theorem interpolation_existsUnique {τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (hτt : τ ≤ t) (ht1 : t < 1) (ha : 1 ≤ a) (hu : a ≤ (1 + m) / (m + τ)) :
    ∃! k : ℝ, 0 < k ∧ weight τ a t * H m t k = a * h0 m := by
  have ht := hτ.trans_le hτt
  have hτ1 := hτt.trans_lt ht1
  have hw := weight_pos hτ1 hτt ha
  have ha0 := zero_lt_one.trans_le ha
  have hbound : a * (m + t) ≤ weight τ a t * (1 + m) := by
    have hpos := sub_pos.mpr hτ1
    have hdiff : weight τ a t * (1 + m) - a * (m + t) =
        (1 - t) / (1 - τ) * (1 + m - a * (m + τ)) := by
      unfold weight
      field_simp
      ring
    rw [← sub_nonneg, hdiff]
    exact mul_nonneg (div_nonneg (sub_nonneg.mpr ht1.le) hpos.le)
      (sub_nonneg.mpr ((le_div_iff₀ (by positivity)).mp hu))
  have htarget : (m + t) * (a * h0 m / weight τ a t) < M m t := by
    rw [← mul_div_assoc, div_lt_iff₀ hw]
    calc
      _ = a * (m + t) * h0 m := by ring
      _ ≤ weight τ a t * (1 + m) * h0 m :=
        mul_le_mul_of_nonneg_right hbound (h0_pos hm).le
      _ = M m 1 * weight τ a t := by rw [mul_assoc, bridge_reference hm, mul_comm]
      _ < _ := mul_lt_mul_of_pos_right (M_strictAntiOn hm ht (Set.mem_Ioi.mpr zero_lt_one) ht1) hw
  obtain ⟨k, ⟨hk, he⟩, huniq⟩ :=
    H_existsUnique hm ht (div_pos (mul_pos ha0 (h0_pos hm)) hw) htarget
  refine ⟨k, ⟨hk, by rw [he, mul_div_cancel₀ _ hw.ne']⟩, ?_⟩
  rintro j ⟨hj, hjval⟩
  exact huniq j ⟨hj, (eq_div_iff hw.ne').mpr ((mul_comm _ _).trans hjval)⟩

/-- The interpolated weight at the initial time never exceeds the
specified coefficient in the scalar test. -/
theorem initial_coefficient_le (hm : 0 < m) (ht : 0 < t) (hk : 0 < k)
    (hcond : a * h0 m ≤ H m t k) {j : ℝ} (hj : 0 < j)
    (he : weight t a t * H m t j = a * h0 m) : j ≤ k := by
  apply ((H_strictMonoOn hm ht).le_iff_le hj hk).mp
  simpa [weight] using he.trans_le hcond



open Filter Topology

/-- The shifted M-value on the interpolation path tends to zero.
This proof covers any function satisfying the defining equation on
the half-open interval. Values outside it are irrelevant. -/
theorem interpolation_shift_limit {τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (hτ1 : τ < 1) (ha : 1 ≤ a) {K : ℝ → ℝ}
    (he : ∀ t ∈ Set.Ico τ 1, 0 < K t ∧ weight τ a t * H m t (K t) = a * h0 m) :
    Tendsto (fun t => M m (t + K t * (m + t))) (𝓝[<] 1) (𝓝 0) := by
  let f := fun t => M m t - (m + t) * (a * h0 m) / weight τ a t
  have hw1 := (weight_endpoints hτ1 a).2
  have ha0 := zero_lt_one.trans_le ha
  have hw : ContinuousAt (weight τ a) 1 :=
    continuousAt_const.add
      (((continuousAt_id.sub continuousAt_const).div_const _).mul continuousAt_const)
  have hf : ContinuousAt f 1 :=
    (M_deriv hm zero_lt_one).continuousAt.sub
      (((continuousAt_const.add continuousAt_id).mul continuousAt_const).div hw
        (show weight τ a 1 ≠ 0 by rw [hw1]; exact ha0.ne'))
  have hf1 : f 1 = 0 := by
    unfold f
    rw [hw1, ← bridge_reference hm]
    field_simp
    ring
  have hlim : Tendsto f (𝓝[<] 1) (𝓝 0) := hf1 ▸
    tendsto_nhdsWithin_of_tendsto_nhds hf.tendsto
  apply hlim.congr'
  filter_upwards [Ico_mem_nhdsLT hτ1] with t ht
  obtain ⟨hk, hke⟩ := he t ht
  have hwpos := weight_pos hτ1 ht.1 ha
  unfold f
  rw [← hke, mul_left_comm, mul_div_cancel_left₀ _ hwpos.ne',
    bridge_weighted hm (hτ.trans_le ht.1) hk, sub_sub_cancel]

/-- Divergence of the entropy multiplier k at the upper endpoint
of the interpolation, obtained from decreasing M. -/
theorem interpolation_atTop {τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (hτ1 : τ < 1) (ha : 1 ≤ a) {K : ℝ → ℝ}
    (he : ∀ t ∈ Set.Ico τ 1, 0 < K t ∧ weight τ a t * H m t (K t) = a * h0 m) :
    Tendsto K (𝓝[<] 1) atTop := by
  have hlim := interpolation_shift_limit hm hτ hτ1 ha he
  refine tendsto_atTop.mpr fun b => ?_
  let c := max 0 b
  have hc : 0 ≤ c := le_max_left _ _
  have hu : 0 < 1 + c * (m + 1) := by positivity
  filter_upwards [Ico_mem_nhdsLT hτ1, hlim.eventually_lt_const (M_pos hm hu)] with t ht hlt
  have ht0 := hτ.trans_le ht.1
  have hk := (he t ht).1
  have hbig : 1 + c * (m + 1) < t + K t * (m + t) :=
    ((M_strictAntiOn hm).lt_iff_gt (Set.mem_Ioi.mpr (by positivity))
      (Set.mem_Ioi.mpr hu)).mp hlt
  apply (le_max_right 0 b).trans
  by_contra! h
  have hprod := mul_le_mul h.le (add_le_add_right ht.2.le m) (by positivity) hc
  exact (not_lt.mpr (add_le_add ht.2.le hprod)) hbig

/-- Limits of μ(t)=a(t)k(t) and w(t)=t+t/k(t). -/
theorem interpolation_limits {τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (hτ1 : τ < 1) (ha : 1 ≤ a) {K : ℝ → ℝ}
    (he : ∀ t ∈ Set.Ico τ 1, 0 < K t ∧ weight τ a t * H m t (K t) = a * h0 m) :
    Tendsto (fun t => weight τ a t * K t) (𝓝[<] 1) atTop ∧
    Tendsto (fun t => t + t / K t) (𝓝[<] 1) (𝓝 1) := by
  have hk := interpolation_atTop hm hτ hτ1 ha he
  constructor
  · refine tendsto_atTop_mono' _ ?_ hk
    filter_upwards [Ico_mem_nhdsLT hτ1] with t ht
    apply le_mul_of_one_le_left (he t ht).1.le
    exact le_add_of_nonneg_right
      (mul_nonneg (div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr hτ1.le))
        (sub_nonneg.mpr ha))
  · have hid : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using hid.add (hid.div_atTop hk)


/-! ## Order along the interpolation path -/

private def kernel (τ a t w x : ℝ) : ℝ := weight τ a t * (x / ((x + t) * (x + w)))

private theorem kernel_cont {w : ℝ} (ht : 0 < t) (hw : 0 < w) (m τ a : ℝ) :
    ContinuousOn (kernel τ a t w) (Set.Icc 0 m) := by
  apply ContinuousOn.mul continuousOn_const
  apply ContinuousOn.div
  · exact continuousOn_id
  · exact (continuous_id.add continuous_const).continuousOn.mul
      (continuous_id.add continuous_const).continuousOn
  · intro x hx
    have h := hx.1
    change (x + t) * (x + w) ≠ 0
    positivity

private theorem kernel_order {s τ w v x : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1)
    (hs : τ ≤ s) (hst : s < t) (ha : 1 ≤ a) (hw : 0 < w) (hwv : w ≤ v)
    (hx : 0 < x) (hu : a * (x + τ) ≤ 1 + x) :
    kernel τ a t v x ≤ kernel τ a s w x ∧
      (a * (x + τ) < 1 + x → kernel τ a t v x < kernel τ a s w x) := by
  have hs0 := hτ.trans_le hs
  have ht := hs0.trans hst
  have hv := hw.trans_le hwv
  have hwgt := weight_pos hτ1 (hs.trans hst.le) ha
  have hsplit : ∀ y z, kernel τ a y z x = weight τ a y / (x + y) * (x / (x + z)) := by
    intro y z
    unfold kernel
    rw [div_mul_div_comm, mul_div_assoc]
  rw [hsplit, hsplit]
  have hpart : weight τ a t / (x + t) * (x / (x + v)) ≤
      weight τ a t / (x + t) * (x / (x + w)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact div_le_div_of_nonneg_left hx.le (by positivity) (add_le_add_right hwv x)
  have hp := sub_pos.mpr hτ1
  have hdiff : weight τ a s * (x + t) - weight τ a t * (x + s) =
      (t - s) / (1 - τ) * (1 + x - a * (x + τ)) := by
    unfold weight
    field_simp
    ring
  have hr := div_pos (sub_pos.mpr hst) hp
  constructor
  · apply hpart.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity), ← sub_nonneg, hdiff]
    exact mul_nonneg hr.le (sub_nonneg.mpr hu)
  · intro hstrict
    apply hpart.trans_lt
    apply mul_lt_mul_of_pos_right _ (by positivity)
    rw [div_lt_div_iff₀ (by positivity) (by positivity), ← sub_pos, hdiff]
    exact mul_pos hr (sub_pos.mpr hstrict)

/-- The weighted integral strictly decreases when time increases and
the second denominator parameter does not decrease. -/
private theorem kernel_integral_lt {s τ w v : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (hτ1 : τ < 1) (hs : τ ≤ s) (hst : s < t) (ha : 1 ≤ a)
    (hu : a ≤ (1 + m) / (m + τ)) (hw : 0 < w) (hwv : w ≤ v) :
    (∫ x in (0 : ℝ)..m, kernel τ a t v x) < ∫ x in (0 : ℝ)..m, kernel τ a s w x := by
  have hs0 := hτ.trans_le hs
  have hmain := (le_div_iff₀ (by positivity : 0 < m + τ)).mp hu
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hm
    (kernel_cont (hs0.trans hst) (hw.trans_le hwv) m τ a) (kernel_cont hs0 hw m τ a)
  · intro x hx
    have h : a * (x + τ) ≤ 1 + x := by
      linarith only [hmain, mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr ha)]
    exact (kernel_order hτ hτ1 hs hst ha hw hwv hx.1 h).1
  · have hx : 0 < m / 2 := by positivity
    have hxm : m / 2 < m := by linarith
    have h : a * (m / 2 + τ) < 1 + m / 2 := by
      rcases ha.eq_or_lt with h | h
      · rw [← h, one_mul]; linarith
      · linarith only [hmain, mul_lt_mul_of_pos_left hxm (sub_pos.mpr h)]
    exact ⟨m / 2, ⟨hx.le, hxm.le⟩, (kernel_order hτ hτ1 hs hst ha hw hwv hx h.le).2 h⟩

private theorem kernel_integral (hm : 0 < m) (ht : 0 < t) (hk : 0 < k) (τ a : ℝ) :
    (∫ x in (0 : ℝ)..m, kernel τ a t (t + t / k) x) = weight τ a t * H m t k := by
  unfold kernel
  rw [intervalIntegral.integral_const_mul, H_integral hm.le ht hk]
  simp only [add_assoc]

theorem interpolation_w_gt_one {τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (hτt : τ ≤ t) (ht1 : t < 1) (ha : 1 ≤ a) (hu : a ≤ (1 + m) / (m + τ))
    (hk : 0 < k) (he : weight τ a t * H m t k = a * h0 m) :
    1 < t + t / k := by
  have ht := hτ.trans_le hτt
  have hτ1 := hτt.trans_lt ht1
  by_contra! hw
  have h := kernel_integral_lt hm hτ hτ1 hτt ht1 ha hu (by positivity) hw
  rw [kernel_integral hm ht hk, he] at h
  unfold kernel at h
  rw [intervalIntegral.integral_const_mul, (weight_endpoints hτ1 a).2,
    ← h0_integral hm.le] at h
  exact lt_irrefl _ h

theorem interpolation_w_strictAntiOn {τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (ha : 1 ≤ a) (hu : a ≤ (1 + m) / (m + τ)) {K : ℝ → ℝ}
    (he : ∀ t ∈ Set.Ico τ 1, 0 < K t ∧ weight τ a t * H m t (K t) = a * h0 m) :
    StrictAntiOn (fun t => t + t / K t) (Set.Ico τ 1) := by
  intro s hs t ht hst
  have hs0 := hτ.trans_le hs.1
  have ht0 := hτ.trans_le ht.1
  obtain ⟨hks, hes⟩ := he s hs
  obtain ⟨hkt, het⟩ := he t ht
  by_contra! hw
  have h := kernel_integral_lt hm hτ (hs.1.trans_lt hs.2) hs.1 hst ha hu (by positivity) hw
  rw [kernel_integral hm ht0 hkt, kernel_integral hm hs0 hks, het, hes] at h
  exact lt_irrefl _ h


/-- The two multipliers k(t) and μ(t) increase strictly. -/
theorem interpolation_strictMonoOn {τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (ha : 1 ≤ a) (hu : a ≤ (1 + m) / (m + τ)) {K : ℝ → ℝ}
    (he : ∀ t ∈ Set.Ico τ 1, 0 < K t ∧ weight τ a t * H m t (K t) = a * h0 m) :
    StrictMonoOn K (Set.Ico τ 1) ∧
    StrictMonoOn (fun t => weight τ a t * K t) (Set.Ico τ 1) := by
  have hmono : StrictMonoOn K (Set.Ico τ 1) := by
    intro s hs t ht hst
    have hks := (he s hs).1
    have hkt := (he t ht).1
    have hw : t + t / K t < s + s / K s :=
      interpolation_w_strictAntiOn hm hτ ha hu he hs ht hst
    have hratio : t / K t < s / K s := by linarith
    apply (mul_lt_mul_iff_right₀ (hτ.trans_le hs.1)).mp
    exact (mul_lt_mul_of_pos_right hst hks).trans ((div_lt_div_iff₀ hkt hks).mp hratio)
  refine ⟨hmono, ?_⟩
  intro s hs t ht hst
  have hτ1 := hs.1.trans_lt hs.2
  have hweight : weight τ a s ≤ weight τ a t := by
    apply add_le_add le_rfl
    refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr ha)
    exact div_le_div_of_nonneg_right (sub_le_sub hst.le le_rfl) (sub_nonneg.mpr hτ1.le)
  exact (mul_lt_mul_of_pos_left (hmono hs ht hst) (weight_pos hτ1 hs.1 ha)).trans_le
    (mul_le_mul_of_nonneg_right hweight (he t ht).1.le)


/-- Construction from the two scalar conditions alone. Existence,
strict monotonicity, endpoint limits, and admissibility of the initial
multiplier are derived without any regularity assumption on the path. -/
theorem interpolation {τ : ℝ} (hm : 0 < m) (hτ : 0 < τ) (hτ1 : τ < 1)
    (hk : 0 < k) (ha : 1 ≤ a) (h : scalarTest m τ k a) :
    ∃ K : ℝ → ℝ,
      (∀ t ∈ Set.Ico τ 1, 0 < K t ∧ weight τ a t * H m t (K t) = a * h0 m) ∧
      K τ ≤ k ∧
      StrictMonoOn K (Set.Ico τ 1) ∧
      StrictMonoOn (fun t => weight τ a t * K t) (Set.Ico τ 1) ∧
      StrictAntiOn (fun t => t + t / K t) (Set.Ico τ 1) ∧
      Tendsto K (𝓝[<] 1) atTop ∧
      Tendsto (fun t => weight τ a t * K t) (𝓝[<] 1) atTop ∧
      Tendsto (fun t => t + t / K t) (𝓝[<] 1) (𝓝 1) := by
  classical
  have hex : ∀ t ∈ Set.Ico τ 1, ∃ j : ℝ, 0 < j ∧ weight τ a t * H m t j = a * h0 m :=
    fun _ ht => (interpolation_existsUnique hm hτ ht.1 ht.2 ha h.1).exists
  let K := fun t => if ht : t ∈ Set.Ico τ 1 then (hex t ht).choose else 0
  have he : ∀ t ∈ Set.Ico τ 1, 0 < K t ∧ weight τ a t * H m t (K t) = a * h0 m := by
    intro t ht
    simpa only [K, dite_eq_left ht] using (hex t ht).choose_spec
  obtain ⟨hpos, heq⟩ := he τ ⟨le_rfl, hτ1⟩
  obtain ⟨hkmono, hμmono⟩ := interpolation_strictMonoOn hm hτ ha h.1 he
  exact ⟨K, he, initial_coefficient_le hm hτ hk h.2 hpos heq, hkmono, hμmono,
    interpolation_w_strictAntiOn hm hτ ha h.1 he, interpolation_atTop hm hτ hτ1 ha he,
    interpolation_limits hm hτ hτ1 ha he⟩




end

end TIN.Sharp
