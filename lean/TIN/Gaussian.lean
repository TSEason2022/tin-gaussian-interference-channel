import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gaussian benchmark for diagonal power allocations

For the symmetric channel at power P and squared cross gain q, the scalar
TIN formula is summed over independent coordinates, in nats and multiplied
by two. We prove that the bound for **all** diagonal power allocations is
equivalent to J ≥ 0. The reverse implication uses compensating powers in the
remaining coordinates. This is the real-variable part of Proposition 1.
No coding theorem or reduction from arbitrary covariance matrices is assumed
in the statements or proved here.
-/

namespace TIN.Gaussian

noncomputable section
open Filter Topology

/-- Disturbance and output powers for the symmetric allocation. -/
def B (P q : ℝ) : ℝ := 1 + q * P
def S (P q : ℝ) : ℝ := P + B P q

/-- Twice the TIN sum rate at arbitrary coordinate powers. -/
def rate (q x y : ℝ) : ℝ :=
  Real.log ((x + B y q) / B y q) + Real.log ((y + B x q) / B x q)

/-- The common slope for twice the sum rate. -/
def d (P q : ℝ) : ℝ := 1 / (B P q * S P q)

/-- The margin in the Gaussian benchmark. -/
def J (P q : ℝ) : ℝ :=
  1 + Real.log (S P q / B P q ^ 3) - (1 + 2 * P) / (B P q * S P q)

/-- The full family of separate average power constraints for diagonal inputs. -/
def DiagonalBound (P q : ℝ) : Prop :=
  ∀ (n : ℕ) (x y : Fin n → ℝ), (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) →
    (∑ i, x i) ≤ n * P → (∑ i, y i) ≤ n * P →
      (∑ i, rate q (x i) (y i)) ≤ n * rate q P P

/-- The affine upper bound from the common supporting plane. -/
def Support (P q : ℝ) : Prop :=
  ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
    rate q x y ≤ rate q P P + d P q * (x + y - 2 * P)

variable {P q x y : ℝ}

private theorem Bpos (hx : 0 ≤ x) (hq : 0 ≤ q) : 0 < B x q := by
  unfold B
  positivity

private theorem Spos (hx : 0 ≤ x) (hq : 0 ≤ q) : 0 < S x q :=
  add_pos_of_nonneg_of_pos hx (Bpos hx hq)

theorem rate_diag (x q : ℝ) : rate q x x = 2 * Real.log (S x q / B x q) := by
  rw [two_mul]
  rfl

theorem rate_axis (hx : 0 ≤ x) (hq : 0 ≤ q) : rate q x 0 = Real.log (1 + x) := by
  have hB := Bpos hx hq
  simp only [rate, zero_add, div_self hB.ne', Real.log_one, add_zero]
  simp [B, add_comm]

/-- At fixed total power only the product of the coordinate powers varies. -/
theorem exp_rate (hq : 0 ≤ q) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.exp (rate q x y) = 1 + (x + y) +
      (1 - 2*q - q^2*(x+y)) * (x*y / (1 + q*(x+y) + q^2*(x*y))) := by
  have hX := Bpos hx hq
  have hY := Bpos hy hq
  rw [rate, Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by positivity),
    show 1 + q*(x+y) + q^2*(x*y) = B x q * B y q by unfold B; ring]
  field_simp
  unfold B
  ring

/-- Exactly one endpoint need be considered at each total power.
When the coefficient vanishes, both endpoints attain the same value. -/
theorem axis_or_diagonal (hq : 0 ≤ q) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    rate q x y ≤ rate q (x+y) 0 ∨
      rate q x y ≤ rate q ((x+y)/2) ((x+y)/2) := by
  have hs := add_nonneg hx hy
  rcases le_total (1 - 2*q - q^2*(x+y)) 0 with hn | hn
  · left
    rw [← Real.exp_le_exp, exp_rate hq hx hy, exp_rate hq hs le_rfl]
    simp only [add_zero, mul_zero, zero_div]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hn (by positivity))
  · right
    have ht : 0 ≤ (x+y)/2 := by positivity
    rw [← Real.exp_le_exp, exp_rate hq hx hy, exp_rate hq ht ht,
      show (x+y)/2 + (x+y)/2 = x+y by ring]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hn)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hp : x*y ≤ (x+y)/2 * ((x+y)/2) := by nlinarith [sq_nonneg (x-y)]
    linarith only [mul_le_mul_of_nonneg_left hp (show 0 ≤ 1 + q*(x+y) by positivity)]

/-- The logarithm lies below its tangent. For the diagonal TIN formula the
remaining error is a negative multiple of the squared change of power. -/
theorem diagonal_tangent (hP : 0 ≤ P) (hq : 0 ≤ q) (hx : 0 ≤ x) :
    rate q x x ≤ rate q P P + d P q * (x+x-2*P) := by
  have hb := Bpos hP hq
  have hc := Bpos hx hq
  have hs := Spos hP hq
  have ht := Spos hx hq
  have h := Real.log_le_sub_one_of_pos
    (show 0 < (S x q / B x q) / (S P q / B P q) by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at h
  have he : (S x q / B x q) / (S P q / B P q) - 1 =
      d P q * (x-P) - q*(x-P)^2 / (B x q * B P q * S P q) := by
    unfold d
    field_simp
    unfold S B
    ring
  rw [he] at h
  rw [rate_diag, rate_diag]
  have hnn : 0 ≤ q*(x-P)^2 / (B x q * B P q * S P q) := by positivity
  linarith only [h, hnn]

/-- Difference between the diagonal and axis intercepts, or equivalently
the value of the supporting plane minus the rate at its axis contact. -/
theorem contact_gap (hP : 0 ≤ P) (hq : 0 ≤ q) :
    rate q P P + d P q * (B P q * S P q - 1 - 2*P) -
      Real.log (B P q * S P q) = J P q := by
  have hb := Bpos hP hq
  have hs := Spos hP hq
  rw [rate_diag, d, J, Real.log_div hs.ne' hb.ne', Real.log_div hs.ne' (by positivity),
    Real.log_pow, Real.log_mul hb.ne' hs.ne']
  push_cast
  field_simp
  ring

theorem axis_tangent (hP : 0 ≤ P) (hq : 0 ≤ q) (hx : 0 ≤ x) :
    rate q x 0 + J P q ≤ rate q P P + d P q * (x-2*P) := by
  have hb := Bpos hP hq
  have hs := Spos hP hq
  have h := Real.log_le_sub_one_of_pos
    (show 0 < (1+x) / (B P q * S P q) by positivity)
  rw [Real.log_div (by positivity) (by positivity),
    show (1+x)/(B P q*S P q) - 1 = d P q*(1+x-B P q*S P q) by unfold d; field_simp] at h
  rw [rate_axis hx hq, ← contact_gap hP hq]
  linarith only [h]

theorem support_iff (hP : 0 ≤ P) (hq : 0 ≤ q) : Support P q ↔ 0 ≤ J P q := by
  constructor
  · intro h
    have hb : 1 ≤ B P q := le_add_of_nonneg_right (mul_nonneg hq hP)
    have hs : 1 ≤ S P q := hb.trans (le_add_of_nonneg_left hP)
    have hx := sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le hb hs)
    have hax := h _ _ hx le_rfl
    rw [rate_axis hx hq, add_sub_cancel, add_zero] at hax
    rw [← contact_gap hP hq]
    exact sub_nonneg.mpr hax
  · intro hj x y hx hy
    rcases axis_or_diagonal hq hx hy with ha | hd
    · exact ha.trans ((le_add_of_nonneg_right hj).trans (axis_tangent hP hq (add_nonneg hx hy)))
    · refine hd.trans ?_
      simpa only [add_halves] using diagonal_tangent hP hq (show 0 ≤ (x+y)/2 by positivity)


/-- Average the support inequality without assuming that either user
exhausts the power budget. -/
theorem bound_of_support (hP : 0 ≤ P) (hq : 0 ≤ q) (h : Support P q) : DiagonalBound P q := by
  intro n x y hx hy hX hY
  have hd : 0 ≤ d P q := (div_pos zero_lt_one (mul_pos (Bpos hP hq) (Spos hP hq))).le
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h _ _ (hx i) (hy i))).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hd (by linarith only [hX,hY]))

private theorem perturb_tendsto (x a : ℝ) :
    Tendsto (fun n : ℕ => x + a / (n:ℝ)) atTop (𝓝 x) := by
  simpa using (tendsto_const_nhds (x := x)).add
    ((tendsto_const_nhds (x := a)).div_atTop tendsto_natCast_atTop_atTop)

/-- A uniform Taylor estimate, valid for either sign of the displacement
once the perturbed argument is at least half its initial value. -/
private theorem log_error {v a n : ℝ} (hv : 0 < v) (hn : 0 < n) (hm : v/2 ≤ v + a/n) :
    |n * (Real.log (v+a/n) - Real.log v) - a/v| ≤ (2*a^2/v^2)/n := by
  have hp : 0 < v+a/n := lt_of_lt_of_le (by positivity) hm
  have h := Real.log_le_sub_one_of_pos (div_pos hp hv)
  have h' := Real.one_sub_inv_le_log_of_pos (div_pos hp hv)
  rw [Real.log_div hp.ne' hv.ne'] at h h'
  rw [inv_div] at h'
  have hδ := mul_le_mul_of_nonneg_left h hn.le
  have hε := mul_le_mul_of_nonneg_left h' hn.le
  rw [show n*((v+a/n)/v-1) = a/v by field_simp; ring] at hδ
  have hna : 0 < v*n+a := by rw [show v*n+a = (v+a/n)*n by field_simp]; positivity
  have han : 0 < n*v+a := by rwa [mul_comm n]
  rw [show n*(1-v/(v+a/n)) = a/v - (a^2/(v*(v+a/n)))/n by field_simp; ring] at hε
  have ha : a^2/(v*(v+a/n)) ≤ 2*a^2/v^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ 2*a^2*v by positivity)]
  rw [abs_of_nonpos (sub_nonpos.mpr hδ)]
  linarith only [hε, div_le_div_of_nonneg_right ha hn.le]

/-- A finite constant controlling the four logarithmic remainders. -/
def remainder (P q a b : ℝ) : ℝ :=
  2*(a+q*b)^2 / S P q^2 + 2*(q*b)^2 / B P q^2 +
  (2*(b+q*a)^2 / S P q^2 + 2*(q*a)^2 / B P q^2)

private theorem rate_logs (hq : 0 ≤ q) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    rate q x y = Real.log (x + B y q) - Real.log (B y q) +
      (Real.log (y + B x q) - Real.log (B x q)) := by
  have hb := Bpos hx hq
  have hc := Bpos hy hq
  rw [rate, Real.log_div (by positivity) hc.ne', Real.log_div (by positivity) hb.ne']

/-- The two first-order coefficients coincide and are equal to d. -/
theorem linear_term (hP : 0 ≤ P) (hq : 0 ≤ q) (a b : ℝ) :
    (a+q*b)/S P q - q*b/B P q + ((b+q*a)/S P q - q*a/B P q) = d P q*(a+b) := by
  have hb := Bpos hP hq
  have hs := Spos hP hq
  unfold d
  field_simp
  unfold S B
  ring

private theorem error_sum {a b c d e f g h : ℝ} (ha : |a| ≤ e) (hb : |b| ≤ f)
    (hc : |c| ≤ g) (hd : |d| ≤ h) :
    |a-b+(c-d)| ≤ e+f+(g+h) := by
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add ha hb)) ((abs_sub _ _).trans (add_le_add hc hd)))

/-- An explicit O(1/n) estimate for the aggregate change in rate
on the n compensating coordinates. -/
theorem compensation_error (hP : 0 < P) (hq : 0 ≤ q) (a b : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      |(n:ℝ) * (rate q (P+a/n) (P+b/n) - rate q P P) - d P q*(a+b)| ≤
        remainder P q a b / n := by
  have hb := Bpos hP.le hq
  have hs := Spos hP.le hq
  have he {v : ℝ} (hv : 0 < v) (z : ℝ) :
      ∀ᶠ n : ℕ in atTop, v/2 ≤ v+z/n :=
    (perturb_tendsto v z).eventually (eventually_ge_nhds (by linarith))
  filter_upwards [eventually_gt_atTop 0, he hP a, he hP b, he hs (a+q*b), he hs (b+q*a),
    he hb (q*a), he hb (q*b)] with n hn ha hb' hu hv hw hz
  have hn' : 0 < (n:ℝ) := by positivity
  have hn₁ : 0 ≤ P+a/n := le_trans (by positivity) ha
  have hn₂ : 0 ≤ P+b/n := le_trans (by positivity) hb'
  have hδ := error_sum (log_error hs hn' hu) (log_error hb hn' hz)
    (log_error hs hn' hv) (log_error hb hn' hw)
  rw [rate_logs hq hn₁ hn₂, rate_logs hq hP.le hP.le, ← linear_term hP.le hq,
    show P+a/n+B (P+b/n) q = S P q + (a+q*b)/n by unfold S B; ring,
    show P+b/n+B (P+a/n) q = S P q + (b+q*a)/n by unfold S B; ring,
    show B (P+a/n) q = B P q + q*a/n by unfold B; ring,
    show B (P+b/n) q = B P q + q*b/n by unfold B; ring]
  unfold remainder S
  unfold S at hδ
  convert hδ using 1
  · congr 1
    ring
  · ring


/-- Coordinate zero receives power x and n coordinates share the remainder. -/
def allocation (P x : ℝ) (n : ℕ) : Fin (n+1) → ℝ :=
  Fin.cons (α := fun _ => ℝ) x (fun _ => P + (P-x)/n)

theorem allocation_feasible (hP : 0 < P) (hx : 0 ≤ x) :
    ∀ᶠ n : ℕ in atTop,
      (∀ i, 0 ≤ allocation P x n i) ∧ (∑ i, allocation P x n i) = ((n+1:ℕ):ℝ)*P := by
  filter_upwards [eventually_gt_atTop 0,
    (perturb_tendsto P (P-x)).eventually (eventually_gt_nhds hP)] with n hn h
  constructor
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [allocation] using hx
    · simpa [allocation] using h.le
  · rw [Fin.sum_univ_succ]
    simp only [allocation, Fin.cons_zero, Fin.cons_succ, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have hnr : 0 < (n:ℝ) := by positivity
    field_simp
    ring

/-- Total loss in twice the rate of an allocation with one exceptional coordinate. -/
def loss (P q x y : ℝ) (n : ℕ) : ℝ :=
  ((n+1:ℕ):ℝ) * rate q P P - ∑ i, rate q (allocation P x n i) (allocation P y n i)

/-- A version of the exceptional-coordinate estimate for any fixed first
pair x,y. No limit interchange across a family of allocations is required. -/
theorem loss_error (hP : 0 < P) (hq : 0 ≤ q) (x y : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      |loss P q x y n - (rate q P P + d P q * (x+y-2*P) - rate q x y)| ≤
        remainder P q (P-x) (P-y) / n := by
  filter_upwards [compensation_error hP hq (P-x) (P-y)] with n h
  unfold loss
  rw [Fin.sum_univ_succ]
  simp only [allocation, Fin.cons_zero, Fin.cons_succ, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [← abs_neg]
  convert h using 2
  ring

/-- In particular, at the axis contact the loss is J with an explicit
O(1/n) remainder, with n+1 coordinates in total. -/
theorem exceptional_coordinate (hP : 0 < P) (hq : 0 ≤ q) :
    let x := B P q * S P q - 1
    ∀ᶠ n : ℕ in atTop, |loss P q x 0 n - J P q| ≤ remainder P q (P-x) P / n := by
  have hb : 1 ≤ B P q := le_add_of_nonneg_right (mul_nonneg hq hP.le)
  have hs : 1 ≤ S P q := hb.trans (le_add_of_nonneg_left hP.le)
  have hx := sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le hb hs)
  have h := loss_error hP hq (B P q * S P q - 1) 0
  simp only [add_zero, sub_zero, rate_axis hx hq, add_sub_cancel, contact_gap hP.le hq] at h
  exact h

/-- Necessity of the common support inequality follows from one exceptional
coordinate and the individual power constraints, for any nonnegative x,y. -/
theorem support_of_bound (hP : 0 < P) (hq : 0 ≤ q) (h : DiagonalBound P q) : Support P q := by
  intro x y hx hy
  have ht : Tendsto (fun n : ℕ => -(remainder P q (P-x) (P-y) / n)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := remainder P q (P-x) (P-y))).div_atTop
      tendsto_natCast_atTop_atTop).neg
  rw [← sub_nonneg]
  apply le_of_tendsto ht
  filter_upwards [loss_error hP hq x y, allocation_feasible hP hx, allocation_feasible hP hy]
    with n he hx' hy'
  have hl : 0 ≤ loss P q x y n :=
    sub_nonneg.mpr (h _ _ _ hx'.1 hy'.1 hx'.2.le hy'.2.le)
  exact by linarith only [hl, (abs_le.mp he).2]

/-- Scalar Gaussian benchmark. The universal inequality for the sums of
the two logarithmic rates under separate power constraints is exact. -/
theorem diagonal_bound_iff (hP : 0 < P) (hq : 0 ≤ q) : DiagonalBound P q ↔ 0 ≤ J P q :=
  Iff.trans ⟨support_of_bound hP hq, bound_of_support hP.le hq⟩ (support_iff hP.le hq)


/-! ## Strict separation of the logarithmic and Gaussian tests -/

/-- Logarithmic margin in the symmetric channel. -/
def F (P q : ℝ) : ℝ :=
  q * S P q * Real.log (S P q / B P q) - 2 * B P q * Real.log (B P q) + B P q - 1

/-- The logarithmic margin as a function of m = qP at fixed t = qB. -/
private def margin (t m : ℝ) : ℝ :=
  (m+t) * Real.log ((m+t)/t) - 2*((m+1)*Real.log (m+1)) + m

private theorem margin_deriv {m t : ℝ} (hm : 0 ≤ m) (ht : 0 < t) :
    HasDerivAt (margin t) (Real.log ((m+t)/t) - 2*Real.log (m+1)) m := by
  have h := hasDerivAt_id' m
  have h₁ := h.add_const t
  have h₂ := h.add_const 1
  have h₃ := (h₁.div_const t).log (by dsimp; positivity)
  have h₄ := h₂.log (by dsimp; positivity)
  convert ((h₁.mul h₃).sub ((h₂.mul h₄).const_mul 2)).add h using 1
  · rfl
  field_simp
  ring

/-- At t ≥ 1/2, the fixed-t margin decreases from zero. This proves the
time-division restriction directly from the logarithmic test. -/
theorem t_lt_half (hP : 0 < P) (hq : 0 < q) (hf : 0 ≤ F P q) : q * B P q < 1/2 := by
  by_contra! h
  let t := q * B P q
  have hb := Bpos hP.le hq.le
  have ht : 0 < t := mul_pos hq hb
  have hanti : StrictAntiOn (margin t) (Set.Ici 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _)
    · intro m hm
      exact (margin_deriv hm ht).continuousAt.continuousWithinAt
    · intro m hm
      rw [interior_Ici] at hm
      have hm' : 0 < m := hm
      rw [(margin_deriv hm'.le ht).deriv, sub_neg]
      have hrel : (m+t)/t < (m+1)^2 := by
        rw [div_lt_iff₀ ht]
        have h2 : 1 ≤ 2*t := by change 1/2 ≤ t at h; linarith
        linarith only [mul_le_mul_of_nonneg_right h2 hm'.le, mul_pos (sq_pos_of_pos hm') ht]
      simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_lt_log (by positivity) hrel
  have hm := mul_pos hq hP
  have hne := hanti (le_refl (0:ℝ)) hm.le hm
  have h0 : margin t 0 = 0 := by simp [margin, ht.ne']
  have he : margin t (q*P) = F P q := by
    have e₁ : q*P + t = q*S P q := by unfold t S; ring
    have e₂ : q*S P q/t = S P q/B P q := by unfold t; field_simp
    rw [margin, e₁, e₂, show q*P+1 = B P q by unfold B; ring, F]
    unfold B
    ring
  rw [he, h0] at hne
  exact hne.not_ge hf

/-- Strict second-order logarithm estimate. This is π φ(π) > π²/2
written without division by π. -/
theorem strict_log_bound (hx : 0 < x) (h₁ : x < 1) :
    x^2/2 < -Real.log (1-x) - x := by
  have hab : |x| < 1 := by rwa [abs_of_pos hx]
  have hs := (hasSum_nat_add_iff' 2).mpr (Real.hasSum_pow_div_log_of_abs_lt_one hab)
  have hp := hasSum_lt (i := 0) (hf := hasSum_zero) (hg := hs)
    (by intro n; dsimp; positivity) (by dsimp; positivity)
  norm_num [Finset.sum_range_succ] at hp
  linarith only [hp]

/-- Direct subtraction of the two tests. The term log B - π is π φ(π). -/
theorem margin_gap (hP : 0 ≤ P) (hq : 0 ≤ q) :
    let t := q * B P q
    let π := q * P / B P q
    q * S P q * J P q - F P q = 2*(1-t)*(Real.log (B P q) - π) - t * π^2 := by
  have hb := Bpos hP hq
  have hs := Spos hP hq
  dsimp only
  rw [J, F, Real.log_div hs.ne' (by positivity), Real.log_pow, Real.log_div hs.ne' hb.ne']
  push_cast
  field_simp
  unfold S B
  ring

/-- The logarithmic sufficient test lies strictly inside the region of
the scalar Gaussian benchmark at every positive power and squared gain. -/
theorem J_pos_of_F_nonneg (hP : 0 < P) (hq : 0 < q) (hf : 0 ≤ F P q) : 0 < J P q := by
  have hb := Bpos hP.le hq.le
  have hs := Spos hP.le hq.le
  let π := q*P/B P q
  have hπ : 0 < π := div_pos (mul_pos hq hP) hb
  have hπ' : π < 1 := (div_lt_one hb).mpr (lt_add_of_pos_left _ zero_lt_one)
  have hlog := strict_log_bound hπ hπ'
  have hv : 1-π = (B P q)⁻¹ := by
    unfold π
    field_simp
    unfold B
    ring
  rw [hv, Real.log_inv, neg_neg] at hlog
  have ht := t_lt_half hP hq hf
  have hm : 0 < 2 * (1-q*B P q) := by linarith only [ht]
  have hi := mul_lt_mul_of_pos_left hlog hm
  have hg := mul_pos (show 0 < 1-2*(q*B P q) by linarith only [ht]) (sq_pos_of_pos hπ)
  apply (mul_pos_iff_of_pos_left (mul_pos hq hs)).mp
  have he := margin_gap hP.le hq.le
  dsimp only at he
  unfold π at hi hg
  linarith only [hf, hi, hg, he]

/-! ## Positive Gaussian power threshold -/

@[simp] theorem J_zero (q : ℝ) : J 0 q = 0 := by simp [J, S, B]

/-- The derivative at fixed squared gain, factored to reveal its sign. -/
theorem J_deriv (hP : 0 ≤ P) (hq : 0 ≤ q) :
    HasDerivAt (fun x => J x q)
      (P * (q * S P q + B P q * (1+q)) * (1-2*q-q*(1+q)*P) /
        (B P q * S P q)^2) P := by
  have hb := Bpos hP hq
  have hs := Spos hP hq
  have hi := hasDerivAt_id' P
  have hB : HasDerivAt (fun x => B x q) q P := by
    simpa [B] using (hi.const_mul q).const_add 1
  have hS : HasDerivAt (fun x => S x q) (1+q) P := hi.add hB
  have hL := (hS.div (hB.pow 3) (show B P q^3 ≠ 0 by positivity)).log
    (show S P q / B P q^3 ≠ 0 by positivity)
  have hD := ((hi.const_mul 2).const_add 1).div (hB.mul hS) (mul_pos hb hs).ne'
  convert (hL.const_add 1).sub hD using 1
  · rfl
  simp only [Pi.pow_apply, Pi.div_apply, Pi.mul_apply, Nat.cast_ofNat,
    show (3:ℕ)-1 = 2 from rfl]
  field_simp
  unfold S B
  ring

/-- Time division rules out the benchmark for sufficiently large power.
This gives a negative value of J without taking a logarithmic limit. -/
theorem J_neg_of_time_division (hP : 0 < P) (hq : 0 ≤ q) (ht : 1/2 < q * B P q) :
    J P q < 0 := by
  by_contra! hj
  have ha := (support_iff hP.le hq).mpr hj (P+P) 0 (by positivity) le_rfl
  rw [add_zero, show P+P-2*P = 0 by ring, mul_zero, add_zero, rate_axis (by positivity) hq,
    ← Real.exp_le_exp, Real.exp_log (by positivity), exp_rate hq hP.le hP.le] at ha
  have hn : 1-2*q-q^2*(P+P) < 0 := by unfold B at ht; linarith only [ht]
  have hp : 0 < P*P/(1+q*(P+P)+q^2*(P*P)) := by positivity
  exact (not_lt.mpr ha) (add_lt_of_neg_right _ (mul_neg_of_neg_of_pos hn hp))

/-- For 0 < q < 1/2, J has a single positive root, is positive below it
at positive powers, and is negative above it. -/
theorem threshold (hq : 0 < q) (hq' : q < 1/2) :
    ∃ r : ℝ, 0 < r ∧ J r q = 0 ∧
      (∀ P : ℝ, 0 < P → P < r → 0 < J P q) ∧ (∀ P : ℝ, r < P → J P q < 0) := by
  let c := (1-2*q)/(q*(1+q))
  have hc : 0 < c := div_pos (by linarith only [hq']) (by positivity)
  have hct : c*(q*(1+q)) = 1-2*q := div_mul_cancel₀ _ (by positivity)
  let f := fun x => J x q
  have hcont : ContinuousOn f (Set.Ici 0) := by
    intro x hx
    exact (J_deriv hx hq.le).continuousAt.continuousWithinAt
  have hinc : StrictMonoOn f (Set.Icc 0 c) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hcont.mono (fun _ h => h.1))
    intro x hx
    rw [interior_Icc] at hx
    have hxp : 0 < x := hx.1
    have hs := Spos hxp.le hq.le
    have hb := Bpos hxp.le hq.le
    have ht : 0 < 1-2*q-q*(1+q)*x := by
      linarith only [hct, mul_lt_mul_of_pos_right hx.2 (show 0 < q*(1+q) by positivity)]
    rw [show deriv f x = _ from (J_deriv hxp.le hq.le).deriv]
    positivity
  have hdec : StrictAntiOn f (Set.Ici c) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _) (hcont.mono (Set.Ici_subset_Ici.mpr hc.le))
    intro x hx
    rw [interior_Ici] at hx
    have hxp := hc.trans (show c < x from hx)
    have hs := Spos hxp.le hq.le
    have hb := Bpos hxp.le hq.le
    have ht : 1-2*q-q*(1+q)*x < 0 := by
      linarith only [hct, mul_lt_mul_of_pos_right (show c < x from hx)
        (show 0 < q*(1+q) by positivity)]
    rw [show deriv f x = _ from (J_deriv hxp.le hq.le).deriv]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) ht) (by positivity)
  have hearly : ∀ x : ℝ, 0 < x → x ≤ c → 0 < f x := by
    intro x hx hxc
    have h := hinc (show (0:ℝ) ∈ Set.Icc 0 c from ⟨le_rfl,hc.le⟩) ⟨hx.le,hxc⟩ hx
    simpa only [f, J_zero] using h
  let L := c + 1/q^2
  have hcL : c < L := lt_add_of_pos_right _ (by positivity)
  have ht : 1/2 < q * B L q := by
    have he : q * B L q = q * B c q + 1 := by unfold L B; field_simp; ring
    linarith only [he, mul_pos hq (Bpos hc.le hq.le)]
  have hL : f L < 0 := J_neg_of_time_division (hc.trans hcL) hq.le ht
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hcL.le
    (hcont.mono (show Set.Icc c L ⊆ Set.Ici 0 from fun _ h => hc.le.trans h.1))
    (show (0:ℝ) ∈ Set.Icc (f L) (f c) from ⟨hL.le,(hearly c hc le_rfl).le⟩)
  refine ⟨r, hc.trans_le hr.1, hr0, ?_, ?_⟩
  · intro x hx hxr
    rcases le_total x c with h | h
    · exact hearly x hx h
    · exact hr0 ▸ hdec h hr.1 hxr
  · intro x hrx
    exact hr0 ▸ hdec hr.1 (hr.1.trans hrx.le) hrx

/-- Uniqueness in the positive half-line. The zero-power root is excluded. -/
theorem unique_positive_root (hq : 0 < q) (hq' : q < 1/2) :
    ∃! r : ℝ, 0 < r ∧ J r q = 0 := by
  obtain ⟨r, hr, h0, hpos, hneg⟩ := threshold hq hq'
  refine ⟨r, ⟨hr, h0⟩, ?_⟩
  rintro x ⟨hx, he⟩
  rcases lt_trichotomy x r with h | h | h
  · exact False.elim ((hpos x hx h).ne' he)
  · exact h
  · exact False.elim ((hneg x h).ne he)

/-- The unique positive root is the exact endpoint of the diagonal test.
Every positive power passing the logarithmic test is strictly below it. -/
theorem benchmark_threshold (hq : 0 < q) (hq' : q < 1/2) :
    ∃ r : ℝ, 0 < r ∧ J r q = 0 ∧
      (∀ P : ℝ, 0 < P → (DiagonalBound P q ↔ P ≤ r)) ∧
      (∀ P : ℝ, 0 < P → 0 ≤ F P q → P < r) := by
  obtain ⟨r, hr, h0, hpos, hneg⟩ := threshold hq hq'
  refine ⟨r, hr, h0, ?_, ?_⟩
  · intro x hx
    rw [diagonal_bound_iff hx hq.le]
    constructor
    · intro hj
      exact le_of_not_gt (fun h => (hneg x h).not_ge hj)
    · intro h
      rcases h.eq_or_lt with he | hl
      · exact (he.symm ▸ h0 : J x q = 0).ge
      · exact (hpos x hx hl).le
  · intro x hx hf
    have hj := J_pos_of_F_nonneg hx hq hf
    rcases lt_trichotomy x r with h | h | h
    · exact h
    · exact False.elim (hj.ne' (h.symm ▸ h0))
    · exact False.elim ((hneg x h).not_ge hj.le)

end
end TIN.Gaussian
