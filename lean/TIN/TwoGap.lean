import TIN.PhysicalTwo
import TIN.DiagonalSufficiency
import TIN.TwoCompact

/-!
# Strict separation from the Gaussian power benchmark

Evaluate the scalar Gaussian comparison at one coordinate, where the
signal and noise variances may depart from their averages. The two-level
cancellation then gives a lower bound on the contact gap without taking
a limit of compensating coordinates.
-/

namespace TIN.TwoGap
noncomputable section
open TwoComparison
variable {P q s L₂ g : ℝ}

open TwoLevels Sharp Gaussian
variable {x y t L : ℝ}

private def obs (P q x s : ℝ) : ℝ := psi ((q * x + s) / (q * P + s))
private def out (P q x y s : ℝ) : ℝ := psi ((x + q * y + s) / (P + q * P + s))

/-- The one-coordinate slack test has no average-power hypothesis. -/
private theorem coordinate (hP : 0 < P) (hq : 0 < q) (hs : 1 ≤ s)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 < t) (hL : 0 < L)
    (hd : 0 ≤ margin (q * P) q s t L) :
    let m := q * P
    (m + t) / R m q 1 * obs P q x t - L * ((m + s) / R m q 1 * obs P q y s) ≤
      R m q s / R m q 1 * out P q x y s := by
  intro m
  have hm : 0 < m := mul_pos hq hP
  have hs0 := zero_lt_one.trans_le hs
  have hR := R_pos hm hq zero_lt_one
  have hS := R_pos hm hq hs0
  have hk : 0 < noise m q s L := div_pos (mul_pos hL (add_pos hm hs0)) hS
  have ha : 0 < TwoComparison.reference m q s t := div_pos (add_pos hm ht) hS
  have h := DiagonalSufficiency.slack_nonneg (div_pos hm ht)
    (div_pos (mul_pos hq (add_pos hm hs0)) ht) ha.le hk
    ((margin_iff_scalar hm hq hs0 ht hL).mp hd)
    (show 0 ≤ q * x / t by positivity) (show 0 < q * (q * y + s) / t by positivity)
  have he : (q * x / t + q * (q * y + s) / t) / (m / t + q * (m + s) / t) =
      (x + q * y + s) / (P + q * P + s) := by
    rw [← add_div, ← add_div, div_div_div_cancel_right₀ ht.ne']
    unfold m
    rw [← mul_add, ← mul_add, mul_div_mul_left _ _ hq.ne', ← add_assoc, ← add_assoc]
  have hf : (q * x / t + 1) / (1 + m / t) = (q * x + t) / (q * P + t) := by
    rw [add_comm 1, ← div_self ht.ne', ← add_div, ← add_div,
      div_div_div_cancel_right₀ ht.ne']
  rw [Necessity.slack, he, div_div_div_cancel_right₀ ht.ne', mul_div_mul_left _ _ hq.ne', hf] at h
  have ha' : R m q s / R m q 1 * TwoComparison.reference m q s t = (m + t) / R m q 1 := by
    rw [TwoComparison.reference, mul_comm, div_mul_div_cancel₀ hS.ne']
  have hk' : R m q s / R m q 1 * noise m q s L = L * ((m + s) / R m q 1) := by
    rw [noise, mul_comm, div_mul_div_cancel₀ hS.ne', mul_div_assoc]
  have hh := mul_le_mul_of_nonneg_left (sub_nonneg.mp h) (div_pos hS hR).le
  rw [mul_add, ← mul_assoc, ha', ← mul_assoc _ (noise m q s L), hk', mul_assoc L] at hh
  exact sub_le_iff_le_add.mpr hh

private theorem strict_smoothing {a b z : ℝ} (ha : 0 < a) (hab : a < b)
    (hz : 0 < z) (hne : z ≠ 1) :
    b / a * psi (a / b * z + (1 - a / b)) < psi z := by
  have hb := ha.trans hab
  have ht := div_pos ha hb
  have ht' := (div_lt_one hb).mpr hab
  have h := strictConcaveOn_log_Ioi.2 (Set.mem_Ioi.mpr hz) (Set.mem_Ioi.mpr zero_lt_one)
    hne ht (sub_pos.mpr ht') (add_sub_cancel _ _)
  simp only [smul_eq_mul, Real.log_one, mul_zero, mul_one, add_zero] at h
  have h' : psi (a / b * z + (1 - a / b)) < a / b * psi z := by
    unfold psi
    linarith only [h]
  apply (mul_lt_mul_of_pos_left h' (div_pos hb ha)).trans_eq
  rw [← mul_assoc, div_mul_div_cancel₀ ha.ne', div_self hb.ne', one_mul]

private theorem loss (hP : 0 < P) (hq : 0 < q) (hs : 1 < s)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let m := q * P
    let z := (x + q * y + 1) / (P + q * P + 1)
    let Es := R m q s / R m q 1 * out P q x y s
    Es ≤ out P q x y 1 ∧ (z ≠ 1 → Es < out P q x y 1) := by
  intro m z Es
  have hm : 0 < m := mul_pos hq hP
  have hs0 := zero_lt_one.trans hs
  have hR := R_pos hm hq zero_lt_one
  have hRs := R_pos hm hq hs0
  have hlt : R m q 1 < R m q s :=
    add_lt_add_right (mul_lt_mul_of_pos_left (add_lt_add_right hs m) hq) m
  have hv (v : ℝ) : R m q v = q * (P + q * P + v) := by unfold R m; ring
  have hz : 0 < z := by unfold z; positivity
  have he : Es = R m q s / R m q 1 *
      psi (R m q 1 / R m q s * z + (1 - R m q 1 / R m q s)) := by
    unfold Es out
    rw [hv, hv, mul_div_mul_left _ _ hq.ne', mul_div_mul_left _ _ hq.ne']
    congr 2
    unfold z
    field_simp
    ring
  change Es ≤ psi z ∧ (z ≠ 1 → Es < psi z)
  rw [he]
  by_cases h : z = 1
  · simp [h]
  exact ⟨(strict_smoothing hR hlt hz h).le, fun _ => strict_smoothing hR hlt hz h⟩

private theorem coord_cancel (hP : 0 < P) (hq : 0 < q) (hs : 1 ≤ s)
    (ht : q * (q * P + s) < 1) (ha : admissible (q * P) q s L₂)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let m := q * P
    let G := fun u => (m + s) / R m q 1 * obs P q u s
    alpha (ratio m q) * (G x - G y) ≤
      R m q s / R m q 1 * out P q x y s - obs P q x 1 := by
  intro m G
  have hm : 0 < m := mul_pos hq hP
  have hr := ratio_gt_one hm hq hs ht
  have hL := mul_pos (sub_pos.mpr hr) (sub_pos.mpr ha.2.1)
  have hu := coordinate hP hq hs hx hy zero_lt_one hL ha.2.2.1
  have hv := coordinate hP hq hs hx hy (zero_lt_one.trans_le hs) ha.1 ha.2.2.2
  have h : (m + 1) / R m q 1 = ratio m q := by rw [R, ratio, add_comm m 1]
  dsimp only at hu hv
  unfold m at h
  rw [h] at hu
  exact (cancellation (L₂ := L₂) hr le_rfl hu hv).1

/-- For exceptional powers X,0 the sum of the one-coordinate Gaussian
deficit differences is the gap to the common supporting plane. -/
private theorem identity_axis (hP : 0 < P) (hq : 0 < q) (hx : 0 ≤ x) :
    (out P q x 0 1 - obs P q x 1) + (out P q 0 x 1 - obs P q 0 1) =
      rate q P P + d P q * (x - 2*P) - Real.log (1 + x) := by
  have hB : 0 < B P q := by unfold B; positivity
  have hS : 0 < S P q := by unfold S; positivity
  have hY : 0 < q*x+1 := by positivity
  have he : P + q * P + 1 = S P q := by unfold S B; ring
  have hf : q * P + 1 = B P q := by unfold B; ring
  rw [rate_diag, out, out, obs, obs, he, hf, mul_zero, add_zero, zero_add, zero_add]
  unfold psi
  rw [Real.log_div (by positivity) hS.ne', Real.log_div hY.ne' hB.ne',
    Real.log_div hY.ne' hS.ne', Real.log_div one_ne_zero hB.ne',
    Real.log_div hS.ne' hB.ne', Real.log_one, add_comm 1 x]
  have hh : (x + 1) / S P q - (q*x+1) / B P q +
      ((q*x+1) / S P q - 1 / B P q) = d P q * (x - 2 * P) := by
    unfold d
    field_simp
    unfold S B
    ring
  linarith only [hh]

/-- For a strictly positive additional smoothing variance the first
exceptional output contributes the explicit strict lower bound in the paper. -/
theorem smoothing_gap (hP : 0 < P) (hq : 0 < q) (hs : 1 < s)
    (ht : q * (q * P + s) < 1) (ha : admissible (q * P) q s L₂) :
    let β := R (q*P) q 1 / R (q*P) q s
    0 < psi (B P q) - β⁻¹ * psi (1 + β * (B P q - 1)) ∧
    psi (B P q) - β⁻¹ * psi (1 + β * (B P q - 1)) ≤ J P q := by
  intro β
  let X := B P q * S P q - 1
  have hB : 1 < B P q := lt_add_of_pos_right _ (mul_pos hq hP)
  have hS : 1 < S P q := hB.trans (lt_add_of_pos_left _ hP)
  have hx : 0 ≤ X := sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le hB.le hS.le)
  have eR : R (q*P) q s / R (q*P) q 1 = β⁻¹ := (inv_div ..).symm
  have hz : (X + q * 0 + 1) / (P + q * P + 1) = B P q := by
    have hs' : P + q * P + 1 = S P q := by unfold S B; ring
    rw [hs', mul_zero, add_zero, show X + 1 = B P q * S P q by unfold X; ring,
      mul_div_cancel_right₀ _ (zero_lt_one.trans hS).ne']
  have hf : out P q X 0 s = psi (1 + β * (B P q - 1)) := by
    have hv (v : ℝ) : R (q*P) q v = q * (P + q * P + v) := by unfold R; ring
    unfold out β
    rw [hv, hv, mul_div_mul_left _ _ hq.ne']
    apply congrArg psi
    have hs0 := zero_lt_one.trans hs
    rw [div_mul_eq_mul_div]
    field_simp
    unfold X S B
    ring
  have he : out P q X 0 1 = psi (B P q) := by rw [out, hz]
  have h₁ := (loss hP hq hs hx (le_refl 0)).2 (hz.trans_ne hB.ne')
  have h₂ := (loss hP hq hs (le_refl 0) hx).1
  have h₃ := coord_cancel hP hq hs.le ht ha hx (le_refl 0)
  have h₄ := coord_cancel hP hq hs.le ht ha (le_refl 0) hx
  have h₅ := identity_axis hP hq hx
  have eX : 1 + X = B P q * S P q := by unfold X; ring
  rw [eX] at h₅
  have h₆ := contact_gap hP.le hq.le
  change rate q P P + d P q * (X - 2 * P) - Real.log (B P q * S P q) = J P q at h₆
  rw [← he, ← hf, ← eR]
  exact ⟨sub_pos.mpr h₁, by linarith only [h₂, h₃, h₄, h₅, h₆]⟩

/-- Both cases, with no hypothesis on the sign of the Gaussian margin. -/
theorem feasible_strict (hg : 0 < g) (h : P ∈ Cost.powers g) : 0 < J P (g^2) := by
  obtain ⟨s, L, hP, hs, ht, ha⟩ := h
  have hq := sq_pos_of_pos hg
  rcases hs.eq_or_lt with rfl | hs
  · rw [add_comm _ 1] at ht
    have hf := (TwoLevels.one_level_log hP hq).mp ⟨ht, L, ha⟩
    exact J_pos_of_F_nonneg hP hq ((Logarithmic.F_iff_logarithmic hP g).mpr hf)
  · obtain ⟨h₁, h₂⟩ := smoothing_gap hP hq hs ht ha
    exact h₁.trans_le h₂

/-- Strict separation from the Gaussian benchmark follows at the attained threshold. -/
theorem strict (hg : 0 < g) (hg' : g < 1 / Real.sqrt 2) :
    Cost.P_two g < Threshold.P_G g := by
  obtain ⟨hw, _, _, hf, _⟩ := Threshold.strict_thresholds hg hg'
  have hn : (Cost.powers g).Nonempty := ⟨_, PhysicalTwo.log_subset hg ⟨hw, hf.ge⟩⟩
  have h := TwoCompact.attained hg hn
  have hP : 0 < Cost.P_two g := by obtain ⟨_, _, h⟩ := h; exact h.1
  exact Threshold.lt_P_G_of_J_pos hP hg (feasible_strict hg h)

/-- The complete threshold chain for independently signed cross gains. -/
theorem thresholds (a b : Bool) (hg : 0 < g) (hg' : g < 1 / Real.sqrt 2) :
    Asymptotic.P_W g ≤ Cost.P_two g ∧
    Cost.P_two g ≤ Symmetric.P_star (Operational.sumCapacity a b) g ∧
    Symmetric.P_star (Operational.sumCapacity a b) g ≤ Threshold.P_G g ∧
    Cost.P_two g < Threshold.P_G g := by
  obtain ⟨h₁, h₂, h₃⟩ := PhysicalTwo.thresholds a b hg
  exact ⟨h₁, h₂, h₃, strict hg hg'⟩

end
end TIN.TwoGap
