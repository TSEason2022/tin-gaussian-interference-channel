import TIN.Weights

/-!
# A finite construction when one reduced parameter is below one

The disturbance powers are `B = s²` and `1 + 1/B`, with weights `1/s` and
`1`. Explicit bounds replace the two asymptotic estimates. Only the scalar
weight inequalities are addressed here.
-/

namespace TIN.Unbalanced

open TIN.Weights

noncomputable section

/-- A linear upper bound on the small argument of the second row. -/
private lemma phi_small {v : ℝ} (hv : 0 < v) (hv' : v ≤ 1 / 2) :
    phi v ≤ 2 * v := by
  have hw : 0 < 1 - v := by linarith
  have h := Real.log_le_sub_one_of_pos (one_div_pos.mpr hw)
  rw [one_div, Real.log_inv] at h
  simp only [phi, hv.ne', ↓reduceIte]
  rw [sub_le_iff_le_add, div_le_iff₀ hv]
  refine h.trans ?_
  rw [sub_le_iff_le_add, ← one_div, div_le_iff₀ hw]
  linarith only [mul_nonneg (sq_nonneg v) (by linarith : 0 ≤ 1 - 2 * v)]

/-- At the second receiver the gap stays uniformly positive. The estimate
comes from applying `log x ≤ x − 1` to the ratio of the two complements. -/
theorem phi_gap {B t : ℝ} (hB : 1 < B) (ht : 0 < t) (ht' : t < 1)
    (hlog : Real.log B ≤ (B - 1) / 2) :
    phi ((B - 1) / B) + (1 - t) / 2 ≤ phi ((B - 1) / (B - 1 + t)) := by
  let p := (B - 1) / (B - 1 + t)
  let y := (B - 1) / B
  have hB₀ := zero_lt_one.trans hB
  have hm := sub_pos.mpr hB
  have hd := add_pos hm ht
  have hp : 0 < p := div_pos hm hd
  have hy : 0 < y := div_pos hm hB₀
  have hcp : 0 < 1 - p := sub_pos.mpr ((div_lt_one hd).mpr (lt_add_of_pos_right _ ht))
  have ecy : 1 - y = 1 / B := by
    dsimp [y]
    field_simp
    ring
  have hcy : 0 < 1 - y := ecy.symm ▸ one_div_pos.mpr hB₀
  have ely : Real.log (1 - y) = -Real.log B := by rw [ecy, one_div, Real.log_inv]
  have hratio : 1 - (1 - p) / (1 - y) = (1 - t) * p := by
    rw [ecy]
    dsimp [p]
    field_simp
    ring
  have hl : Real.log B + (1 - t) * p ≤ -Real.log (1 - p) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hcp hcy)
    rw [Real.log_div hcp.ne' hcy.ne', ely] at h
    linarith only [h, hratio]
  have hc : Real.log B / y * p ≤ Real.log B + (1 - t) / 2 * p := by
    calc
      Real.log B / y * p =
          Real.log B + (1 - t) / (B - 1 + t) * Real.log B := by
            dsimp [p, y]
            field_simp
            ring
      _ ≤ Real.log B + (1 - t) / (B - 1 + t) * ((B - 1) / 2) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog (div_pos (sub_pos.mpr ht') hd).le)
      _ = Real.log B + (1 - t) / 2 * p := by dsimp [p]; ring
  change phi y + (1 - t) / 2 ≤ phi p
  simp only [phi, hy.ne', hp.ne', ↓reduceIte, ely, neg_neg]
  apply le_of_mul_le_mul_right _ hp
  rw [add_mul, sub_mul, sub_mul, div_mul_cancel₀ _ hp.ne']
  linarith only [hl, hc]

/-- Reducing both rows to one small ratio. For the first row the scaling
bound gives a common factor `phi x`. The second uses the uniform gap above. -/
private lemma sufficient {x z B t r : ℝ}
    (hx : 0 < x) (hx' : x < 1) (hz : 0 < z) (hB : 1 < B)
    (ht : 0 < t) (ht' : t < 1) (hr : 0 < r) (hr' : r ≤ 1)
    (hrB : r ^ 2 = 1 / B) (hlog : Real.log B ≤ (B - 1) / 2)
    (hsmall : z / r ≤ (1 - t) / 4) :
    normalized x ((B - 1) / (B - 1 + t)) z ((B - 1 + t) / B) r 1 := by
  let p := (B - 1) / (B - 1 + t)
  let w := (B - 1 + t) / B
  have hB₀ := zero_lt_one.trans hB
  have hm := sub_pos.mpr hB
  have hd := add_pos hm ht
  have hp : 0 < p := div_pos hm hd
  have hp' : p < 1 := (div_lt_one hd).mpr (lt_add_of_pos_right _ ht)
  have hw : 0 < w := div_pos hd hB₀
  have hw' : w < 1 := (div_lt_one hB₀).mpr (by linarith)
  have hzr : z < r := (div_lt_one hr).mp (by linarith)
  have hbudget : w + r * z ≤ 1 := by
    calc
      w + r * z = w + r ^ 2 * (z / r) := by field_simp
      _ ≤ w + r ^ 2 * (1 - t) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg r))
      _ = 1 := by rw [hrB]; dsimp [w]; field_simp; ring
  refine ⟨hzr, hr', hw', le_rfl, ?_, ?_⟩
  · rw [div_one]
    have h := add_le_add (phi_scale hx hx' hw hw'.le)
      (mul_le_mul_of_nonneg_left (phi_scale hx hx' hz (hzr.le.trans hr')) hr.le)
    rw [← mul_assoc, ← add_mul] at h
    exact h.trans (mul_le_of_le_one_left (phi_pos hx hx').le hbudget)
  · change phi (z * p / r) + 1 * phi (w * p) ≤ phi p
    have ewp : w * p = (B - 1) / B := by
      dsimp [w, p]
      field_simp
    have hv : 0 < z * p / r := div_pos (mul_pos hz hp) hr
    have hv' : z * p / r ≤ (1 - t) / 4 := by
      rw [mul_div_right_comm]
      exact (mul_le_of_le_one_right (div_pos hz hr).le hp'.le).trans hsmall
    have hvφ : phi (z * p / r) ≤ (1 - t) / 2 :=
      (phi_small hv (by linarith)).trans (by linarith)
    rw [one_mul, ewp, add_comm]
    exact (add_le_add le_rfl hvφ).trans (phi_gap hB ht ht' hlog)

/-- A finite sufficient scale. The reduced parameters need not be ordered.
Take disturbance powers `B₁ = s²`, `B₂ = 1 + 1/B₁` and weights `(1/s, 1)`. -/
theorem at_scale {u₁ u₂ s : ℝ} (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (hu₂' : u₂ < 1)
    (hs : 3 ≤ s) (hscale : 4 * (1 + u₁ ^ 2) ≤ s * (1 - u₂ ^ 2)) :
    let B₁ := s ^ 2
    let B₂ := 1 + 1 / B₁
    normalized ((B₂ - 1) / (B₂ - 1 + u₁ ^ 2 / B₁))
      ((B₁ - 1) / (B₁ - 1 + u₂ ^ 2 / B₂))
      ((B₂ - 1 + u₁ ^ 2 / B₁) / B₂) ((B₁ - 1 + u₂ ^ 2 / B₂) / B₁) (1 / s) 1 := by
  have hs₀ : 0 < s := by linarith
  have hB₁ : 1 < s ^ 2 := by nlinarith
  have hB₂ : 1 < 1 + 1 / s ^ 2 := lt_add_of_pos_right _ (by positivity)
  have hm := sub_pos.mpr hB₂
  have ht₁ : 0 < u₁ ^ 2 / s ^ 2 := by positivity
  have ht₂ : 0 < u₂ ^ 2 / (1 + 1 / s ^ 2) := by positivity
  have ht₂' := div_lt_self (sq_pos_of_pos hu₂) hB₂
  have hu₂sq : u₂ ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).mpr (by rwa [abs_of_pos hu₂])
  have hlog : Real.log (s ^ 2) ≤ (s ^ 2 - 1) / 2 := by
    rw [Real.log_pow]
    norm_num
    nlinarith only [Real.log_le_sub_one_of_pos hs₀,
      mul_nonneg (by linarith : 0 ≤ s - 1) (by linarith : 0 ≤ s - 3)]
  refine sufficient (div_pos hm (add_pos hm ht₁))
    ((div_lt_one (add_pos hm ht₁)).mpr (lt_add_of_pos_right _ ht₁))
    (div_pos (add_pos hm ht₁) (zero_lt_one.trans hB₂)) hB₁ ht₂ (ht₂'.trans hu₂sq)
    (one_div_pos.mpr hs₀) ((div_le_one hs₀).mpr (by linarith)) (by rw [div_pow, one_pow])
    hlog ?_
  have ez : (1 + 1 / s ^ 2 - 1 + u₁ ^ 2 / s ^ 2) / (1 + 1 / s ^ 2) =
      (1 + u₁ ^ 2) / (s ^ 2 + 1) := by
    rw [add_sub_cancel_left]
    field_simp
  rw [ez]
  calc
    (1 + u₁ ^ 2) / (s ^ 2 + 1) / (1 / s) ≤ (1 + u₁ ^ 2) / s := by
      field_simp
      linarith only [sq_nonneg u₁]
    _ ≤ (1 - u₂ ^ 2) / 4 := by
      rw [div_le_iff₀ hs₀]
      linarith only [hscale]
    _ ≤ (1 - u₂ ^ 2 / (1 + 1 / s ^ 2)) / 4 := by linarith only [ht₂']

/-- A normalized pair exists when the second reduced parameter is below one.
The power parameter and the first weight are chosen jointly. -/
theorem exists_normalized {u₁ u₂ : ℝ} (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (hu₂' : u₂ < 1) :
    ∃ B : ℝ, 1 < B ∧ ∃ r₁ : ℝ,
      normalized ((1 + 1 / B - 1) / (1 + 1 / B - 1 + u₁ ^ 2 / B))
        ((B - 1) / (B - 1 + u₂ ^ 2 / (1 + 1 / B)))
        ((1 + 1 / B - 1 + u₁ ^ 2 / B) / (1 + 1 / B))
        ((B - 1 + u₂ ^ 2 / (1 + 1 / B)) / B) r₁ 1 := by
  let s := max 3 (4 * (1 + u₁ ^ 2) / (1 - u₂ ^ 2))
  have hs : 3 ≤ s := le_max_left _ _
  have hu₂sq : u₂ ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).mpr (by rwa [abs_of_pos hu₂])
  have hscale : 4 * (1 + u₁ ^ 2) ≤ s * (1 - u₂ ^ 2) :=
    (div_le_iff₀ (sub_pos.mpr hu₂sq)).mp (le_max_right _ _)
  exact ⟨s ^ 2, by nlinarith, 1 / s, at_scale hu₁ hu₂ hu₂' hs hscale⟩

end
end TIN.Unbalanced
