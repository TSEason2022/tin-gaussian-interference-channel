import TIN.RampData

/-!
# Signed enclosures for a single affine segment

A lower bound rounds a positive density down and a negative density up
in magnitude. For an upper bound the roles reverse. In both cases the
same integer density occurs at the two endpoints with opposite signs.
The abscissa difference multiplying it is nonnegative at every tick.
-/

namespace TIN.RampData

open PathData PathCheck

theorem ramp_phys (C : Corner) (hh : 0 < unitDen C) (a z : ℕ) :
    max (phys C a - phys C z) 0 = phys C (a - z) := by
  rcases lt_or_ge z a with h | h
  · rw [max_eq_left (sub_nonneg.mpr (phys_strict hh h).le)]
    unfold phys
    rw [Nat.cast_sub h.le, sub_div]
  · rw [max_eq_right (sub_nonpos.mpr (phys_mono C h)), Nat.sub_eq_zero_of_le h]
    simp [phys]

private theorem phys_max (C : Corner) (a c : ℕ) :
    max (phys C a) (phys C c) = phys C (max a c) := by
  rcases le_total a c with h | h
  · rw [max_eq_right h, max_eq_right (phys_mono C h)]
  · rw [max_eq_left h, max_eq_left (phys_mono C h)]

private theorem phys_min (C : Corner) (a c : ℕ) :
    min (phys C a) (phys C c) = phys C (min a c) := by
  rcases le_total a c with h | h
  · rw [min_eq_left h, min_eq_left (phys_mono C h)]
  · rw [min_eq_right h, min_eq_right (phys_mono C h)]

private theorem rounding (n d : ℕ) :
    ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / d ∧
    (n : ℝ) / d ≤ (( (n + d - 1) / d : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  constructor
  · apply (le_div_iff₀ hd').mpr
    exact_mod_cast Nat.div_mul_le_self n d
  · apply (div_le_iff₀ hd').mpr
    have hu : n ≤ ((n + d - 1) / d) * d := by
      rw [Nat.mul_comm]
      have hm := Nat.mod_lt (n + d - 1) hd
      have he := Nat.mod_add_div (n + d - 1) d
      omega
    exact_mod_cast hu

/-- The length in ticks remaining above the threshold. -/
private noncomputable def span (a c z : ℕ) : ℝ :=
  ((max a c - z : ℕ) : ℝ) - ((min a c - z : ℕ) : ℝ)

private theorem span_nonneg (a c z : ℕ) : 0 ≤ span a c z := by
  exact sub_nonneg.mpr (Nat.cast_le.mpr (Nat.sub_le_sub_right
    ((min_le_left a c).trans (le_max_left a c)) z))

private theorem unsigned (C : Corner) (hh : 0 < unitDen C) (b n d a c z : ℕ) (hd : 0 < d) :
    (b : ℝ) * scale * unitDen C * Interpolation.bar (phys C n / (d : ℝ))
      (phys C a) (phys C c) (phys C z) =
    ((b * n * scale : ℕ) : ℝ) / ((d * (max a c - min a c) : ℕ) : ℝ) * span a c z := by
  rw [Interpolation.bar, phys_max, phys_min, ramp_phys C hh, ramp_phys C hh]
  have hle : min a c ≤ max a c := (min_le_left _ _).trans (le_max_left _ _)
  rcases hle.eq_or_lt with h | h
  · simp [span, h]
  have hH : (0 : ℝ) < unitDen C := Nat.cast_pos.mpr hh
  have hD : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hu : (0 : ℝ) < (max a c : ℕ) - (min a c : ℕ) := sub_pos.mpr (Nat.cast_lt.mpr h)
  unfold phys span
  rw [← sub_div, ← sub_div, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hle]
  field_simp

private theorem events_pair (hi lo w z : ℕ) (neg : Bool) :
    total [ramp hi w neg, ramp lo w (!neg)] z =
      if neg then -((w : ℝ) * (((hi - z : ℕ) : ℝ) - ((lo - z : ℕ) : ℝ)))
      else (w : ℝ) * (((hi - z : ℕ) : ℝ) - ((lo - z : ℕ) : ℝ)) := by
  cases neg <;> simp [total, value, ramp] <;> ring

private theorem bar_neg (w u v x : ℝ) :
    Interpolation.bar (-w) u v x = -Interpolation.bar w u v x := by
  rw [Interpolation.bar, Interpolation.bar, neg_div, neg_mul]

/-- Each signed segment has the claimed bound at every threshold tick,
including the zero-limit tick. When the endpoints coincide both terms
in the difference of ramps cancel, on the real and integer sides. -/
theorem segment_bound (C : Corner) (hh : 0 < unitDen C) (upper neg : Bool)
    (b n d a c z : ℕ) (hd : 0 < d) :
    let v := (b : ℝ) * scale * unitDen C *
      Interpolation.bar (if neg then -(phys C n / (d : ℝ)) else phys C n / (d : ℝ))
        (phys C a) (phys C c) (phys C z)
    let w := total (segment upper neg b n d a c) z
    if upper then v ≤ w else w ≤ v := by
  have h := rounding (b * n * scale) (d * (max a c - min a c))
  have hlo := mul_le_mul_of_nonneg_right h.1 (span_nonneg a c z)
  have hhi := mul_le_mul_of_nonneg_right h.2 (span_nonneg a c z)
  have he := unsigned C hh b n d a c z hd
  simp only [segment, events_pair]
  cases upper <;> cases neg <;> simp only [Bool.false_eq_true,
    Bool.false_beq, Bool.true_beq, Bool.not_false, Bool.not_true, ↓reduceIte, bar_neg, mul_neg, he]
  · exact hlo
  · exact neg_le_neg hhi
  · exact hhi
  · exact neg_le_neg hlo

end TIN.RampData
