import TIN.TimeDivision
import TIN.Weights

/-!
# From reduced coordinates to channels

The first subscript of a squared gain labels the transmitting user. Its
interference appears in the other user's denominator. We relate the scalar
comparisons in (29) to (14) and (16)–(17), without assuming an entropy
comparison theorem or a capacity result.
-/

namespace TIN.Coordinates

open TIN.TimeDivision TIN.Weights

noncomputable section

/-- The signal fraction of user i at its own receiver in (14).
The other transmitter has squared gain q' and power P'. -/
def signalFraction (P q' P' : ℝ) : ℝ := P / (P + noisePower q' P')

/-- The ratio zᵢ = qᵢ Sᵢ / Bⱼ in (14), with the first user listed first. -/
def gainRatio (q q' P P' : ℝ) : ℝ := q * (P + noisePower q' P') / noisePower q P

/-- Existence of the normalized weights (29) in the positive-gain case. -/
def Test (q₁ q₂ P₁ P₂ : ℝ) : Prop :=
  0 < q₁ ∧ 0 < q₂ ∧ ∃ r s : ℝ,
    normalized (signalFraction P₁ q₂ P₂) (signalFraction P₂ q₁ P₁)
      (gainRatio q₁ q₂ P₁ P₂) (gainRatio q₂ q₁ P₂ P₁) r s

/-- Inverse coordinates for user i, with A = Bᵢ and B = Bⱼ. -/
def p (u A B : ℝ) : ℝ := (B - 1) / (B - 1 + u ^ 2 / A)

/-- The corresponding ratio of interference and desired signal fractions. -/
def z (u A B : ℝ) : ℝ := (B - 1 + u ^ 2 / A) / B

variable {q₁ q₂ P₁ P₂ u v A B r s : ℝ}

/-- Relabeling both rows and both weights preserves the test. -/
theorem Test.swap (h : Test q₁ q₂ P₁ P₂) : Test q₂ q₁ P₂ P₁ := by
  obtain ⟨h₁, h₂, r', s', hr, hr', hs, hs', hi, hj⟩ := h
  exact ⟨h₂, h₁, s', r', hs, hs', hr, hr', hj, hi⟩

/-- The ratio times pᵢ is precisely the interference fraction πᵢ. -/
theorem gainRatio_mul_fraction (hq₂ : 0 < q₂) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (q₁ : ℝ) :
    gainRatio q₁ q₂ P₁ P₂ * signalFraction P₁ q₂ P₂ = q₁ * P₁ / noisePower q₁ P₁ := by
  have hS : 0 < P₁ + noisePower q₂ P₂ := by unfold noisePower; positivity
  rw [gainRatio, signalFraction, div_mul_eq_mul_div, mul_assoc,
    mul_div_cancel₀ _ hS.ne']

/-- The reduced row of a physical channel, using qP = B - 1 and qA = u²/A.
No ordering between the two users is needed. -/
theorem row_coordinates (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hP₂ : 0 < P₂)
    (hu : Real.sqrt q₁ * noisePower q₂ P₂ = u) (P₁ : ℝ) :
    signalFraction P₁ q₂ P₂ = p u (noisePower q₂ P₂) (noisePower q₁ P₁) ∧
    gainRatio q₁ q₂ P₁ P₂ = z u (noisePower q₂ P₂) (noisePower q₁ P₁) := by
  have hA : 0 < noisePower q₂ P₂ := by unfold noisePower; positivity
  have hm : noisePower q₁ P₁ - 1 = q₁ * P₁ := by rw [noisePower, add_sub_cancel_left]
  have ht : u ^ 2 / noisePower q₂ P₂ = q₁ * noisePower q₂ P₂ := by
    rw [← hu, mul_pow, Real.sq_sqrt hq₁.le, sq, ← mul_assoc, mul_div_cancel_right₀ _ hA.ne']
  rw [signalFraction, gainRatio, p, z, hm, ht, ← mul_add, mul_div_mul_left _ _ hq₁.ne']
  exact ⟨rfl, rfl⟩

/-- For a compatible channel with both gains positive the two descriptions
give the same test, with exactly the same two weights. -/
theorem test_iff_reduced (hc : Compatible u v q₁ q₂ P₁ P₂) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    Test q₁ q₂ P₁ P₂ ↔ ∃ r s : ℝ,
      normalized (p u (noisePower q₂ P₂) (noisePower q₁ P₁))
        (p v (noisePower q₁ P₁) (noisePower q₂ P₂))
        (z u (noisePower q₂ P₂) (noisePower q₁ P₁))
        (z v (noisePower q₁ P₁) (noisePower q₂ P₂)) r s := by
  obtain ⟨hp₁, hz₁⟩ := row_coordinates hq₁ hq₂ hc.hP₂ hc.red₁ P₁
  obtain ⟨hp₂, hz₂⟩ := row_coordinates hq₂ hq₁ hc.hP₁ hc.red₂ P₂
  rw [Test, hp₁, hp₂, hz₁, hz₂]
  exact ⟨fun h => h.2.2, fun h => ⟨hq₁, hq₂, h⟩⟩

/-- A witness at prescribed disturbance powers gives a physical channel
with exactly the prescribed reduced parameters and passing (29). -/
theorem realize (hu : 0 < u) (hv : 0 < v) (hA : 1 < A) (hB : 1 < B)
    (hr : normalized (p u A B) (p v B A) (z u A B) (z v B A) r s) :
    ∃ q₁ q₂ P₁ P₂ : ℝ, Compatible u v q₁ q₂ P₁ P₂ ∧ Test q₁ q₂ P₁ P₂ := by
  obtain ⟨hc, h₁, h₂⟩ := inverse_channel hu hv hA hB
  have hq₁ := div_pos (sq_pos_of_pos hu) (sq_pos_of_pos (zero_lt_one.trans hA))
  have hq₂ := div_pos (sq_pos_of_pos hv) (sq_pos_of_pos (zero_lt_one.trans hB))
  refine ⟨_, _, _, _, hc, (test_iff_reduced hc hq₁ hq₂).mpr ?_⟩
  rw [h₁, h₂]
  exact ⟨r, s, hr⟩

/-- In the positive quadrant, searching over both disturbance powers loses
no channel and introduces no fictitious witness. -/
theorem exists_test_iff (hu : 0 < u) (hv : 0 < v) :
    (∃ q₁ q₂ P₁ P₂ : ℝ, Compatible u v q₁ q₂ P₁ P₂ ∧ Test q₁ q₂ P₁ P₂) ↔
    ∃ A B : ℝ, 1 < A ∧ 1 < B ∧ ∃ r s : ℝ,
      normalized (p u A B) (p v B A) (z u A B) (z v B A) r s := by
  constructor
  · rintro ⟨q₁, q₂, P₁, P₂, hc, ht⟩
    exact ⟨noisePower q₂ P₂, noisePower q₁ P₁,
      lt_add_of_pos_right _ (mul_pos ht.2.1 hc.hP₂),
      lt_add_of_pos_right _ (mul_pos ht.1 hc.hP₁),
      (test_iff_reduced hc ht.1 ht.2.1).mp ht⟩
  · rintro ⟨A, B, hA, hB, r, s, hr⟩
    exact realize hu hv hA hB hr

/-- The closed test in (16)–(17) for a channel already ordered by p₂ ≤ p₁. -/
theorem test_iff_closedTest (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hP₁ : 0 < P₁) (hP₂ : 0 < P₂)
    (hord : signalFraction P₂ q₁ P₁ ≤ signalFraction P₁ q₂ P₂) :
    Test q₁ q₂ P₁ P₂ ↔ closedTest (signalFraction P₁ q₂ P₂) (signalFraction P₂ q₁ P₁)
      (gainRatio q₁ q₂ P₁ P₂) (gainRatio q₂ q₁ P₂ P₁) := by
  have hB₁ : 0 < noisePower q₂ P₂ := by unfold noisePower; positivity
  have hB₂ : 0 < noisePower q₁ P₁ := by unfold noisePower; positivity
  have hp₂ : 0 < signalFraction P₂ q₁ P₁ := div_pos hP₂ (add_pos hP₂ hB₂)
  have hp₁ : signalFraction P₁ q₂ P₂ < 1 :=
    (div_lt_one (add_pos hP₁ hB₁)).mpr (lt_add_of_pos_right _ hB₁)
  have hz₁ : 0 < gainRatio q₁ q₂ P₁ P₂ := div_pos (mul_pos hq₁ (add_pos hP₁ hB₁)) hB₂
  have hz₂ : 0 < gainRatio q₂ q₁ P₂ P₁ := div_pos (mul_pos hq₂ (add_pos hP₂ hB₂)) hB₁
  rw [Test, normalized_iff hp₂ hord hp₁ hz₁ hz₂]
  exact ⟨fun h => h.2.2, fun h => ⟨hq₁, hq₂, h⟩⟩

/-- The computable ordering of the two users, including ties. -/
theorem test_iff_sorted (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) :
    Test q₁ q₂ P₁ P₂ ↔
      if signalFraction P₂ q₁ P₁ ≤ signalFraction P₁ q₂ P₂ then
        closedTest (signalFraction P₁ q₂ P₂) (signalFraction P₂ q₁ P₁)
          (gainRatio q₁ q₂ P₁ P₂) (gainRatio q₂ q₁ P₂ P₁)
      else
        closedTest (signalFraction P₂ q₁ P₁) (signalFraction P₁ q₂ P₂)
          (gainRatio q₂ q₁ P₂ P₁) (gainRatio q₁ q₂ P₁ P₂) := by
  split
  · exact test_iff_closedTest hq₁ hq₂ hP₁ hP₂ (by assumption)
  · next hn =>
    exact (show Test q₁ q₂ P₁ P₂ ↔ Test q₂ q₁ P₂ P₁ from ⟨Test.swap, Test.swap⟩).trans
      (test_iff_closedTest hq₂ hq₁ hP₂ hP₁ (le_of_not_ge hn))

end

end TIN.Coordinates
