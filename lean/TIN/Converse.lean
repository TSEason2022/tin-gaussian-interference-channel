import TIN.Chord
import TIN.Deficits
import TIN.Coordinates
import TIN.Weights
import TIN.Sharp

/-!
# The normalized channel test and the conditional converse

For positive powers and gains, (29) is equivalent to the existence of two
pairs of scalar coefficients satisfying (24) and the cross constraints in
(13). This equivalence is purely analytic. Applying the coefficients to a
block uses the scalar-to-entropy implication in Chord.BlockFacts. The final
bound on rates uses the separate padding and coding hypotheses in Deficits.
-/

namespace TIN.Converse

open Deficits Coordinates Weights TimeDivision

noncomputable section

variable {m t b a q q' P P' : ℝ}

/-- Equation (20) with the series-normalized function used by Weights. -/
theorem M_eq_phi (hm : 0 < m) (ht : 0 < t) :
    Sharp.M m t = m * phi (m / (m + t)) := by
  have he : 1 - m / (m + t) = (1 + m / t)⁻¹ := by
    field_simp
    ring
  rw [Sharp.M, phi, ite_eq_right (div_pos hm (add_pos hm ht)).ne', he, Real.log_inv, neg_neg]
  field_simp

/-- The optimized comparison cost in (21) in terms of the two observations. -/
theorem H_eq_phi (hm : 0 < m) (ht : 0 < t) (hb : 0 < b) :
    (m + t) * Sharp.H m t b =
      m * (phi (m / (m + t)) - phi (m / (m + t) / (1 + b))) := by
  have hv : 0 < t + b * (m + t) := by positivity
  have he : m + (t + b * (m + t)) = (m + t) * (1 + b) := by ring
  rw [Sharp.bridge_weighted hm ht hb, M_eq_phi hm ht, M_eq_phi hm hv, he, div_mul_eq_div_div,
    mul_sub]

/-- Equivalence of (28) and (24) at a single receiver. All logarithm
arguments and the denominator in (28) are positive even before t < 1
is deduced from the cross-coefficient constraints. -/
theorem rowBound_iff_scalar (hm : 0 < m) (ht : 0 < t) (hb : 0 < b) (a : ℝ) :
    a ≤ rowBound (m / (m + t)) ((m + t) / (1 + m)) b ↔ Sharp.scalarTest m t b a := by
  have hz : 0 < (m + t) / (1 + m) := by positivity
  have hπ : (m + t) / (1 + m) * (m / (m + t)) = m / (1 + m) := by field_simp
  have hp := phi_pos (div_pos hm (by positivity : 0 < 1 + m))
    ((div_lt_one (by positivity)).mpr (by linarith))
  have href : m * phi (m / (1 + m)) = (1 + m) * Sharp.h0 m := by
    rw [Sharp.bridge_reference hm, M_eq_phi hm one_pos, add_comm m 1]
  have he : m * (a * ((m + t) / (1 + m) * phi (m / (1 + m)))) =
      (m + t) * (a * Sharp.h0 m) := by
    calc
      _ = a * ((m + t) / (1 + m)) * (m * phi (m / (1 + m))) := by ring
      _ = _ := by rw [href]; field_simp
  rw [rowBound, le_min_iff, div_div_eq_mul_div, one_mul, hπ, le_div_iff₀ (mul_pos hz hp),
    Sharp.scalarTest]
  apply and_congr_right
  intro _
  rw [← mul_le_mul_iff_right₀ hm, he, ← H_eq_phi hm ht hb, mul_le_mul_iff_right₀ (add_pos hm ht)]

/-- The same equivalence in physical powers and squared gains. -/
theorem physical_row_iff (hq : 0 < q) (hq' : 0 < q') (hP : 0 < P) (hP' : 0 < P')
    (hb : 0 < b) (a : ℝ) :
    a ≤ rowBound (signalFraction P q' P') (gainRatio q q' P P') b ↔
      Sharp.scalarTest (q * P) (q * noisePower q' P') b a := by
  have ht : 0 < q * noisePower q' P' := by unfold noisePower; positivity
  rw [← rowBound_iff_scalar (mul_pos hq hP) ht hb, ← mul_add, mul_div_mul_left _ _ hq.ne']
  rfl

variable {c : Channel} {a₁ a₂ b₁ b₂ : ℝ}

/-- Joint scalar constraints on a channel with two positive squared gains.
Either sign is allowed for each underlying cross gain. -/
structure ScalarRows (c : Channel) (a₁ a₂ b₁ b₂ : ℝ) : Prop where
  hq₁ : 0 < c.q₁
  hq₂ : 0 < c.q₂
  hb₁ : 0 < b₁
  hb₂ : 0 < b₂
  ha₁ : 1 + b₂ ≤ a₁
  ha₂ : 1 + b₁ ≤ a₂
  test₁ : Sharp.scalarTest (c.q₁ * c.P₁) (c.q₁ * c.B₁) b₁ a₁
  test₂ : Sharp.scalarTest (c.q₂ * c.P₂) (c.q₂ * c.B₂) b₂ a₂

private theorem physical_domain (hq : 0 < q) (hq' : 0 < q') (hP : 0 < P) (hP' : 0 < P') :
    0 < signalFraction P q' P' ∧ signalFraction P q' P' < 1 ∧ 0 < gainRatio q q' P P' := by
  have hB : 0 < noisePower q' P' := by unfold noisePower; positivity
  refine ⟨div_pos hP (add_pos hP hB), (div_lt_one (add_pos hP hB)).mpr
    (lt_add_of_pos_right _ hB), ?_⟩
  unfold gainRatio noisePower
  positivity

/-- Existence of the normalized weights in (29) is exactly existence of
the two scalar tests with the required balance. The construction of the
coefficients is independent of the block length and the input laws. -/
theorem test_iff_scalar_rows (h₁ : 0 < c.P₁) (h₂ : 0 < c.P₂) :
    Test c.q₁ c.q₂ c.P₁ c.P₂ ↔ ∃ a₁ a₂ b₁ b₂, ScalarRows c a₁ a₂ b₁ b₂ := by
  constructor
  · rintro ⟨hq₁, hq₂, r, s, hn⟩
    obtain ⟨hp₁, hp₁', hz₁⟩ := physical_domain hq₁ hq₂ h₁ h₂
    obtain ⟨hp₂, hp₂', hz₂⟩ := physical_domain hq₂ hq₁ h₂ h₁
    obtain ⟨hb₁, hb₂, ha₁, ha₂, hw₁, hw₂⟩ := recover hp₁ hp₁' hp₂ hp₂' hz₁ hz₂ hn
    exact ⟨_, _, _, _, hq₁, hq₂, hb₁, hb₂, ha₁, ha₂,
      (physical_row_iff hq₁ hq₂ h₁ h₂ hb₁ _).mp hw₁,
      (physical_row_iff hq₂ hq₁ h₂ h₁ hb₂ _).mp hw₂⟩
  · rintro ⟨a₁, a₂, b₁, b₂, h⟩
    obtain ⟨hp₁, hp₁', hz₁⟩ := physical_domain h.hq₁ h.hq₂ h₁ h₂
    obtain ⟨hp₂, hp₂', hz₂⟩ := physical_domain h.hq₂ h.hq₁ h₂ h₁
    have hw₁ := (physical_row_iff h.hq₁ h.hq₂ h₁ h₂ h.hb₁ a₁).mpr h.test₁
    have hw₂ := (physical_row_iff h.hq₂ h.hq₁ h₂ h₁ h.hb₂ a₂).mpr h.test₂
    exact ⟨h.hq₁, h.hq₂, _, _, Weights.normalize hp₁ hp₁' hp₂ hp₂' hz₁ hz₂
      ⟨h.hb₁, h.hb₂, h.ha₁, h.ha₂, hw₁, hw₂⟩⟩

/-- For positive gains the previous sufficient condition is contained in
the normalized test. This implication needs no entropy hypotheses. -/
theorem previous_implies_test (hq₁ : 0 < c.q₁) (hq₂ : 0 < c.q₂)
    (h₁ : 0 < c.P₁) (h₂ : 0 < c.P₂) (h : Chord.previous c.q₁ c.q₂ c.P₁ c.P₂) :
    Test c.q₁ c.q₂ c.P₁ c.P₂ := by
  obtain ⟨r₁, r₂⟩ := Chord.previous_rows hq₁ hq₂ h₁ h₂ h
  exact (test_iff_scalar_rows h₁ h₂).mpr
    ⟨_, _, _, _, hq₁, hq₂, r₁.hk, r₂.hk, r₁.balance, r₂.balance, r₁.test, r₂.test⟩

/-- The slope bound in (24) forces the strict domain required for (23). -/
theorem t_lt_one (hm : 0 < m) (ht : 0 < t) (ha : 1 < a)
    (h : Sharp.scalarTest m t b a) : t < 1 := by
  have hs := (one_lt_div (add_pos hm ht)).mp (ha.trans_le h.1)
  linarith only [hs]

/-- Passage from the scalar constraints to (13) at one block. It is here
that the two scalar-to-entropy implications from BlockFacts enter. -/
theorem ScalarRows.rows (h : ScalarRows c a₁ a₂ b₁ b₂) (h₁ : 0 < c.P₁) (h₂ : 0 < c.P₂)
    {n : ℕ} {e : Block} (hf : Chord.BlockFacts c n e) : Rows c n e a₁ a₂ b₁ b₂ := by
  have hm₁ := mul_pos h.hq₁ h₁
  have hm₂ := mul_pos h.hq₂ h₂
  have ht₁ := mul_pos h.hq₁ c.B₁_pos
  have ht₂ := mul_pos h.hq₂ c.B₂_pos
  have ha₁ := (lt_add_of_pos_right _ h.hb₂).trans_le h.ha₁
  have ha₂ := (lt_add_of_pos_right _ h.hb₁).trans_le h.ha₂
  exact ⟨hf.compare₁ h.hq₁ h.hq₂ hm₁ ht₁ (t_lt_one hm₁ ht₁ ha₁ h.test₁) _ _ ha₁.le h.hb₁ h.test₁,
    hf.compare₂ h.hq₁ h.hq₂ hm₂ ht₂ (t_lt_one hm₂ ht₂ ha₂ h.test₂) _ _ ha₂.le h.hb₂ h.test₂,
    h.ha₁, h.ha₂⟩

/-- The same four weights certify all blocks satisfying BlockFacts. -/
theorem test_uniform (h₁ : 0 < c.P₁) (h₂ : 0 < c.P₂) (h : Test c.q₁ c.q₂ c.P₁ c.P₂) :
    Chord.Uniform c := by
  obtain ⟨a₁, a₂, b₁, b₂, hr⟩ := (test_iff_scalar_rows h₁ h₂).mp h
  refine ⟨a₁, a₂, b₁, b₂, ?_⟩
  intro n e hf
  have rows := hr.rows h₁ h₂ hf
  exact ⟨rows, weighted_bound c n e hf.hf₁ hf.hf₂ rows⟩

variable {admissible full : ℕ → Block → Prop} {rates : Set ℝ} {C : ℝ}

/-- Apply a uniform comparison to the coding converse. Padding is the
centering and power-completion hypothesis. The block facts include the
entropy comparison, and Supported includes the two Fano estimates. -/
theorem uniform_capacity_bound (hu : Chord.Uniform c)
    (pad : Padding c admissible full)
    (facts : ∀ n e, 0 < n → full n e → Chord.BlockFacts c n e)
    (capacity : IsLUB rates C) (codes : ∀ R ∈ rates, Supported admissible R) :
    C ≤ c.rate := by
  obtain ⟨a₁, a₂, b₁, b₂, h⟩ := hu
  apply weighted_capacity_bound c pad _ (a₁ := a₁) (a₂ := a₂) (b₁ := b₁) (b₂ := b₂)
    _ capacity codes
  · intro n e hn he
    have hf := facts n e hn he
    exact ⟨hf.hf₁, hf.hf₂⟩
  · exact fun n e hn he => (h n e (facts n e hn he)).1

/-- Conditional capacity upper bound from the channel test (29). -/
theorem test_capacity_bound (h₁ : 0 < c.P₁) (h₂ : 0 < c.P₂)
    (h : Test c.q₁ c.q₂ c.P₁ c.P₂) (pad : Padding c admissible full)
    (facts : ∀ n e, 0 < n → full n e → Chord.BlockFacts c n e)
    (capacity : IsLUB rates C) (codes : ∀ R ∈ rates, Supported admissible R) :
    C ≤ c.rate :=
  uniform_capacity_bound (test_uniform h₁ h₂ h) pad facts capacity codes

/-- Equality additionally requires achievability at rates arbitrarily
close to the Gaussian TIN rate. Attainment of the supremum is unnecessary. -/
theorem uniform_capacity_eq (hu : Chord.Uniform c)
    (pad : Padding c admissible full)
    (facts : ∀ n e, 0 < n → full n e → Chord.BlockFacts c n e)
    (capacity : IsLUB rates C) (codes : ∀ R ∈ rates, Supported admissible R)
    (achieve : ∀ ε : ℝ, 0 < ε → ∃ R ∈ rates, c.rate - ε ≤ R) :
    C = c.rate := by
  apply le_antisymm (uniform_capacity_bound hu pad facts capacity codes)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨R, hR, hr⟩ := achieve ε hε
  exact sub_le_iff_le_add.mp (hr.trans (capacity.1 hR))

/-- From the explicit test (16)–(17) for users ordered by signal fraction
to equality, conditional on the entropy and coding inputs listed here. -/
theorem closed_capacity_eq (hq₁ : 0 < c.q₁) (hq₂ : 0 < c.q₂)
    (h₁ : 0 < c.P₁) (h₂ : 0 < c.P₂)
    (hord : signalFraction c.P₂ c.q₁ c.P₁ ≤ signalFraction c.P₁ c.q₂ c.P₂)
    (h : closedTest (signalFraction c.P₁ c.q₂ c.P₂) (signalFraction c.P₂ c.q₁ c.P₁)
      (gainRatio c.q₁ c.q₂ c.P₁ c.P₂) (gainRatio c.q₂ c.q₁ c.P₂ c.P₁))
    (pad : Padding c admissible full)
    (facts : ∀ n e, 0 < n → full n e → Chord.BlockFacts c n e)
    (capacity : IsLUB rates C) (codes : ∀ R ∈ rates, Supported admissible R)
    (achieve : ∀ ε : ℝ, 0 < ε → ∃ R ∈ rates, c.rate - ε ≤ R) :
    C = c.rate :=
  uniform_capacity_eq (test_uniform h₁ h₂ ((test_iff_closedTest hq₁ hq₂ h₁ h₂ hord).mpr h))
    pad facts capacity codes achieve

end

end TIN.Converse
