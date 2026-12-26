import TIN.Theorems

/-!
# Symmetric specialization of the weighted comparisons

A single logarithmic inequality characterizes feasibility of the two
weighted entropy inequalities. No necessity claim for sum capacity is made.
-/

namespace TIN.SymmetricRows
open PhysicalCode DiagonalSufficiency Logarithmic

variable {P g g₁ g₂ : ℝ}

/-- The two gain signs can be chosen independently. Necessity uses only
diagonal Gaussian inputs. Sufficiency gives the same coefficients for all
centered input pairs at full power, including the zero-gain case. -/
theorem characterization (hP : 0 < P) (hg₁ : g₁ ^ 2 = g ^ 2) (hg₂ : g₂ ^ 2 = g ^ 2) :
    let c := Symmetric.channel g P hP
    (Weighted.W c (Full c g₁ g₂) ↔ logarithmic P g) ∧
    (Weighted.W c (Diagonal c g₁ g₂) ↔ logarithmic P g) := by
  intro c
  have restrict : Weighted.W c (Full c g₁ g₂) → Weighted.W c (Diagonal c g₁ g₂) := by
    rintro ⟨a, b, k, l, hw⟩
    exact ⟨a, b, k, l, fun n e hn he => hw n e hn (diagonal_full he)⟩
  have necessary : Weighted.W c (Diagonal c g₁ g₂) → logarithmic P g := by
    by_cases hg : g = 0
    · simp [hg, logarithmic, B]
    · have hq := sq_pos_of_ne_zero hg
      exact ((W_iff_test (c := c) hg₁ hg₂ hP hP hq hq).trans
        (Symmetric.test_iff_logarithmic hP hg)).mp
  have sufficient : logarithmic P g → Weighted.W c (Full c g₁ g₂) :=
    fun h => (Theorems.coding (c := c) hg₁ hg₂ hP hP).weighted
      (Symmetric.uniform_of_logarithmic hP h)
  exact ⟨⟨necessary ∘ restrict, sufficient⟩, ⟨necessary, restrict ∘ sufficient⟩⟩

/-- Both classes pass the weighted comparison for all positive powers
when neither receiver sees interference. -/
theorem zero_gain (hP : 0 < P) :
    let c := Symmetric.channel 0 P hP
    Weighted.W c (Full c 0 0) ∧ Weighted.W c (Diagonal c 0 0) := by
  have h := characterization (g := 0) (g₁ := 0) (g₂ := 0) hP rfl rfl
  have hl : logarithmic P 0 := by simp [logarithmic, B]
  exact ⟨h.1.mpr hl, h.2.mpr hl⟩

end TIN.SymmetricRows
