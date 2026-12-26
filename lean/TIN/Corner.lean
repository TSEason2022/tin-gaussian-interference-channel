import TIN.KnotData
import TIN.RealKnots

/-!
# Conditional transfer of the two certificates

The integer inequalities, their zero limits and the conversion of the margins
to 38/10⁶ and 26/10⁶ are checked in Lean. Each application still needs
the correspondence between the finite rows and lower bounds for a particular
mixture at every knot, piecewise affine interpolation, and the path bounds.
The functions A and C used here extend the tails by their right limits at
zero. The original mixture may have atoms at that point.
-/

namespace TIN.Corner

open TIN.KnotData TIN.RealKnots TIN.Scaling TIN.Knots

noncomputable section

variable {g : Grid} {A C : ℝ → ℝ} {m : Mixture 15 66} {P₁ P₂ q₁ q₂ : ℝ}

/-- The units in the two integer tables are set by their actual weight sums. -/
def unit5813 : ℝ := 999999999999 * 10 ^ 40
def unit3821 : ℝ := 999999999998 * 10 ^ 40

/-- The origin denotes the right limits. Only positive arguments identify
the values of the actual mixture. -/
structure Interpolation (g : Grid) (A C : ℝ → ℝ) (m : Mixture 15 66) : Prop where
  own : Pieces g A A
  cross : Pieces g C C
  agrees : ∀ t, 0 < t → t ≤ 1 → A t = m.A t ∧ C t = m.C t

/-- Equation (95) at the first corner, conditional on the sampling link. -/
theorem margin_one (hs : Samples g A C grid unit5813 rows5813 zeroA5813 zeroCp5813 zeroCm5813)
    (hi : Interpolation g A C m) :
    0.000038 < sInf (cornerValues m.A m.C) := by
  have h := mixture_inf_strict (m := m) (by norm_num [grid] : (1 : ℝ) ≤ grid)
    (by norm_num [unit5813] : 0 < unit5813) bounds5813 zeroBounds5813 hs
    hi.own hi.cross hi.agrees
  have he : (margin5813 : ℝ) / unit5813 = 0.000038 := by
    norm_num [margin5813, unit5813]
  rwa [he] at h

/-- Equation (95) at the second corner, conditional on the sampling link. -/
theorem margin_ten (hs : Samples g A C grid unit3821 rows3821 zeroA3821 zeroCp3821 zeroCm3821)
    (hi : Interpolation g A C m) :
    0.000026 < sInf (cornerValues m.A m.C) := by
  have h := mixture_inf_strict (m := m) (by norm_num [grid] : (1 : ℝ) ≤ grid)
    (by norm_num [unit3821] : 0 < unit3821) bounds3821 zeroBounds3821 hs
    hi.own hi.cross hi.agrees
  have he : (margin3821 : ℝ) / unit3821 = 0.000026 := by
    norm_num [margin3821, unit3821]
  rwa [he] at h

/-- Both normalized columns in the first box of (62), or the weak Z case. -/
theorem transfer_one
    (hs : Samples g A C grid unit5813 rows5813 zeroA5813 zeroCp5813 zeroCm5813)
    (hi : Interpolation g A C m) (hm : m.Bounded) (hb : Box 1 0.5813 P₁ P₂ q₁ q₂) :
    Transfer m 0.000038 1 0.5813 P₁ P₂ q₁ q₂ :=
  box_one hm (margin_one hs hi) hb

/-- Both normalized columns in the second box of (62), or the weak Z case. -/
theorem transfer_ten
    (hs : Samples g A C grid unit3821 rows3821 zeroA3821 zeroCp3821 zeroCm3821)
    (hi : Interpolation g A C m) (hm : m.Bounded) (hb : Box 10 0.3821 P₁ P₂ q₁ q₂) :
    Transfer m 0.000026 10 0.3821 P₁ P₂ q₁ q₂ :=
  box_ten hm (margin_ten hs hi) hb

end

end TIN.Corner
