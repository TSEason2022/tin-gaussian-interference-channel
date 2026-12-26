import TIN.KnotData
import TIN.PurePairs
import TIN.PathCheck

/-!
# Negative controls

These are positive proofs of rejection, carried out without modifying a data file.
They check specific failure modes, not a general corruption-detection guarantee.
-/

namespace TIN.Controls

/-- Keeping the original corner while altering the gain by one unit in 10⁴ fails. -/
theorem wrong_gain :
    PathCheck.cornerOK PathData.corner5813 1 5814 = false ∧
    PathCheck.cornerOK PathData.corner3821 10 3822 = false := by
  decide +kernel

/-- An equality in either zero-limit constraint cannot certify a strict margin. -/
theorem zero_tie (m : ℕ) :
    Suffix.checkZero m m 0 0 = false ∧ Suffix.checkZero m (m+1) 0 1 = false := by
  simp [Suffix.checkZero]

/-- The order predicate rejects repeated abscissas even if every other
quantity is valid. This is independent of the table size. -/
theorem duplicate_knot (G d : ℕ) (r : Suffix.Row) (rs : List Suffix.Row) :
    Suffix.check G d (r :: r :: rs) = false := by
  simp [Suffix.check, Suffix.nextOK]

/-- Change the label of the first real counterexample. The list has the same
length, same tick and same upper entries as before. -/
def mislabel : List PurePairs.Row → List PurePairs.Row
  | [] => []
  | r :: rs => { r with i := 1 } :: rs

set_option maxRecDepth 8192 in
theorem wrong_pair :
    PurePairs.check 151 (mislabel PurePairs.rows5813) = false ∧
    PurePairs.check 167 (mislabel PurePairs.rows3821) = false := by
  decide +kernel

end TIN.Controls
