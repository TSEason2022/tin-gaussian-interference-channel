import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.Ring

/-!
# A linear certificate for all ordered knot inequalities

The positive knots in (94) have integer ticks z, with both lower tails
in a common integer unit. In each row r the nonnegative integer R bounds
the magnitude of a negative suffix bound. Thus −R/grid is a lower bound
on every later C/z and zero. The separate zero-limit test avoids a ratio
at zero. No reconstruction of the aggregate tails is assumed by the code.
-/

namespace TIN.Suffix

/-- (z, A, C⁺, C⁻, R), representing a signed cross tail C = C⁺ − C⁻. -/
abbrev Row := ℕ × ℕ × ℕ × ℕ × ℕ

def z (r : Row) := r.1
def a (r : Row) := r.2.1
def cp (r : Row) := r.2.2.1
def cm (r : Row) := r.2.2.2.1
def mag (r : Row) := r.2.2.2.2

/-- Local bounds use only products and sums in ℕ. -/
def rowOK (grid margin : ℕ) (r : Row) : Bool :=
  decide (0 < z r) &&
  decide (cm r * grid ≤ cp r * grid + z r * mag r) &&
  decide (margin * grid + z r * mag r < a r * grid)

def nextOK (i j : Row) : Bool := decide (z i < z j) && decide (mag j ≤ mag i)

/-- Linear scan. The signs of the two monotonicity checks are opposite. -/
def check (grid margin : ℕ) : List Row → Bool
  | [] => true
  | r :: rs => rowOK grid margin r &&
      (match rs with | [] => true | s :: _ => nextOK r s) &&
      check grid margin rs

def checkZero (margin a cp cm : ℕ) : Bool :=
  decide (margin < a) && decide (margin + cm < a + cp)

/-- Bounds at all positive knots, including the diagonal pair i = j. -/
def Bounds (margin : ℕ) (rows : List Row) : Prop :=
  ∀ i ∈ rows, 0 < z i ∧ margin < a i ∧ ∀ j ∈ rows, z i ≤ z j →
    margin * z j + z i * cm j < a i * z j + z i * cp j

variable {grid margin : ℕ} {rows : List Row} {i j : Row}

theorem zero_sound {a cp cm : ℕ} (h : checkZero margin a cp cm = true) :
    margin < a ∧ margin + cm < a + cp := by
  simpa only [checkZero, Bool.and_eq_true, decide_eq_true_eq] using h

/-- Propagation from neighboring knots to ordered knot pairs. -/
def Later (i j : Row) : Prop := z i < z j ∧ mag j ≤ mag i

private theorem chain (h : check grid margin rows = true) :
    rows.IsChain Later := by
  induction rows with
  | nil => exact .nil
  | cons i l ih =>
    rw [check.eq_def, Bool.and_eq_true, Bool.and_eq_true] at h
    cases l with
    | nil => exact .singleton _
    | cons j l =>
      rw [List.isChain_cons_cons]
      refine ⟨?_, ih h.2⟩
      simpa only [Later, nextOK, Bool.and_eq_true, decide_eq_true_eq] using h.1.2

theorem ordered (h : check grid margin rows = true) :
    rows.Pairwise Later := by
  let _ : Trans Later Later Later := ⟨fun h k => ⟨h.1.trans k.1, k.2.trans h.2⟩⟩
  exact List.isChain_iff_pairwise.mp (chain h)

theorem mag_anti (h : rows.Pairwise Later) (hi : i ∈ rows) (hj : j ∈ rows)
    (hz : z i ≤ z j) : mag j ≤ mag i := by
  induction rows with
  | nil => exact False.elim (List.not_mem_nil hi)
  | cons a l ih =>
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp hi with rfl | hti
    · rcases List.mem_cons.mp hj with rfl | htj
      · exact le_rfl
      · exact (h.1 _ htj).2
    · rcases List.mem_cons.mp hj with rfl | htj
      · exact False.elim ((h.1 _ hti).1.not_ge hz)
      · exact ih h.2 hti htj

theorem local_bounds (h : check grid margin rows = true) (hi : i ∈ rows) :
    0 < z i ∧ cm i * grid ≤ cp i * grid + z i * mag i ∧
      margin * grid + z i * mag i < a i * grid := by
  induction rows with
  | nil => exact False.elim (List.not_mem_nil hi)
  | cons r l ih =>
    rw [check.eq_def, Bool.and_eq_true, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hi with rfl | hti
    · simpa only [rowOK, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h.1.1
    · exact ih h.2 hti

/-- Multiplying the local test at i by zⱼ and using the suffix bound for j
eliminates the auxiliary integer R. All arithmetic stays in ℕ. -/
theorem pair_bound (h : check grid margin rows = true)
    (hi : i ∈ rows) (hj : j ∈ rows) (hz : z i ≤ z j) :
    margin * z j + z i * cm j < a i * z j + z i * cp j := by
  have hmag := mag_anti (ordered h) hi hj hz
  have hi' := local_bounds h hi
  have hj' := local_bounds h hj
  have hcm : cm j * grid ≤ cp j * grid + z j * mag i :=
    hj'.2.1.trans (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left _ hmag))
  apply Nat.lt_of_mul_lt_mul_right (a := grid)
  apply Nat.lt_of_add_lt_add_right (n := z i * (z j * mag i))
  calc
    _ = (margin * grid + z i * mag i) * z j + z i * (cm j * grid) := by ring
    _ < a i * grid * z j + z i * (cp j * grid + z j * mag i) :=
      Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hi'.2.2 hj'.1)
        (Nat.mul_le_mul_left _ hcm)
    _ = _ := by ring

/-- Linear checks suffice for both tests at all ordered positive knots. -/
theorem sound (hg : 0 < grid) (h : check grid margin rows = true) : Bounds margin rows := by
  intro i hi
  have hr := local_bounds h hi
  refine ⟨hr.1, ?_, fun j hj hz => pair_bound h hi hj hz⟩
  exact (mul_lt_mul_iff_left₀ hg).mp
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hr.2.2)

end TIN.Suffix
