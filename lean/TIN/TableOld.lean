import TIN.Chord
import TIN.Regions
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.NormNum

/-!
# Six-decimal cross-gain thresholds for the Disk and Previous columns

The formulas use the gain magnitude g, so the argument of the channel
tests is g². Each integer k represents k/10⁶. We check the exact signs at
the two half-unit endpoints from certificates/table.py. Strict increase
on the nonnegative axis makes the enclosed root the entire threshold.
-/

namespace TIN.TableOld

open Set

noncomputable section

/-- Left side of the quarter-disk test for a symmetric channel. -/
def disk (P g : ℝ) : ℝ := 2 * g ^ 2 * (1 + g ^ 2 * P) ^ 2

/-- Common left side of both inequalities in the previous criterion. -/
def previous (P g : ℝ) : ℝ := g ^ 2 * (1 + g ^ 2 * P) * (1 + g ^ 2 * P + 1)

theorem disk_iff (P g : ℝ) :
    Regions.Disk (g * Chord.B (g ^ 2) P) (g * Chord.B (g ^ 2) P) ↔ disk P g ≤ 1 := by
  unfold Regions.Disk disk Chord.B TimeDivision.noisePower
  rw [← two_mul, mul_pow, mul_assoc]

theorem previous_iff (P g : ℝ) : Chord.previous (g ^ 2) (g ^ 2) P P ↔ previous P g ≤ 1 := by
  have he : g ^ 2 * Chord.B (g ^ 2) P + Chord.U (g ^ 2) (Chord.B (g ^ 2) P) =
      previous P g := by
    unfold Chord.U Chord.B TimeDivision.noisePower previous
    ring
  rw [Chord.previous, add_comm (Chord.U _ _), he, and_self]

private theorem product_lt {x y a b : ℝ} (hx : 0 ≤ x) (hxy : x < y)
    (ha : 0 < a) (hab : a ≤ b) : x * a < y * b :=
  (mul_lt_mul_of_pos_right hxy ha).trans_le (mul_le_mul_of_nonneg_left hab (hx.trans hxy.le))

theorem disk_strict {P : ℝ} (hP : 0 ≤ P) : StrictMonoOn (disk P) (Ici 0) := by
  intro x hx y _ hxy
  have hs : x ^ 2 < y ^ 2 := pow_lt_pow_left₀ hxy (mem_Ici.mp hx) (by decide)
  have hb : 1 + x ^ 2 * P ≤ 1 + y ^ 2 * P := by gcongr
  exact product_lt (by positivity) (mul_lt_mul_of_pos_left hs two_pos)
    (by positivity) (pow_le_pow_left₀ (by positivity) hb 2)

theorem previous_strict {P : ℝ} (hP : 0 ≤ P) : StrictMonoOn (previous P) (Ici 0) := by
  intro x hx y _ hxy
  have hs : x ^ 2 < y ^ 2 := pow_lt_pow_left₀ hxy (mem_Ici.mp hx) (by decide)
  have hb : 1 + x ^ 2 * P ≤ 1 + y ^ 2 * P := by gcongr
  have h := product_lt (sq_nonneg x) hs (by positivity) hb
  exact product_lt (by positivity) h (by positivity) (add_le_add_left hb 1)

def lower (k : ℕ) : ℝ := (2 * (k : ℝ) - 1) / 2000000
def upper (k : ℕ) : ℝ := (2 * (k : ℝ) + 1) / 2000000

/-- A unique nonnegative root r, the threshold interpretation of r, its
open rounding interval, and the nearest integer after scaling by 10⁶. -/
def Enclosed (f : ℝ → ℝ) (k : ℕ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ f r = 1 ∧
    (∀ g, 0 ≤ g → (f g = 1 ↔ g = r) ∧ (f g ≤ 1 ↔ g ≤ r)) ∧
    lower k < r ∧ r < upper k ∧ round (1000000 * r) = (k : ℤ)

theorem enclosed_of_signs {f : ℝ → ℝ} {k : ℕ} (hc : Continuous f)
    (hs : StrictMonoOn f (Ici 0)) (hk : 0 < lower k)
    (hl : f (lower k) < 1) (hu : 1 < f (upper k)) : Enclosed f k := by
  have hle : lower k ≤ upper k := by unfold lower upper; linarith
  obtain ⟨r, ⟨hr, hr'⟩, he⟩ := intermediate_value_Icc hle hc.continuousOn
    (show (1 : ℝ) ∈ Icc (f (lower k)) (f (upper k)) from ⟨hl.le, hu.le⟩)
  have hr0 : 0 < r := hk.trans_le hr
  have hr1 : lower k < r := hr.lt_of_ne (by rintro h; rw [h, he] at hl; exact hl.false)
  have hr2 : r < upper k := hr'.lt_of_ne (by rintro h; rw [← h, he] at hu; exact hu.false)
  refine ⟨r, hr0, he, ?_, hr1, hr2, ?_⟩
  · intro g hg
    rw [← he]
    exact ⟨hs.eq_iff_eq hg hr0.le, hs.le_iff_le hg hr0.le⟩
  · rw [round_eq_iff, mem_Ico, Int.cast_natCast]
    unfold lower at hr1
    unfold upper at hr2
    constructor <;> linarith only [hr1, hr2]

/-- The pair of six-decimal entries at a given power. -/
def Row (P : ℝ) (d p : ℕ) : Prop :=
  Enclosed (disk P) d ∧ Enclosed (previous P) p

private theorem row_of_signs {P : ℝ} {d p : ℕ} (hP : 0 ≤ P)
    (hd : 0 < lower d ∧ disk P (lower d) < 1 ∧ 1 < disk P (upper d))
    (hp : 0 < lower p ∧ previous P (lower p) < 1 ∧ 1 < previous P (upper p)) :
    Row P d p := by
  exact ⟨enclosed_of_signs (by unfold disk; fun_prop) (disk_strict hP) hd.1 hd.2.1 hd.2.2,
    enclosed_of_signs (by unfold previous; fun_prop) (previous_strict hP) hp.1 hp.2.1 hp.2.2⟩

theorem row_1 : Row 1 545121 569840 := by
  apply row_of_signs <;> norm_num [lower, upper, disk, previous]

theorem row_10 : Row 10 334117 361788 := by
  apply row_of_signs <;> norm_num [lower, upper, disk, previous]

theorem row_100 : Row 100 174623 192702 := by
  apply row_of_signs <;> norm_num [lower, upper, disk, previous]

theorem row_1000 : Row 1000 85351 95044 := by
  apply row_of_signs <;> norm_num [lower, upper, disk, previous]

theorem row_10000 : Row 10000 40546 45343 := by
  apply row_of_signs <;> norm_num [lower, upper, disk, previous]

/-- The Disk and Previous columns, in increasing order of power. -/
theorem table :
    Row 1 545121 569840 ∧ Row 10 334117 361788 ∧ Row 100 174623 192702 ∧
    Row 1000 85351 95044 ∧ Row 10000 40546 45343 :=
  ⟨row_1, row_10, row_100, row_1000, row_10000⟩

/-- The largest admissible gain for the indicated test lies within a
strict half-unit of the displayed decimal. -/
def Rounded (test : ℝ → Prop) (value : ℝ) : Prop :=
  ∃ r : ℝ, IsGreatest {g | 0 ≤ g ∧ test g} r ∧
    value - 1/2000000 < r ∧ r < value + 1/2000000

theorem Enclosed.rounded {f : ℝ → ℝ} {k : ℕ} {test : ℝ → Prop} (h : Enclosed f k)
    (he : ∀ g, test g ↔ f g ≤ 1) : Rounded test (k / 1000000 : ℝ) := by
  obtain ⟨r, hr, hfr, hs, hl, hu, _⟩ := h
  refine ⟨r, ⟨⟨hr.le, (he r).mpr hfr.le⟩, ?_⟩, ?_, ?_⟩
  · exact fun g hg => (hs g hg.1).2.mp ((he g).mp hg.2)
  · unfold lower at hl
    linarith only [hl]
  · unfold upper at hu
    linarith only [hu]

/-- The displayed decimals refer directly to the two channel criteria. -/
def Displayed (P d p : ℝ) : Prop :=
  Rounded (fun g => Regions.Disk (g * Chord.B (g ^ 2) P) (g * Chord.B (g ^ 2) P)) d ∧
  Rounded (fun g => Chord.previous (g ^ 2) (g ^ 2) P P) p

theorem Row.displayed {P : ℝ} {d p : ℕ} (h : Row P d p) :
    Displayed P (d / 1000000) (p / 1000000) :=
  ⟨h.1.rounded (disk_iff P), h.2.rounded (previous_iff P)⟩

theorem six_decimals :
    Displayed 1 0.545121 0.569840 ∧ Displayed 10 0.334117 0.361788 ∧
    Displayed 100 0.174623 0.192702 ∧ Displayed 1000 0.085351 0.095044 ∧
    Displayed 10000 0.040546 0.045343 := by
  convert And.intro row_1.displayed (And.intro row_10.displayed (And.intro row_100.displayed
    (And.intro row_1000.displayed row_10000.displayed))) using 1 <;> norm_num

end
end TIN.TableOld
