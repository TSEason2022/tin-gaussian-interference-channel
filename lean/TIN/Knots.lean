import TIN.Tails
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite tests for piecewise affine signed tails

The value at an interior knot includes its atom. The right trace excludes it.
We use affine interpolation on intervals open at the left and closed at the
right, so the endpoint tests at zero and one are unambiguous.
-/

namespace TIN.Knots

open Finset

noncomputable section

/-- A finite partition of the unit interval, including both endpoints. -/
structure Grid where
  knots : Finset ℝ
  zero : 0 ∈ knots
  one : 1 ∈ knots
  bounds : ∀ x ∈ knots, x ∈ Set.Icc (0 : ℝ) 1

variable {g : Grid} {a b x : ℝ}

/-- Consecutive grid points. -/
structure Adj (g : Grid) (a b : ℝ) : Prop where
  left : a ∈ g.knots
  right : b ∈ g.knots
  lt : a < b
  next : ∀ y ∈ g.knots, a < y → b ≤ y

theorem Grid.successor (g : Grid) (ha : a ∈ g.knots) (ha' : a < 1) :
    ∃ b, Adj g a b := by
  obtain ⟨b, hb, hmin⟩ := exists_min_image (g.knots.filter (a < ·)) id
    ⟨1, mem_filter.mpr ⟨g.one, ha'⟩⟩
  obtain ⟨hb, hab⟩ := mem_filter.mp hb
  exact ⟨b, ha, hb, hab, fun y hy hay => hmin y (mem_filter.mpr ⟨hy, hay⟩)⟩

/-- Every positive threshold lies in one of the half-open cells. -/
theorem Grid.cell (g : Grid) (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ a b, Adj g a b ∧ a < x ∧ x ≤ b := by
  obtain ⟨a, ha, hmax⟩ := exists_max_image (g.knots.filter (· < x)) id
    ⟨0, mem_filter.mpr ⟨g.zero, hx.1⟩⟩
  obtain ⟨ha, hax⟩ := mem_filter.mp ha
  obtain ⟨b, hab⟩ := g.successor ha (hax.trans_le hx.2)
  refine ⟨a, b, hab, hax, le_of_not_gt fun hbx => ?_⟩
  exact hab.lt.not_ge (hmax b (mem_filter.mpr ⟨hab.right, hbx⟩))

/-- The interpolated endpoints on (a,b] are U(a) and T(b). -/
def Pieces (g : Grid) (T U : ℝ → ℝ) : Prop :=
  ∀ ⦃a b⦄, Adj g a b → ∀ ⦃x⦄, a < x → x ≤ b →
    (b - a) * T x = (b - x) * U a + (x - a) * T b

/-- The two tests at each interior knot, the right trace at zero and the
inclusive value at one. Neither T(0) nor U(1) enters. -/
def Tests (g : Grid) (T U : ℝ → ℝ) : Prop :=
  (∀ b ∈ g.knots, 0 < b → 0 ≤ T b) ∧ (∀ a ∈ g.knots, a < 1 → 0 ≤ U a)

variable {T U : ℝ → ℝ}

theorem Pieces.nonneg (h : Pieces g T U) (ht : Tests g T U)
    (hx : x ∈ Set.Ioc (0 : ℝ) 1) : 0 ≤ T x := by
  obtain ⟨a, b, hab, hax, hxb⟩ := g.cell hx
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hab.lt)
  rw [h hab hax hxb]
  exact add_nonneg
    (mul_nonneg (sub_nonneg.mpr hxb) (ht.2 a hab.left (hax.trans_le hx.2)))
    (mul_nonneg (sub_nonneg.mpr hax.le) (ht.1 b hab.right (hx.1.trans_le hxb)))

/-- Necessity follows by extending the nonnegative affine numerator from
the interior to the closed cell. The two traces need not agree. -/
theorem Pieces.tests_iff (h : Pieces g T U) :
    Tests g T U ↔ ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ T x := by
  refine ⟨fun ht _ hx => h.nonneg ht ⟨hx.1, hx.2.le⟩, fun hn => ?_⟩
  have ext (a b : ℝ) (hab : Adj g a b) :
      0 ≤ U a ∧ 0 ≤ T b := by
    let f (x : ℝ) := (b - x) * U a + (x - a) * T b
    have hc : Continuous f :=
      ((continuous_const.sub continuous_id).mul continuous_const).add
        ((continuous_id.sub continuous_const).mul continuous_const)
    have he : Set.Ioo a b ⊆ {x | 0 ≤ f x} := by
      intro x hx
      change 0 ≤ (b - x) * U a + (x - a) * T b
      rw [← h hab hx.1 hx.2.le]
      exact mul_nonneg (sub_nonneg.mpr hab.lt.le) (hn x
        ⟨(g.bounds a hab.left).1.trans_lt hx.1, hx.2.trans_le (g.bounds b hab.right).2⟩)
    have he' := closure_minimal he (isClosed_le continuous_const hc)
    rw [closure_Ioo hab.lt.ne] at he'
    constructor
    · apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hab.lt)
      simpa [f] using (show 0 ≤ f a from he' ⟨le_rfl, hab.lt.le⟩)
    · apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hab.lt)
      simpa [f] using (show 0 ≤ f b from he' ⟨hab.lt.le, le_rfl⟩)
  constructor
  · intro b hb hb0
    obtain ⟨a, c, hac, hab, hbc⟩ := g.cell ⟨hb0, (g.bounds b hb).2⟩
    have hcb := hac.next b hb hab
    rw [hbc.antisymm hcb]
    exact (ext a c hac).2
  · intro a ha ha1
    obtain ⟨b, hab⟩ := g.successor ha ha1
    exact (ext a b hab).1

/-- One signed atom. At its level the inclusive and exclusive tests differ
by its full signed weight. -/
theorem atom {t : ℝ} (ht : t ∈ g.knots) (w : ℝ) :
    Pieces g (fun x => if x ≤ t then w else 0) (fun x => if x < t then w else 0) := by
  intro a b hab x hax hxb
  rcases lt_or_ge a t with hat | hta
  · have hbt := hab.next t ht hat
    simp only [ite_eq_left hat, ite_eq_left hbt, ite_eq_left (hxb.trans hbt)]
    ring
  · simp [hta.not_gt, (hta.trans_lt hax).not_ge, (hta.trans_lt hab.lt).not_ge]

/-- The tail of a unit density on [0,t]. -/
theorem ramp {t : ℝ} (ht : t ∈ g.knots) :
    Pieces g (fun x => max (t - x) 0) (fun x => max (t - x) 0) := by
  intro a b hab x hax hxb
  rcases lt_or_ge a t with hat | hta
  · have hbt := hab.next t ht hat
    dsimp only
    rw [max_eq_left (sub_nonneg.mpr (hxb.trans hbt)), max_eq_left (sub_nonneg.mpr hat.le),
      max_eq_left (sub_nonneg.mpr hbt)]
    ring
  · simp [max_eq_right (sub_nonpos.mpr (hta.trans hax.le)), max_eq_right (sub_nonpos.mpr hta),
      max_eq_right (sub_nonpos.mpr (hta.trans hab.lt.le))]

/-- Tail of a signed constant density on [u,v], written as a difference of ramps. -/
theorem uniform {u v : ℝ} (hu : u ∈ g.knots) (hv : v ∈ g.knots) (d : ℝ) :
    Pieces g (fun x => d * (max (v - x) 0 - max (u - x) 0))
      (fun x => d * (max (v - x) 0 - max (u - x) 0)) := by
  intro a b hab x hax hxb
  linarith only [congrArg (fun z => d * z) (ramp hv hab hax hxb),
    congrArg (fun z => d * z) (ramp hu hab hax hxb)]

/-- A common grid works for every finite linear combination, including
signed combinations. No sign assumption on the individual tails is used. -/
theorem combine {I : Type*} (s : Finset I) (w : I → ℝ) (T U : I → ℝ → ℝ)
    (hp : ∀ i ∈ s, Pieces g (T i) (U i)) :
    Pieces g (fun x => ∑ i ∈ s, w i * T i x) (fun x => ∑ i ∈ s, w i * U i x) := by
  intro a b hab x hax hxb
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  linarith only [congrArg (fun z => w i * z) (hp i hi hab hax hxb)]

/-- Equivalence of the open-interval test and finite linear tests for
arbitrary row lists. The weights w are shared by all columns r. -/
theorem weighted_iff {I L R : Type*} (rows : Finset I) (lists : I → Finset L)
    (grid : R → Grid) (w : I → L → ℝ) (T U : I → L → R → ℝ → ℝ)
    (hp : ∀ i ∈ rows, ∀ l ∈ lists i, ∀ r, Pieces (grid r) (T i l r) (U i l r)) :
    (∀ r, Tests (grid r)
      (fun x => ∑ i ∈ rows, ∑ l ∈ lists i, w i l * T i l r x)
      (fun x => ∑ i ∈ rows, ∑ l ∈ lists i, w i l * U i l r x)) ↔
    (∀ r, ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ ∑ i ∈ rows, ∑ l ∈ lists i, w i l * T i l r x) := by
  refine forall_congr' fun r => Pieces.tests_iff ?_
  have h := combine (g := grid r) rows (fun _ => 1)
    (fun i x => ∑ l ∈ lists i, w i l * T i l r x)
    (fun i x => ∑ l ∈ lists i, w i l * U i l r x)
    (fun i hi => combine (lists i) (w i) (fun l => T i l r) (fun l => U i l r)
      (fun l hl => hp i hi l hl r))
  simpa only [one_mul] using h

/-- Normalizing any finite list of nonnegative weights with positive total
gives a convex row. Each resulting tail is the raw weighted tail divided by
that same total. -/
theorem normalize {L : Type*} (s : Finset L) (w : L → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hs : 0 < ∑ i ∈ s, w i) :
    (∀ i ∈ s, 0 ≤ w i / ∑ j ∈ s, w j) ∧
    (∑ i ∈ s, w i / ∑ j ∈ s, w j) = 1 ∧
    ∀ f : L → ℝ, (∑ i ∈ s, (w i / ∑ j ∈ s, w j) * f i) =
      (∑ i ∈ s, w i * f i) / ∑ i ∈ s, w i := by
  refine ⟨fun i hi => div_nonneg (hw i hi) hs.le, ?_, ?_⟩
  · simp only [div_eq_mul_inv, ← sum_mul, mul_inv_cancel₀ hs.ne']
  · intro f
    simp only [div_eq_mul_inv, sum_mul]
    exact sum_congr rfl fun i _ => mul_right_comm ..

/-! ## Linear constraints for the ordered pairs in the matrix path test -/

/-- Zero and the suffix of ratios C(v)/v starting at x. Only positive x
are used in the matrix test. -/
def candidates (g : Grid) (C : ℝ → ℝ) (x : ℝ) : Finset ℝ :=
  insert 0 ((g.knots.filter (x ≤ ·)).image fun v => C v / v)

/-- The suffix minimum with terminal value zero. -/
def scan (g : Grid) (C : ℝ → ℝ) (x : ℝ) : ℝ :=
  (candidates g C x).min' ⟨0, mem_insert_self ..⟩

theorem le_scan_iff {C : ℝ → ℝ} {z : ℝ} :
    z ≤ scan g C x ↔ z ≤ 0 ∧ ∀ v ∈ g.knots, x ≤ v → z ≤ C v / v := by
  constructor
  · intro hz
    have h (y) (hy : y ∈ candidates g C x) : z ≤ y :=
      hz.trans (min'_le _ y hy)
    exact ⟨h 0 (mem_insert_self ..), fun v hv hxv =>
      h _ (mem_insert_of_mem (mem_image.mpr ⟨v, mem_filter.mpr ⟨hv, hxv⟩, rfl⟩))⟩
  · intro hz
    apply Finset.le_min'
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact hz.1
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    exact hz.2 v (mem_filter.mp hv).1 (mem_filter.mp hv).2

/-- The scan solves the linear upper bounds with the largest possible
value at every positive knot. -/
theorem scan_greatest (g : Grid) (C : ℝ → ℝ) (ζ : ℝ → ℝ)
    (hζ : ∀ x ∈ g.knots, 0 < x → ζ x ≤ 0 ∧ x * ζ x ≤ C x ∧
      ∀ v ∈ g.knots, x ≤ v → ζ x ≤ ζ v) (hx : x ∈ g.knots) (hx0 : 0 < x) :
    ζ x ≤ scan g C x := by
  refine le_scan_iff.mpr ⟨(hζ x hx hx0).1, fun v hv hxv => ?_⟩
  have hv0 := hx0.trans_le hxv
  exact ((hζ x hx hx0).2.2 v hv hxv).trans ((le_div_iff₀' hv0).mpr (hζ v hv hv0).2.1)

/-- A single minimum test is equivalent to the separate linear inequalities
at all ordered pairs with first coordinate x. -/
theorem scan_iff {A C : ℝ → ℝ} (hx : 0 < x) :
    0 ≤ A x + x * scan g C x ↔ 0 ≤ A x ∧
      ∀ v ∈ g.knots, x ≤ v → 0 ≤ v * A x + x * C v := by
  rw [add_comm (A x), ← neg_le_iff_add_nonneg, ← div_le_iff₀' hx, le_scan_iff]
  simp only [div_le_iff₀' hx, mul_zero, neg_nonpos]
  refine and_congr_right fun _ => forall_congr' fun v =>
    forall_congr' fun _ => forall_congr' fun hxv => ?_
  rw [← mul_div_assoc, le_div_iff₀' (hx.trans_le hxv)]
  constructor <;> intro h <;> linarith only [h]

/-- Linear feasibility with no minima is equivalent to the suffix scan.
Monotonicity is stated for all ordered knot pairs. -/
theorem scan_linear_iff (g : Grid) (A C : ℝ → ℝ) :
    (∀ x ∈ g.knots, 0 < x → 0 ≤ A x + x * scan g C x) ↔
    ∃ ζ : ℝ → ℝ, ∀ x ∈ g.knots, 0 < x →
      (ζ x ≤ 0 ∧ x * ζ x ≤ C x ∧ ∀ v ∈ g.knots, x ≤ v → ζ x ≤ ζ v) ∧
      0 ≤ A x + x * ζ x := by
  constructor
  · intro h
    refine ⟨scan g C, fun x hx hx0 => ⟨?_, h x hx hx0⟩⟩
    have hs := (le_scan_iff (g := g) (C := C) (x := x)).mp le_rfl
    exact ⟨hs.1, (le_div_iff₀' hx0).mp (hs.2 x hx le_rfl),
      fun _ _ hxv => le_scan_iff.mpr ⟨hs.1, fun t ht hvt => hs.2 t ht (hxv.trans hvt)⟩⟩
  · rintro ⟨ζ, hζ⟩ x hx hx0
    exact (hζ x hx hx0).2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (scan_greatest g C ζ (fun y hy hy0 => (hζ y hy hy0).1) hx hx0) hx0.le))

/-! ## Passing from the scan to the whole triangular region

The matrix-path application has no positive atoms. A(0) and C(0) here
denote the two right limits. -/

variable {A C : ℝ → ℝ}

private theorem cut_cell {v : ℝ} (hC : Pieces g C C) (hab : Adj g a b)
    (hax : a < x) (hxv : x ≤ v) (hvb : v ≤ b) :
    (b - x) * C v = (b - v) * C x + (v - x) * C b := by
  apply mul_left_cancel₀ (sub_pos.mpr hab.lt).ne'
  linarith only [congrArg (fun z => (b - x) * z) (hC hab (hax.trans_le hxv) hvb),
    congrArg (fun z => (b - v) * z) (hC hab hax (hxv.trans hvb))]

private theorem interpolate {v : ℝ} (h : a < b) (hav : a ≤ v) (hvb : v ≤ b)
    (he : (b - a) * C v = (b - v) * C a + (v - a) * C b)
    (hl : 0 ≤ a * A x + x * C a) (hr : 0 ≤ b * A x + x * C b) :
    0 ≤ v * A x + x * C v := by
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr h)
  linarith only [congrArg (fun z => x * z) he,
    mul_nonneg (sub_nonneg.mpr hvb) hl, mul_nonneg (sub_nonneg.mpr hav) hr]

/-- The two zero tests and the suffix scan suffice for every ordered
pair of real thresholds. Positive knots have no jumps in this application.
The pair inequality is multiplied by v > 0 to avoid division. -/
theorem box_iff (hA : Pieces g A A) (hC : Pieces g C C) :
    (0 ≤ A 0 ∧ 0 ≤ A 0 + C 0 ∧
      ∀ x ∈ g.knots, 0 < x → 0 ≤ A x + x * scan g C x) ↔
    (∀ x v : ℝ, 0 < x → x ≤ v → v ≤ 1 → 0 ≤ A x ∧ 0 ≤ v * A x + x * C v) := by
  have hsum : Pieces g (fun t => A t + C t) (fun t => A t + C t) := by
    intro a b hab x hax hxb
    linarith only [hA hab hax hxb, hC hab hax hxb]
  constructor
  · rintro ⟨ha0, hs0, hscan⟩ x v hx hxv hv
    have hkn (t) (ht : t ∈ g.knots) (ht0 : 0 < t) :=
      (scan_iff ht0).mp (hscan t ht ht0)
    have ha (t) (ht : t ∈ g.knots) : 0 ≤ A t := by
      rcases (g.bounds t ht).1.eq_or_lt with h | h
      · rwa [← h]
      · exact (hkn t ht h).1
    have hs (t) (ht : t ∈ g.knots) : 0 ≤ A t + C t := by
      rcases (g.bounds t ht).1.eq_or_lt with h | h
      · rwa [← h]
      · apply nonneg_of_mul_nonneg_right _ h
        rw [mul_add]
        exact (hkn t ht h).2 t ht le_rfl
    have hx1 := hxv.trans hv
    refine ⟨hA.nonneg ⟨fun t ht _ => ha t ht, fun t ht _ => ha t ht⟩ ⟨hx, hx1⟩, ?_⟩
    have diag : 0 ≤ x * A x + x * C x := by
      rw [← mul_add]
      exact mul_nonneg hx.le
        (hsum.nonneg ⟨fun t ht _ => hs t ht, fun t ht _ => hs t ht⟩ ⟨hx, hx1⟩)
    have atKnot (t) (ht : t ∈ g.knots) (hxt : x ≤ t) : 0 ≤ t * A x + x * C t := by
      obtain ⟨a, b, hab, hax, hxb⟩ := g.cell ⟨hx, hx1⟩
      have hbt := hab.next t ht (hax.trans_le hxt)
      have left : 0 ≤ t * A a + a * C t := by
        rcases (g.bounds a hab.left).1.eq_or_lt with h | h
        · rw [← h, zero_mul, add_zero]
          exact mul_nonneg (g.bounds t ht).1 ha0
        · exact (hkn a hab.left h).2 t ht (hab.lt.le.trans hbt)
      have right := (hkn b hab.right (hx.trans_le hxb)).2 t ht hbt
      apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hab.lt)
      linarith only [congrArg (fun z => t * z) (hA hab hax hxb),
        mul_nonneg (sub_nonneg.mpr hxb) left, mul_nonneg (sub_nonneg.mpr hax.le) right]
    obtain ⟨a, b, hab, hav, hvb⟩ := g.cell ⟨hx.trans_le hxv, hv⟩
    have right := atKnot b hab.right (hxv.trans hvb)
    rcases le_or_gt x a with hxa | hax
    · exact interpolate hab.lt hav.le hvb (hC hab hav hvb) (atKnot a hab.left hxa) right
    · rcases hxv.eq_or_lt with h | h
      · rwa [← h]
      · exact interpolate (h.trans_le hvb) h.le hvb (cut_cell hC hab hax hxv hvb) diag right
  · intro h
    have ha := hA.tests_iff.mpr (fun x hx => (h x x hx.1 le_rfl hx.2.le).1)
    have hs := hsum.tests_iff.mpr (by
      intro x hx
      apply nonneg_of_mul_nonneg_right _ hx.1
      rw [mul_add]
      exact (h x x hx.1 le_rfl hx.2.le).2)
    exact ⟨ha.2 0 g.zero zero_lt_one, hs.2 0 g.zero zero_lt_one,
      fun t ht ht0 => (scan_iff ht0).mpr ⟨ha.1 t ht ht0,
        fun v hv htv => (h t v ht0 htv (g.bounds v hv).2).2⟩⟩

end
end TIN.Knots
