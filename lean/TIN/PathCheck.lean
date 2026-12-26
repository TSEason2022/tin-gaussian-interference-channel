import TIN.PathData
import TIN.Edges

/-!
# Finite geometry of the two 66-edge path libraries

`scripts/gen_paths.py --check` binds the generated inputs to the pinned JSON
bytes. This provenance check, including grouping identical triples, is external
to Lean. The proofs here check the resulting lists by kernel reduction over
natural numbers. Each JSON row supplies (a,c,s) and each generated row also
supplies witnesses (d,u). The common denominator H is a multiple of 10¹².

The off-diagonal at vertex k is k √(xy) / 66 in physical coordinates.
In integer ticks its square times 66² is k² X Y, with X = Hx and Y = Hy.
No approximation of a square root enters any test. The terminal vertex is
appended by construction. These tests do not evaluate the signed tails.
-/

namespace TIN.PathCheck
open TIN.PathData

def grid : Nat := 1000000000000

def unitDen (C : Corner) : Nat := grid * C.mult

def expand (C : Corner) (r : Node) : Node :=
  ⟨r.a * C.mult, r.c * C.mult, r.s * C.mult, r.d * C.mult, r.u * C.mult⟩

def terminal (C : Corner) : Node := ⟨C.x, C.y, 0, 0, unitDen C⟩

/-- `g` is the numerator of the gain over 10000. With q = (g/10000)²
and B = 1 + Pq, the equalities impose L/H = B/(Pq), x/H = B/[q(P+B)]
and y/H = B/(P+B). The last equality is upper tightness at k = 66. -/
def cornerOK (C : Corner) (P g : Nat) : Bool :=
  let R := 100000000
  let G := g * g
  let B := R + P * G
  let S := P * R + B
  let H := unitDen C
  decide (0 < P) && decide (0 < g) &&
    (C.L * (P * G) == H * B) && (C.x * G * S == H * B * R) &&
    (C.y * S == H * B) && decide (H < C.x) && decide (C.x < C.L) &&
    decide (0 < C.y) && decide (C.y < H) &&
    ((C.L - C.x) * (H - C.y) == C.x * C.y) && decide (0 < H)

/-- Diagonal order and the three cleared principal-minor tests in integer ticks. -/
def vertexOK (C : Corner) (k : Nat) (v : Node) : Bool :=
  let t := k * k * C.x * C.y
  decide (v.d ≤ v.a) && decide (v.a < C.L) && decide (v.s ≤ v.c) &&
    decide (v.c ≤ v.u) && decide (v.u ≤ unitDen C) &&
    decide (t ≤ v.a * v.c * 4356) &&
    decide (t ≤ (v.a - v.d) * (v.c - v.s) * 4356) &&
    decide (t ≤ (C.L - v.a) * (v.u - v.c) * 4356)

/-- At k = 0 both bounds agree on the second diagonal. At interior k the
two adjacent tighter grid points fail. The strict inequalities use addition
so they also cover a negative candidate gap without truncated subtraction. -/
def tightOK (C : Corner) (k : Nat) (v : Node) : Bool :=
  if k == 0 then (v.d == v.a) && (v.s == v.c) && (v.u == v.c)
  else
    let t := k * k * C.x * C.y
    decide (v.s < v.c) &&
      decide ((v.a - v.d) * (v.c - v.s) * 4356 < t + C.mult * (v.c - v.s) * 4356) &&
      decide ((C.L - v.a) * (v.u - v.c) * 4356 < t + C.mult * (C.L - v.a) * 4356)

def edgeDen (v w : Node) : Nat := (w.a - v.a) * 4356

def wNum (C : Corner) (v w : Node) : Nat :=
  max ((w.c - v.c) * edgeDen v w) (C.x * C.y)

def kNum (C : Corner) (v w : Node) : Nat :=
  wNum C v w + v.c * edgeDen v w - w.c * edgeDen v w

/-- W and K have denominator H D with D = 66² (a' - a) in ticks.
The balance equation uses addition to allow a negative second increment.
The last tests ensure a nonzero constant bar can only sit at zero. -/
def edgeOK (C : Corner) (v w : Node) : Bool :=
  let D := edgeDen v w
  let W := wNum C v w
  let K := kNum C v w
  decide (v.a < w.a) && decide (0 < W) && decide (C.x * C.y ≤ W) &&
    (K + w.c * D == W + v.c * D) && ((K == 0) || (W == C.x * C.y)) &&
    ((v.d != w.d) || (v.d == 0)) && ((v.s != w.s) || (v.s == 0)) &&
    ((v.u != w.u) || (v.u == 0) || (K == 0))

/-- Indexed physical vertex in H ticks. The last valid index is rows.length. -/
def vertex (C : Corner) : List Node → Nat → Node
  | [], _ => terminal C
  | r :: _, 0 => expand C r
  | _ :: rs, i + 1 => vertex C rs i

def walk (C : Corner) (k : Nat) : List Node → Bool
  | [] => decide (k = 66) && vertexOK C k (terminal C)
  | r :: rs =>
    let v := expand C r
    vertexOK C k v && tightOK C k v && edgeOK C v (vertex C rs 0) && walk C (k+1) rs

def pathOK (C : Corner) (p : Path) : Bool :=
  decide (0 < p.weights.length) && p.weights.all (fun n => decide (0 < n)) &&
    walk C 0 p.rows

def libraryOK (C : Corner) (P g total : Nat) (ps : List Path) : Bool :=
  let weights := ps.flatMap Path.weights
  (ps.length == 15) && (weights.length == 20) &&
    (weights.sum == total) && cornerOK C P g && ps.all (pathOK C)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem verified5813 : libraryOK corner5813 1 5813 999999999999 paths5813 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem verified3821 : libraryOK corner3821 10 3821 999999999998 paths3821 = true := by
  decide +kernel

noncomputable section

/-- Convert a coordinate from the common tick unit to physical units. -/
def phys (C : Corner) (n : Nat) : ℝ := n / (unitDen C : ℝ)

def off (C : Corner) (i : Nat) : ℝ :=
  Edges.offDiag i 66 (phys C C.x) (phys C C.y)

theorem phys_nonneg (C : Corner) (n : Nat) : 0 ≤ phys C n :=
  div_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg _)

theorem phys_strict {C : Corner} (hH : 0 < unitDen C) {m n : Nat}
    (hmn : m < n) : phys C m < phys C n :=
  div_lt_div_of_pos_right (Nat.cast_lt.mpr hmn) (Nat.cast_pos.mpr hH)

theorem phys_mono (C : Corner) {m n : Nat} (hmn : m ≤ n) : phys C m ≤ phys C n :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr hmn) (Nat.cast_nonneg _)

private theorem minor {C : Corner} {k a c d s : Nat}
    (hH : 0 < unitDen C) (hd : d ≤ a) (hs : s ≤ c)
    (h : k * k * C.x * C.y ≤ (a - d) * (c - s) * 4356) :
    Edges.PSD (phys C a - phys C d) (off C k) (phys C c - phys C s) := by
  refine Edges.psd_iff_minors.mpr
    ⟨sub_nonneg.mpr (phys_mono _ hd), sub_nonneg.mpr (phys_mono _ hs), ?_⟩
  have hi : (k : ℝ) * k * C.x * C.y ≤
      ((a - d : Nat) : ℝ) * ((c - s : Nat) : ℝ) * 4356 := by exact_mod_cast h
  rw [Nat.cast_sub hd, Nat.cast_sub hs] at hi
  have hh : (0 : ℝ) < unitDen C := Nat.cast_pos.mpr hH
  rw [off, Edges.offDiag, mul_pow,
    Real.sq_sqrt (mul_nonneg (phys_nonneg _ _) (phys_nonneg _ _))]
  unfold phys
  norm_num
  field_simp
  linarith only [hi]

/-- The decoded matrix is PSD, satisfies both Loewner bounds (57), and
has the strict first pivot and upper-level cap used by Bounds.strict_upper. -/
structure ValidVertex (C : Corner) (i : Nat) (v : Node) : Prop where
  psd : Edges.PSD (phys C v.a) (off C i) (phys C v.c)
  bounds : Edges.Bounds (phys C v.a) (off C i) (phys C v.c)
    (phys C v.d) (phys C v.s) (phys C C.L) (phys C v.u)
  first : phys C v.a < phys C C.L
  second : phys C v.u ≤ 1

theorem vertexOK_sound {C : Corner} {i : Nat} {v : Node} (hH : 0 < unitDen C)
    (h : vertexOK C i v = true) : ValidVertex C i v := by
  simp only [vertexOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hd, ha⟩, hs⟩, hc⟩, hu⟩, hp⟩, hl⟩, ht⟩ := h
  refine ⟨?_, ⟨minor hH hd hs hl, ?_⟩, phys_strict hH ha, ?_⟩
  · have h' := minor (k := i) hH (Nat.zero_le v.a) (Nat.zero_le v.c) (by simpa using hp)
    simpa [phys] using h'
  · rw [Edges.psd_iff_minors, neg_sq, ← Edges.psd_iff_minors]
    exact minor hH ha.le hc ht
  · exact (div_le_one (Nat.cast_pos.mpr hH)).mpr (Nat.cast_le.mpr hu)

private theorem adjacent {C : Corner} {k a c d s : Nat}
    (hH : 0 < unitDen C) (hd : d ≤ a) (hs : s ≤ c)
    (h : (a - d) * (c - s) * 4356 <
      k * k * C.x * C.y + C.mult * (c - s) * 4356) :
    (phys C a - phys C d - 1 / (grid : ℝ)) * (phys C c - phys C s) < (off C k)^2 := by
  have hi : ((a - d : Nat) : ℝ) * ((c - s : Nat) : ℝ) * 4356 <
      (k : ℝ) * k * C.x * C.y + (C.mult : ℝ) * ((c - s : Nat) : ℝ) * 4356 := by
    exact_mod_cast h
  rw [Nat.cast_sub hd, Nat.cast_sub hs] at hi
  have hM : C.mult ≠ 0 := by
    intro hz
    simp [unitDen, hz] at hH
  have hm : (C.mult : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have hgrid : 1 / (grid : ℝ) = phys C C.mult := by
    unfold phys unitDen grid
    norm_num
    field_simp
  have hh : (0 : ℝ) < unitDen C := Nat.cast_pos.mpr hH
  rw [hgrid, off, Edges.offDiag, mul_pow,
    Real.sq_sqrt (mul_nonneg (phys_nonneg _ _) (phys_nonneg _ _))]
  unfold phys
  norm_num
  field_simp
  linarith only [hi]

/-- The reported interior grid levels enclose both real expressions in
the directions of the manuscript, with errors strictly below one tick. -/
def Rounded (C : Corner) (i : Nat) (v : Node) : Prop :=
  let lo := phys C v.a - (off C i)^2 / (phys C v.c - phys C v.s)
  let hi := phys C v.c + (off C i)^2 / (phys C C.L - phys C v.a)
  phys C v.s < phys C v.c ∧
    phys C v.d ≤ lo ∧ lo < phys C v.d + 1 / (grid : ℝ) ∧
    phys C v.u - 1 / (grid : ℝ) < hi ∧ hi ≤ phys C v.u

theorem tightOK_sound {C : Corner} {i : Nat} {v : Node}
    (hH : 0 < unitDen C) (hi : 0 < i) (hv : vertexOK C i v = true)
    (ht : tightOK C i v = true) : Rounded C i v := by
  have bounds := (vertexOK_sound hH hv).bounds
  simp only [vertexOK, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨hd, ha⟩, _⟩, hc⟩, _⟩, _⟩, _⟩, _⟩ := hv
  simp [tightOK, hi.ne'] at ht
  obtain ⟨⟨hs, hl⟩, hu⟩ := ht
  have hlp := sub_pos.mpr (phys_strict hH hs)
  have hup := sub_pos.mpr (phys_strict hH ha)
  have hlo := (div_le_iff₀ hlp).mpr (Edges.psd_iff_minors.mp bounds.lower).2.2
  have hhi := (Edges.psd_iff_minors.mp bounds.upper).2.2
  rw [neg_sq, mul_comm] at hhi
  have hhi' := (div_le_iff₀ hup).mpr hhi
  have hl' := (lt_div_iff₀ hlp).mpr (adjacent hH hd hs.le hl)
  rw [Nat.mul_comm (C.L - v.a) (v.u - v.c)] at hu
  have hu' := (lt_div_iff₀ hup).mpr (adjacent hH hc ha.le hu)
  unfold Rounded
  exact ⟨phys_strict hH hs, le_sub_comm.mp hlo, by linarith only [hl'],
    by linarith only [hu'], by linarith only [hhi']⟩

def weight (C : Corner) (v w : Node) (n : Nat) : ℝ :=
  phys C n / (edgeDen v w : ℝ)

/-- Exact decoding of both corrected edge weights of (58). -/
structure ValidEdge (C : Corner) (i : Nat) (v w : Node) : Prop where
  strict : phys C v.a < phys C w.a
  W : weight C v w (wNum C v w) =
    Edges.W (phys C w.a - phys C v.a) (off C (i+1) - off C i) (phys C w.c - phys C v.c)
  K : weight C v w (kNum C v w) =
    Edges.K (phys C w.a - phys C v.a) (off C (i+1) - off C i) (phys C w.c - phys C v.c)
  ownAtom : v.d = w.d → v.d = 0
  positiveAtom : v.s = w.s → v.s = 0
  negativeAtom : v.u = w.u → v.u = 0 ∨ kNum C v w = 0

private theorem step_ratio {C : Corner} {v w : Node} (i : Nat)
    (hH : 0 < unitDen C) (ha : v.a < w.a) :
    (off C (i+1) - off C i)^2 / (phys C w.a - phys C v.a) = weight C v w (C.x * C.y) := by
  have h : (0 : ℝ) < unitDen C := Nat.cast_pos.mpr hH
  have hd : (0 : ℝ) < (w.a : ℝ) - v.a := sub_pos.mpr (Nat.cast_lt.mpr ha)
  rw [off, off, Edges.offDiag_step_sq i (by decide) (phys_nonneg _ _) (phys_nonneg _ _)]
  unfold weight phys edgeDen
  rw [← sub_div, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub ha.le]
  norm_num
  field_simp

theorem edgeOK_sound {C : Corner} {v w : Node} (i : Nat) (hH : 0 < unitDen C)
    (h : edgeOK C v w = true) : ValidEdge C i v w := by
  simp only [edgeOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨ha, _⟩, hxy⟩, hb⟩, ht⟩, hd⟩, hs⟩, hu⟩ := h
  have hD : (0 : ℝ) < edgeDen v w :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.sub_pos_of_lt ha) (by decide))
  have hU : (0 : ℝ) < unitDen C := Nat.cast_pos.mpr hH
  have hbal : phys C w.c - phys C v.c + weight C v w (kNum C v w) =
      weight C v w (wNum C v w) := by
    have hb' : (kNum C v w : ℝ) + w.c * (edgeDen v w : ℝ) =
        (wNum C v w : ℝ) + v.c * (edgeDen v w : ℝ) := by exact_mod_cast hb
    unfold weight phys
    field_simp
    linarith only [hb']
  have hlow : weight C v w (C.x * C.y) ≤ weight C v w (wNum C v w) :=
    div_le_div_of_nonneg_right (phys_mono C hxy) hD.le
  have hK : 0 ≤ weight C v w (kNum C v w) := div_nonneg (phys_nonneg _ _) hD.le
  have hW : weight C v w (wNum C v w) =
      Edges.W (phys C w.a - phys C v.a) (off C (i+1) - off C i) (phys C w.c - phys C v.c) := by
    rw [Edges.W_eq_max, step_ratio i hH ha]
    rcases ht with hzero | heq
    · have hz : weight C v w (kNum C v w) = 0 := by simp [hzero, weight, phys]
      rw [hz, add_zero] at hbal
      rw [← hbal] at hlow ⊢
      exact (max_eq_left hlow).symm
    · rw [heq] at hbal ⊢
      exact (max_eq_right (by linarith only [hK, hbal])).symm
  refine ⟨phys_strict hH ha, hW, ?_, ?_, ?_, ?_⟩
  · rw [hW, Edges.W] at hbal
    exact add_left_cancel hbal
  · intro eq
    simpa [← eq] using hd
  · intro eq
    simpa [← eq] using hs
  · intro eq
    simpa [← eq] using hu

theorem vertex_last (C : Corner) (rs : List Node) :
    vertex C rs rs.length = terminal C := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simpa only [List.length_cons, vertex] using ih

private theorem walk_spec {C : Corner} {rs : List Node} {k : Nat}
    (h : walk C k rs = true) :
    k + rs.length = 66 ∧
    (∀ i ≤ rs.length, vertexOK C (k+i) (vertex C rs i) = true) ∧
    (∀ i < rs.length, tightOK C (k+i) (vertex C rs i) = true ∧
      edgeOK C (vertex C rs i) (vertex C rs (i+1)) = true) := by
  induction rs generalizing k with
  | nil =>
    simp only [walk, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨by simpa using h.1, ?_, ?_⟩
    · intro i hi
      obtain rfl := Nat.eq_zero_of_le_zero hi
      exact h.2
    · intro i hi
      exact (Nat.not_lt_zero _ hi).elim
  | cons r rs ih =>
    simp only [walk, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hv, ht⟩, he⟩, hw⟩ := h
    obtain ⟨hlen, hvs, hes⟩ := ih hw
    simp only [List.length_cons]
    refine ⟨by omega, ?_, ?_⟩
    · rintro (_ | i) hi
      · exact hv
      · rw [show k + (i + 1) = k + 1 + i by omega]
        exact hvs i (by omega)
    · rintro (_ | i) hi
      · exact ⟨ht, he⟩
      · rw [show k + (i + 1) = k + 1 + i by omega]
        exact hes i (by omega)

/-- All 67 vertices and 66 consecutive edges of a row list, in physical units. -/
structure ValidPath (C : Corner) (p : Path) : Prop where
  positive : 0 < p.weights.length ∧ ∀ n ∈ p.weights, 0 < n
  length : p.rows.length = 66
  endpoint : vertex C p.rows 66 = terminal C
  nodes : ∀ i ≤ 66, ValidVertex C i (vertex C p.rows i)
  edges : ∀ i < 66, ValidEdge C i (vertex C p.rows i) (vertex C p.rows (i+1))
  tight : ∀ i < 66, tightOK C i (vertex C p.rows i) = true
  rounding : ∀ i, 0 < i → i < 66 → Rounded C i (vertex C p.rows i)

theorem pathOK_sound {C : Corner} {p : Path} (hH : 0 < unitDen C)
    (h : pathOK C p = true) : ValidPath C p := by
  simp only [pathOK, Bool.and_eq_true] at h
  obtain ⟨hlen, hvs, hes⟩ := walk_spec h.2
  simp only [Nat.zero_add] at hlen hvs hes
  rw [hlen] at hvs hes
  have hw := h.1
  simp only [List.all_eq_true, decide_eq_true_eq] at hw
  exact ⟨hw, hlen, hlen ▸ vertex_last C p.rows, fun i hi => vertexOK_sound hH (hvs i hi),
    fun i hi => edgeOK_sound i hH (hes i hi).2, fun i hi => (hes i hi).1,
    fun i hi hi' => tightOK_sound hH hi (hvs i hi'.le) (hes i hi').1⟩

theorem libraryOK_sound {C : Corner} {P g total : Nat} {ps : List Path}
    (h : libraryOK C P g total ps = true) : ∀ p ∈ ps, ValidPath C p := by
  simp only [libraryOK, Bool.and_eq_true, List.all_eq_true] at h
  have hc := h.1.2
  simp only [cornerOK, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hH := hc.2
  exact fun p hp => pathOK_sound hH (h.2 p hp)

theorem geometry5813 : ∀ p ∈ paths5813, ValidPath corner5813 p :=
  libraryOK_sound verified5813

theorem geometry3821 : ∀ p ∈ paths3821, ValidPath corner3821 p :=
  libraryOK_sound verified3821

/-- Symmetric corner normalization for the data in physical units. -/
def Normalized (C : Corner) (P g : ℝ) : Prop :=
  let q := g ^ 2
  let B := 1 + P * q
  let pi0 := P * q / B
  let p := P / (P + B)
  let x := phys C C.x
  let y := phys C C.y
  0 < unitDen C ∧ 1 < x ∧ 0 < y ∧ phys C C.L = 1 / pi0 ∧
    x = p / pi0 ∧ y = 1 - p ∧ y = q * x

theorem normalization5813 : Normalized corner5813 1 (5813 / 10000) := by
  norm_num [Normalized, corner5813, phys, unitDen, grid]

theorem normalization3821 : Normalized corner3821 10 (3821 / 10000) := by
  norm_num [Normalized, corner3821, phys, unitDen, grid]

/-- Total signed masses before restricting a tail to the unit interval.
The corrected weights telescope because W − K is exactly Δc. -/
theorem ValidPath.masses {C : Corner} {p : Path} (h : ValidPath C p) :
    let v := vertex C p.rows
    phys C (v 0).a - 1 +
      (∑ i ∈ Finset.range 66, (phys C (v (i+1)).a - phys C (v i).a)) = phys C C.x - 1 ∧
    phys C (v 0).c +
      (∑ i ∈ Finset.range 66, (weight C (v i) (v (i+1)) (wNum C (v i) (v (i+1))) -
        weight C (v i) (v (i+1)) (kNum C (v i) (v (i+1))))) = phys C C.y := by
  intro v
  have hlast : v 66 = terminal C := h.endpoint
  constructor
  · rw [Finset.sum_range_sub (fun i => phys C (v i).a), hlast]
    simp only [terminal]
    ring
  · have hstep : ∀ i ∈ Finset.range 66,
        weight C (v i) (v (i+1)) (wNum C (v i) (v (i+1))) -
        weight C (v i) (v (i+1)) (kNum C (v i) (v (i+1))) =
        phys C (v (i+1)).c - phys C (v i).c := by
      intro i hi
      have he : ValidEdge C i (v i) (v (i+1)) := h.edges i (Finset.mem_range.mp hi)
      rw [he.W, he.K, Edges.W, add_sub_cancel_right]
    rw [Finset.sum_congr rfl hstep, Finset.sum_range_sub (fun i => phys C (v i).c), hlast]
    simp only [terminal]
    ring

/-- Each path receives the sum of the weights of its identical copies. -/
def coefficient (total : Nat) (p : Path) : ℝ := (p.weights.sum : ℝ) / total

private theorem sum_coefficients (total : Nat) (ps : List Path) :
    (ps.map (coefficient total)).sum = ((ps.flatMap Path.weights).sum : ℝ) / total := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.map_cons, List.sum_cons, ih, List.flatMap_cons, List.sum_append,
      Nat.cast_add, add_div]
    rfl

structure Mixture (C : Corner) (total : Nat) (ps : List Path) : Prop where
  size : ps.length = 15
  distinct : (ps.map Path.rows).Nodup
  records : (ps.flatMap Path.weights).length = 20
  mass : (ps.flatMap Path.weights).sum = total
  positive : ∀ p ∈ ps, 0 < coefficient total p
  normalized : (ps.map (coefficient total)).sum = 1
  paths : ∀ p ∈ ps, ValidPath C p

private theorem mixture_of_check {C : Corner} {P g total : Nat} {ps : List Path}
    (h : libraryOK C P g total ps = true) (ht : 0 < total)
    (hd : ((ps.map Path.rows).map (fun rs => (rs.head?.map Node.a).getD 0)).Nodup) :
    Mixture C total ps := by
  have hv := libraryOK_sound h
  simp only [libraryOK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hs, hr⟩, hm⟩, _⟩, _⟩ := h
  have ht' : (0 : ℝ) < total := Nat.cast_pos.mpr ht
  refine ⟨hs, List.Nodup.of_map _ hd, hr, hm, ?_, ?_, hv⟩
  · intro p hp
    have hw := (hv p hp).positive
    exact div_pos (Nat.cast_pos.mpr
      (List.sum_pos p.weights hw.2 (List.length_pos_iff.mp hw.1))) ht'
  · rw [sum_coefficients, hm, div_self ht'.ne']

theorem mixture5813 : Mixture corner5813 999999999999 paths5813 :=
  mixture_of_check verified5813 (by decide) (by decide +kernel)

theorem mixture3821 : Mixture corner3821 999999999998 paths3821 :=
  mixture_of_check verified3821 (by decide) (by decide +kernel)

end
end TIN.PathCheck
