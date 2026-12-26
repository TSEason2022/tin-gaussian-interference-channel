import TIN.Mixture
import TIN.KnotData
import TIN.Interpolation

/-!
# From the path libraries to the abscissas of the two suffix certificates

Each library contributes 15 × (2 + 3 × 66) raw levels before clipping and
deduplication, plus the endpoint one. Twelve rounds suffice to merge 3001
singleton runs. A successful kernel check establishes inclusion regardless
of ordering or duplicate levels. The origin is treated separately.

Only the inequalities on the tabulated tail values remain as hypotheses
in the margin and box-transfer results at the end of this file.
-/

namespace TIN.GridCoverage
open TIN.PathData TIN.Suffix TIN.PathCheck TIN.Mixture

/-- All nonterminal levels in raw grid units. The first two entries
cover the initial ramps, including paths whose first coordinate exceeds one. -/
def ticks (p : Path) : List ℕ :=
  let first := match p.rows with | [] => [] | v :: _ => [v.a, v.c]
  (first ++ p.rows.flatMap fun v => [v.d, v.s, v.u]).map (min grid)

/-- Linear scan. Reuse a matching tick for subsequent duplicate entries.
Running out of fuel gives failure and cannot certify a missing knot. -/
def scan : ℕ → List ℕ → List ℕ → Bool
  | _, [], _ => true
  | 0, _ :: _, _ => false
  | _ + 1, _ :: _, [] => false
  | n + 1, x :: xs, y :: ys =>
    if x = y then scan n xs (y :: ys) else scan n (x :: xs) ys

/-- Merge two runs. If fuel runs out their concatenation still contains
all the input levels. Only preservation of membership matters to soundness. -/
def join : ℕ → List ℕ → List ℕ → List ℕ
  | _, [], ys => ys
  | _, xs, [] => xs
  | 0, x :: xs, y :: ys => (x :: xs) ++ (y :: ys)
  | n + 1, x :: xs, y :: ys =>
    if x ≤ y then x :: join n xs (y :: ys) else y :: join n (x :: xs) ys

def pairs : List (List ℕ) → List (List ℕ)
  | [] => []
  | [xs] => [xs]
  | xs :: ys :: more => join 3020 xs ys :: pairs more

def runs : ℕ → List (List ℕ) → List ℕ
  | 0, ls => ls.flatten
  | k + 1, ls => runs k (pairs ls)

def reorder (xs : List ℕ) := runs 12 (xs.map fun x => [x])

def check (ps : List Path) (rows : List Row) : Bool :=
  scan 6000 (reorder (grid :: ps.flatMap ticks)) (0 :: rows.map z)

private theorem mem_join {t : ℕ} {xs ys : List ℕ} {n : ℕ} :
    t ∈ join n xs ys ↔ t ∈ xs ∨ t ∈ ys := by
  induction n generalizing xs ys with
  | zero => cases xs <;> cases ys <;> simp [join, or_assoc]
  | succ n ih =>
    cases xs with
    | nil => simp [join]
    | cons x xs =>
      cases ys with
      | nil => simp [join]
      | cons y ys =>
        rw [join]
        split <;> simp [ih, or_left_comm, or_assoc]

private theorem mem_pairs {t : ℕ} (ls : List (List ℕ)) :
    t ∈ (pairs ls).flatten ↔ t ∈ ls.flatten := by
  match ls with
  | [] => simp [pairs]
  | [_] => simp [pairs]
  | xs :: ys :: more =>
    simp only [pairs, List.flatten_cons, List.mem_append, mem_join, mem_pairs more, or_assoc]

private theorem mem_runs {t : ℕ} {n : ℕ} {ls : List (List ℕ)} :
    t ∈ runs n ls ↔ t ∈ ls.flatten := by
  induction n generalizing ls with
  | zero => rfl
  | succ n ih => rw [runs, ih, mem_pairs]

private theorem mem_reorder {t : ℕ} {xs : List ℕ} :
    t ∈ reorder xs ↔ t ∈ xs := by
  rw [reorder, mem_runs]
  simp

private theorem scan_sound {n t : ℕ} {xs ys : List ℕ} (h : scan n xs ys = true)
    (ht : t ∈ xs) : t ∈ ys := by
  induction n generalizing xs ys with
  | zero => cases xs <;> simp_all [scan]
  | succ n ih =>
    cases xs with
    | nil => simp at ht
    | cons x xs =>
      cases ys with
      | nil => simp [scan] at h
      | cons y ys =>
        rw [scan] at h
        split at h
        next he =>
          rcases List.mem_cons.mp ht with rfl | ht
          · exact List.mem_cons.mpr (Or.inl he)
          · exact ih h ht
        next => exact List.mem_cons.mpr (Or.inr (ih h ht))

variable {ps : List Path} {rows : List Row}

theorem tick_covered (h : check ps rows = true) {t : ℕ}
    (ht : t ∈ grid :: ps.flatMap ticks) (ht' : 0 < t) :
    ∃ r ∈ rows, z r = t := by
  have hc := scan_sound h (mem_reorder.mpr ht)
  exact List.mem_map.mp ((List.mem_cons.mp hc).resolve_left ht'.ne')

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem checked5813 : check paths5813 KnotData.rows5813 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem checked3821 : check paths3821 KnotData.rows3821 = true := by
  decide +kernel

open TIN.Interpolation
noncomputable section

private def Marked (ps : List Path) (x : ℝ) : Prop :=
  ∃ t ∈ 0 :: grid :: ps.flatMap ticks, clip x = (t : ℝ) / grid

private theorem zero_marked : Marked ps 0 :=
  ⟨0, by simp, by simp [clip]⟩

private theorem one_marked : Marked ps 1 :=
  ⟨grid, by simp, by norm_num [clip, grid]⟩

variable {C : Corner} {p : Path}

private theorem raw_marked (hh : 0 < C.mult) (hp : p ∈ ps)
    {v : ℕ} (hv : min grid v ∈ ticks p) :
    Marked ps (phys C (v * C.mult)) := by
  refine ⟨min grid v, List.mem_cons.mpr (.inr (List.mem_cons.mpr
    (.inr (List.mem_flatMap.mpr ⟨p, hp, hv⟩)))), ?_⟩
  have hg : (0 : ℝ) < grid := by norm_num [grid]
  have h : phys C (v * C.mult) = v / (grid : ℝ) := by
    rw [phys, unitDen, Nat.cast_mul, Nat.cast_mul,
      mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hh.ne')]
  rw [h, clip, max_eq_right (le_min (div_nonneg (Nat.cast_nonneg _) hg.le) zero_le_one)]
  rcases le_total v grid with ht | ht
  · rw [min_eq_right ht, min_eq_left ((div_le_one hg).mpr (Nat.cast_le.mpr ht))]
  · rw [min_eq_left ht, min_eq_right ((one_le_div hg).mpr (Nat.cast_le.mpr ht)),
      div_self hg.ne']

private theorem locate (C : Corner) (rs : List Node) (n : ℕ) :
    vertex C rs n = terminal C ∨ ∃ r ∈ rs, vertex C rs n = expand C r := by
  induction rs generalizing n with
  | nil => exact .inl rfl
  | cons v vs ih =>
    cases n with
    | zero => exact .inr ⟨v, by simp, rfl⟩
    | succ k =>
      rcases ih k with h | ⟨r, hr, he⟩
      · exact .inl h
      · exact .inr ⟨r, List.mem_cons.mpr (.inr hr), he⟩

private theorem marked_node (hh : 0 < C.mult) (hp : p ∈ ps) (k : ℕ) :
    let v := vertex C p.rows k
    Marked ps (phys C v.d) ∧ Marked ps (phys C v.s) ∧ Marked ps (phys C v.u) := by
  dsimp only
  rcases locate C p.rows k with hv | ⟨v, hv, he⟩
  · have hz : phys C 0 = 0 := by simp [phys]
    have hone : phys C (unitDen C) = 1 :=
      div_self (Nat.cast_ne_zero.mpr (Nat.mul_pos (by decide : 0 < grid) hh).ne')
    rw [hv]
    simp only [terminal, hz, hone]
    exact ⟨zero_marked, zero_marked, one_marked⟩
  · rw [he]
    have hl (t : ℕ) (ht : t ∈ [v.d, v.s, v.u]) : min grid t ∈ ticks p :=
      List.mem_map.mpr ⟨t, List.mem_append.mpr
        (.inr (List.mem_flatMap.mpr ⟨v, hv, ht⟩)), rfl⟩
    exact ⟨raw_marked hh hp (hl v.d (by simp)), raw_marked hh hp (hl v.s (by simp)),
      raw_marked hh hp (hl v.u (by simp))⟩

set_option maxRecDepth 8192 in
private theorem marked_path (hh : 0 < C.mult) (hp : p ∈ ps)
    (hv : ValidPath C p) {x : ℝ} (hx : x ∈ pathLevels (decodePath C p)) : Marked ps x := by
  have h0 : p.rows ≠ [] := List.length_pos_iff.mp (by rw [hv.length]; decide)
  have hinit : Marked ps (decodePath C p).a₀ ∧ Marked ps (decodePath C p).c₀ := by
    cases hrow : p.rows with
    | nil => exact (h0 hrow).elim
    | cons v vs =>
      simp only [decodePath, hrow, vertex, expand]
      exact ⟨raw_marked hh hp (by simp [ticks, hrow]), raw_marked hh hp (by simp [ticks, hrow])⟩
  simp only [pathLevels, Finset.mem_insert, Finset.mem_biUnion] at hx
  rcases hx with rfl | rfl | ⟨k, _, hk⟩
  · exact hinit.1
  · exact hinit.2
  have h₀ := marked_node hh hp k.val
  have h₁ := marked_node hh hp (k.val + 1)
  simp only [edgeLevels, Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h₀.1
  · exact h₁.1
  · exact h₀.2.1
  · exact h₁.2.1
  · exact h₀.2.2
  · exact h₁.2.2

/-- Every positive knot used in the interpolation is a row in the input
to the suffix scan. This concerns abscissas only. -/
def Covered (m : Scaling.Mixture 15 66) (rs : List Row) : Prop :=
  ∀ x ∈ (makeGrid m).knots, 0 < x → ∃ i ∈ rs, x = RealKnots.tick KnotData.grid i

set_option maxRecDepth 8192 in
theorem grid_covered {total : ℕ} (h : PathCheck.Mixture C total ps) (hh : 0 < C.mult)
    (hc : check ps rows = true) : Covered (fromLibrary h) rows := by
  intro x hx hx'
  have hm : ∃ t ∈ 0 :: grid :: ps.flatMap ticks, x = (t : ℝ) / grid := by
    rcases (mem_grid (m := fromLibrary h) (x := x)).mp hx with h0 | h1 | ⟨u, hu, he⟩
    · exact (hx'.ne' h0).elim
    · exact ⟨grid, by simp, by rw [h1]; norm_num [grid]⟩
    simp only [levels, Finset.mem_biUnion] at hu
    obtain ⟨i, _, hi⟩ := hu
    have hp := ps.get_mem (i.cast h.size.symm)
    rw [← he]
    exact marked_path hh hp (h.paths _ hp) hi
  obtain ⟨t, ht, ht'⟩ := hm
  have hn : t ≠ 0 := by
    intro h0
    rw [ht', h0, Nat.cast_zero, zero_div] at hx'
    exact (lt_irrefl _ hx')
  obtain ⟨i, hi, he⟩ := tick_covered hc ((List.mem_cons.mp ht).resolve_left hn)
    (Nat.pos_of_ne_zero hn)
  exact ⟨i, hi, by rw [RealKnots.tick, he]; exact ht'⟩

/-- The only data still required from external evaluation after
coverage consists of two lower bounds at zero and two lower bounds
at each supplied positive tick, in their original units. -/
structure LowerEntries (m : Scaling.Mixture 15 66) (D : ℝ) (rs : List Row)
    (a₀ cp₀ cm₀ : ℕ) : Prop where
  ownZero : (a₀ : ℝ) / D ≤ own m 0
  crossZero : ((cp₀ : ℝ) - cm₀) / D ≤ cross m 0
  positive : ∀ r ∈ rs, let x := RealKnots.tick KnotData.grid r
                       RealKnots.lowerA D r ≤ own m x ∧ RealKnots.lowerC D r ≤ cross m x

set_option maxRecDepth 8192 in
theorem samples {m : Scaling.Mixture 15 66} {D : ℝ} {a₀ cp₀ cm₀ : ℕ}
    (hc : Covered m rows) (hl : LowerEntries m D rows a₀ cp₀ cm₀) :
    RealKnots.Samples (makeGrid m) (own m) (cross m) KnotData.grid D rows a₀ cp₀ cm₀ := by
  refine ⟨hl.ownZero, hl.crossZero, ?_⟩
  intro x hx hx'
  obtain ⟨r, hr, rfl⟩ := hc _ hx hx'
  exact ⟨r, hr, rfl, hl.positive _ hr⟩

theorem covered5813 : Covered m5813 KnotData.rows5813 :=
  grid_covered mixture5813 (by decide +kernel) checked5813

def Entries5813 : Prop :=
  LowerEntries m5813 Corner.unit5813 KnotData.rows5813
    KnotData.zeroA5813 KnotData.zeroCp5813 KnotData.zeroCm5813

theorem samples5813 (hl : Entries5813) : Samples5813 :=
  samples covered5813 hl

theorem strict5813 (hl : Entries5813) :
    0.000038 < sInf (Scaling.cornerValues m5813.A m5813.C) :=
  margin5813 (samples5813 hl)

theorem transfer5813 {P₁ P₂ q₁ q₂ : ℝ} (hl : Entries5813)
    (hb : Scaling.Box 1 0.5813 P₁ P₂ q₁ q₂) :
    Scaling.Transfer m5813 0.000038 1 0.5813 P₁ P₂ q₁ q₂ :=
  Interpolation.transfer5813 (samples5813 hl) hb

theorem covered3821 : Covered m3821 KnotData.rows3821 :=
  grid_covered mixture3821 (by decide +kernel) checked3821

def Entries3821 : Prop :=
  LowerEntries m3821 Corner.unit3821 KnotData.rows3821
    KnotData.zeroA3821 KnotData.zeroCp3821 KnotData.zeroCm3821

theorem samples3821 (hl : Entries3821) : Samples3821 :=
  samples covered3821 hl

theorem strict3821 (hl : Entries3821) :
    0.000026 < sInf (Scaling.cornerValues m3821.A m3821.C) :=
  margin3821 (samples3821 hl)

theorem transfer3821 {P₁ P₂ q₁ q₂ : ℝ} (hl : Entries3821)
    (hb : Scaling.Box 10 0.3821 P₁ P₂ q₁ q₂) :
    Scaling.Transfer m3821 0.000026 10 0.3821 P₁ P₂ q₁ q₂ :=
  Interpolation.transfer3821 (samples3821 hl) hb

end

end TIN.GridCoverage
