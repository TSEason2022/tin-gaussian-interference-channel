import TIN.RampPath
import TIN.PurePairs

/-!
# Upper certificates for each ordered pair of individual paths

Both signs of the rounded ramps are accumulated as natural numbers at the
common fine-grid argument. The comparisons clear the two denominators before
subtracting. In particular, no signed total is truncated at zero.
-/

namespace TIN.RampPure
open TIN.PathData TIN.PathCheck TIN.RampData TIN.PurePairs

def mass (f : Event → ℕ) (es : List Event) (z : ℕ) : ℕ :=
  (es.map (fun e => f e * (e.t - z))).sum

def upper (C : Corner) (own : Bool) (p : Path) (x : ℕ) (n : ℤ) : Bool :=
  let es := events C true own 1 p
  let z := x * C.mult
  let den := scale * unitDen C
  decide (10^40 * mass Event.pos es z + (-n).toNat * den ≤
    10^40 * mass Event.neg es z + n.toNat * den)

def row (C : Corner) (paths : Fin 15 → Path) (r : Row) : Bool :=
  decide (0 < r.z) &&
  upper C true (paths (if r.reverse then r.j else r.i)) r.z r.own &&
  upper C false (paths (if r.reverse then r.i else r.j)) r.z r.cross

def pick {C : Corner} {w : ℕ} {ps : List Path} (hm : PathCheck.Mixture C w ps)
    (i : Fin 15) : Path := ps.get (i.cast hm.size.symm)

/-- One extra unit of 10⁻⁴⁰ permits upward rounding of each segment even
when the final exact sample lies on the coarser certificate grid. -/
def adjusted (r : Row) : Row :=
  {r with own := r.own + 1, cross := r.cross + 1}


private theorem total_eq (es : List Event) (z : ℕ) :
    total es z = (mass Event.pos es z : ℝ) - (mass Event.neg es z : ℝ) := by
  induction es with
  | nil => simp [mass, total]
  | cons e es ih =>
    unfold total mass at ih ⊢
    rw [List.map_cons, List.sum_cons, ih]
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul, value]
    ring

private theorem real_upper {es : List Event} {z den : ℕ} {n : ℤ}
    (h : 10^40 * mass Event.pos es z + (-n).toNat * den ≤
       10^40 * mass Event.neg es z + n.toNat * den) :
    total es z * 10^40 ≤ (n : ℝ) * den := by
  have hn : (n.toNat : ℝ) - ((-n).toNat : ℝ) = (n : ℝ) := by
    exact_mod_cast Int.toNat_sub_toNat_neg n
  have h' : (10:ℝ)^40 * mass Event.pos es z + ((-n).toNat : ℝ) * den ≤
      (10:ℝ)^40 * mass Event.neg es z + (n.toNat : ℝ) * den := by exact_mod_cast h
  rw [total_eq, ← hn]
  linarith only [h']

variable {C : Corner} {w : ℕ} {ps : List Path}

private theorem fine_tick (hh : 0 < unitDen C) (r : Row) :
    phys C (r.z * C.mult) = tick r := by
  have hm : C.mult ≠ 0 := by
    intro hm
    simp [unitDen, hm] at hh
  rw [phys, unitDen, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hm)]
  unfold tick grid
  norm_num

private theorem reading (hh : 0 < unitDen C) (own : Bool) (p : Path) (hp : ValidPath C p)
    (r : Row) (hz : 0 < r.z) (n : ℤ) (h : upper C own p r.z n = true) :
    (if own then (Mixture.decodePath C p).A (tick r) else (Mixture.decodePath C p).C (tick r))
      ≤ (n : ℝ) / 10^40 := by
  have ht : 0 < tick r := div_pos (Nat.cast_pos.mpr hz) (by norm_num)
  have hna : ∀ i, Interpolation.NoAtoms ((Mixture.decodePath C p).edge i) :=
    fun i => Mixture.edge_noAtoms hh (hp.edges i.val i.isLt)
  have ha := Interpolation.path_agrees (Mixture.decodePath C p) hna ht
  have hb := path_bound C hh true own 1 p hp (r.z * C.mult)
  simp only [profile, ite_true, Nat.cast_one, one_mul, fine_tick hh r, ha.1, ha.2] at hb
  unfold upper at h
  have hu := real_upper (of_decide_eq_true h)
  rw [Nat.cast_mul] at hu
  have hd : 0 < (scale : ℝ) * unitDen C :=
    mul_pos (Nat.cast_pos.mpr (by decide +kernel)) (Nat.cast_pos.mpr hh)
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 10^40)).mpr
  apply (mul_le_mul_iff_right₀ hd).mp
  rw [← mul_assoc, mul_comm _ (n : ℝ)]
  exact (mul_le_mul_of_nonneg_right hb (by positivity)).trans hu

/-- Lift the natural-number row test to the unrounded A and C functions
of the actual decoded library. -/
theorem bounds {rows : List Row} (hm : PathCheck.Mixture C w ps)
    (hh : 0 < unitDen C) (h : rows.all (row C (pick hm)) = true) :
    UpperBounds rows (fun i => ((Mixture.fromLibrary hm).path i).A)
      (fun i => ((Mixture.fromLibrary hm).path i).C) := by
  intro r hr
  have hv := List.all_eq_true.mp h r hr
  simp only [row, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨hz,ha⟩,hb⟩ := hv
  have hp (i : Fin 15) : ValidPath C (pick hm i) :=
    hm.paths _ (ps.get_mem (i.cast hm.size.symm))
  exact ⟨reading hh true _ (hp _) r hz r.own ha, reading hh false _ (hp _) r hz r.cross hb⟩

/-- The direction selects the path independently for each column. Identical
samples are checked only once, including their proposed signed bound. -/
def sample (own : Bool) (r : Row) : Fin 15 × ℕ × ℤ :=
  if own then (if r.reverse then r.j else r.i, r.z, r.own)
  else (if r.reverse then r.i else r.j, r.z, r.cross)

def column (C : Corner) (paths : Fin 15 → Path) (own : Bool) (rows : List Row) : Bool :=
  ((rows.map (sample own)).eraseDups).all fun k =>
    decide (0 < k.2.1) && upper C own (paths k.1) k.2.1 k.2.2

theorem rows_of_columns {C : Corner} {paths : Fin 15 → Path} {rows : List Row}
    (ha : column C paths true rows = true) (hb : column C paths false rows = true) :
    rows.all (row C paths) = true := by
  apply List.all_eq_true.mpr
  intro r hr
  have h (own : Bool) (ht : column C paths own rows = true) :=
    List.all_eq_true.mp ht (sample own r) (List.mem_eraseDups.mpr
      (List.mem_map.mpr ⟨r,hr,rfl⟩))
  have h1 := h true ha
  have h2 := h false hb
  rw [Bool.and_eq_true] at h1 h2
  rw [row, Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨⟨h1.1, h1.2⟩, h2.2⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem cover5813 : Covers 151 (rows5813.map adjusted) := by
  apply sound
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 40000000 in
theorem checked5813 : (rows5813.map adjusted).all (row corner5813 (pick mixture5813)) = true := by
  apply rows_of_columns
  · decide +kernel
  · decide +kernel

theorem fails5813 : Fails 151 (fun i => (Mixture.m5813.path i).A)
    (fun i => (Mixture.m5813.path i).C) :=
  cover5813.fails (bounds mixture5813 (by decide +kernel) checked5813)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem cover3821 : Covers 167 (rows3821.map adjusted) := by
  apply sound
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 40000000 in
theorem checked3821 : (rows3821.map adjusted).all (row corner3821 (pick mixture3821)) = true := by
  apply rows_of_columns
  · decide +kernel
  · decide +kernel

theorem fails3821 : Fails 167 (fun i => (Mixture.m3821.path i).A)
    (fun i => (Mixture.m3821.path i).C) :=
  cover3821.fails (bounds mixture3821 (by decide +kernel) checked3821)

end TIN.RampPure

