import TIN.RampData
import TIN.Suffix

/-!
# Kernel evaluation of a sum of signed ramps

The state stores positive and negative intercepts and slopes separately.
Processing the larger abscissa first avoids an evaluation of every ramp at
every knot. The scan checks the order of every threshold it visits. A
successful scan proves the lower bound for each row, including zero.
-/

namespace TIN.RampData
open PathData PathCheck Suffix

structure State where
  p : ℕ
  n : ℕ
  s : ℕ
  t : ℕ

def empty : State := ⟨0,0,0,0⟩

def add (q : State) (e : Event) : State :=
  ⟨q.p + e.t * e.pos, q.n + e.t * e.neg, q.s + e.pos, q.t + e.neg⟩

def affine (q : State) (x : ℕ) : ℝ :=
  ((q.p : ℝ) + x * q.t) - (q.n + (x : ℝ) * q.s)

def pos (own : Bool) (i : Row) := if own then a i else cp i
def neg (own : Bool) (i : Row) := if own then 0 else cm i

def test (C : Corner) (own : Bool) (q : State) (i : Row) : Bool :=
  let x := z i * C.mult
  decide (pos own i * scale * unitDen C + (q.n + x * q.s) * 10^40 ≤
    neg own i * scale * unitDen C + (q.p + x * q.t) * 10^40)

def target (C : Corner) (own : Bool) (es : List Event) (i : Row) : Prop :=
  (if own then (a i : ℝ) else (cp i : ℝ) - cm i) * scale * unitDen C ≤
    total es (z i * C.mult) * 10^40

def walkRows (C : Corner) (own : Bool) : ℕ → ℕ → State → List Event → List Row → Bool
  | _, _, _, _, [] => true
  | 0, _, _, _, _ :: _ => false
  | f+1, u, q, [], i :: is =>
      let x := z i * C.mult
      decide (x ≤ u) && test C own q i && walkRows C own f x q [] is
  | f+1, u, q, e :: es, i :: is =>
      let x := z i * C.mult
      if x < e.t then walkRows C own f (min u e.t) (add q e) es (i :: is)
      else decide (x ≤ u) && test C own q i && walkRows C own f x q (e :: es) is

private theorem affine_add (q : State) (e : Event) (x : ℕ) (hx : x ≤ e.t) :
    affine (add q e) x = affine q x + value e x := by
  simp only [affine, add, value, Nat.cast_sub hx, Nat.cast_add, Nat.cast_mul]
  ring

private theorem at_knot {C : Corner} {own : Bool} {q : State} {i : Row}
    {es : List Event} (ht : test C own q i = true)
    (ha : total es (z i * C.mult) = affine q (z i * C.mult)) : target C own es i := by
  simp only [test, decide_eq_true_eq] at ht
  have he : (pos own i : ℝ) * scale * unitDen C +
          (q.n + ((z i * C.mult : ℕ) : ℝ) * q.s) * 10^40 ≤
        (neg own i : ℝ) * scale * unitDen C +
          (q.p + ((z i * C.mult : ℕ) : ℝ) * q.t) * 10^40 := by exact_mod_cast ht
  rw [target, ha, affine]
  have hz : (if own then (a i : ℝ) else (cp i : ℝ) - cm i) =
      (pos own i : ℝ) - (neg own i : ℝ) := by cases own <;> simp [pos,neg]
  rw [hz, sub_mul, sub_mul, sub_mul]
  linarith only [he]

private theorem inactive (es : List Event) (x : ℕ) (h : ∀ e ∈ es, e.t ≤ x) :
    total es x = 0 := by
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
  simp [value, Nat.sub_eq_zero_of_le (h e he)]

private theorem walkRows_sound (C : Corner) (own : Bool) (all : List Event)
    (f u : ℕ) (q : State) (es : List Event) (rs : List Row)
    (hs : es.Pairwise (fun e f => f.t ≤ e.t))
    (hi : ∀ x ≤ u, total all x = affine q x + total es x)
    (hw : walkRows C own f u q es rs = true) : ∀ i ∈ rs, target C own all i := by
  induction f generalizing u q es rs with
  | zero =>
    cases rs with
    | nil => simp
    | cons i is => simp [walkRows] at hw
  | succ f ih =>
    cases rs with
    | nil => simp
    | cons i is =>
      have emit (hx : z i * C.mult ≤ u) (ht : test C own q i = true)
          (hm : ∀ e ∈ es, e.t ≤ z i * C.mult)
          (hw' : walkRows C own f (z i * C.mult) q es is = true) :
          ∀ j ∈ i :: is, target C own all j := by
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact at_knot ht (by rw [hi _ hx, inactive _ _ hm, add_zero])
        · exact ih _ q es is hs (fun x h => hi x (h.trans hx)) hw' j hj
      cases es with
      | nil =>
        simp only [walkRows, Bool.and_eq_true, decide_eq_true_eq] at hw
        exact emit hw.1.1 hw.1.2 (by simp) hw.2
      | cons e es =>
        rw [walkRows] at hw
        split at hw
        next hx =>
          apply ih _ _ _ _ (List.pairwise_cons.mp hs).2 _ hw
          intro x h
          rw [hi x (le_min_iff.mp h).1, affine_add _ _ _ (le_min_iff.mp h).2,
            add_assoc]
          simp [total]
        next hx =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
          refine emit hw.1.1 hw.1.2 ?_ hw.2
          intro e' he
          rcases List.mem_cons.mp he with rfl | he
          · exact le_of_not_gt hx
          · exact ((List.pairwise_cons.mp hs).1 _ he).trans (le_of_not_gt hx)

theorem from_sweep (C : Corner) (own : Bool) (es : List Event) (rs : List Row)
    (hs : es.Pairwise (fun e f => f.t ≤ e.t))
    (hw : walkRows C own 8000 (unitDen C) empty es rs.reverse = true) :
    ∀ i ∈ rs, target C own es i := by
  intro i hi
  apply walkRows_sound C own es 8000 (unitDen C) empty es rs.reverse hs _ hw i
    (List.mem_reverse.mpr hi)
  simp [affine, empty]

end TIN.RampData
