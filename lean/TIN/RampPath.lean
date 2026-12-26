import TIN.RampSegment

/-!
# Directed integer bounds for individual path profiles

The initial terms are exact integer ramps. Each of the 66 edges contributes
one segment to the own tail and two oppositely signed segments to the cross
tail. The same direction of rounding is retained when the terms are added.
All comparisons include the right-limit interpretation at tick zero.
-/

namespace TIN.RampData
open PathData PathCheck

theorem total_append (xs ys : List Event) (z : ℕ) :
    total (xs ++ ys) z = total xs z + total ys z := by
  simp [total]

private theorem total_fin {n : ℕ} (f : Fin n → List Event) (z : ℕ) :
    total ((List.finRange n).flatMap f) z = ∑ i, total (f i) z := by
  rw [← List.sum_ofFn, List.ofFn_eq_map]
  generalize List.finRange n = is
  induction is with
  | nil => simp [total]
  | cons i is ih => rw [List.flatMap_cons, total_append, ih, List.map_cons, List.sum_cons]

private def directed (upper : Bool) (v w : ℝ) : Prop :=
  if upper then v ≤ w else w ≤ v

private theorem dir_add {upper : Bool} {v w x y : ℝ}
    (h : directed upper v w) (h' : directed upper x y) :
    directed upper (v + x) (w + y) := by
  cases upper <;> exact add_le_add h h'

private theorem dir_sum {upper : Bool} {n : ℕ} {v w : Fin n → ℝ}
    (h : ∀ i, directed upper (v i) (w i)) :
    directed upper (∑ i, v i) (∑ i, w i) := by
  cases upper <;> exact Finset.sum_le_sum fun i _ => h i

private theorem ramp_scaled (C : Corner) (hh : 0 < unitDen C) (b t z : ℕ) :
    (b : ℝ) * scale * unitDen C * max (phys C t - phys C z) 0 =
      (b : ℝ) * scale * ((t - z : ℕ) : ℝ) := by
  rw [ramp_phys C hh, phys, mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hh.ne')]

private def startEvents (C : Corner) (own : Bool) (b : ℕ) (v : Node) : List Event :=
  if own then [ramp v.a (b * scale) false, ramp (unitDen C) (b * scale) true]
  else [ramp v.c (b * scale) false]

private noncomputable def startTerm (C : Corner) (own : Bool) (v : Node) (z : ℕ) : ℝ :=
  if own then max (phys C v.a - phys C z) 0 - max (1 - phys C z) 0
  else max (phys C v.c - phys C z) 0

private theorem start_exact (C : Corner) (hh : 0 < unitDen C) (own : Bool)
    (b : ℕ) (v : Node) (z : ℕ) :
    (b : ℝ) * scale * unitDen C * startTerm C own v z = total (startEvents C own b v) z := by
  have h1 : phys C (unitDen C) = 1 := div_self (Nat.cast_ne_zero.mpr hh.ne')
  have h := ramp_scaled C hh b (unitDen C) z
  rw [h1] at h
  cases own
  · simpa [startTerm, startEvents, value, ramp, total] using ramp_scaled C hh b v.c z
  · simp only [startTerm, ↓reduceIte, mul_sub, ramp_scaled C hh, h]
    simp [startEvents, value, ramp, total, sub_eq_add_neg, neg_mul]

private noncomputable def contribution (own : Bool) (e : Scaling.Edge) (x : ℝ) : ℝ :=
  if own then Interpolation.bar e.da e.d₀ e.d₁ x
  else Interpolation.bar e.W e.s₀ e.s₁ x - Interpolation.bar e.K e.u₀ e.u₁ x

private theorem bar_neg (v a c x : ℝ) :
    Interpolation.bar (-v) a c x = -Interpolation.bar v a c x := by
  rw [Interpolation.bar, Interpolation.bar, neg_div, neg_mul]

private theorem edge_bound (C : Corner) (hh : 0 < unitDen C) (upper own : Bool)
    (b : ℕ) (v w : Node) (k z : ℕ) (hv : ValidEdge C k v w) :
    directed upper ((b : ℝ) * scale * unitDen C *
      contribution own (Mixture.decodeEdge C k v w) (phys C z))
      (total (edge C upper own b v w) z) := by
  have ha : v.a < w.a := lt_of_not_ge (fun h => hv.strict.not_ge (phys_mono C h))
  have hd : 0 < edgeDen v w := Nat.mul_pos (Nat.sub_pos_of_lt ha) (by decide)
  cases own
  · have hp := segment_bound C hh upper false b (wNum C v w) (edgeDen v w) v.s w.s z hd
    have hn := segment_bound C hh upper true b (kNum C v w) (edgeDen v w) v.u w.u z hd
    have hW := (Mixture.edge_weights hv).1
    have hK := (Mixture.edge_weights hv).2
    simp only [edge, contribution, Bool.false_eq_true, ↓reduceIte, total_append, hW, hK,
      sub_eq_add_neg, ← bar_neg, mul_add]
    exact dir_add hp hn
  · have hda : (Mixture.decodeEdge C k v w).da = phys C (w.a - v.a) := by
      simp only [Mixture.decodeEdge, phys, Nat.cast_sub ha.le, sub_div]
    have h := segment_bound C hh upper false b (w.a - v.a) 1 v.d w.d z (by decide)
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_one, div_one] at h
    simp only [edge, contribution, ↓reduceIte, hda]
    exact h

private theorem profile_split (C : Corner) (own : Bool) (p : Path) (z : ℕ) :
    profile C own p z =
      startTerm C own (vertex C p.rows 0) z +
      ∑ i, contribution own ((Mixture.decodePath C p).edge i) (phys C z) := by
  cases own <;> rfl

/-- A pathwise bound with arbitrary nonnegative integer weight. Set
upper to true for an upper bound and false for a lower bound. -/
theorem path_bound (C : Corner) (hh : 0 < unitDen C) (upper own : Bool) (b : ℕ)
    (p : Path) (hp : ValidPath C p) (z : ℕ) :
    let v := (b : ℝ) * scale * unitDen C * profile C own p z
    let w := total (events C upper own b p) z
    if upper then v ≤ w else w ≤ v := by
  change directed upper ((b : ℝ) * scale * unitDen C * profile C own p z)
    (total (events C upper own b p) z)
  rw [profile_split, mul_add, start_exact C hh, Finset.mul_sum, events]
  rw [total_append, total_fin]
  apply dir_add
  · cases upper <;> exact le_rfl
  · apply dir_sum
    intro i
    exact edge_bound C hh upper own b _ _ i.val z (hp.edges i.val i.isLt)

end TIN.RampData
