import TIN.RampPath

/-!
# Transfer the directed ramp estimate to the two mixture profiles

The integer event list uses the merged weight of each path. The analytic
mixture uses those same paths with weights normalized by the full mass.
Both are evaluated at a common fine-grid tick, which may be zero.
-/

namespace TIN.RampData

open PathData PathCheck

private theorem sum_by_path {ps : List Path} {m : ℕ} (hs : ps.length = m)
    (f : Path → ℝ) :
    (ps.map f).sum = ∑ i : Fin m, f (ps.get (i.cast hs.symm)) := by
  subst m
  rw [← List.sum_ofFn]
  change _ = (List.ofFn (f ∘ ps.get)).sum
  rw [← List.map_ofFn, List.ofFn_get]

private theorem total_flatMap (ps : List Path) (f : Path → List Event) (z : ℕ) :
    total (ps.flatMap f) z = (ps.map fun p => total (f p) z).sum := by
  induction ps with
  | nil => simp [total]
  | cons p ps ih =>
    unfold total at ih ⊢
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

private theorem sum_profile {C : Corner} {ps : List Path} {n : ℕ}
    (hm : PathCheck.Mixture C n ps) (own : Bool) (z : ℕ) :
    (if own then Interpolation.own (Mixture.fromLibrary hm) (phys C z)
      else Interpolation.cross (Mixture.fromLibrary hm) (phys C z)) =
      ∑ i : Fin 15, let p := ps.get (i.cast hm.size.symm)
                    coefficient n p * profile C own p z := by
  cases own <;> rfl

private theorem combine {C : Corner} {ps : List Path} {n : ℕ}
    (hm : PathCheck.Mixture C n ps) (hn : 0 < n)
    (own : Bool) (z : ℕ)
    (hp : ∀ p ∈ ps, total (events C false own p.weights.sum p) z ≤
      (p.weights.sum : ℝ) * scale * unitDen C * profile C own p z) :
    total (library C own ps) z ≤ (n : ℝ) * scale * unitDen C *
      (if own then Interpolation.own (Mixture.fromLibrary hm) (phys C z)
       else Interpolation.cross (Mixture.fromLibrary hm) (phys C z)) := by
  rw [sum_profile hm own z, library, total_flatMap, sum_by_path hm.size, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  refine (hp _ (ps.get_mem (i.cast hm.size.symm))).trans_eq ?_
  dsimp only [coefficient]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp

/-- The aggregate integer ramps form a lower bound on the corresponding
real mixture tail, including its right limit at zero. -/
theorem library_bound {C : Corner} {ps : List Path} {n : ℕ}
    (hm : PathCheck.Mixture C n ps) (hh : 0 < unitDen C) (hn : 0 < n)
    (own : Bool) (z : ℕ) :
    total (library C own ps) z ≤ (n : ℝ) * scale * unitDen C *
      (if own then Interpolation.own (Mixture.fromLibrary hm) (phys C z)
       else Interpolation.cross (Mixture.fromLibrary hm) (phys C z)) := by
  apply combine hm hn own z
  intro p hp
  exact path_bound C hh false own p.weights.sum p (hm.paths p hp) z

end TIN.RampData
