import TIN.RampLibrary
import TIN.GridCoverage

/-!
# From ramp comparisons to the normalized lower entries

The same positive normalization applies to the own tail and the signed
cross tail. The row at zero uses the same estimate as the positive knots.
-/

namespace TIN.RampData

open PathData PathCheck Suffix

private theorem normalize_entry {x t v s u n d : ℝ}
    (hs : 0 < s) (hu : 0 < u) (hn : 0 < n) (hd : 0 < d)
    (hx : x * s * u ≤ t * d) (ht : t ≤ n * s * u * v) :
    x / (n * d) ≤ v := by
  apply (div_le_iff₀ (mul_pos hn hd)).2
  apply (mul_le_mul_iff_right₀ (mul_pos hs hu)).mp
  linarith only [hx, mul_le_mul_of_nonneg_right ht hd.le]

theorem lower_entries {C : Corner} {ps : List Path} {n : ℕ}
    (hm : PathCheck.Mixture C n ps) (hh : 0 < C.mult) (hn : 0 < n)
    (rows : List Row) (a₀ cp₀ cm₀ : ℕ)
    (hl : ∀ (own : Bool), ∀ i ∈ ((0, a₀, cp₀, cm₀, 0) :: rows),
      (if own then (a i : ℝ) else (cp i : ℝ) - cm i) * scale * unitDen C ≤
        total (library C own ps) (z i * C.mult) * 10^40) :
    GridCoverage.LowerEntries (Mixture.fromLibrary hm) ((n : ℝ) * 10^40) rows a₀ cp₀ cm₀ := by
  have hu : 0 < unitDen C := Nat.mul_pos (by decide : 0 < grid) hh
  have entry (own : Bool) (i : Row) (hi : i ∈ ((0, a₀, cp₀, cm₀, 0) :: rows)) :
      (if own then (a i : ℝ) else (cp i : ℝ) - cm i) / ((n : ℝ) * 10^40) ≤
        (if own then Interpolation.own (Mixture.fromLibrary hm) (RealKnots.tick KnotData.grid i)
         else Interpolation.cross (Mixture.fromLibrary hm) (RealKnots.tick KnotData.grid i)) := by
    have ht := library_bound hm hu hn own (z i * C.mult)
    have hcoord : phys C (z i * C.mult) = RealKnots.tick KnotData.grid i := by
      rw [phys, unitDen, Nat.cast_mul, Nat.cast_mul,
        mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hh.ne')]
      rfl
    rw [hcoord] at ht
    exact normalize_entry (Nat.cast_pos.mpr (by decide : 0 < scale)) (Nat.cast_pos.mpr hu)
      (Nat.cast_pos.mpr hn) (by norm_num) (hl own i hi) ht
  constructor
  · simpa [RealKnots.tick, z, a] using entry true _ List.mem_cons_self
  · simpa [RealKnots.tick, z, cp, cm] using entry false _ List.mem_cons_self
  · intro i hi
    exact ⟨entry true i (List.mem_cons_of_mem _ hi), entry false i (List.mem_cons_of_mem _ hi)⟩

end TIN.RampData
