import TIN.Regions
import TIN.Chord
import TIN.Coordinates
import TIN.Balanced
import TIN.Unbalanced
import TIN.Exclusion
import TIN.Support

/-!
# Theorem 1, from local tests to both projections

The witness and obstruction results below are unconditional statements about
scalar certificates and feasible two-mode power allocations. The final result
is a transfer theorem. Its three local implications are arguments, never axioms.
No mutual information or operational definition of capacity is built into C.
-/

namespace TIN.Projection

open Regions TimeDivision Coordinates

variable {u v q t P Q : ℝ}

/-- For every point in the disk every channel satisfies (8). Outside the disk
there is a channel where even the two orthogonal modes give a strict gain. -/
theorem disk_dichotomy (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (Disk u v → Every Chord.previous u v) ∧
    (¬ Disk u v → SomeChannel Support.Improvable u v) := by
  constructor
  · exact fun hd _ _ _ _ hc => (Chord.all_previous_iff_disk hu hv).mpr hd _ _ _ _ hc
  · intro hd
    obtain ⟨q,t,P,Q,hc,hg⟩ := (exists_strict_td_gain_iff hu hv).mpr (not_le.mp hd)
    exact ⟨q,t,P,Q,hc,Support.of_td hc.hP₁ hc.hP₂ hg⟩

private theorem small_second (hu : 0 < u) (hv : 0 < v) (h : v < 1) :
    SomeChannel Test u v := by
  obtain ⟨B,hB,r,hr⟩ := Unbalanced.exists_normalized hu hv h
  have hB' : 1 < 1 + 1 / B :=
    lt_add_of_pos_right 1 (one_div_pos.mpr (zero_lt_one.trans hB))
  exact realize hu hv hB hB' (r := r) (s := 1) hr

/-- Both constructions in Section III, with physical powers and squared gains. -/
theorem test_witness (hu : 0 < u) (hv : 0 < v)
    (h : min u v < 1 ∨ max u v < Real.sqrt (Real.exp 1)) :
    SomeChannel Test u v := by
  rcases h with h|h
  · rcases min_lt_iff.mp h with h|h
    · obtain ⟨q,t,P,Q,hc,hw⟩ := small_second hv hu h
      exact ⟨t,q,Q,P,swap hc,hw.swap⟩
    · exact small_second hu hv h
  · have hs : (max u v)^2 < Real.exp 1 :=
      (Real.lt_sqrt (hu.le.trans (le_max_left _ _))).mp h
    obtain ⟨B,hB,hr⟩ := Balanced.exists_normalized hu hv
      ((pow_le_pow_left₀ hu.le (le_max_left _ _) 2).trans_lt hs)
      ((pow_le_pow_left₀ hv.le (le_max_right _ _) 2).trans_lt hs)
    exact realize hu hv hB hB (r := 1) (s := 1) hr

/-- Outside the second region *every* compatible channel admits a strictly
better two-mode power allocation. Includes the two axes and equality cases. -/
theorem excluded_improvement (hu : 0 ≤ u) (hv : 0 ≤ v) (hn : ¬ Possible u v) :
    Every Support.Improvable u v := by
  intro q t P Q hc
  by_cases hz : u = 0 ∨ v = 0
  · exact Support.of_td hc.hP₁ hc.hP₂ (lt_of_not_ge fun h =>
      hn (.inl ((axis_tdsafe hc hz).mp h)))
  push Not at hz
  obtain ⟨hl,hh⟩ := (excluded_pos (hu.lt_of_ne (Ne.symm hz.1))
    (hv.lt_of_ne (Ne.symm hz.2))).mp hn
  obtain ⟨hq,ht,h⟩ := Exclusion.ordered_gain_bounds hc.hq₁ hc.hq₂ hc.red₁ hc.red₂ hl hh
  rcases h with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact Support.axis_violation_improves hq ht hc.hP₁ hc.hP₂
      (Exclusion.axis_support_violation hq ht hc.hP₁ hc.hP₂ rfl rfl ha hb)
  · exact (Support.axis_violation_improves ht hq hc.hP₂ hc.hP₁
      (Exclusion.axis_support_violation ht hq hc.hP₂ hc.hP₁ rfl rfl ha hb)).swap

/-- Local obligations for any proposed operating criterion, on the given fibre.
For actual TIN optimality the first two require entropy converses and coding
arguments. The last requires achievability of the two-mode rates. -/
structure Bridges (C : Property) (u v : ℝ) : Prop where
  previous : ∀ ⦃q t P Q⦄, Compatible u v q t P Q → Chord.previous q t P Q → C q t P Q
  normalized : ∀ ⦃q t P Q⦄, Compatible u v q t P Q → Test q t P Q → C q t P Q
  obstruction : ∀ ⦃q t P Q⦄, Compatible u v q t P Q → C q t P Q → ¬ Support.Improvable q t P Q

/-- Quantifier transfer for the two projections in Theorem 1. -/
theorem classification {C : Property} (hu : 0 ≤ u) (hv : 0 ≤ v) (b : Bridges C u v) :
    (Every C u v ↔ Disk u v) ∧ (SomeChannel C u v ↔ Possible u v) := by
  obtain ⟨hall,hbad⟩ := disk_dichotomy hu hv
  constructor
  · constructor
    · intro h
      by_contra hn
      obtain ⟨_,_,_,_,hc,hg⟩ := hbad hn
      exact b.obstruction hc (h hc) hg
    · exact fun hd _ _ _ _ hc => b.previous hc (hall hd hc)
  · constructor
    · rintro ⟨q,t,P,Q,hc,hy⟩
      exact of_not_not (fun hn => b.obstruction hc hy (excluded_improvement hu hv hn hc))
    · rintro (hd|⟨hu',hv',h⟩)
      · obtain ⟨q,t,P,Q,hc⟩ := inhabited_fibre hu hv
        exact ⟨q,t,P,Q,hc,b.previous hc (hall hd hc)⟩
      · obtain ⟨q,t,P,Q,hc,hw⟩ := test_witness hu' hv' h
        exact ⟨q,t,P,Q,hc,b.normalized hc hw⟩

/-- Under precisely the same local obligations, a point supports both outcomes
exactly in the intermediate region. -/
theorem mixed_iff {C : Property} (hu : 0 ≤ u) (hv : 0 ≤ v) (b : Bridges C u v) :
    (SomeChannel C u v ∧ SomeChannel (fun q t P Q => ¬ C q t P Q) u v) ↔
      Possible u v ∧ ¬ Disk u v := by
  obtain ⟨ha,he⟩ := classification hu hv b
  rw [he, ← ha]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨_,_,_,_,hc,hn⟩ h
    exact hn (h hc)
  · intro hn
    unfold Every at hn
    push Not at hn
    exact hn

end TIN.Projection
