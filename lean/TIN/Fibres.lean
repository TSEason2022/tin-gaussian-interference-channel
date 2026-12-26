import TIN.Weighted

/-!
# The two projections are invariant under strengthening the weighted test

Fix one family of rate and entropy models on a compatible fibre. Here W uses
the full-power blocks of that same model. No diagonal-membership assumption
is needed for either projection. The converse inputs remain explicit.
-/

namespace TIN.Fibres

open TimeDivision Regions Model

variable {cap : Bound} {u v : ℝ}

abbrev Data (cap : Bound) (u v : ℝ) :=
  ∀ ⦃q t P Q : ℝ⦄ (hc : Compatible u v q t P Q), Inputs (channel hc) (cap q t P Q)

def Passes (d : Data cap u v) : Property :=
  fun q t P Q => ∃ hc : Compatible u v q t P Q, Weighted.W (channel hc) (d hc).full

set_option maxHeartbeats 8000000 in
theorem sound (d : Data cap u v) {q t P Q : ℝ} (hw : Passes d q t P Q) :
    Optimal cap q t P Q := by
  obtain ⟨h,hw⟩ := hw
  exact Weighted.capacity_of_W (d h) hw

/-- Any intermediate criterion, from W itself through exact optimality,
has the same two projections in this model. -/
theorem intermediate (d : Data cap u v) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (C : Property)
    (lower : ∀ ⦃q t P Q⦄, Compatible u v q t P Q → Passes d q t P Q → C q t P Q)
    (upper : ∀ ⦃q t P Q⦄, Compatible u v q t P Q → C q t P Q → Optimal cap q t P Q) :
    (Every C u v ↔ Disk u v) ∧ (SomeChannel C u v ↔ Possible u v) := by
  apply Projection.classification hu hv
  constructor
  · intro q t P Q h hp
    obtain ⟨a,b,c,e,hh⟩ := Chord.previous_uniform (c := channel h) h.hP₁ h.hP₂ hp
    exact lower h ⟨h,a,b,c,e,fun n f hn hf => (hh n f ((d h).facts n f hn hf)).1⟩
  · intro q t P Q h ht
    exact lower h ⟨h, Weighted.W_of_test (c := channel h) h.hP₁ h.hP₂ (d h).facts ht⟩
  · intro q t P Q h hc hi
    exact ((d h).strict_of_improvement hi).ne' (upper h hc)

/-- Equality of the universal and existential projections, including the axes. -/
theorem same_projections (d : Data cap u v) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (Every (Passes d) u v ↔ Every (Optimal cap) u v) ∧
    (SomeChannel (Passes d) u v ↔ SomeChannel (Optimal cap) u v) := by
  obtain ⟨ha,he⟩ := intermediate d hu hv (Passes d)
    (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ h => sound d h)
  obtain ⟨ka,ke⟩ := reduced_pair (cap := cap) hu hv (fun _ _ _ _ h => ⟨d h⟩)
  exact ⟨ha.trans ka.symm,he.trans ke.symm⟩

end TIN.Fibres
