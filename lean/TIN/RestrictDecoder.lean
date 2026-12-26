import TIN.PhysicalCode

/-!
# Restricting a physical decoder to retained messages

Relabel retained decisions by a left inverse of the message embedding.
Decisions outside its range can be reassigned to any retained message.
For every retained pair the new success event contains the original one.
-/

namespace TIN.RestrictDecoder

open MeasureTheory ProbabilityTheory Encoding PhysicalCode

/-- Restrict both message lists independently. The receiver uses the original
measurable decision followed by a relabeling of its finite outputs. -/
theorem exists_decoder {n M N m k : ℕ} {x : Fin M → Space n} {y : Fin N → Space n}
    {d : Decoder M N} {g : ℝ} (hd : Decodes d x y g) (hm : 0 < m)
    (u : Fin m ↪ Fin M) (v : Fin k ↪ Fin N) :
    ∃ d' : Decoder m k, Decodes d' (fun i => x (u i)) (fun j => y (v j)) g ∧
      ∀ i j, d.prob (u i) (v j) (u i) ≤ d'.prob i j i := by
  obtain ⟨f, hf, hd⟩ := hd
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨r, hr⟩ := u.injective.hasLeftInverse
  have hrf := (measurable_of_countable r).comp hf
  let D : Decoder m k := {
    prob := fun i j a => ((stdGaussian (Space n)).map
      (fun z => r (f (x (u i) + (g • y (v j) + z))))).real {a}
    nonneg := fun _ _ _ => measureReal_nonneg
    total := by intros; simp }
  refine ⟨D, ⟨r ∘ f, hrf, fun _ _ _ => rfl⟩, ?_⟩
  intro i j
  let zmap := fun z => x (u i) + (g • y (v j) + z)
  have hz : Measurable zmap := by unfold zmap; fun_prop
  rw [hd]
  change ((stdGaussian (Space n)).map (f ∘ zmap)).real {u i} ≤
    ((stdGaussian (Space n)).map ((r ∘ f) ∘ zmap)).real {i}
  rw [map_measureReal_apply (hf.comp hz) (measurableSet_singleton _),
    map_measureReal_apply (hrf.comp hz) (measurableSet_singleton _)]
  refine measureReal_mono fun z h => ?_
  exact (congrArg r (show f (zmap z) = u i from h)).trans (hr i)

end TIN.RestrictDecoder

