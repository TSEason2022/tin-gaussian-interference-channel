import TIN.BlockBooks
import TIN.BlockFlatten
import TIN.BlockLLN

/-!
# Average power of independently concatenated codewords

Unpacking an entire book gives M L independent draws from the original
block law. Thus a single weak-law threshold for L suffices for every
positive book size M. The block energies need only be integrable.
-/

namespace TIN.BlockBudget

noncomputable section

open Filter MeasureTheory PhysicalCode BlockFlatten
open CodeBooks (Books)

variable {n L M : ℕ} {μ : Measure (Space n)} [IsProbabilityMeasure μ]

/-- Recover the consecutive blocks in the book, word by word. -/
def unpack (n L M : ℕ) (x : Fin M → Space (L*n)) (k : Fin (M*L)) : Space n :=
  (flat n L).symm (x (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2

@[fun_prop] theorem measurable_unpack (n L M : ℕ) : Measurable (unpack n L M) := by
  unfold unpack
  fun_prop

theorem unpack_law (μ : Measure (Space n)) [IsProbabilityMeasure μ] (L M : ℕ) :
    (Measure.pi (fun _ : Fin M => repeatLaw μ L)).map (unpack n L M) =
      Measure.pi (fun _ : Fin (M*L) => μ) := by
  symm
  apply Measure.pi_eq
  intro s hs
  let S := fun i : Fin M => Set.univ.pi (fun t : Fin L => s (finProdFinEquiv (i,t)))
  have hpre : unpack n L M ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i => (flat n L).symm ⁻¹' S i) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, S, unpack]
    constructor
    · intro h i t
      simpa only [Equiv.symm_apply_apply] using h (finProdFinEquiv (i,t))
    · intro h k
      obtain ⟨⟨i,t⟩, rfl⟩ := (finProdFinEquiv (m := M) (n := L)).surjective k
      simpa only [Equiv.symm_apply_apply] using h i t
  rw [Measure.map_apply (measurable_unpack n L M) (.univ_pi hs), hpre, Measure.pi_pi,
    ← (finProdFinEquiv (m := M) (n := L)).prod_comp, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hS : MeasurableSet (S i) := .univ_pi fun t => hs (finProdFinEquiv (i,t))
  rw [← Measure.map_apply (measurable_unflat n L) hS, map_unflat, Measure.pi_pi]

theorem unpack_energy (x : Fin M → Space (L*n)) :
    ∑ k, ‖unpack n L M x k‖ ^ 2 = ∑ i, ∑ t, (x i t)^2 := by
  rw [← (finProdFinEquiv (m := M) (n := L)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [unpack, Equiv.symm_apply_apply]
  rw [← norm_sq, LinearEquiv.apply_symm_apply, EuclideanSpace.real_norm_sq_eq]

/-- The threshold in the weak law can be chosen independently of the
number of words and of the ambient probability space for the book. -/
theorem single {P ε : ℝ} (hμ : Integrable (fun x => ‖x‖^2) μ)
    (hP : (∫ x, ‖x‖^2 ∂μ) < n * P) (he : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ M : ℕ, 0 < M →
      ∀ {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω}
      (X : Ω → Fin M → Space (L*n)), Measurable X →
      ρ.map X = Measure.pi (fun _ : Fin M => repeatLaw μ L) →
      ρ.real {ω | ¬ (∑ i, ∑ t, (X ω i t)^2) ≤ M * ((L*n : ℕ) * P)} ≤ ε := by
  obtain ⟨d, hd⟩ := eventually_atTop.1 (BlockLLN.upper
    (f := fun x : Space n => ‖x‖^2) (by fun_prop) hμ hP he)
  refine eventually_atTop.2 ⟨d, ?_⟩
  intro L hL M hM Ω _ ρ X hX hmap
  have h := hd (M*L) (hL.trans (Nat.le_mul_of_pos_left L hM))
  have hbook : ρ.map (unpack n L M ∘ X) = Measure.pi (fun _ : Fin (M*L) => μ) := by
    rw [← Measure.map_map (measurable_unpack n L M) hX, hmap, unpack_law]
  rw [← hbook, measureReal_def, Measure.map_apply ((measurable_unpack n L M).comp hX)
    (measurableSet_lt measurable_const (by fun_prop))] at h
  have ht : (↑(M*L : ℕ) : ℝ) * (n * P) = M * ((L*n : ℕ) * P) := by
    push_cast
    ring
  simpa only [measureReal_def, Set.preimage_ofPred_eq, Function.comp_apply, unpack_energy,
    ht, not_le] using h

/-- Both users meet their power budgets except on an event of probability
at most ε, uniformly over all positive message counts. -/
theorem budget {μ ν : Measure (Space n)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {P Q ε : ℝ} (hμ : Integrable (fun x => ‖x‖^2) μ) (hν : Integrable (fun x => ‖x‖^2) ν)
    (hP : (∫ x, ‖x‖^2 ∂μ) < n * P) (hQ : (∫ x, ‖x‖^2 ∂ν) < n * Q) (he : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ M N : ℕ, 0 < M → 0 < N →
      (BlockBooks.law (L*n) M N (repeatLaw μ L) (repeatLaw ν L)).real {ω | ¬
        ((∑ i, ∑ t, (ω.1 i t)^2) ≤ M * ((L*n : ℕ) * P) ∧
         (∑ j, ∑ t, (ω.2 j t)^2) ≤ N * ((L*n : ℕ) * Q))} ≤ ε := by
  filter_upwards [single hμ hP (half_pos he), single hν hQ (half_pos he)] with L h₁ h₂
  intro M N hM hN
  let A := {ω : Books (L*n) M N | ¬ (∑ i, ∑ t, (ω.1 i t)^2) ≤ M * ((L*n : ℕ) * P)}
  let B := {ω : Books (L*n) M N | ¬ (∑ j, ∑ t, (ω.2 j t)^2) ≤ N * ((L*n : ℕ) * Q)}
  refine (measureReal_mono (s₂ := A ∪ B) ?_).trans ((measureReal_union_le _ _).trans ?_)
  · intro ω hw
    exact or_iff_not_imp_left.mpr fun h h' => hw ⟨not_not.mp h, h'⟩
  · refine (add_le_add ?_ ?_).trans (show ε / 2 + ε / 2 ≤ ε by linarith)
    · exact h₁ M hM Prod.fst measurable_fst (BlockBooks.fst_law _ _)
    · exact h₂ N hN Prod.snd measurable_snd (BlockBooks.snd_law _ _)

end

end TIN.BlockBudget
