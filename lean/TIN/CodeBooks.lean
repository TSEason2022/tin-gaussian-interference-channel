import TIN.PhysicalCode
import TIN.RandomCode

/-!
# Joint law of two independent random codebooks and a noise vector

The same probability space supports either ordering of the two books.
Selecting a pair of transmitted messages leaves their prescribed product
law with independent noise. The full family also includes the unused words.
-/

namespace TIN.CodeBooks

open MeasureTheory ProbabilityTheory KernelDPI
open PhysicalCode (Space)

noncomputable section

abbrev Books (n M N : ℕ) := (Fin M → Space n) × (Fin N → Space n)

/-- Independent words in two independently drawn codebooks. -/
def law (n M N : ℕ) (p q : ℝ) : Measure (Books n M N) :=
  (Measure.pi fun _ : Fin M => white (Space n) p).prod
    (Measure.pi fun _ : Fin N => white (Space n) q)

instance law_prob (n M N : ℕ) (p q : ℝ) : IsProbabilityMeasure (law n M N p q) := by
  unfold law
  infer_instance

abbrev sample (n M N : ℕ) (p q : ℝ) :=
  (law n M N p q).prod (stdGaussian (Space n))

variable {n M N : ℕ}

def X (i : Fin M) (ω : Books n M N × Space n) : Space n := ω.1.1 i
def W (k : Fin N) (ω : Books n M N × Space n) : Space n := ω.1.2 k
def Z (ω : Books n M N × Space n) : Space n := ω.2

@[fun_prop] theorem meas_X (i : Fin M) : Measurable (X (n := n) (N := N) i) :=
  (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)

@[fun_prop] theorem meas_W (k : Fin N) : Measurable (W (n := n) (M := M) k) :=
  (measurable_pi_apply k).comp (measurable_snd.comp measurable_fst)

@[fun_prop] theorem meas_Z : Measurable (Z (n := n) (M := M) (N := N)) := measurable_snd

theorem fst_law (p q : ℝ) :
    (law n M N p q).map Prod.fst = Measure.pi (fun _ : Fin M => white (Space n) p) := by
  simp [law]

theorem snd_law (p q : ℝ) :
    (law n M N p q).map Prod.snd = Measure.pi (fun _ : Fin N => white (Space n) q) := by
  simp [law]

theorem word_X (p q : ℝ) (i : Fin M) :
    (law n M N p q).map (fun ω => ω.1 i) = white (Space n) p := by
  rw [show (fun ω : Books n M N => ω.1 i) = Function.eval i ∘ Prod.fst by rfl,
    ← Measure.map_map (measurable_pi_apply _) measurable_fst, fst_law]
  exact (measurePreserving_eval _ i).map_eq

theorem word_W (p q : ℝ) (k : Fin N) :
    (law n M N p q).map (fun ω => ω.2 k) = white (Space n) q := by
  rw [show (fun ω : Books n M N => ω.2 k) = Function.eval k ∘ Prod.snd by rfl,
    ← Measure.map_map (measurable_pi_apply _) measurable_snd, snd_law]
  exact (measurePreserving_eval _ k).map_eq

theorem map_X (p q : ℝ) (i : Fin M) :
    (sample n M N p q).map (X i) = white (Space n) p := by
  have hm : Measurable (fun ω : Books n M N => ω.1 i) :=
    (measurable_pi_apply _).comp measurable_fst
  rw [show X (n := n) (N := N) i = (fun ω : Books n M N => ω.1 i) ∘ Prod.fst by rfl,
    ← Measure.map_map hm measurable_fst]
  simp [sample, word_X]

theorem map_W (p q : ℝ) (k : Fin N) :
    (sample n M N p q).map (W k) = white (Space n) q := by
  have hm : Measurable (fun ω : Books n M N => ω.2 k) :=
    (measurable_pi_apply _).comp measurable_snd
  rw [show W (n := n) (M := M) k = (fun ω : Books n M N => ω.2 k) ∘ Prod.fst by rfl,
    ← Measure.map_map hm measurable_fst]
  simp [sample, word_W]

theorem map_Z (p q : ℝ) :
    (sample n M N p q).map Z = stdGaussian (Space n) := by
  change (sample n M N p q).map Prod.snd = _
  simp [sample]

theorem draw_meas (j : Fin M ⊕ (Fin N ⊕ Unit)) :
    Measurable (RandomCode.draw (X (n := n)) W Z j) := by
  rcases j with i | k | u
  · exact meas_X i
  · exact meas_W k
  · exact meas_Z

/-- Finite rectangular events factor under the product law of the
codebooks and the independent channel noise. -/
theorem indep (n M N : ℕ) (p q : ℝ) :
    iIndepFun (RandomCode.draw X W Z) (sample n M N p q) := by
  let f := RandomCode.draw (X (n := n) (M := M) (N := N)) W Z
  have hm : ∀ j, Measurable (f j) := draw_meas
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun j => (hm j).aemeasurable)]
  symm
  apply Measure.pi_eq
  intro s hs
  have he : (fun ω j => f j ω) ⁻¹' Set.univ.pi s =
      (Set.univ.pi (fun i : Fin M => s (.inl i)) ×ˢ
       Set.univ.pi (fun k : Fin N => s (.inr (.inl k)))) ×ˢ s (.inr (.inr ())) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
    constructor
    · intro h
      exact ⟨⟨fun i => h (.inl i), fun k => h (.inr (.inl k))⟩, h (.inr (.inr ()))⟩
    · rintro ⟨⟨hx, hw⟩, hz⟩ (i | k | u)
      · exact hx i
      · exact hw k
      · exact hz
  rw [Measure.map_apply (measurable_pi_iff.mpr hm) (.univ_pi hs), he,
    Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [Fintype.prod_unique, f, RandomCode.draw, Sum.elim_inl, Sum.elim_inr, map_X, map_W, map_Z]
  rw [sample, law, Measure.prod_prod, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, mul_assoc]

private def swapIndex : Fin N ⊕ (Fin M ⊕ Unit) → Fin M ⊕ (Fin N ⊕ Unit) :=
  Sum.elim (fun k => .inr (.inl k)) (Sum.elim Sum.inl (fun u => .inr (.inr u)))

/-- Swapping the roles of the two books only relabels the independent
family. The underlying probability space stays the same. -/
theorem indep_swap (n M N : ℕ) (p q : ℝ) :
    iIndepFun (RandomCode.draw W X Z) (sample n M N p q) := by
  have hi : Function.Injective (swapIndex (M := M) (N := N)) := by
    apply Function.LeftInverse.injective (g := swapIndex)
    rintro (i | k | u) <;> rfl
  have he : RandomCode.draw (W (n := n) (M := M) (N := N)) X Z =
      fun j => RandomCode.draw X W Z (swapIndex j) := by
    funext j
    rcases j with i | k | u <;> rfl
  rw [he]
  exact (indep n M N p q).precomp hi

theorem draw_swap_meas (j : Fin N ⊕ (Fin M ⊕ Unit)) :
    Measurable (RandomCode.draw (W (n := n)) X Z j) := by
  rcases j with i | k | u
  · exact meas_W i
  · exact meas_X k
  · exact meas_Z

private theorem map_draw {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {x : Fin M → Ω → E} {w : Fin N → Ω → E} {z : Ω → E}
    (hi : iIndepFun (RandomCode.draw x w z) μ)
    (hm : ∀ j, Measurable (RandomCode.draw x w z j)) (i : Fin M) (k : Fin N) :
    μ.map (fun ω => (x i ω, w k ω, z ω)) =
      (μ.map (x i)).prod ((μ.map (w k)).prod (μ.map z)) := by
  have hx : Measurable (x i) := hm (.inl i)
  have hw : Measurable (w k) := hm (.inr (.inl k))
  have hz : Measurable z := hm (.inr (.inr ()))
  have ht : IndepFun (x i) (fun ω => (w k ω, z ω)) μ :=
    (hi.indepFun_prodMk hm (.inr (.inl k)) (.inr (.inr ())) (.inl i)
      (by simp) (by simp)).symm
  have hp : IndepFun (w k) z μ :=
    hi.indepFun (i := .inr (.inl k)) (j := .inr (.inr ())) (by simp)
  rw [ht.map_prod_eq_prod_map_map hx.aemeasurable (hw.prodMk hz).aemeasurable,
    hp.map_prod_eq_prod_map_map hw.aemeasurable hz.aemeasurable]

/-- Joint law of the transmitted words and the noise at the first receiver. -/
theorem map_triple (p q : ℝ) (i : Fin M) (k : Fin N) :
    (sample n M N p q).map (fun ω => (X i ω, W k ω, Z ω)) =
      (white (Space n) p).prod ((white (Space n) q).prod (stdGaussian (Space n))) := by
  rw [map_draw (indep n M N p q) draw_meas i k, map_X, map_W, map_Z]

/-- Joint law at the other receiver, with the desired word placed first. -/
theorem map_triple_swap (p q : ℝ) (i : Fin M) (k : Fin N) :
    (sample n M N p q).map (fun ω => (W k ω, X i ω, Z ω)) =
      (white (Space n) q).prod ((white (Space n) p).prod (stdGaussian (Space n))) := by
  rw [map_draw (indep_swap n M N p q) draw_swap_meas k i, map_W, map_X, map_Z]

end
end TIN.CodeBooks
