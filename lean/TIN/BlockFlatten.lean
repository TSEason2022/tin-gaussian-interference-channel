import TIN.Padding

/-!
# Concatenating independent Euclidean signal blocks

The ordinary function space of L consecutive words has a supremum norm.
The explicit linear equivalence below preserves the sum of their squared
Euclidean norms, and transports the product of L standard Gaussian laws
to the standard Gaussian law on L n real coordinates.
-/

namespace TIN.BlockFlatten

open MeasureTheory ProbabilityTheory WithLp Padding
open scoped RealInnerProductSpace

noncomputable section

/-- Concatenate words in order, with index j inside block i. -/
def flat (n L : ℕ) : (Fin L → Space n) ≃ₗ[ℝ] Space (L*n) where
  toFun x := toLp 2 fun k =>
    x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  invFun y i := toLp 2 fun j => y (finProdFinEquiv (i,j))
  left_inv x := by
    funext i
    ext j
    simp
  right_inv y := by
    ext k
    change y (finProdFinEquiv (finProdFinEquiv.symm k)) = y k
    rw [Equiv.apply_symm_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem flat_apply (n L : ℕ) (x : Fin L → Space n) (i : Fin L) (j : Fin n) :
    flat n L x (finProdFinEquiv (i,j)) = x i j := by
  change x (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1
    (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2 = x i j
  rw [Equiv.symm_apply_apply]

@[simp] theorem unflat_apply (n L : ℕ) (x : Space (L*n)) (i : Fin L) (j : Fin n) :
    (flat n L).symm x i j = x (finProdFinEquiv (i,j)) := rfl

@[fun_prop] theorem measurable_flat (n L : ℕ) : Measurable (flat n L) :=
  (flat n L).toLinearMap.continuous_of_finiteDimensional.measurable

@[fun_prop] theorem measurable_unflat (n L : ℕ) : Measurable (flat n L).symm :=
  (flat n L).symm.toLinearMap.continuous_of_finiteDimensional.measurable

theorem norm_sq (n L : ℕ) (x : Fin L → Space n) :
    ‖flat n L x‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq]
  rw [← (finProdFinEquiv (m := L) (n := n)).sum_comp, Fintype.sum_prod_type]
  simp only [flat_apply]

theorem inner_flat (n L : ℕ) (x y : Fin L → Space n) :
    ⟪flat n L x, flat n L y⟫ = ∑ i, ⟪x i, y i⟫ := by
  simp only [PiLp.inner_apply]
  rw [← (finProdFinEquiv (m := L) (n := n)).sum_comp, Fintype.sum_prod_type]
  simp only [flat_apply]

/-- The distribution of the concatenation of L independent words. -/
def repeatLaw {n : ℕ} (μ : Measure (Space n)) (L : ℕ) : Measure (Space (L*n)) :=
  (Measure.pi (fun _ : Fin L => μ)).map (flat n L)

instance repeatLaw_probability {n : ℕ} (μ : Measure (Space n)) [IsProbabilityMeasure μ] (L : ℕ) :
    IsProbabilityMeasure (repeatLaw μ L) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_flat n L).aemeasurable).mpr inferInstance

theorem charFun_repeatLaw {n : ℕ} (μ : Measure (Space n)) [IsProbabilityMeasure μ]
    (L : ℕ) (x : Fin L → Space n) :
    charFun (repeatLaw μ L) (flat n L x) = ∏ i, charFun μ (x i) := by
  have h := charFun_pi (μ := fun _ : Fin L => μ)
    (toLp 2 x : PiLp 2 (fun _ : Fin L => Space n))
  refine Eq.trans ?_ h
  rw [repeatLaw, charFun_apply, charFun_apply,
    integral_map (measurable_flat n L).aemeasurable (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)]
  simp_rw [inner_flat, PiLp.inner_apply]

/-- Concatenation preserves white Gaussian noise, including empty blocks. -/
theorem noise (n L : ℕ) :
    repeatLaw (stdGaussian (Space n)) L = stdGaussian (Space (L*n)) := by
  apply Measure.ext_of_charFun
  funext y
  obtain ⟨x, rfl⟩ := (flat n L).surjective y
  rw [charFun_repeatLaw]
  simp_rw [charFun_stdGaussian, ← Complex.exp_sum, ← Complex.ofReal_pow, norm_sq,
    Complex.ofReal_sum, ← Finset.sum_div, Finset.sum_neg_distrib]

theorem map_unflat {n : ℕ} (μ : Measure (Space n)) (L : ℕ) :
    (repeatLaw μ L).map (flat n L).symm = Measure.pi (fun _ : Fin L => μ) := by
  rw [repeatLaw, Measure.map_map (measurable_unflat n L) (measurable_flat n L),
    show (flat n L).symm ∘ (flat n L) = id from funext (flat n L).symm_apply_apply, Measure.map_id]

/-- Recover the independent noises from the single length-Ln noise vector. -/
theorem unnoise (n L : ℕ) :
    (stdGaussian (Space (L*n))).map (flat n L).symm =
      Measure.pi (fun _ : Fin L => stdGaussian (Space n)) := by
  rw [← noise, map_unflat]

end
end TIN.BlockFlatten
