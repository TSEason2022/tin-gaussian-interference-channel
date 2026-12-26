import TIN.FiniteCost
import TIN.PartitionKL

/-!
A finite-range martingale pair gives a finite prior and one conditional
observation law per positive-mass input value. The same indexing works
for every choice of the Gaussian reference variances.
-/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace TIN.FiniteInput
noncomputable section

open KernelDPI

private theorem atoms {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    (μ : Measure A) {s : Set A} (hf : s.Finite) (hs : ∀ᵐ x ∂μ, x ∈ s) :
    ∃ (n : ℕ) (x : Fin n → A), Function.Injective x ∧
        (∀ i, μ {x i} ≠ 0) ∧
        ∀ f : A → ℝ≥0∞, (∫⁻ y, f y ∂μ) = ∑ i, μ {x i} * f (x i) := by
  classical
  let t := hf.toFinset.filter (fun y => μ {y} ≠ 0)
  let e := (Fintype.equivFin ↥t).symm
  let x : Fin (Fintype.card ↥t) → A := fun i => (e i).1
  refine ⟨_, x, Subtype.val_injective.comp e.injective,
    fun i => (Finset.mem_filter.mp (e i).2).2, ?_⟩
  intro f
  have hfin : (∫⁻ y, f y ∂μ) = ∑ y ∈ hf.toFinset, f y * μ {y} := by
    rw [← lintegral_finset, Set.Finite.coe_toFinset, Measure.restrict_eq_self_of_ae_mem hs]
  calc
    _ = ∑ y ∈ t, f y * μ {y} := by
      rw [hfin]
      symm
      apply Finset.sum_filter_of_ne
      intro y _ h hz
      exact h (by rw [hz, mul_zero])
    _ = ∑ i : ↥t, f i.val * μ {i.val} := t.sum_subtype (fun _ => Iff.rfl) _
    _ = ∑ i, f (x i) * μ {x i} := (e.sum_comp (fun y => f y.val * μ {y.val})).symm
    _ = _ := Finset.sum_congr rfl fun _ _ => mul_comm _ _

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [mE : MeasurableSpace E] [BorelSpace E] [StandardBorelSpace E]
  [MeasurableSpace Ω] {M : Measure Ω} [IsProbabilityMeasure M] {X Y : Ω → E}

private theorem admissible_at (hX : Measurable X) (hY : Measurable Y) (hi : Integrable Y M)
    (hm : M[Y | mE.comap X] =ᵐ[M] X) {x : E} (hx : M.map X {x} ≠ 0) :
    Integrable (fun y => y) (condDistrib Y X M x) ∧
      (∫ y, y ∂condDistrib Y X M x) = x := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hp : Integrable (fun p : E × E => p.2) (M.map (fun w => (X w, Y w))) := by
    rw [integrable_map_measure (by fun_prop) (hX.prodMk hY).aemeasurable]
    exact hi
  have he := condExp_ae_eq_integral_condDistrib' hX hi
  have hmeas : Measurable (fun a => ∫ y, y ∂condDistrib Y X M a) :=
    (StronglyMeasurable.integral_kernel (κ := condDistrib Y X M)
      (show StronglyMeasurable (fun y : E => y) from stronglyMeasurable_id)).measurable
  have hae : ∀ᵐ a ∂M.map X, (∫ y, y ∂condDistrib Y X M a) = a :=
    (ae_map_iff hX.aemeasurable (measurableSet_eq_fun hmeas measurable_id)).mpr (he.symm.trans hm)
  have both := (hp.condDistrib_ae_map hX.aemeasurable hY.aemeasurable).and hae
  by_contra h
  exact hx (measure_mono_null (Set.singleton_subset_iff.mpr h) (ae_iff.mp both))

private theorem residual (hX : Measurable X) (hY : Measurable Y) {x : E}
    (hx : M.map X {x} ≠ 0) :
    condDistrib (Y - X) X M x = (condDistrib Y X M x).map (fun y => y - x) := by
  ext1 s hs
  have hm : Measurable (fun y : E => y - x) := by fun_prop
  have hN : Measurable (Y - X) := hY.sub hX
  rw [Measure.map_apply hm hs, condDistrib_apply_of_ne_zero hX hY x hx,
    condDistrib_apply_of_ne_zero hX hN x hx,
    Measure.map_apply (hX.prodMk hY) ((measurableSet_singleton x).prod (hm hs)),
    Measure.map_apply (hX.prodMk hN) ((measurableSet_singleton x).prod hs)]
  congr 2
  ext w
  simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, Pi.sub_apply]
  exact and_congr_right fun h => by rw [h]

/-- Enumerate the positive-mass atoms of the input law. Their observation
laws satisfy the mean constraints and preserve both terms of the cost. -/
theorem represent (hX : Measurable X) (hf : (Set.range X).Finite)
    (hY : Measurable Y) (hiY : MemLp Y 2 M)
    (hm : M[Y | mE.comap X] =ᵐ[M] X) :
    ∃ n : ℕ, 0 < n ∧ ∃ (α : Fin n → ℝ) (x : Fin n → E) (Q : Fin n → Measure E),
      (∀ i, 0 < α i) ∧ (∑ i, α i) = 1 ∧ Function.Injective x ∧
      FiniteCost.Admissible x Q ∧
      M.map X = (∑ i, ENNReal.ofReal (α i) • Measure.dirac (x i)) ∧
      M.map Y = (∑ i, ENNReal.ofReal (α i) • Q i) ∧
      (∀ v : ℝ, PartitionKL.cost M X Y v =
        ∑ i, ENNReal.ofReal (α i) * klDiv ((Q i).map (fun y => y - x i)) (white E v)) ∧
      ∀ a k R t : ℝ, FiniteCost.measureCost α x a k R t Q =
        ENNReal.ofReal a * klDiv (M.map Y) (white E R) +
        ENNReal.ofReal (a * k) * PartitionKL.cost M X Y t := by
  obtain ⟨n, x, hx, hxn, hint⟩ := atoms (M.map X) hf
    (ae_map_mem_range hf.measurableSet hX.aemeasurable)
  have hs : ∑ i, M.map X {x i} = 1 := by simpa using (hint (fun _ => 1)).symm
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro hn; subst n; simp at hs)
  let α := fun i => (M.map X {x i}).toReal
  let Q := fun i => condDistrib Y X M (x i)
  have hmass (i) : ENNReal.ofReal (α i) = M.map X {x i} :=
    ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hpos (i) : 0 < α i := ENNReal.toReal_pos (hxn i) (measure_ne_top _ _)
  have ha := congrArg ENNReal.toReal hs
  rw [ENNReal.toReal_sum (fun i _ => measure_ne_top _ _), ENNReal.toReal_one] at ha
  have hQ : FiniteCost.Admissible x Q :=
    fun i => ⟨inferInstance, admissible_at hX hY (hiY.integrable (by norm_num)) hm (hxn i)⟩
  have prior : M.map X = ∑ i, ENNReal.ofReal (α i) • Measure.dirac (x i) := by
    ext1 s hs
    rw [← lintegral_indicator_one hs, hint, sum_apply]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply, hmass]
  have hout : M.map Y = ∑ i, ENNReal.ofReal (α i) • Q i := by
    ext1 s hs
    rw [← condDistrib_comp_map hX.aemeasurable hY.aemeasurable,
      Measure.bind_apply hs (Kernel.aemeasurable _), hint, sum_apply]
    simp only [smul_apply, smul_eq_mul, hmass, Q]
  have hnoise : ∀ v : ℝ, PartitionKL.cost M X Y v =
      ∑ i, ENNReal.ofReal (α i) * klDiv ((Q i).map (fun y => y - x i)) (white E v) := by
    intro v
    rw [PartitionKL.cost, hint]
    exact Finset.sum_congr rfl fun i _ => by rw [hmass, residual hX hY (hxn i)]
  refine ⟨n, hn, α, x, Q, hpos, ha, hx, hQ, prior, hout, hnoise, ?_⟩
  intro a k R t
  rw [FiniteCost.measureCost, hout, hnoise]

end
end TIN.FiniteInput
