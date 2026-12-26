import TIN.Quantize
import TIN.Competitor
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Kernel.Composition.RadonNikodym
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# KL under finite conditional-mean approximation

The common-first-law chain rule and data processing give the loss from
keeping only the group label. An input-dependent Gaussian shift preserves
the actual output. Combined with finite conditional means this reduces
the arbitrary-input comparison to finite-input optimizing paths.
-/
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
namespace TIN.PartitionKL
noncomputable section

variable {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace I]

section Conditional
variable [MeasurableSpace.CountableOrCountablyGenerated X Y]
  (μ : Measure X) [IsFiniteMeasure μ] (κ η : Kernel X Y)
  [IsFiniteKernel κ] [IsFiniteKernel η]

private def integrand (p : X × Y) : ℝ≥0∞ :=
  ENNReal.ofReal (klFun (κ.rnDeriv η p.1 p.2).toReal)

omit [IsFiniteKernel κ] [IsFiniteKernel η] in
private theorem measurable_integrand : Measurable (integrand κ η) := by
  unfold integrand
  exact (measurable_klFun.comp (κ.measurable_rnDeriv η).ennreal_toReal).ennreal_ofReal

private theorem fibre_eq {x : X} (ha : κ x ≪ η x) :
    klDiv (κ x) (η x) = ∫⁻ y, integrand κ η (x,y) ∂η x := by
  rw [klDiv_eq_lintegral_klFun_of_ac ha]
  apply lintegral_congr_ae
  filter_upwards [κ.rnDeriv_eq_rnDeriv_measure (η := η) (a := x)] with y hy
  simp only [integrand,hy]

/-- The divergence of two finite kernels is a measurable function of the input. -/
theorem measurable_kl : Measurable (fun x => klDiv (κ x) (η x)) := by
  classical
  let g := fun x => ∫⁻ y, integrand κ η (x,y) ∂η x
  have hg : Measurable g :=
    Measurable.lintegral_kernel_prod_right
      (f := fun x y => integrand κ η (x,y)) (measurable_integrand κ η)
  have he : (fun x => klDiv (κ x) (η x)) = fun x => if κ x ≪ η x then g x else ∞ := by
    funext x
    by_cases ha : κ x ≪ η x
    · rw [ite_eq_left ha]
      exact fibre_eq κ η ha
    · simp [ha]
  rw [he]
  exact Measurable.ite (κ.measurableSet_absolutelyContinuous η) hg measurable_const

/-- Conditional relative entropy with the same first marginal, allowing
infinite divergence and singular conditional laws on positive-mass sets. -/
theorem kl_compProd :
    klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) = ∫⁻ x, klDiv (κ x) (η x) ∂μ := by
  by_cases h : μ ⊗ₘ κ ≪ μ ⊗ₘ η
  · rw [klDiv_eq_lintegral_klFun_of_ac h]
    have he : (fun p => ENNReal.ofReal (klFun (((μ ⊗ₘ κ).rnDeriv (μ ⊗ₘ η) p).toReal)))
        =ᵐ[μ ⊗ₘ η] integrand κ η := by
      filter_upwards [rnDeriv_measure_compProd_right μ κ η] with p hp
      simp only [integrand,hp]
    rw [lintegral_congr_ae he, Measure.lintegral_compProd (measurable_integrand κ η)]
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.absolutelyContinuous_compProd_right_iff.mp h] with x hx
    exact (fibre_eq κ η hx).symm
  · rw [klDiv_of_not_ac h]
    by_contra hne
    apply h
    rw [Measure.absolutelyContinuous_compProd_right_iff]
    filter_upwards [ae_lt_top (measurable_kl κ η) (Ne.symm hne)] with x hx
    exact (klDiv_ne_top_iff.mp hx.ne).1

end Conditional

section Grouping
variable (ρ : Measure (X × Y)) [IsFiniteMeasure ρ]
  (γ : Measure Y) [IsFiniteMeasure γ]

/-- Quantizing the input coordinate and retaining the second coordinate
contracts KL relative to the corresponding product law. -/
theorem quantize_le {a : X → I} (ha : Measurable a) :
    klDiv (ρ.map (Prod.map a id)) ((ρ.fst.map a).prod γ) ≤ klDiv ρ (ρ.fst.prod γ) := by
  have he := Measure.map_prod_map ρ.fst γ ha (measurable_id (α := Y))
  rw [Measure.map_id] at he
  rw [he]
  exact klDiv_map_le _ _ (ha.prodMap measurable_id)

variable [StandardBorelSpace Y] [Nonempty Y]

/-- The conditional law is canonically chosen by disintegration. -/
theorem conditional_eq :
    klDiv ρ (ρ.fst.prod γ) = ∫⁻ x, klDiv (ρ.condKernel x) γ ∂ρ.fst := by
  have h := kl_compProd ρ.fst ρ.condKernel (Kernel.const X γ)
  rw [ρ.disintegrate ρ.condKernel, Measure.compProd_const] at h
  simpa only [Kernel.const_apply] using h

theorem finite_eq [Fintype X] [MeasurableSingletonClass X] :
    klDiv ρ (ρ.fst.prod γ) = ∑ x, klDiv (ρ.condKernel x) γ * ρ.fst {x} := by
  rw [conditional_eq,lintegral_fintype]

omit [IsFiniteMeasure ρ] [StandardBorelSpace Y] [Nonempty Y] in
theorem fst_quantized {a : X → I} (ha : Measurable a) :
    (ρ.map (Prod.map a id)).fst = ρ.fst.map a := by
  unfold Measure.fst
  rw [Measure.map_map measurable_fst (ha.prodMap measurable_id),Measure.map_map ha measurable_fst]
  rfl

theorem finite_quantized_le [Fintype I] [MeasurableSingletonClass I]
    {a : X → I} (ha : Measurable a) :
    let σ := ρ.map (Prod.map a id)
    (∑ i, klDiv (σ.condKernel i) γ * σ.fst {i}) ≤ klDiv ρ (ρ.fst.prod γ) := by
  dsimp only
  rw [← finite_eq, fst_quantized ρ ha]
  exact quantize_le ρ γ ha

end Grouping

section Displacement
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure X) [IsFiniteMeasure μ]
    (κ : Kernel X E) [IsMarkovKernel κ] {d : X → E}

/-- Conditional law after an input-dependent translation. -/
def shifted (κ : Kernel X E) (d : X → E) : Kernel X E :=
  (Kernel.id ×ₖ κ).map (fun p => p.2 + d p.1)

theorem shifted_apply (hd : Measurable d) (x : X) :
    shifted κ d x = (κ x).map (fun n => n + d x) := by
  have hg : Measurable (fun p : X × E => p.2 + d p.1) := by fun_prop
  rw [shifted, Kernel.map_apply _ hg, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
    Measure.map_map hg measurable_prodMk_left]
  rfl

theorem shifted_joint (hd : Measurable d) :
    μ ⊗ₘ shifted κ d = (μ ⊗ₘ κ).map (fun p => (p.1, p.2 + d p.1)) := by
  have hg : Measurable (fun p : X × E => (p.1, p.2 + d p.1)) := by fun_prop
  have : IsMarkovKernel (shifted κ d) :=
    Kernel.IsMarkovKernel.map _ (measurable_snd.add (hd.comp measurable_fst))
  ext s hs
  rw [Measure.map_apply hg hs, Measure.compProd_apply hs, Measure.compProd_apply (hg hs)]
  refine lintegral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [shifted_apply κ hd x, Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]
  rfl

variable [StandardBorelSpace E] (γ : Measure E) [IsFiniteMeasure γ]

theorem shifted_kl_le {a : X → I} (ha : Measurable a) (hd : Measurable d) :
    let σ := (μ ⊗ₘ κ).map (fun p => (a p.1, p.2 + d p.1))
    klDiv σ (σ.fst.prod γ) ≤ ∫⁻ x, klDiv ((κ x).map (fun n => n + d x)) γ ∂μ := by
  have : IsMarkovKernel (shifted κ d) :=
    Kernel.IsMarkovKernel.map _ (measurable_snd.add (hd.comp measurable_fst))
  have he := kl_compProd μ (shifted κ d) (Kernel.const X γ)
  rw [Measure.compProd_const] at he
  simp_rw [Kernel.const_apply,shifted_apply κ hd] at he
  have h := quantize_le (μ ⊗ₘ shifted κ d) γ ha
  rw [← fst_quantized _ ha, Measure.fst_compProd, he, shifted_joint μ κ hd,
    Measure.map_map (ha.prodMap measurable_id) (by fun_prop)] at h
  exact h

end Displacement

section Gaussian
open KernelDPI Competitor
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure X} [IsFiniteMeasure μ] (κ : Kernel X E) [IsMarkovKernel κ]
  {v : ℝ} {a : X → I} {d : X → E}

/-- The grouped conditional cost is at most the original cost plus the
mean-square displacement divided by twice the reference variance. -/
theorem grouped_cost_le (hv : 0 < v) (ha : Measurable a) (hd : Measurable d)
    (hi : Integrable (fun x => ‖d x‖ ^ 2) μ)
    (hs : ∀ᵐ x ∂μ, klDiv ((κ x).map (fun n => n + d x)) (white E v) =
      klDiv (κ x) (white E v) + ENNReal.ofReal (‖d x‖ ^ 2 / (2 * v))) :
    let σ := (μ ⊗ₘ κ).map (fun p => (a p.1, p.2 + d p.1))
    klDiv σ (σ.fst.prod (white E v)) ≤
      (∫⁻ x, klDiv (κ x) (white E v) ∂μ) +
        ENNReal.ofReal ((∫ x, ‖d x‖ ^ 2 ∂μ) / (2 * v)) := by
  refine (shifted_kl_le μ κ (white E v) ha hd).trans ?_
  rw [lintegral_congr_ae hs, lintegral_add_right _ (by fun_prop),
    ← ofReal_integral_eq_lintegral_ofReal (hi.div_const (2 * v)) ?_, integral_div]
  exact ae_of_all _ fun x => by dsimp; positivity

/-- Finite partition form. Labels of zero probability contribute zero
even when the conditional law chosen there has infinite divergence. -/
theorem finite_cost_le [Fintype I] [MeasurableSingletonClass I]
    (hv : 0 < v) (ha : Measurable a) (hd : Measurable d)
    (hi : Integrable (fun x => ‖d x‖ ^ 2) μ)
    (hn : ∀ᵐ x ∂μ, Integrable (fun n => ‖n‖ ^ 2) (κ x))
    (hm : ∀ᵐ x ∂μ, (∫ n, n ∂κ x) = 0) :
    let σ := (μ ⊗ₘ κ).map (fun p => (a p.1, p.2 + d p.1))
    (∑ i, klDiv (σ.condKernel i) (white E v) * σ.fst {i}) ≤
      (∫⁻ x, klDiv (κ x) (white E v) ∂μ) +
        ENNReal.ofReal ((∫ x, ‖d x‖ ^ 2 ∂μ) / (2 * v)) := by
  dsimp only
  rw [← finite_eq]
  exact grouped_cost_le κ hv ha hd hi (klDiv_shift_ae κ hv hn hm d)

end Gaussian

section Physical
open KernelDPI Competitor
variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [mE : MeasurableSpace E] [BorelSpace E]
  [StandardBorelSpace E] [MeasurableSpace Ω] {M : Measure Ω} [IsFiniteMeasure M]
  {X Y A : Ω → E} {v : ℝ}

/-- The conditional noise divergence, valued in the extended nonnegative reals. -/
def cost (M : Measure Ω) [IsFiniteMeasure M] (X Y : Ω → E) (v : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, klDiv (condDistrib (Y - X) X M x) (white E v) ∂M.map X

omit [BorelSpace E] in
/-- For a finite-range input, the physical conditional cost is a sum over
distinct input values, even when several partition labels share a center. -/
theorem cost_eq_sum (hX : Measurable X) (h : (Set.range X).Finite) :
    cost M X Y v = ∑ x ∈ h.toFinset,
      klDiv (condDistrib (Y - X) X M x) (white E v) * M.map X {x} := by
  rw [cost, ← lintegral_finset, Set.Finite.coe_toFinset,
    Measure.restrict_eq_self_of_ae_mem (ae_map_mem_range h.measurableSet hX.aemeasurable)]

omit [BorelSpace E] in
/-- The real-valued finite sum, with no positivity assumption on the mass
at an individual input value. -/
theorem cost_toReal_eq_sum (hX : Measurable X) (h : (Set.range X).Finite)
    (hf : cost M X Y v ≠ ∞) :
    (cost M X Y v).toReal = ∑ x ∈ h.toFinset,
      (klDiv (condDistrib (Y - X) X M x) (white E v)).toReal * (M.map X {x}).toReal := by
  rw [cost_eq_sum hX h] at hf ⊢
  rw [ENNReal.toReal_sum]
  · simp only [ENNReal.toReal_mul]
  · intro x hx
    exact ne_top_of_le_ne_top hf (Finset.single_le_sum
      (f := fun y => klDiv (condDistrib (Y - X) X M y) (white E v) * M.map X {y})
      (fun _ _ => zero_le) hx)

/-- Disintegration expresses the conditional noise cost as a joint divergence. -/
theorem cost_eq_joint (hX : Measurable X) (hY : AEMeasurable Y M) :
    cost M X Y v = klDiv (M.map (fun w => (X w, Y w - X w)))
      ((M.map X).prod (white E v)) := by
  have h := kl_compProd (M.map X) (condDistrib (Y - X) X M) (Kernel.const E (white E v))
  rw [compProd_map_condDistrib hX.aemeasurable (hY.sub hX.aemeasurable), Measure.compProd_const] at h
  exact h.symm

/-- Replacing the input by any square-integrable function of it preserves
the physical output and costs at most the Gaussian mean-shift penalty. -/
theorem physical_cost_le_ennreal (hv : 0 < v) (hX : Measurable X)
    (hiX : MemLp X 2 M) (hiY : MemLp Y 2 M)
    (hm : M[Y | mE.comap X] =ᵐ[M] X)
    (hA : Measurable[mE.comap X] A) (hδ : MemLp (A - X) 2 M) :
    cost M A Y v ≤ cost M X Y v + ENNReal.ofReal
      ((∫ w, ‖A w - X w‖ ^ 2 ∂M) / (2 * v)) := by
  obtain ⟨f, hf, rfl⟩ := hA.exists_eq_measurable_comp
  have hi : Integrable (fun x => ‖x - f x‖ ^ 2) (M.map X) := by
    rw [integrable_map_measure (by fun_prop) hX.aemeasurable]
    simpa only [Function.comp_def, Pi.sub_apply, norm_sub_rev] using
      (memLp_two_iff_integrable_sq_norm hδ.aestronglyMeasurable).mp hδ
  have h := grouped_cost_le (condDistrib (Y - X) X M) hv hf
    (measurable_id.sub hf) hi (physical_shift hv hX hiX hiY hm f)
  have hY := hiY.aestronglyMeasurable.aemeasurable
  dsimp only [Pi.sub_apply, id_eq] at h
  rw [physical_joint hX hY hf hf, physical_mse M hX hf] at h
  have hj := compProd_map_condDistrib (hf.comp hX).aemeasurable
    (hY.sub (hf.comp hX).aemeasurable)
  simp only [Function.comp_apply, Pi.sub_apply] at hj
  rw [← hj, Measure.fst_compProd] at h
  rw [cost_eq_joint (hf.comp hX) hY]
  simp only [Function.comp_apply]
  rw [← hj]
  exact h

/-- Real-valued version for the finite-cost comparison, with finiteness
proved before taking real parts. -/
theorem physical_cost_le (hv : 0 < v) (hX : Measurable X)
    (hiX : MemLp X 2 M) (hiY : MemLp Y 2 M)
    (hm : M[Y | mE.comap X] =ᵐ[M] X)
    (hA : Measurable[mE.comap X] A) (hδ : MemLp (A - X) 2 M)
    (hf : cost M X Y v ≠ ∞) :
    cost M A Y v ≠ ∞ ∧
    (cost M A Y v).toReal ≤ (cost M X Y v).toReal +
      (∫ w, ‖A w - X w‖ ^ 2 ∂M) / (2 * v) := by
  have h := physical_cost_le_ennreal hv hX hiX hiY hm hA hδ
  have hfin := ENNReal.add_ne_top.mpr ⟨hf, ENNReal.ofReal_ne_top (r :=
    (∫ w, ‖A w - X w‖ ^ 2 ∂M) / (2 * v))⟩
  refine ⟨ne_top_of_le_ne_top hfin h, ?_⟩
  have h' := ENNReal.toReal_mono hfin h
  rw [ENNReal.toReal_add hf ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (div_nonneg (integral_nonneg fun _ => sq_nonneg _) (by positivity))] at h'
  exact h'

end Physical

section Comparison
open TIN.Comparison

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [mE : MeasurableSpace E] [BorelSpace E]
  [StandardBorelSpace E] [MeasurableSpace Ω] (M : ProbabilityMeasure Ω)
  {X Y Z : Ω → E} {Q : ProbabilityMeasure E} {m v out : ℝ}

/-- The only remaining analytic input is a realization at each finite
input with its actual cost and the same physical output. -/
def approximation_of_finite (hX : Measurable X) (hiX : MemLp X 2 (M : Measure Ω))
    (hiY : MemLp Y 2 (M : Measure Ω))
    (hm : (M : Measure Ω)[Y | mE.comap X] =ᵐ[(M : Measure Ω)] X)
    (hf : cost (M : Measure Ω) X Y v ≠ ∞) (hv : 0 < v)
    (hp : ∀ B : Ω → E, Measurable[mE.comap X] B → (Set.range B).Finite →
      MemLp B 2 (M : Measure Ω) → (M : Measure Ω)[Y | mE.comap B] =ᵐ[(M : Measure Ω)] B →
      cost (M : Measure Ω) B Y v ≠ ∞ → ∀ a, 1 ≤ a → a ≤ (1 + m) / (m + v) →
        Realized (M.map (B + Z)) Q m v a out (cost (M : Measure Ω) B Y v).toReal) :
    Approximation M X Z Q m v out (cost (M : Measure Ω) X Y v).toReal := by
  letI : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have h (n : ℕ) := physical_cost_le hv hX hiX hiY hm (Quantize.A_of_X _ hX n)
    ((Quantize.A_lp _ hX hiX n).sub hiX) hf
  refine Quantize.approximation M hX hiX
    (fun n => (cost (M : Measure Ω) (Quantize.A (M : Measure Ω) hX n) Y v).toReal)
    (fun _ => ENNReal.toReal_nonneg) (fun n => (h n).2) ?_
  intro n
  exact hp _ (Quantize.A_of_X _ hX n) (Quantize.A_finite _ hX n)
    (Quantize.A_lp _ hX hiX n) (Quantize.barycenter _ hX hm n) (h n).1

/-- No approximation or conditional cost estimate remains as a premise.
The finite-input optimizing paths are still a hypothesis. -/
theorem receiver_of_finite (hv : 0 < v) (hX : Measurable X)
    (hiX : MemLp X 2 (M : Measure Ω)) (hiY : MemLp Y 2 (M : Measure Ω))
    (hm : (M : Measure Ω)[Y | mE.comap X] =ᵐ[(M : Measure Ω)] X)
    (hZ : Measurable Z) (ho : 0 ≤ out) (hf : cost (M : Measure Ω) X Y v ≠ ∞)
    (hp : ∀ B : Ω → E, Measurable[mE.comap X] B → (Set.range B).Finite →
      MemLp B 2 (M : Measure Ω) → (M : Measure Ω)[Y | mE.comap B] =ᵐ[(M : Measure Ω)] B →
      cost (M : Measure Ω) B Y v ≠ ∞ → ∀ a, 1 ≤ a → a ≤ (1 + m) / (m + v) →
        Realized (M.map (B + Z)) Q m v a out (cost (M : Measure Ω) B Y v).toReal) :
    Chord.Comparison m v out (Endpoint.D (M.map (X + Z), Q)).toReal
      (cost (M : Measure Ω) X Y v).toReal :=
  receiver_of_paths M hZ (approximation_of_finite M hX hiX hiY hm hf hv hp)
    ho ENNReal.toReal_nonneg

end Comparison

end
end TIN.PartitionKL
