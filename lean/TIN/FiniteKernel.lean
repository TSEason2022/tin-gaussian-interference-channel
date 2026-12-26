import TIN.FiniteCost
import TIN.PartitionKL

/-!
# Joint and reference laws for the finite-input variational problem

The support point is the first coordinate. The second coordinate is the
residual obtained by subtracting that point from the conditional output.
The divergence of the joint laws is evaluated before passing to real values.
-/

namespace TIN.FiniteKernel

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Filter Topology
open TIN.KernelDPI TIN.Endpoint TIN.FiniteCost
open scoped ENNReal

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {α : ι → ℝ} {x : ι → E} {Q : ι → Measure E}

/-- The input distribution with its actual support locations. -/
def prior (α : ι → ℝ) (x : ι → E) : Measure E :=
  ∑ i, ENNReal.ofReal (α i) • Measure.dirac (x i)

/-- Joint law of the support point and its additive residual. -/
def joint (α : ι → ℝ) (x : ι → E) (Q : ι → Measure E) : Measure (E × E) :=
  ∑ i, ENNReal.ofReal (α i) • (Q i).map (fun y => (x i, y - x i))

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem prior_prob (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1) (x : ι → E) :
    IsProbabilityMeasure (prior α x) := by
  constructor
  simp only [prior, sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (hα i).le), hs, ENNReal.ofReal_one]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem joint_prob (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1) (x : ι → E)
    (hQ : ∀ i, IsProbabilityMeasure (Q i)) : IsProbabilityMeasure (joint α x Q) := by
  constructor
  simp only [joint, sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (hα i).le), hs, ENNReal.ofReal_one]

/-- Addition exactly recovers the conditional-output mixture. -/
theorem joint_output (α : ι → ℝ) (x : ι → E) (Q : ι → Measure E) :
    (joint α x Q).map (fun p => p.1 + p.2) = ∑ i, ENNReal.ofReal (α i) • Q i := by
  have hm : Measurable (fun p : E × E => p.1 + p.2) := by fun_prop
  rw [joint, ← Measure.mapₗ_apply_of_measurable hm, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Measure.mapₗ_apply_of_measurable hm, Measure.map_map hm (by fun_prop)]
  simp [Function.comp_def]

/-- On distinct support points the residual is a genuine Markov kernel.
Values away from the support are irrelevant to the induced joint law. -/
private theorem residual_exists [Nonempty ι] (hx : Function.Injective x)
    (hQ : ∀ i, IsProbabilityMeasure (Q i)) :
    ∃ κ : Kernel E E, IsMarkovKernel κ ∧
      ∀ i, κ (x i) = (Q i).map (fun y => y - x i) := by
  let F := fun i => (Q i).map (fun y => y - x i)
  have hm : Measurable (F ∘ Function.invFun x) := by
    refine measurable_of_measurable_on_compl_finite (Set.range x) (Set.finite_range x) ?_
    have he : (Set.range x)ᶜ.domRestrict (F ∘ Function.invFun x) =
        fun _ => F (Classical.choice (inferInstance : Nonempty ι)) := by
      funext z
      exact congrArg F (Function.invFun_neg (f := x) z.2)
    rw [he]
    exact measurable_const
  refine ⟨⟨_, hm⟩, ⟨fun z => ?_⟩, fun i => ?_⟩
  · change IsProbabilityMeasure ((Q _).map _)
    infer_instance
  · change F (Function.invFun x (x i)) = F i
    rw [Function.leftInverse_invFun hx i]

/-- Exact weighted conditional KL. This equality also holds with infinite
divergences and does not discard singular conditional components. -/
theorem joint_kl (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1) (hx : Function.Injective x)
    (hQ : ∀ i, IsProbabilityMeasure (Q i)) (t : ℝ) :
    klDiv (joint α x Q) ((prior α x).prod (white E t)) =
      ∑ i, ENNReal.ofReal (α i) * klDiv ((Q i).map (fun y => y - x i)) (white E t) := by
  have : Nonempty ι := by by_contra! h; simp at hs
  have : IsProbabilityMeasure (prior α x) := prior_prob hα hs x
  obtain ⟨κ, hκ, hk⟩ := residual_exists hx hQ
  have hj : joint α x Q = prior α x ⊗ₘ κ := by
    ext1 s hsm
    rw [Measure.compProd_apply hsm, joint, prior, sum_apply,
      lintegral_finsetSum_measure]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_apply, lintegral_smul_measure, lintegral_dirac, hk i,
      Measure.map_apply (by fun_prop) hsm, Measure.map_apply (by fun_prop)
        (measurable_prodMk_left hsm)]
    rfl
  rw [hj, ← Measure.compProd_const, PartitionKL.kl_compProd, prior, lintegral_finsetSum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, Kernel.const_apply, hk]

/-- An optimizer family may only specify probability laws on the time
interval in use. Outside it, an arbitrary filler makes a total function. -/
def J (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1) (x : ι → E)
    (Q : ι → Measure E) : ProbabilityMeasure (E × E) := by
  classical
  refine ⟨if ∀ i, IsProbabilityMeasure (Q i) then joint α x Q else Measure.dirac (0, 0), ?_⟩
  split
  · exact joint_prob hα hs x (by assumption)
  · infer_instance

/-- Product of the same input prior with fresh white noise of variance t. -/
def R (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1) (x : ι → E)
    (t : ℝ) : ProbabilityMeasure (E × E) := by
  have : IsProbabilityMeasure (prior α x) := prior_prob hα hs x
  exact ⟨(prior α x).prod (white E t), inferInstance⟩

variable (E) in
/-- White output reference. -/
def G (v : ℝ) : ProbabilityMeasure E := ⟨white E v, inferInstance⟩

/-- The variational objective exactly equals the two extended KL terms
for the optimizer laws, including the factor a in the second coefficient. -/
theorem cost_eq (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1) (hx : Function.Injective x)
    (hQ : Admissible x Q) (a k v t : ℝ) :
    measureCost α x a k v t Q =
      ENNReal.ofReal a * D (output (J hα hs x Q), G E v) +
      ENNReal.ofReal (a * k) * D (J hα hs x Q, R hα hs x t) := by
  have hp : ∀ i, IsProbabilityMeasure (Q i) := fun i => (hQ i).1
  have he : (J hα hs x Q : Measure (E × E)) = joint α x Q := by
    simp [J, hp]
  simp only [D, output, ProbabilityMeasure.toMeasure_map, he]
  change measureCost α x a k v t Q =
    ENNReal.ofReal a * klDiv ((joint α x Q).map (fun p => p.1 + p.2)) (white E v) +
      ENNReal.ofReal (a * k) * klDiv (joint α x Q) ((prior α x).prod (white E t))
  rw [joint_output, joint_kl hα hs hx hp, measureCost]

/-- The realization field of an envelope path. Both KLs are proved
finite from the single extended-valued objective bound. -/
theorem realized {a k v t : ℝ} (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
    (hx : Function.Injective x) (hQ : Admissible x Q) (ha : 0 < a) (hk : 0 < k)
    (hfin : measureCost α x a k v t Q ≠ ∞) :
    D (output (J hα hs x Q), G E v) ≠ ∞ ∧ D (J hα hs x Q, R hα hs x t) ≠ ∞ ∧
      (measureCost α x a k v t Q).toReal =
        a * (D (output (J hα hs x Q), G E v)).toReal +
        a * k * (D (J hα hs x Q, R hα hs x t)).toReal := by
  rw [cost_eq hα hs hx hQ] at hfin ⊢
  obtain ⟨h₁, h₂⟩ := ENNReal.add_ne_top.mp hfin
  refine ⟨fun he => h₁ ?_, fun he => h₂ ?_, ?_⟩
  · rw [he, ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha).ne']
  · rw [he, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (mul_pos ha hk)).ne']
  · rw [ENNReal.toReal_add h₁ h₂, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal ha.le, ENNReal.toReal_ofReal (mul_pos ha hk).le]

/-- The output law under the independent residual tends weakly to the
convolution of the input prior with a standard Gaussian. -/
theorem weakOutput (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1) (x : ι → E) :
    Tendsto (fun t => output (R hα hs x t)) (𝓝[<] (1 : ℝ))
      (𝓝 (⟨prior α x ∗ stdGaussian E, by
        have : IsProbabilityMeasure (prior α x) := prior_prob hα hs x
        infer_instance⟩ : ProbabilityMeasure E)) := by
  have : IsProbabilityMeasure (prior α x) := prior_prob hα hs x
  let M : ProbabilityMeasure (E × E) := ⟨(prior α x).prod (stdGaussian E), inferInstance⟩
  have he (t : ℝ) :
      output (R hα hs x t) = M.map (fun p => p.1 + Real.sqrt t • p.2) := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((prior α x).prod (white E t)).map (fun p => p.1 + p.2) =
      ((prior α x).prod (stdGaussian E)).map (fun p => p.1 + Real.sqrt t • p.2)
    have h := Measure.map_prod_map (prior α x) (stdGaussian E) measurable_id
      (show Measurable (fun z : E => Real.sqrt t • z) by fun_prop)
    rw [Measure.map_id] at h
    rw [white, h, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  simp_rw [he]
  exact (reference_limits M measurable_fst measurable_snd 0).1

variable (E) in
/-- Weak convergence of the Gaussian output reference at the endpoint. -/
theorem weakReference (m : ℝ) :
    Tendsto (fun t => G E (m + t)) (𝓝[<] (1 : ℝ)) (𝓝 (G E (1 + m))) := by
  let M : ProbabilityMeasure E := ⟨stdGaussian E, inferInstance⟩
  exact (reference_limits M (X := fun _ => (0 : E)) measurable_const measurable_id m).2

end
end TIN.FiniteKernel
