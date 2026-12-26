import TIN.EntropyKL
import Mathlib.Probability.Kernel.CondDistrib

/-!
# Changing the conditional Gaussian mean in the finite approximation

Translate a noise law by the error between the original input and its
finite approximation. Translation does not change the log density with
respect to volume at corresponding points. Against a white Gaussian the
log density gains a linear term and a constant. Integration kills the
linear term for conditionally centered noise. Singular laws and infinite
divergence are allowed in the extended-real statement.
-/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal RealInnerProductSpace

namespace TIN.Competitor
noncomputable section

open KernelDPI EntropyKL

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {v : ℝ} {μ : Measure E} [IsProbabilityMeasure μ]

/-- The Gaussian likelihood ratio for a translated law, pulled back
to the original probability space. -/
theorem llr_shift (hv : 0 < v) (ha : μ ≪ white E v) (d : E) :
    μ.map (fun n => n + d) ≪ white E v ∧
    ∀ᵐ n ∂μ, llr (μ.map (fun n => n + d)) (white E v) (n + d) =
      llr μ (white E v) n + (2 * ⟪d, n⟫ + ‖d‖ ^ 2) / (2 * v) := by
  have he : MeasurableEmbedding (fun n => n + d) :=
    (MeasurableEquiv.addRight d).measurableEmbedding
  have hi := integrable_exp_quadratic (E := E) (by positivity : 0 < 1 / (2 * v))
  rw [white_eq_tilted hv] at ha ⊢
  have h := ha.trans (tilted_absolutelyContinuous _ _)
  have ht := h.map he.measurable
  have hr := he.rnDeriv_map μ (volume : Measure E)
  rw [Measure.IsAddRightInvariant.map_add_right_eq_self (μ := (volume : Measure E)) d] at ht hr
  refine ⟨ht.trans (absolutelyContinuous_tilted hi), ?_⟩
  filter_upwards [h.ae_le hr, llr_tilted_right h hi,
    ae_of_ae_map he.measurable.aemeasurable (llr_tilted_right ht hi)] with n hn h₁ h₂
  rw [h₂, h₁, llr, hn, llr]
  unfold quadratic
  rw [norm_add_sq_real, real_inner_comm n d]
  ring

/-- The exact cost increment for arbitrary mean. A first moment suffices
for this formula because the quadratic terms cancel pointwise. -/
theorem klDiv_shift_finite (hv : 0 < v) (hi : Integrable (fun n => n) μ)
    (hf : klDiv μ (white E v) ≠ ∞) (d : E) :
    klDiv (μ.map (fun n => n + d)) (white E v) ≠ ∞ ∧
    (klDiv (μ.map (fun n => n + d)) (white E v)).toReal =
      (klDiv μ (white E v)).toReal + (2 * ⟪d, ∫ n, n ∂μ⟫ + ‖d‖ ^ 2) / (2 * v) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hT : Measurable (fun n => n + d) := by fun_prop
  have : IsProbabilityMeasure (μ.map (fun n => n + d)) := by infer_instance
  obtain ⟨ha, hl⟩ := klDiv_ne_top_iff.mp hf
  obtain ⟨ha', he⟩ := llr_shift hv ha d
  have hm := (measurable_llr (μ.map (fun n => n + d)) (white E v)).aestronglyMeasurable
    (μ := μ.map (fun n => n + d))
  have hc : Integrable (fun n => 2 * ⟪d, n⟫) μ :=
    (hi.const_inner d).const_mul 2
  have hx : Integrable (fun n => (2 * ⟪d, n⟫ + ‖d‖ ^ 2) / (2 * v)) μ :=
    (hc.add (integrable_const _)).div_const _
  refine ⟨klDiv_ne_top ha' ((integrable_map_measure hm hT.aemeasurable).mpr
    ((hl.add hx).congr (Filter.EventuallyEq.symm he))), ?_⟩
  rw [toReal_klDiv_of_measure_eq ha' (by simp), toReal_klDiv_of_measure_eq ha (by simp),
    integral_map hT.aemeasurable hm, integral_congr_ae he, integral_add hl hx,
    integral_div, integral_add hc (integrable_const _), integral_const_mul, integral_inner hi]
  simp

/-- A shift of a centered law increases the divergence by the squared
displacement over twice the variance. This includes infinite KL, without
taking its real part. -/
theorem klDiv_shift (hv : 0 < v) (hi : Integrable (fun n => ‖n‖ ^ 2) μ)
    (hm : (∫ n, n ∂μ) = 0) (d : E) :
    klDiv (μ.map (fun n => n + d)) (white E v) =
      klDiv μ (white E v) + ENNReal.ofReal (‖d‖ ^ 2 / (2 * v)) := by
  have h₁ : Integrable (fun n => n) μ :=
    ((memLp_two_iff_integrable_sq_norm (by fun_prop : AEStronglyMeasurable
      (fun n => n) μ)).mpr hi).integrable (by norm_num)
  by_cases hf : klDiv μ (white E v) = ∞
  · rw [hf, top_add]
    by_contra hn
    have : IsProbabilityMeasure (μ.map (fun n => n + d)) := by infer_instance
    have h₂ : Integrable (fun n => n) (μ.map (fun n => n + d)) := by
      rw [integrable_map_measure (by fun_prop) (by fun_prop)]
      exact h₁.add (integrable_const _)
    have hh := (klDiv_shift_finite hv h₂ hn (-d)).1
    rw [Measure.map_map (by fun_prop) (by fun_prop)] at hh
    exact hh (by simpa [Function.comp_def] using hf)
  obtain ⟨hf', he⟩ := klDiv_shift_finite hv h₁ hf d
  apply (ENNReal.toReal_eq_toReal_iff' hf' (ENNReal.add_ne_top.mpr
    ⟨hf, ENNReal.ofReal_ne_top⟩)).mp
  rw [he, hm, inner_zero_right, mul_zero, zero_add,
    ENNReal.toReal_add hf ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)]

variable {Ω : Type*} [MeasurableSpace Ω] {M : Measure Ω}

/-- The pointwise identity for a regular conditional noise law `K x`.
It applies to the displacement `d x = x - c (a x)` of any partition. -/
theorem klDiv_shift_ae (K : Kernel Ω E) [IsMarkovKernel K] (hv : 0 < v)
    (hi : ∀ᵐ x ∂M, Integrable (fun n => ‖n‖ ^ 2) (K x))
    (hm : ∀ᵐ x ∂M, (∫ n, n ∂K x) = 0) (d : Ω → E) :
    ∀ᵐ x ∂M, klDiv ((K x).map (fun n => n + d x)) (white E v) =
      klDiv (K x) (white E v) + ENNReal.ofReal (‖d x‖ ^ 2 / (2 * v)) := by
  filter_upwards [hi, hm] with x hx hmx
  exact klDiv_shift hv hx hmx (d x)

section Conditional

variable [IsFiniteMeasure M] [StandardBorelSpace E] {X N Y : Ω → E}

/-- Square integrability and zero conditional expectation pass to almost
all fibers of the regular conditional distribution. -/
theorem conditional_moments (hX : Measurable X) (hi : MemLp N 2 M)
    (hm : M[N | (inferInstance : MeasurableSpace E).comap X] =ᵐ[M] 0) :
    (∀ᵐ x ∂M.map X, Integrable (fun n => ‖n‖ ^ 2) (condDistrib N X M x)) ∧
    (∀ᵐ x ∂M.map X, (∫ n, n ∂condDistrib N X M x) = 0) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hN := hi.aestronglyMeasurable.aemeasurable
  have h₂ := (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp hi
  have hp : Integrable (fun p : E × E => ‖p.2‖ ^ 2) (M.map fun w => (X w, N w)) := by
    rw [integrable_map_measure (by fun_prop) (hX.aemeasurable.prodMk hN)]
    exact h₂
  refine ⟨hp.condDistrib_ae_map hX.aemeasurable hN, ?_⟩
  have he := condExp_ae_eq_integral_condDistrib' hX (hi.integrable (by norm_num))
  have hmeas : Measurable (fun x => ∫ n, n ∂condDistrib N X M x) :=
    (StronglyMeasurable.integral_kernel (κ := condDistrib N X M)
      (show StronglyMeasurable (fun n : E => n) from stronglyMeasurable_id)).measurable
  exact (ae_map_iff hX.aemeasurable (measurableSet_eq_fun hmeas measurable_const)).mpr
    (he.symm.trans hm)

/-- Gaussian change of mean for the actual conditional noise law given
the unquantized signal. The approximation need not be a conditional mean
for this equality. -/
theorem condDistrib_shift (hv : 0 < v) (hX : Measurable X) (hi : MemLp N 2 M)
    (hm : M[N | (inferInstance : MeasurableSpace E).comap X] =ᵐ[M] 0) (d : E → E) :
    ∀ᵐ x ∂M.map X,
      klDiv ((condDistrib N X M x).map (fun n => n + d x)) (white E v) =
        klDiv (condDistrib N X M x) (white E v) + ENNReal.ofReal (‖d x‖ ^ 2 / (2 * v)) := by
  obtain ⟨hi', hm'⟩ := conditional_moments hX hi hm
  exact klDiv_shift_ae _ hv hi' hm' d

/-- The martingale constraint in the weighted comparison centers `N = Y-X`.
Taking `A` to be the quantized signal then gives the required competitor. -/
theorem physical_shift (hv : 0 < v) (hX : Measurable X)
    (hiX : MemLp X 2 M) (hiY : MemLp Y 2 M)
    (hm : M[Y | (inferInstance : MeasurableSpace E).comap X] =ᵐ[M] X)
    (A : E → E) :
    ∀ᵐ x ∂M.map X,
      klDiv ((condDistrib (Y - X) X M x).map (fun n => n + (x - A x))) (white E v) =
        klDiv (condDistrib (Y - X) X M x) (white E v) +
          ENNReal.ofReal (‖x - A x‖ ^ 2 / (2 * v)) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have h₁ := hiX.integrable (by norm_num)
  have h₂ := hiY.integrable (by norm_num)
  have hself := condExp_of_stronglyMeasurable hX.comap_le
    (Measurable.of_comap_le le_rfl).stronglyMeasurable h₁
  refine condDistrib_shift hv hX (hiY.sub hiX) ?_ (fun x => x - A x)
  refine (condExp_sub h₂ h₁ _).trans ?_
  rw [hself]
  filter_upwards [hm] with w hw
  simp [hw]

/-- Translating the conditional noise and retaining just the partition
label gives precisely the joint law of this label with the physical
residual. The output `Y` itself is unchanged. -/
theorem physical_joint {I : Type*} [MeasurableSpace I] {a : E → I} {A : E → E}
    (hX : Measurable X) (hY : AEMeasurable Y M) (ha : Measurable a) (hA : Measurable A) :
    ((M.map X) ⊗ₘ condDistrib (Y - X) X M).map
        (fun p => (a p.1, p.2 + (p.1 - A p.1))) =
      M.map (fun w => (a (X w), Y w - A (X w))) := by
  have hN : AEMeasurable (Y - X) M := hY.sub hX.aemeasurable
  rw [compProd_map_condDistrib hX.aemeasurable hN,
    AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hX.aemeasurable.prodMk hN)]
  simp [Function.comp_def, sub_add_sub_cancel]

end Conditional

/-- The displacement energy in the kernel calculation is the mean
squared error on the original probability space, with the sign used in
`Comparison.Approximation.change`. -/
theorem physical_mse {X : Ω → E} {A : E → E} (M : Measure Ω)
    (hX : Measurable X) (hA : Measurable A) :
    (∫ x, ‖x - A x‖ ^ 2 ∂M.map X) = ∫ w, ‖A (X w) - X w‖ ^ 2 ∂M := by
  rw [integral_map hX.aemeasurable (by fun_prop)]
  simp_rw [norm_sub_rev]

end
end TIN.Competitor
