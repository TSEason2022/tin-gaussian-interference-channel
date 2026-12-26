import TIN.EntropyKL
import TIN.Spectrum
import Mathlib.LinearAlgebra.SesquilinearForm.Star
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Differential entropy of real Gaussian blocks

We transport the Radon–Nikodym derivative with respect to Lebesgue measure
through an invertible affine map. The resulting log-determinant identity
applies at the two receivers even for singular input covariances, since
the independent noise makes the output and disturbance nondegenerate.
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace TIN.GaussianDet

open EntropyKL KernelDPI
noncomputable section

section Transformation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ]

/-- Finiteness of a differential entropy integral, with absolute continuity
included to preclude a singular component. -/
def FiniteEntropy (ρ : Measure E) : Prop :=
  ρ ≪ volume ∧ Integrable (llr ρ volume) ρ

theorem FiniteEntropy.integrable (h : FiniteEntropy μ) :
    Integrable (fun x ↦ density μ x * Real.log (density μ x)) volume :=
  (integrable_rnDeriv_mul_log_iff h.1).mpr h.2

/-- The Jacobian correction follows from the actual likelihood ratio of
the pushforward. Here the pushforward of volume is c times volume. -/
theorem entropy_map (h : FiniteEntropy μ) {f : E → E} (hf : MeasurableEmbedding f)
    {c : ℝ} (hc : 0 < c)
    (hvol : Measure.map f volume = ENNReal.ofReal c • volume) :
    FiniteEntropy (μ.map f) ∧ entropy (μ.map f) = entropy μ - Real.log c := by
  have hac : μ.map f ≪ volume := by
    have hm := hf.absolutelyContinuous_map h.1
    rw [hvol] at hm
    exact hm.trans Measure.smul_absolutelyContinuous
  have he : (fun x ↦ llr (μ.map f) volume (f x)) =ᵐ[μ]
      fun x ↦ llr μ volume x + Real.log c := by
    have h1 := h.1.ae_le (hf.rnDeriv_map μ volume)
    have h2 := llr_smul_right hac (ENNReal.ofReal c) (by positivity)
      ENNReal.ofReal_ne_top
    rw [← hvol, ENNReal.toReal_ofReal hc.le] at h2
    filter_upwards [h1, ae_of_ae_map hf.measurable.aemeasurable h2] with x hx hy
    exact (sub_eq_iff_eq_add.mp (hy.symm.trans (congrArg
      (fun v : ℝ≥0∞ ↦ Real.log v.toReal) hx)))
  refine ⟨⟨hac, hf.integrable_map_iff.mpr ((h.2.add (integrable_const _)).congr he.symm)⟩, ?_⟩
  unfold entropy density
  rw [integral_rnDeriv_mul_log hac, integral_rnDeriv_mul_log h.1, hf.integral_map,
    integral_congr_ae he, integral_add h.2 (integrable_const _)]
  simp [sub_eq_add_neg, add_comm]

/-- Change of differential entropy under an invertible real affine map. -/
theorem entropy_affine (h : FiniteEntropy μ) (b : E) {L : E →ₗ[ℝ] E}
    (hL : LinearMap.det L ≠ 0) :
    FiniteEntropy (μ.map (fun x ↦ b + L x)) ∧
      entropy (μ.map (fun x ↦ b + L x)) = entropy μ + Real.log |LinearMap.det L| := by
  have hl : MeasurableEmbedding L :=
    (L.equivOfDetNeZero hL).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hf : MeasurableEmbedding (fun x ↦ b + L x) :=
    (MeasurableEquiv.addLeft b).measurableEmbedding.comp hl
  have hm : Measure.map (fun x ↦ b + L x) volume =
      ENNReal.ofReal |(LinearMap.det L)⁻¹| • volume := by
    change Measure.map ((fun x ↦ b + x) ∘ L) volume = _
    rw [← Measure.map_map (measurable_const_add b) hl.measurable,
      Measure.map_linearMap_addHaar_eq_smul_addHaar volume hL,
      Measure.map_smul _ (measurable_const_add b).aemeasurable, (measurePreserving_add_left volume b).map_eq]
  simpa only [abs_inv, Real.log_inv, sub_neg_eq_add] using
    entropy_map h hf (abs_pos.mpr (inv_ne_zero hL)) hm

theorem finiteEntropy_standard : FiniteEntropy (stdGaussian E) := by
  have h := white_matched (E := E) one_pos
  rw [white_one] at h
  exact ⟨h.ac, (integrable_rnDeriv_mul_log_iff h.ac).mp h.entropy_int⟩

end Transformation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A C : Matrix ι ι ℝ} {a b : EuclideanSpace ℝ ι}

/-- The nondegenerate Gaussian entropy formula, with integrability.
The covariance square root supplies an invertible linear transport and
its determinant squared is exactly the covariance determinant. -/
theorem entropy_multivariateGaussian (a : EuclideanSpace ℝ ι) (hA : A.PosDef) :
    FiniteEntropy (multivariateGaussian a A) ∧
      entropy (multivariateGaussian a A) =
        standardEntropy (Fintype.card ι) + Real.log A.det / 2 := by
  let L := toEuclideanLin (CFC.sqrt A)
  have hdet : LinearMap.det L = (CFC.sqrt A).det := by
    rw [show L = toEuclideanLin (CFC.sqrt A) from rfl,
      toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
  have hsq : (LinearMap.det L) ^ 2 = A.det := by
    rw [hdet, pow_two, ← Matrix.det_mul, CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
  have hL : LinearMap.det L ≠ 0 := fun he ↦ by
    rw [he, zero_pow (by decide)] at hsq
    exact hA.det_pos.ne hsq
  have h := entropy_affine finiteEntropy_standard a hL
  rw [entropy_stdGaussian, finrank_euclideanSpace, Real.log_abs] at h
  rw [← hsq, Real.log_pow]
  simpa using! h

/-- Independent Gaussian vectors add by convolution, including singular laws. -/
theorem conv_gaussian (a b : EuclideanSpace ℝ ι)
    (hA : A.PosSemidef) (hC : C.PosSemidef) :
    multivariateGaussian a A ∗ multivariateGaussian b C =
      multivariateGaussian (a + b) (A + C) := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_conv, charFun_multivariateGaussian hA, charFun_multivariateGaussian hC,
    charFun_multivariateGaussian (hA.add hC), ← Complex.exp_add, inner_add_right,
    add_mulVec, dotProduct_add]
  push_cast
  ring_nf

/-- A signed gain rescales the mean by g and the covariance by its square. -/
theorem map_gaussian (g : ℝ) (a : EuclideanSpace ℝ ι) (hA : A.PosSemidef) :
    (multivariateGaussian a A).map (fun x ↦ g • x) =
      multivariateGaussian (g • a) (g ^ 2 • A) := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_map_smul, charFun_multivariateGaussian hA,
    charFun_multivariateGaussian (hA.smul (sq_nonneg g)), real_inner_smul_left,
    real_inner_smul_right, WithLp.ofLp_smul, mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_mulVec, dotProduct_smul]
  simp only [smul_eq_mul]
  push_cast
  ring_nf

theorem noisy_gaussian (g : ℝ) (b : EuclideanSpace ℝ ι) (hC : C.PosSemidef) :
    noisy g (multivariateGaussian b C) =
      multivariateGaussian (g • b) (1 + g ^ 2 • C) := by
  rw [noisy, map_gaussian g b hC, ← multivariateGaussian_zero_one,
    conv_gaussian _ _ (hC.smul (sq_nonneg g)) PosSemidef.one, add_zero, add_comm]

theorem output_gaussian (g : ℝ) (a b : EuclideanSpace ℝ ι)
    (hA : A.PosSemidef) (hC : C.PosSemidef) :
    multivariateGaussian a A ∗ noisy g (multivariateGaussian b C) =
      multivariateGaussian (a + g • b) (1 + A + g ^ 2 • C) := by
  rw [noisy_gaussian g b hC, conv_gaussian _ _ hA (PosSemidef.one.add (hC.smul (sq_nonneg g))),
    ← add_assoc, add_comm A 1]

/-- Each of the two entropies is finite even if either input is singular. -/
theorem receiver (g : ℝ) (a b : EuclideanSpace ℝ ι)
    (hA : A.PosSemidef) (hC : C.PosSemidef) :
    let V := noisy g (multivariateGaussian b C)
    let Y := multivariateGaussian a A ∗ V
    FiniteEntropy Y ∧ FiniteEntropy V ∧
      entropy Y - entropy V =
        (Real.log (1 + A + g ^ 2 • C).det - Real.log (1 + g ^ 2 • C).det) / 2 := by
  dsimp only
  rw [output_gaussian g a b hA hC, noisy_gaussian g b hC]
  have hv := entropy_multivariateGaussian (g • b)
    (PosDef.one.add_posSemidef (hC.smul (sq_nonneg g)))
  have hy := entropy_multivariateGaussian (a + g • b)
    ((PosDef.one.add_posSemidef hA).add_posSemidef (hC.smul (sq_nonneg g)))
  refine ⟨hy.1, hv.1, ?_⟩
  rw [hy.2, hv.2]
  ring

/-- The block power includes the squared norm of the mean. -/
theorem power (a : EuclideanSpace ℝ ι) (hA : A.PosSemidef) :
    (∫ x, ‖x‖ ^ 2 ∂multivariateGaussian a A) = A.trace + ‖a‖ ^ 2 := by
  have hmem (i : ι) : MemLp (fun x : EuclideanSpace ℝ ι ↦ x i) 2
      (multivariateGaussian a A) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp'
      (IsGaussian.memLp_two_id (μ := multivariateGaussian a A))
  have hi (i : ι) :
      (∫ x, x i ^ 2 ∂multivariateGaussian a A) = A i i + a i ^ 2 := by
    have hv := variance_eval_multivariateGaussian (μ := a) hA i
    rw [variance_eq_sub (hmem i), ← EuclideanSpace.coe_proj,
      ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id,
      integral_id_multivariateGaussian] at hv
    exact sub_eq_iff_eq_add.mp hv
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum _ (fun i _ ↦ (hmem i).integrable_sq)]
  simp_rw [hi, Finset.sum_add_distrib]
  rfl

/-- Any Gaussian law is included, whether or not it has a density.
The covariance matrix represents the covariance form on the standard basis. -/
theorem gaussian_representation (μ : Measure (EuclideanSpace ℝ ι)) [IsGaussian μ] :
    ∃ (a : EuclideanSpace ℝ ι) (A : Matrix ι ι ℝ),
      A.PosSemidef ∧ μ = multivariateGaussian a A := by
  let e := (EuclideanSpace.basisFun ι ℝ).toBasis
  let A := LinearMap.toMatrix₂ e e (covarianceBilin μ).toBilinForm
  have hA : A.PosSemidef :=
    (LinearMap.isPosSemidef_iff_posSemidef_toMatrix e).mp
      (LinearMap.BilinForm.isPosSemidef_iff.mp (isPosSemidef_covarianceBilin (μ := μ)))
  refine ⟨∫ x, x ∂μ, A, hA, ?_⟩
  apply IsGaussian.ext
  · simp
  rw [← ContinuousLinearMap.toBilinForm_inj]
  refine LinearMap.BilinForm.ext_basis e fun i j ↦ ?_
  rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
    covarianceBilin_multivariateGaussian hA]
  simp [A, e, LinearMap.toMatrix₂_apply]

/-- The two interference links may have different signs. -/
theorem block_sum (g₁ g₂ : ℝ) (a b : EuclideanSpace ℝ ι)
    (hA : A.PosSemidef) (hC : C.PosSemidef) :
    (channelBlock (multivariateGaussian a A) (multivariateGaussian b C) g₁ g₂).sumI =
      ((Real.log (1 + A + g₂ ^ 2 • C).det - Real.log (1 + g₂ ^ 2 • C).det) +
       (Real.log (1 + C + g₁ ^ 2 • A).det - Real.log (1 + g₁ ^ 2 • A).det)) / 2 := by
  simp only [channelBlock, block, Deficits.Block.sumI, Deficits.I,
    (receiver g₂ a b hA hC).2.2, (receiver g₁ b a hC hA).2.2, add_div]

/-- The universal Gaussian test for independent input laws. Convolution
encodes independence and the energy bounds are on the actual second moments. -/
def EntropyBound (P g₁ g₂ : ℝ) : Prop :=
  ∀ (m : ℕ) (μ ν : Measure (EuclideanSpace ℝ (Fin m))), IsGaussian μ → IsGaussian ν →
    (∫ x, ‖x‖ ^ 2 ∂μ) ≤ m * P → (∫ x, ‖x‖ ^ 2 ∂ν) ≤ m * P →
    (channelBlock μ ν g₁ g₂).sumI ≤
      m * Real.log (Gaussian.S P (g₁ ^ 2) / Gaussian.B P (g₁ ^ 2))

/-- Proposition 1 in terms of the differential entropies of the actual
output and disturbance laws. Nonzero input means consume power without
changing any of the four entropies. -/
theorem entropy_bound_iff {P g₁ g₂ : ℝ} (hP : 0 < P) (hg : g₂ ^ 2 = g₁ ^ 2) :
    EntropyBound P g₁ g₂ ↔ 0 ≤ Gaussian.J P (g₁ ^ 2) := by
  refine Iff.trans ?_ (Spectrum.logdet_bound_iff hP (sq_nonneg g₁))
  constructor
  · intro h m A C hA hC h1 h2
    have hm := h m (multivariateGaussian 0 A) (multivariateGaussian 0 C)
      inferInstance inferInstance
      (by simpa [power _ hA] using h1) (by simpa [power _ hC] using h2)
    rw [block_sum _ _ _ _ hA hC, hg] at hm
    exact hm
  · intro h m μ ν hμ hν h1 h2
    obtain ⟨a, A, hA, rfl⟩ := gaussian_representation μ
    obtain ⟨b, C, hC, rfl⟩ := gaussian_representation ν
    rw [power _ hA] at h1
    rw [power _ hC] at h2
    rw [block_sum _ _ _ _ hA hC, hg]
    exact h m A C hA hC ((le_add_of_nonneg_right (sq_nonneg _)).trans h1)
      ((le_add_of_nonneg_right (sq_nonneg _)).trans h2)

end
end TIN.GaussianDet
