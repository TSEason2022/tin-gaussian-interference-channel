import TIN.AdditiveMI
import TIN.MatrixMI

/-!
# Finite Gaussian mixtures and mutual information

The finite input puts mass pᵢ on each location aᵢ. Locations may coincide.
The output law has density given by the Gaussian mixture with the same
normalizer as the noise. Taking log densities and integrating gives the
functional differentiated in MatrixMI. The last step identifies it with
the KL divergence of the joint law from the product of its marginals.
-/

namespace TIN.MatrixKL

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
open MatrixMI EntropyKL AdditiveMI

noncomputable section

variable {ι E : Type*} [Fintype ι] [MeasurableSpace E]

/-- Law of the noiseless finite signal, retaining any repeated locations. -/
def law (p : ι → ℝ) (a : ι → E) : Measure E :=
  ∑ i, ENNReal.ofReal (p i) • Measure.dirac (a i)

variable {p : ι → ℝ}

theorem law_prob (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (a : ι → E) :
    IsProbabilityMeasure (law p a) := by
  constructor
  simp only [law, sum_apply, smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (hp i).le), h1, ENNReal.ofReal_one]

theorem map_law {F : Type*} [MeasurableSpace F] (p : ι → ℝ) (a : ι → E)
    {f : E → F} (hf : Measurable f) :
    (law p a).map f = law p (fun i ↦ f (a i)) := by
  simp only [law, ← Measure.mapₗ_apply_of_measurable hf, map_sum, map_smul]
  simp only [Measure.mapₗ_apply_of_measurable hf, Measure.map_dirac' hf]

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- Condition on the finite signal before adding an independent disturbance. -/
theorem law_conv (p : ι → ℝ) (a : ι → E) (V : Measure E) [IsProbabilityMeasure V] :
    law p a ∗ V =
      ∑ i, ENNReal.ofReal (p i) • V.map (fun z ↦ a i + z) := by
  rw [law, Measure.conv, ← Measure.sum_fintype, Measure.prod_sum_left,
    Measure.map_sum (by fun_prop), Measure.sum_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Measure.prod_smul_left, Measure.map_smul _ (by fun_prop)]
  exact congrArg (ENNReal.ofReal (p i) • ·) (Measure.dirac_conv (a i) V)

variable (E) in
/-- Lebesgue normalizer of a standard Gaussian in the observation space. -/
def normalizer : ℝ := (2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2)

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem normalizer_pos : 0 < normalizer E := by unfold normalizer; positivity

theorem noise_density :
    stdGaussian E = (volume : Measure E).withDensity
      (fun z ↦ ENNReal.ofReal (likelihood z / normalizer E)) := by
  rw [← KernelDPI.white_one, white_withDensity one_pos]
  congr 1
  funext z
  simp only [mul_one, likelihood, quadratic, normalizer]
  ring_nf

theorem translated_density (v : E) :
    (stdGaussian E).map (fun z ↦ v + z) = (volume : Measure E).withDensity
      (fun y ↦ ENNReal.ofReal (likelihood (y - v) / normalizer E)) := by
  rw [noise_density]
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [lintegral_map hf (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (by unfold likelihood; fun_prop)
      (by exact hf.comp (measurable_const_add v)),
    lintegral_withDensity_eq_lintegral_mul _ (by unfold likelihood; fun_prop) hf]
  conv_rhs => rw [← lintegral_add_left_eq_self _ v]
  simp only [Pi.mul_apply, add_sub_cancel_left]

/-- The output density is the normalized finite Gaussian mixture. -/
theorem output_density (hp : ∀ i, 0 < p i) (a : ι → E) :
    law p a ∗ stdGaussian E = (volume : Measure E).withDensity
      (fun y ↦ ENNReal.ofReal (mix p a y / normalizer E)) := by
  let F (i : ι) : E → ℝ≥0∞ :=
    ENNReal.ofReal (p i) • (fun y ↦ ENNReal.ofReal (likelihood (y - a i) / normalizer E))
  have hm (i : ι) : Measurable (F i) := by
    simp only [F, Pi.smul_def, smul_eq_mul, likelihood]
    fun_prop
  have he : (fun y ↦ ENNReal.ofReal (mix p a y / normalizer E)) = ∑' i, F i := by
    rw [tsum_fintype]
    funext y
    simp only [mix, Finset.sum_div, Finset.sum_apply, F, Pi.smul_apply, smul_eq_mul]
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ =>
      div_nonneg (mul_pos (hp i) (likelihood_pos _)).le normalizer_pos.le)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_div_assoc, ENNReal.ofReal_mul (hp i).le]
  rw [he, withDensity_tsum hm, Measure.sum_fintype, law_conv]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  unfold F
  rw [translated_density, withDensity_smul' _ _ ENNReal.ofReal_ne_top]

def logNoise (z : E) : ℝ := -‖z‖ ^ 2 / 2 - Real.log (normalizer E)
def logOutput (p : ι → ℝ) (a : ι → E) (y : E) : ℝ :=
  Real.log (mix p a y) - Real.log (normalizer E)

theorem logNoise_integrable : Integrable logNoise (stdGaussian E) :=
  (stdGaussian_power.1.neg.div_const 2).sub (integrable_const _)

/-- Relate a normalized positive density to the likelihood ratio used
for differential entropy, on a set of full probability. -/
private theorem llr_eq {ρ : Measure E} {f : E → ℝ} (hf : Measurable f)
    (hpos : ∀ x, 0 < f x)
    (h : ρ = (volume : Measure E).withDensity
      (fun x ↦ ENNReal.ofReal (f x / normalizer E))) :
    ρ ≪ volume ∧ llr ρ volume =ᵐ[ρ] (fun x ↦ Real.log (f x) - Real.log (normalizer E)) := by
  rw [h]
  have hm : Measurable (fun x ↦ ENNReal.ofReal (f x / normalizer E)) := by fun_prop
  have hac := withDensity_absolutelyContinuous (volume : Measure E)
    (fun x ↦ ENNReal.ofReal (f x / normalizer E))
  refine ⟨hac, hac.ae_eq ?_⟩
  filter_upwards [Measure.rnDeriv_withDensity volume hm] with x hx
  rw [llr, hx, ENNReal.toReal_ofReal (div_pos (hpos x) normalizer_pos).le,
    Real.log_div (hpos x).ne' normalizer_pos.ne']

theorem llr_noise :
    stdGaussian E ≪ volume ∧ llr (stdGaussian E) volume =ᵐ[stdGaussian E] logNoise := by
  have h := llr_eq (f := likelihood) (by unfold likelihood; fun_prop)
    likelihood_pos (noise_density (E := E))
  simpa only [likelihood, Real.log_exp] using! h

variable [Nonempty ι]

theorem llr_output (hp : ∀ i, 0 < p i) (a : ι → E) :
    law p a ∗ stdGaussian E ≪ volume ∧
      llr (law p a ∗ stdGaussian E) volume =ᵐ[law p a ∗ stdGaussian E] logOutput p a :=
  llr_eq (mix_continuous p a).measurable (mix_pos hp a) (output_density hp a)

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] [Nonempty ι] in
theorem logOutput_shift (p : ι → ℝ) (a : ι → E) (i : ι) (z : E) :
    logOutput p a (a i + z) = logNoise z - infoDensity p a i z := by
  unfold logOutput logNoise infoDensity
  rw [add_comm (a i) z]
  ring

/-- Integrate the log density one component at a time. Integrability of
the centered log ratio is supplied by its Gaussian quadratic bound. -/
theorem logOutput_integral (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (a : ι → E) :
    Integrable (logOutput p a) (law p a ∗ stdGaussian E) ∧
      (∫ y, logOutput p a y ∂(law p a ∗ stdGaussian E)) =
        (∫ z, logNoise z ∂stdGaussian E) - information p a := by
  have hm : Measurable (logOutput p a) :=
    (mix_continuous p a).measurable.log.sub measurable_const
  have hi (i : ι) : Integrable (logOutput p a)
      (ENNReal.ofReal (p i) • (stdGaussian E).map (fun z ↦ a i + z)) := by
    apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
    rw [integrable_map_measure hm.aestronglyMeasurable (by fun_prop)]
    simp only [Function.comp_def, logOutput_shift]
    exact logNoise_integrable.sub (density_integrable hp h1 a i)
  rw [law_conv]
  refine ⟨integrable_finsetSum_measure.mpr (fun i _ ↦ hi i), ?_⟩
  rw [integral_finsetSum_measure (fun i _ ↦ hi i)]
  have ht (i : ι) :
      (∫ y, logOutput p a y ∂(stdGaussian E).map (fun z ↦ a i + z)) =
        ∫ z, logOutput p a (a i + z) ∂stdGaussian E :=
    integral_map (measurable_const_add (a i)).aemeasurable hm.aestronglyMeasurable
  simp only [integral_smul_measure, ht, logOutput_shift, smul_eq_mul]
  have hz (i : ι) : (∫ z, logNoise z - infoDensity p a i z ∂stdGaussian E) =
      (∫ z, logNoise z ∂stdGaussian E) - ∫ z, infoDensity p a i z ∂stdGaussian E :=
    integral_sub logNoise_integrable (density_integrable hp h1 a i)
  simp only [hz, fun i ↦ ENNReal.toReal_ofReal (hp i).le, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, h1, one_mul, information]

/-- The information functional is the actual entropy increase caused by
adding the finite signal to white Gaussian noise. -/
theorem information_eq_entropy (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (a : ι → E) :
    information p a = entropy (law p a ∗ stdGaussian E) - entropy (stdGaussian E) := by
  let := law_prob hp h1 a
  obtain ⟨hZ, hz⟩ := llr_noise (E := E)
  obtain ⟨hY, hy⟩ := llr_output hp a
  unfold entropy density
  rw [integral_rnDeriv_mul_log hY, integral_rnDeriv_mul_log hZ, integral_congr_ae hy,
    integral_congr_ae hz, (logOutput_integral hp h1 a).2]
  ring

/-- The divergence defining mutual information is finite. Its real value
equals the log-likelihood integral used in the matrix derivative. -/
theorem information_eq_kl (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (a : ι → E) :
    mutualInfo (law p a) (stdGaussian E) ≠ ∞ ∧
      information p a = (mutualInfo (law p a) (stdGaussian E)).toReal := by
  let := law_prob hp h1 a
  obtain ⟨hZ, hz⟩ := llr_noise (E := E)
  obtain ⟨hY, hy⟩ := llr_output hp a
  obtain ⟨hf, he⟩ := mutualInfo_eq hZ hY (logNoise_integrable.congr hz.symm)
    ((logOutput_integral hp h1 a).1.congr hy.symm)
  exact ⟨hf, (information_eq_entropy hp h1 a).trans he.symm⟩

/-- The same identity with the KL divergence and its two marginals
displayed explicitly, before taking any real-valued projection. -/
theorem kl_eq_information (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (a : ι → E) :
    let J := joint (law p a) (stdGaussian E)
    klDiv J ((J.map Prod.fst).prod (J.map Prod.snd)) = ENNReal.ofReal (information p a) := by
  let := law_prob hp h1 a
  obtain ⟨hf, he⟩ := information_eq_kl hp h1 a
  dsimp only
  rw [joint_fst, joint_snd, he, ENNReal.ofReal_toReal hf]
  rfl

theorem information_nonneg (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (a : ι → E) :
    0 ≤ information p a := by
  rw [(information_eq_kl hp h1 a).2]
  exact ENNReal.toReal_nonneg

/-- The same equality for a gain applied to a finite input, including
zero or negative gains. -/
theorem scaled_entropy (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (x : ι → E) (g : ℝ) :
    information p (fun i ↦ g • x i) =
      entropy (KernelDPI.noisy g (law p x)) - entropy (stdGaussian E) := by
  rw [KernelDPI.noisy, map_law p x (measurable_const_smul g)]
  exact information_eq_entropy hp h1 _

section Source

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {f : X → E}

/-- Joint law before replacing the source by its channel mean. The map
from a source value to its mean need not be injective. -/
def sourceJoint (μ : Measure X) (f : X → E) : Measure (X × E) :=
  (μ.prod (stdGaussian E)).map fun z ↦ (z.1, f z.1 + z.2)

private theorem source_density (hf : Measurable f) :
    sourceJoint μ f = (μ.prod (volume : Measure E)).withDensity
      (fun z ↦ ENNReal.ofReal (likelihood (z.2 - f z.1) / normalizer E)) := by
  let T : X × E → X × E := fun z ↦ (z.1, f z.1 + z.2)
  have ht : MeasurePreserving T (μ.prod volume) (μ.prod volume) :=
    (MeasurePreserving.id μ).skew_product (g := fun x y ↦ f x + y)
      (by unfold Function.uncurry; fun_prop)
      (ae_of_all _ fun x ↦ (measurePreserving_add_left volume (f x)).map_eq)
  rw [sourceJoint, noise_density, prod_withDensity_right (by unfold likelihood; fun_prop)]
  refine Measure.ext_of_lintegral _ fun F hF ↦ ?_
  rw [lintegral_map hF ht.measurable,
    lintegral_withDensity_eq_lintegral_mul _ (by unfold likelihood; fun_prop)
      (by exact hF.comp ht.measurable),
    lintegral_withDensity_eq_lintegral_mul _ (by unfold likelihood; fun_prop) hF]
  conv_rhs => rw [← ht.lintegral_comp (by unfold likelihood; fun_prop)]
  simp only [T, Pi.mul_apply, add_sub_cancel_left]

private def ratio (p : ι → ℝ) (a : ι → E) (z : E × E) : ℝ≥0∞ :=
  ENNReal.ofReal (likelihood (z.2 - z.1) / mix p a z.2)

omit [Nonempty ι] in
private theorem ratio_measurable (p : ι → ℝ) (a : ι → E) :
    Measurable (ratio p a) := by
  have hm := (mix_continuous p a).measurable
  unfold ratio likelihood
  fun_prop

private theorem source_ratio (hp : ∀ i, 0 < p i) (a : ι → E) (hf : Measurable f) :
    sourceJoint μ f = (μ.prod (law p a ∗ stdGaussian E)).withDensity
      (ratio p a ∘ Prod.map f id) := by
  have ht : Measurable (ratio p a ∘ Prod.map f id) :=
    (ratio_measurable p a).comp (hf.prodMap measurable_id)
  have hm : Measurable (fun y ↦ ENNReal.ofReal (mix p a y / normalizer E)) := by
    have h := (mix_continuous p a).measurable
    fun_prop
  rw [source_density hf, output_density hp a, prod_withDensity_right hm,
    ← withDensity_mul _ (by exact hm.comp measurable_snd) ht]
  congr 1
  funext z
  change _ = ENNReal.ofReal (mix p a z.2 / normalizer E) *
    ENNReal.ofReal (likelihood (z.2 - f z.1) / mix p a z.2)
  rw [← ENNReal.ofReal_mul (div_pos (mix_pos hp a z.2) normalizer_pos).le]
  congr 1
  have h := (mix_pos hp a z.2).ne'
  field_simp

/-- Reduction of the source to its channel mean preserves the likelihood
ratio, hence also the divergence, even for a many-to-one channel matrix. -/
theorem source_kl (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (a : ι → E)
    (hf : Measurable f) (hm : μ.map f = law p a) :
    klDiv (sourceJoint μ f) (μ.prod (law p a ∗ stdGaussian E)) =
      mutualInfo (law p a) (stdGaussian E) := by
  let := law_prob hp h1 a
  have hs : IsProbabilityMeasure (sourceJoint μ f) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have ht : MeasurePreserving (Prod.map f (@id E))
      (μ.prod (law p a ∗ stdGaussian E)) ((law p a).prod (law p a ∗ stdGaussian E)) :=
    (show MeasurePreserving f μ (law p a) from ⟨hf, hm⟩).prod (MeasurePreserving.id _)
  have hJ := source_ratio (μ := μ) hp a hf
  have hK : joint (law p a) (stdGaussian E) =
      ((law p a).prod (law p a ∗ stdGaussian E)).withDensity (ratio p a) := by
    simpa only [Prod.map_id, Function.comp_id] using!
      source_ratio (μ := law p a) hp a (measurable_id (α := E))
  have hQ := withDensity_absolutelyContinuous (μ.prod (law p a ∗ stdGaussian E))
    (ratio p a ∘ Prod.map f id)
  have hR := withDensity_absolutelyContinuous ((law p a).prod (law p a ∗ stdGaussian E))
    (ratio p a)
  rw [← hJ] at hQ
  rw [← hK] at hR
  rw [mutualInfo, klDiv_eq_lintegral_klFun_of_ac hQ, klDiv_eq_lintegral_klFun_of_ac hR,
    ← ht.lintegral_comp (by fun_prop)]
  have hJ' := Measure.rnDeriv_withDensity (μ.prod (law p a ∗ stdGaussian E))
    ((ratio_measurable p a).comp ht.measurable)
  have hK' := Measure.rnDeriv_withDensity ((law p a).prod (law p a ∗ stdGaussian E))
    (ratio_measurable p a)
  rw [← hJ] at hJ'
  rw [← hK] at hK'
  refine lintegral_congr_ae ?_
  filter_upwards [hJ', ht.quasiMeasurePreserving.ae hK'] with z hz hw
  rw [hz, hw]
  rfl

omit [IsProbabilityMeasure μ] in
theorem source_fst (hf : Measurable f) : (sourceJoint μ f).map Prod.fst = μ := by
  rw [sourceJoint, Measure.map_map measurable_fst (by fun_prop)]
  exact measurePreserving_fst.map_eq

omit [IsProbabilityMeasure μ] in
theorem source_snd (hf : Measurable f) :
    (sourceJoint μ f).map Prod.snd = μ.map f ∗ stdGaussian E := by
  have h := Measure.map_prod_map μ (stdGaussian E) hf measurable_id
  rw [Measure.map_id] at h
  rw [sourceJoint, Measure.map_map measurable_snd (by fun_prop), Measure.conv, h,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- The actual mutual information between a source and its noisy image.
Only the distribution of the noiseless image needs to be finite. -/
theorem source_information (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (a : ι → E)
    (hf : Measurable f) (hm : μ.map f = law p a) :
    let J := sourceJoint μ f
    let D := klDiv J ((J.map Prod.fst).prod (J.map Prod.snd))
    D ≠ ∞ ∧ information p a = D.toReal := by
  dsimp only
  rw [source_fst hf, source_snd hf, hm, source_kl hp h1 a hf hm]
  exact information_eq_kl hp h1 a

end Source

section MatrixChannel
open Matrix

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The input here is the original vector xᵢ and the observation is
A xᵢ + Z. In particular the matrix can have a nontrivial kernel. -/
def matrixMutualInfo (p : ι → ℝ) (x : ι → n → ℝ) (A : Matrix m n ℝ) : ℝ≥0∞ :=
  let J := sourceJoint (law p x) (fun v ↦ WithLp.toLp 2 (A *ᵥ v))
  klDiv J ((J.map Prod.fst).prod (J.map Prod.snd))

theorem matrixInfo_eq (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    (x : ι → n → ℝ) (A : Matrix m n ℝ) :
    matrixMutualInfo p x A ≠ ∞ ∧ matrixInfo p x A = (matrixMutualInfo p x A).toReal := by
  let := law_prob hp h1 x
  have hf : Measurable (fun v ↦ WithLp.toLp 2 (A *ᵥ v)) := by
    unfold Matrix.mulVec dotProduct
    fun_prop
  exact source_information hp h1 (means A x) hf (map_law p x hf)

/-- Directional derivative of the joint-vs-product divergence itself. -/
theorem matrix_deriv (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    (x : ι → n → ℝ) (A B : Matrix m n ℝ) :
    HasDerivAt (fun t : ℝ ↦ (matrixMutualInfo p x (A + t • B)).toReal)
      (trace ((A * errorMatrix p A x)ᵀ * B)) 0 := by
  simp_rw [← fun M : Matrix m n ℝ ↦ (matrixInfo_eq hp h1 x M).2]
  exact MatrixMI.matrix_deriv hp h1 x A B

open scoped Matrix.Norms.Operator

/-- The full Fréchet derivative, evaluated on an arbitrary perturbation. -/
theorem matrix_gradient (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    (x : ι → n → ℝ) (A : Matrix m n ℝ) :
    DifferentiableAt ℝ (fun M ↦ (matrixMutualInfo p x M).toReal) A ∧
      ∀ B, fderiv ℝ (fun M ↦ (matrixMutualInfo p x M).toReal) A B =
        trace ((A * errorMatrix p A x)ᵀ * B) := by
  simp_rw [← fun M : Matrix m n ℝ ↦ (matrixInfo_eq hp h1 x M).2]
  exact ⟨MatrixMI.matrix_diff hp h1 x A, MatrixMI.matrix_fderiv hp h1 x A⟩

/-- The factor one half in the real Gram derivative now applies to the
mutual information defined directly from the physical joint law. -/
theorem gram_path (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (x : ι → n → ℝ)
    {A : ℝ → Matrix n n ℝ} {B : Matrix n n ℝ} {t : ℝ} (ha : HasDerivAt A B t) :
    HasDerivAt (fun s ↦ (matrixMutualInfo p x (A s)).toReal)
      (Gram.pairing (errorMatrix p (A t) x) (Bᵀ * A t + (A t)ᵀ * B) / 2) t := by
  simp_rw [← fun M : Matrix n n ℝ ↦ (matrixInfo_eq hp h1 x M).2]
  exact MatrixMI.gram_path hp h1 x ha

end MatrixChannel

end
end TIN.MatrixKL
