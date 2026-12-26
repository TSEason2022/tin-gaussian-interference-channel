import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Tactic.Ring

/-!
# KL comparisons for a one-sided channel and a matrix path endpoint

The underlying space is any finite-dimensional real inner product space with
its Borel sigma-algebra. Convolution models the sum of independent vectors.
The attenuation kernel uses the same fresh-noise law under the actual and
reference inputs. Both pushforwards are proved, including at the endpoints.

Divergences are in nats. We assume finiteness of the output KLs and derive
finiteness after processing before using real-valued inequalities. Connecting
these KLs to differences of differential entropies at matched total powers,
the coding converse and the matrix representation of the informative block
are separate steps.
-/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

namespace TIN.KernelDPI
noncomputable section

/-- A common Markov kernel sends both the observation and its reference to
their degraded laws. Only the input divergence is assumed finite. -/
theorem finite_dpi {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ ν : Measure A} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {μ' ν' : Measure B} (K : Kernel A B) [IsMarkovKernel K]
    (hμ : K ∘ₘ μ = μ') (hν : K ∘ₘ ν = ν') (h : klDiv μ ν ≠ ∞) :
    klDiv μ' ν' ≠ ∞ ∧ (klDiv μ' ν').toReal ≤ (klDiv μ ν).toReal := by
  have hd := klDiv_comp_right_le μ ν K
  rw [hμ, hν] at hd
  exact ⟨ne_top_of_le_ne_top h hd, ENNReal.toReal_mono h hd⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (E) in
/-- White Gaussian reference law of variance v per coordinate for v ≥ 0. -/
def white (v : ℝ) : Measure E :=
  (stdGaussian E).map (fun z ↦ Real.sqrt v • z)

instance white_prob (v : ℝ) : IsProbabilityMeasure (white E v) := by
  unfold white
  infer_instance

omit [BorelSpace E] in
theorem white_one : white E 1 = stdGaussian E := by
  simp [white]

theorem charFun_white {v : ℝ} (hv : 0 ≤ v) (t : E) :
    charFun (white E v) t = Complex.exp (-(v : ℂ) * (‖t‖ : ℂ) ^ 2 / 2) := by
  rw [white, charFun_map_smul, charFun_stdGaussian, norm_smul, Real.norm_eq_abs,
    ← Complex.ofReal_pow, mul_pow, sq_abs, Real.sq_sqrt hv, Complex.ofReal_mul,
    Complex.ofReal_pow, neg_mul]

variable (E) in
/-- For c² ≤ 1, map y to c y + sqrt(1 − c²) Z with fresh standard Gaussian Z.
The product kernel enforces independent noise for each input law. -/
def attenuate (c : ℝ) : Kernel E E :=
  (Kernel.id ×ₖ Kernel.const E (stdGaussian E)).map
    (fun p : E × E ↦ c • p.1 + Real.sqrt (1 - c^2) • p.2)

instance attenuate_markov (c : ℝ) : IsMarkovKernel (attenuate E c) := by
  exact Kernel.IsMarkovKernel.map _ (by fun_prop)

theorem attenuate_comp (μ : Measure E) [IsProbabilityMeasure μ] (c : ℝ) :
    attenuate E c ∘ₘ μ = μ.map (fun x ↦ c • x) ∗ white E (1 - c^2) := by
  rw [attenuate, ← Measure.map_comp _ _ (by fun_prop),
    ← Measure.compProd_eq_comp_prod, Measure.compProd_const, Measure.conv, white,
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

theorem attenuate_white {c P : ℝ} (hc : c ^ 2 ≤ 1) (hP : 0 ≤ P) :
    attenuate E c ∘ₘ white E (1 + P) = white E (1 + c^2 * P) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  apply Measure.ext_of_charFun
  funext t
  rw [attenuate_comp, charFun_conv, charFun_map_smul,
    charFun_white (add_nonneg zero_le_one hP),
    charFun_white (sub_nonneg.mpr hc),
    charFun_white (add_nonneg zero_le_one (mul_nonneg (sq_nonneg _) hP)),
    norm_smul, Real.norm_eq_abs, ← Complex.ofReal_pow, mul_pow, sq_abs, ← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem attenuate_std {c : ℝ} (hc : c^2 ≤ 1) :
    attenuate E c ∘ₘ stdGaussian E = stdGaussian E := by
  simpa only [add_zero, mul_zero, white_one] using
    attenuate_white (E := E) hc (le_refl (0 : ℝ))

theorem attenuate_noisy (μ : Measure E) [IsProbabilityMeasure μ]
    {c : ℝ} (hc : c^2 ≤ 1) :
    attenuate E c ∘ₘ (μ ∗ stdGaussian E) =
      μ.map (fun x ↦ c • x) ∗ stdGaussian E := by
  have hs := attenuate_std (E := E) hc
  rw [attenuate_comp] at hs ⊢
  have hlin : (μ ∗ stdGaussian E).map (fun x ↦ c • x) =
      μ.map (fun x ↦ c • x) ∗ (stdGaussian E).map (fun x ↦ c • x) :=
    Measure.map_conv_continuousLinearMap (c • ContinuousLinearMap.id ℝ E)
  rw [hlin, Measure.conv_assoc, hs]

/-- The law of c X + Z for X with law μ and independent standard Gaussian noise Z. -/
def noisy (c : ℝ) (μ : Measure E) : Measure E :=
  μ.map (fun x ↦ c • x) ∗ stdGaussian E

theorem noisy_zero (μ : Measure E) [IsProbabilityMeasure μ] :
    noisy 0 μ = stdGaussian E := by
  simp [noisy, Measure.map_const]

omit [BorelSpace E] in
theorem noisy_one (μ : Measure E) :
    noisy 1 μ = μ ∗ stdGaussian E := by
  simp [noisy]

/-- In the axis case h_ji = 0, the observation Y_j = X_j + Z_j generates
V_i in distribution. Its white reference of variance 1 + P generates the
white reference of variance 1 + c²P. This includes both signs and c² = 1. -/
theorem axis_interference_le_output (μ : Measure E) [IsProbabilityMeasure μ]
    {c P : ℝ} (hc : c^2 ≤ 1) (hP : 0 ≤ P)
    (hfin : klDiv (noisy 1 μ) (white E (1 + P)) ≠ ∞) :
    klDiv (noisy c μ) (white E (1 + c^2 * P)) ≠ ∞ ∧
    (klDiv (noisy c μ) (white E (1 + c^2 * P))).toReal ≤
      (klDiv (noisy 1 μ) (white E (1 + P))).toReal := by
  rw [noisy_one] at hfin ⊢
  exact finite_dpi (attenuate E c) (attenuate_noisy μ hc) (attenuate_white hc hP) hfin

/-- The real KL version of the two unweighted comparisons on the axes.
The first disturbance, indexed by transmitter i, equals its own reference.
The finite KL assumptions are only on the two outputs. In the channel model
the laws of the two independent inputs are μ and ν, with reference powers
P and Q, in transmitter order i,j. The outgoing gains are zero and c. -/
theorem axis_deficit_sum_nonneg (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : ℝ} (P Q : ℝ≥0) (hc : c^2 ≤ 1)
    (hi : klDiv (μ ∗ noisy c ν) (white E ((P : ℝ) + (1 + c^2 * Q))) ≠ ∞)
    (hj : klDiv (noisy 1 ν) (white E (1 + Q)) ≠ ∞) :
    let Ei := klDiv (μ ∗ noisy c ν) (white E ((P : ℝ) + (1 + c^2 * Q)))
    let Fi := klDiv (noisy 0 μ) (white E 1)
    let Ej := klDiv (noisy 1 ν) (white E (1 + Q))
    let Fj := klDiv (noisy c ν) (white E (1 + c^2 * Q))
    Ei ≠ ∞ ∧ Fi = 0 ∧ Ej ≠ ∞ ∧ Fj ≠ ∞ ∧ Fj.toReal ≤ Ej.toReal ∧
      0 ≤ (Ei.toReal - Fi.toReal) + (Ej.toReal - Fj.toReal) := by
  have hFi : klDiv (noisy 0 μ) (white E 1) = 0 := by
    rw [noisy_zero, white_one, klDiv_self]
  obtain ⟨hFj, hle⟩ := axis_interference_le_output ν hc Q.coe_nonneg hj
  refine ⟨hi, hFi, hj, hFj, hle, add_nonneg ?_ (sub_nonneg.mpr hle)⟩
  rw [hFi, ENNReal.toReal_zero, sub_zero]
  exact ENNReal.toReal_nonneg

/-- Standardizing the reference of variance S. -/
theorem normalize_white {S : ℝ} (hS : 0 < S) :
    (white E S).map (fun x ↦ (Real.sqrt S)⁻¹ • x) = stdGaussian E := by
  rw [white, Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def, smul_smul, (Real.sqrt_pos.mpr hS).ne']

/-- Positive normalization of both laws preserves KL, even for infinite KL. -/
theorem normalize_klDiv (μ : Measure E) [IsProbabilityMeasure μ]
    {S : ℝ} (hS : 0 < S) :
    klDiv (μ.map (fun x ↦ (Real.sqrt S)⁻¹ • x)) (stdGaussian E) =
      klDiv μ (white E S) := by
  apply le_antisymm
  · have h := klDiv_map_le μ (white E S)
      (show Measurable (fun x : E ↦ (Real.sqrt S)⁻¹ • x) by fun_prop)
    rwa [normalize_white hS] at h
  · have h := klDiv_map_le (μ.map (fun x ↦ (Real.sqrt S)⁻¹ • x)) (stdGaussian E)
      (show Measurable (fun x : E ↦ Real.sqrt S • x) by fun_prop)
    rw [Measure.map_map (by fun_prop) (by fun_prop)] at h
    simpa [white, Function.comp_def, smul_smul, (Real.sqrt_pos.mpr hS).ne'] using h

/-- The informative block at endpoint fraction r = a_N / x_i in [0,1].
Convolution with the white law of variance 1 − r uses independent noise. -/
def endpoint (μ : Measure E) (S r : ℝ) : Measure E :=
  μ.map (fun y ↦ (Real.sqrt r / Real.sqrt S) • y) ∗ white E (1 - r)

theorem endpoint_eq_attenuate (μ : Measure E) [IsProbabilityMeasure μ]
    (S : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    endpoint μ S r =
      attenuate E (Real.sqrt r) ∘ₘ μ.map (fun x ↦ (Real.sqrt S)⁻¹ • x) := by
  rw [attenuate_comp, Real.sq_sqrt hr, Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [endpoint, Function.comp_def, smul_smul, div_eq_mul_inv]

/-- Data processing at any path endpoint, including the full endpoint. -/
theorem matrix_endpoint_le_output (μ : Measure E) [IsProbabilityMeasure μ]
    {S r : ℝ} (hS : 0 < S) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hfin : klDiv μ (white E S) ≠ ∞) :
    klDiv (endpoint μ S r) (stdGaussian E) ≠ ∞ ∧
      (klDiv (endpoint μ S r) (stdGaussian E)).toReal ≤ (klDiv μ (white E S)).toReal := by
  have hc : Real.sqrt r ^ 2 ≤ 1 := by rwa [Real.sq_sqrt hr]
  rw [← normalize_klDiv μ hS] at hfin ⊢
  exact finite_dpi (attenuate E (Real.sqrt r)) (endpoint_eq_attenuate μ S hr).symm
    (attenuate_std hc) hfin

/-- The full endpoint retains the entire output divergence. -/
theorem matrix_endpoint_full (μ : Measure E) [IsProbabilityMeasure μ]
    {S : ℝ} (hS : 0 < S) :
    klDiv (endpoint μ S 1) (stdGaussian E) = klDiv μ (white E S) := by
  rw [← normalize_klDiv μ hS]
  simp [endpoint, white, Measure.map_const]

end
end TIN.KernelDPI
