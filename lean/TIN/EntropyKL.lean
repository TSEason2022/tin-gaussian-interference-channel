import TIN.Deficits
import TIN.Chord
import TIN.KernelDPI
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Differential entropy and divergence to a white Gaussian

On a finite-dimensional real inner product space with its Borel sigma algebra
and canonical volume, we identify the scaled Gaussian of KernelDPI with its
density, evaluate its cross entropy at matched total power, and recover the
four entropy deficits in Deficits. For independent centered input laws the
noisy observations have integrable log densities by Gaussian smoothing and
the power constraints. The input laws may be singular and the coordinates
within a block may be dependent. The two positive-gain comparisons remain
explicit hypotheses. Neither comparison is needed for a weak Z channel.
-/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal RealInnerProductSpace

namespace TIN.EntropyKL
noncomputable section

open KernelDPI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The unnormalized log density with precision parameter 2b. -/
def quadratic (b : ℝ) (x : E) : ℝ := -b * ‖x‖ ^ 2

variable {b v : ℝ}

theorem integrable_exp_quadratic (hb : 0 < b) :
    Integrable (fun x : E ↦ Real.exp (quadratic b x)) volume := by
  by_contra h
  have he := integral_undef h
  rw [show (fun x : E ↦ Real.exp (quadratic b x)) =
      (fun x : E ↦ Real.exp (-b * ‖x‖ ^ 2)) from rfl,
    GaussianFourier.integral_rexp_neg_mul_sq_norm hb] at he
  exact (ne_of_gt (by positivity)) he

/-- Characteristic function of the normalized exponential quadratic,
computed from its Fourier integral against volume. -/
theorem charFun_tilted (hb : 0 < b) (w : E) :
    charFun ((volume : Measure E).tilted (quadratic b)) w =
      Complex.exp (-((‖w‖ : ℂ) ^ 2) / (4 * (b : ℂ))) := by
  let Z := ∫ x : E, Real.exp (quadratic b x)
  have hZ : 0 < Z := integral_exp_pos (integrable_exp_quadratic hb)
  have hZc : (Z : ℂ) = (↑Real.pi / (b : ℂ)) ^ (Module.finrank ℝ E / 2 : ℂ) := by
    dsimp [Z, quadratic]
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb, Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  have hzc : (Z : ℂ) ≠ 0 := by exact_mod_cast hZ.ne'
  rw [charFun_apply, integral_tilted]
  calc
    _ = ∫ x : E, Complex.exp (-(b : ℂ) * (‖x‖ : ℂ) ^ 2 + Complex.I * ⟪w, x⟫) / (Z : ℂ) := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      change (Real.exp (quadratic b x) / Z) • Complex.exp _ = _
      dsimp only
      rw [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_exp, Complex.exp_add,
        real_inner_comm x w, mul_comm (↑⟪x, w⟫ : ℂ) Complex.I, div_mul_eq_mul_div]
      simp [quadratic]
    _ = _ := by
      rw [integral_div, GaussianFourier.integral_cexp_neg_mul_sq_norm_add
        (show 0 < (b : ℂ).re from hb), ← hZc, Complex.I_sq, neg_one_mul,
        mul_div_cancel_left₀ _ hzc]

/-- The scaled standard Gaussian has the density proportional to
exp(-‖x‖²/(2v)). This identity also fixes the normalizing measure. -/
theorem white_eq_tilted (hv : 0 < v) :
    white E v = (volume : Measure E).tilted (quadratic (1 / (2 * v))) := by
  have hb : 0 < 1 / (2 * v) := by positivity
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : IsProbabilityMeasure ((volume : Measure E).tilted (quadratic (1 / (2 * v)))) :=
    isProbabilityMeasure_tilted (integrable_exp_quadratic hb)
  apply Measure.ext_of_charFun
  funext w
  rw [charFun_white hv.le, charFun_tilted hb]
  congr 1
  have hv' : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  push_cast
  field_simp
  ring

/-- Density with respect to the canonical Lebesgue measure. -/
def density (μ : Measure E) (x : E) : ℝ := (μ.rnDeriv volume x).toReal

/-- Differential entropy in nats. The hypotheses below rule out divergent integrals. -/
def entropy (μ : Measure E) : ℝ := -∫ x, density μ x * Real.log (density μ x)

/-- Entropy of a standard Gaussian in n dimensions. -/
def standardEntropy (n : ℕ) : ℝ := (n : ℝ) / 2 * (Real.log (2 * Real.pi) + 1)

/-- The total second moment, rather than a prescribed covariance matrix,
is the power constraint required for the exact deficit identity. -/
structure Matched (μ : Measure E) (v : ℝ) : Prop where
  ac : μ ≪ volume
  entropy_int : Integrable (fun x ↦ density μ x * Real.log (density μ x)) volume
  power_int : Integrable (fun x ↦ ‖x‖ ^ 2) μ
  power : ∫ x, ‖x‖ ^ 2 ∂μ = (Module.finrank ℝ E : ℝ) * v

variable {μ : Measure E} [IsProbabilityMeasure μ]

/-- The normalizer for the isotropic Gaussian of variance v per coordinate. -/
theorem normalizer (hv : 0 < v) :
    (∫ x : E, Real.exp (quadratic (1 / (2 * v)) x)) =
      (2 * Real.pi * v) ^ ((Module.finrank ℝ E : ℝ) / 2) := by
  unfold quadratic
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity)]
  congr 1
  field_simp

/-- The density defining the actual scaled white law. -/
theorem white_withDensity (hv : 0 < v) :
    white E v = (volume : Measure E).withDensity (fun x ↦ ENNReal.ofReal
      (Real.exp (quadratic (1 / (2 * v)) x) /
        (2 * Real.pi * v) ^ ((Module.finrank ℝ E : ℝ) / 2))) := by
  rw [white_eq_tilted hv, Measure.tilted, normalizer hv]

/-- The KL divergence is finite and equals the entropy deficit in (11).
In particular, the use of ENNReal.toReal does not discard an infinity. -/
theorem klDiv_matched (hv : 0 < v) (hμ : Matched μ v) :
    klDiv μ (white E v) ≠ ∞ ∧ (klDiv μ (white E v)).toReal =
      standardEntropy (Module.finrank ℝ E) - Deficits.h (Module.finrank ℝ E) (entropy μ) v := by
  have hb : 0 < 1 / (2 * v) := by positivity
  have he := integrable_exp_quadratic (E := E) hb
  have hll := (integrable_rnDeriv_mul_log_iff hμ.ac).mp hμ.entropy_int
  have hq : Integrable (quadratic (1 / (2 * v))) μ := hμ.power_int.const_mul _
  have hac := hμ.ac.trans (absolutelyContinuous_tilted he)
  have : IsProbabilityMeasure ((volume : Measure E).tilted (quadratic (1 / (2 * v)))) :=
    isProbabilityMeasure_tilted he
  rw [white_eq_tilted hv]
  refine ⟨klDiv_ne_top hac (integrable_llr_tilted_right hμ.ac hq hll he), ?_⟩
  rw [toReal_klDiv_of_measure_eq hac (by simp only [measure_univ]), integral_llr_tilted_right hμ.ac hq he hll,
    normalizer hv, ← integral_rnDeriv_mul_log hμ.ac]
  have hint : ∫ x, quadratic (1 / (2 * v)) x ∂μ = -(Module.finrank ℝ E : ℝ) / 2 := by
    unfold quadratic
    rw [integral_const_mul, hμ.power]
    field_simp
  rw [hint, Real.log_rpow (by positivity), Real.log_mul (by positivity) hv.ne',
    standardEntropy, Deficits.h, Real.log_sqrt hv.le, entropy]
  simp only [density]
  ring

/-- Conversely, finite KL and matched second moment suffice to obtain the
integrability of p log p and the exact deficit identity. -/
theorem matched_of_finite (hv : 0 < v)
    (hi : Integrable (fun x ↦ ‖x‖ ^ 2) μ)
    (hp : ∫ x, ‖x‖ ^ 2 ∂μ = (Module.finrank ℝ E : ℝ) * v)
    (hf : klDiv μ (white E v) ≠ ∞) : Matched μ v := by
  have hb : 0 < 1 / (2 * v) := by positivity
  have he := integrable_exp_quadratic (E := E) hb
  rw [white_eq_tilted hv] at hf
  obtain ⟨hac, hl⟩ := klDiv_ne_top_iff.mp hf
  have ha := hac.trans (tilted_absolutelyContinuous _ _)
  refine ⟨ha, (integrable_rnDeriv_mul_log_iff ha).mpr ?_, hi, hp⟩
  have hq : Integrable (quadratic (1 / (2 * v))) μ := hi.const_mul _
  have h := hl.congr (llr_tilted_right ha he)
  have hh := h.sub (hq.neg.add
    (integrable_const (Real.log (∫ x : E, Real.exp (quadratic (1 / (2 * v)) x)))))
  exact hh.congr (ae_of_all _ fun x => by simp)

/-- Parseval and the N(0,1) law of each basis coordinate give the total
power n of a standard Gaussian, with no restriction on the dimension. -/
theorem stdGaussian_power :
    Integrable (fun x : E ↦ ‖x‖ ^ 2) (stdGaussian E) ∧
    (∫ x : E, ‖x‖ ^ 2 ∂stdGaussian E) = (Module.finrank ℝ E : ℝ) := by
  let e := stdOrthonormalBasis ℝ E
  have hi (i : Fin (Module.finrank ℝ E)) :
      (∫ x, ⟪e i, x⟫ ^ 2 ∂stdGaussian E) = 1 := by
    have h := variance_dual_stdGaussian (innerSL ℝ (e i))
    rw [variance_eq_integral (by fun_prop), integral_strongDual_stdGaussian,
      innerSL_apply_norm, e.orthonormal.1 i] at h
    simpa only [sub_zero, innerSL_apply_apply, one_pow] using h
  have hint (i : Fin (Module.finrank ℝ E)) :
      Integrable (fun x ↦ ⟪e i, x⟫ ^ 2) (stdGaussian E) := by
    by_contra hn
    exact zero_ne_one ((integral_undef hn).symm.trans (hi i))
  have hr : (fun x : E ↦ ‖x‖ ^ 2) = (fun x ↦ ∑ i, ⟪e i, x⟫ ^ 2) :=
    funext fun x => (e.sum_sq_inner_right x).symm
  rw [hr, integral_finsetSum _ (fun i _ => hint i)]
  exact ⟨integrable_finsetSum _ (fun i _ => hint i), by simp [hi]⟩

/-- All the density, entropy and moment hypotheses hold for the actual
white reference, by scaling and zero KL against itself. -/
theorem white_matched (hv : 0 < v) : Matched (white E v) v := by
  obtain ⟨hi, hp⟩ := stdGaussian_power (E := E)
  apply matched_of_finite hv _ _ (by rw [klDiv_self]; simp)
  · rw [white, integrable_map_measure (by fun_prop) (by fun_prop)]
    simpa only [Function.comp_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      Real.sq_sqrt hv.le] using hi.const_mul v
  · rw [white, integral_map (by fun_prop) (by fun_prop)]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt hv.le]
    rw [integral_const_mul, hp, mul_comm]

theorem entropy_white (hv : 0 < v) :
    entropy (white E v) =
      standardEntropy (Module.finrank ℝ E) + Module.finrank ℝ E * Real.log (Real.sqrt v) := by
  have h := (klDiv_matched hv (white_matched (E := E) hv)).2
  rw [klDiv_self, ENNReal.toReal_zero, Deficits.h] at h
  linarith only [h]

theorem entropy_stdGaussian :
    entropy (stdGaussian E) = standardEntropy (Module.finrank ℝ E) := by
  simpa only [white_one, Real.sqrt_one, Real.log_one, mul_zero, add_zero] using
    entropy_white (E := E) one_pos

/-- The real-valued normalization formula used by Deficits.h is the
differential entropy of the actual rescaled random vector. This follows
from KL invariance and the transformed total second moment. -/
theorem entropy_standardized (hv : 0 < v) (hμ : Matched μ v) :
    entropy (μ.map (fun x ↦ (Real.sqrt v)⁻¹ • x)) =
      Deficits.h (Module.finrank ℝ E) (entropy μ) v := by
  let η := μ.map (fun x ↦ (Real.sqrt v)⁻¹ • x)
  have : IsProbabilityMeasure η := by unfold η; infer_instance
  have he : klDiv η (white E 1) = klDiv μ (white E v) := by
    rw [white_one]
    exact normalize_klDiv μ hv
  obtain ⟨hf, hk⟩ := klDiv_matched hv hμ
  have hη : Matched η 1 := by
    refine matched_of_finite one_pos ?_ ?_ (by rw [he]; exact hf)
    · unfold η
      rw [integrable_map_measure (by fun_prop) (by fun_prop)]
      simpa only [Function.comp_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        using hμ.power_int.const_mul ((Real.sqrt v)⁻¹ ^ 2)
    · unfold η
      rw [integral_map (by fun_prop) (by fun_prop)]
      simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [integral_const_mul, hμ.power, inv_pow, Real.sq_sqrt hv.le]
      field_simp
  have h := (klDiv_matched one_pos hη).2
  have hh : Deficits.h (Module.finrank ℝ E) (entropy η) 1 = entropy η := by simp [Deficits.h]
  rw [he, hk, hh] at h
  exact (sub_right_inj.mp h).symm

/-- At matched total power, Gaussian maximal entropy and its equality case. -/
theorem maximum_entropy (hv : 0 < v) (hμ : Matched μ v) :
    entropy μ ≤ entropy (white E v) ∧ (entropy μ = entropy (white E v) ↔ μ = white E v) := by
  obtain ⟨hf, he⟩ := klDiv_matched hv hμ
  rw [Deficits.h] at he
  refine ⟨?_, ?_⟩
  · rw [entropy_white hv]
    linarith only [he, ENNReal.toReal_nonneg (a := klDiv μ (white E v))]
  · constructor
    · intro h
      rw [entropy_white hv] at h
      have hz : (klDiv μ (white E v)).toReal = 0 := by linarith only [he, h]
      exact klDiv_eq_zero_iff.mp ((ENNReal.toReal_eq_zero_iff _).mp hz |>.resolve_right hf)
    · intro h
      exact congrArg entropy h

open Deficits

/-- Entropies of the actual four observations in receiver order. -/
def block (Y₁ Y₂ V₁ V₂ : Measure E) : Block :=
  ⟨entropy (stdGaussian E), entropy Y₁, entropy Y₂, entropy V₁, entropy V₂⟩

/-- Real-valued KL used below only after finiteness is proved from Matched. -/
def divWhite (ρ : Measure E) (s : ℝ) : ℝ := (klDiv ρ (white E s)).toReal

variable {c : Channel} {Y₁ Y₂ V₁ V₂ : Measure E}
  [IsProbabilityMeasure Y₁] [IsProbabilityMeasure Y₂]
  [IsProbabilityMeasure V₁] [IsProbabilityMeasure V₂]

/-- The four identities in (11). The disturbance belonging to transmitter
one is observed at receiver two, and conversely. -/
theorem block_deficits (hy₁ : Matched Y₁ c.S₁) (hy₂ : Matched Y₂ c.S₂)
    (hv₁ : Matched V₁ c.B₁) (hv₂ : Matched V₂ c.B₂) :
    let n := Module.finrank ℝ E
    let e := block Y₁ Y₂ V₁ V₂
    E₁ c n e = divWhite Y₁ c.S₁ ∧ E₂ c n e = divWhite Y₂ c.S₂ ∧
    F₁ c n e = divWhite V₂ c.B₂ ∧ F₂ c n e = divWhite V₁ c.B₁ := by
  dsimp only [block, E₁, E₂, F₁, F₂]
  rw [entropy_stdGaussian]
  exact ⟨(klDiv_matched c.S₁_pos hy₁).2.symm, (klDiv_matched c.S₂_pos hy₂).2.symm,
    (klDiv_matched c.B₂_pos hv₂).2.symm, (klDiv_matched c.B₁_pos hv₁).2.symm⟩

/-- Equation (12) for densities, with no assumptions about the comparison
weights. Identification of sumI with mutual informations is separate. -/
theorem block_gap (hy₁ : Matched Y₁ c.S₁) (hy₂ : Matched Y₂ c.S₂)
    (hv₁ : Matched V₁ c.B₁) (hv₂ : Matched V₂ c.B₂) :
    Module.finrank ℝ E * c.rate - (block Y₁ Y₂ V₁ V₂).sumI =
      (divWhite Y₁ c.S₁ - divWhite V₂ c.B₂) + (divWhite Y₂ c.S₂ - divWhite V₁ c.B₁) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := block_deficits hy₁ hy₂ hv₁ hv₂
  rw [sum_identity, h₁, h₂, h₃, h₄]

variable {ν : Measure E} [IsProbabilityMeasure ν]

private theorem axis_kl {g d P Q : ℝ} (hg : g ^ 2 = 0) (hd : d ^ 2 ≤ 1) (hQ : 0 ≤ Q)
    (hy : Matched (ν ∗ noisy g μ) (Q + (1 + g ^ 2 * P))) :
    divWhite (noisy g μ) (1 + g ^ 2 * P) = 0 ∧
      divWhite (noisy d ν) (1 + d ^ 2 * Q) ≤
      divWhite (ν ∗ noisy g μ) (Q + (1 + g ^ 2 * P)) := by
  have hn : IsProbabilityMeasure (noisy 1 ν) := by rw [noisy_one]; infer_instance
  have hg' : g = 0 := sq_eq_zero_iff.mp hg
  simp only [hg', zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero, noisy_zero, white_one, divWhite, klDiv_self,
    ENNReal.toReal_zero, true_and, add_comm Q 1, ← noisy_one] at hy ⊢
  exact (axis_interference_le_output ν hd hQ
    (klDiv_matched (add_pos_of_pos_of_nonneg one_pos hQ) hy).1).2

/-- For independent inputs μ and ν, form the receiver laws by convolution.
Only the positive-gain comparisons are left as analytic hypotheses. On
either axis the missing comparison follows from Gaussian degradation.
All matched powers and finite entropy assumptions are explicit. -/
theorem channel_block_facts {g₁ g₂ : ℝ} (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    (hy₁ : Matched (μ ∗ noisy g₂ ν) c.S₁) (hy₂ : Matched (ν ∗ noisy g₁ μ) c.S₂)
    (hv₁ : Matched (noisy g₂ ν) c.B₁) (hv₂ : Matched (noisy g₁ μ) c.B₂)
    (h₁ : 0 < c.q₁ → 0 < c.q₂ → Chord.Comparison (c.q₁ * c.P₁) (c.q₁ * c.B₁)
      (divWhite (μ ∗ noisy g₂ ν) c.S₁) (divWhite (noisy g₁ μ) c.B₂) (divWhite (noisy g₂ ν) c.B₁))
    (h₂ : 0 < c.q₁ → 0 < c.q₂ → Chord.Comparison (c.q₂ * c.P₂) (c.q₂ * c.B₂)
      (divWhite (ν ∗ noisy g₁ μ) c.S₂) (divWhite (noisy g₂ ν) c.B₁) (divWhite (noisy g₁ μ) c.B₂)) :
    Chord.BlockFacts c (Module.finrank ℝ E)
      (block (μ ∗ noisy g₂ ν) (ν ∗ noisy g₁ μ) (noisy g₂ ν) (noisy g₁ μ)) := by
  have : IsProbabilityMeasure (noisy g₁ μ) := by unfold noisy; infer_instance
  have : IsProbabilityMeasure (noisy g₂ ν) := by unfold noisy; infer_instance
  obtain ⟨ey₁, ey₂, ev₂, ev₁⟩ := block_deficits hy₁ hy₂ hv₁ hv₂
  constructor
  · rw [ev₂]
    exact ENNReal.toReal_nonneg
  · rw [ev₁]
    exact ENNReal.toReal_nonneg
  · intro hzero hle
    rw [ev₂, ey₁, ev₁, ey₂]
    simp only [Channel.S₂, Channel.B₂, Channel.B₁] at hy₂ ⊢
    rw [← hg₁] at hy₂
    rw [← hg₁, ← hg₂]
    obtain ⟨hz, hd⟩ := axis_kl (hg₁.trans hzero) (hg₂.trans_le hle) c.hp₂ hy₂
    exact ⟨hz, ENNReal.toReal_nonneg, hd⟩
  · intro hzero hle
    rw [ev₁, ey₂, ev₂, ey₁]
    simp only [Channel.S₁, Channel.B₁, Channel.B₂] at hy₁ ⊢
    rw [← hg₂] at hy₁
    rw [← hg₁, ← hg₂]
    obtain ⟨hz, hd⟩ := axis_kl (hg₂.trans hzero) (hg₁.trans_le hle) c.hp₁ hy₁
    exact ⟨hz, ENNReal.toReal_nonneg, hd⟩
  · rw [ey₁, ev₂, ev₁]
    exact h₁
  · rw [ey₂, ev₁, ev₂]
    exact h₂

/-- The unit Gaussian density is at most one, in every dimension. -/
theorem stdGaussian_le_volume : stdGaussian E ≤ volume := by
  rw [← white_one, white_withDensity one_pos]
  refine (withDensity_mono ?_).trans (withDensity_one (μ := volume)).le
  refine ae_of_all _ fun x => ENNReal.ofReal_le_one.mpr ?_
  apply div_le_one_of_le₀
  · refine le_trans (Real.exp_le_one_iff.mpr ?_) (Real.one_le_rpow ?_ (by positivity))
    · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)
    · linarith only [Real.two_le_pi]
  · positivity

/-- Convolution with any probability distribution preserves domination by
Lebesgue measure. In particular Gaussian smoothing yields a bounded density. -/
theorem conv_le_volume (μ : Measure E) [IsProbabilityMeasure μ] (hν : ν ≤ volume) :
    μ ∗ ν ≤ volume := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.conv, Measure.map_apply (by fun_prop) hs,
    Measure.prod_apply (hs.preimage (by fun_prop))]
  calc
    _ ≤ ∫⁻ _ : E, volume s ∂μ := by
      refine lintegral_mono fun x => ?_
      change ν ((fun y : E => x + y) ⁻¹' s) ≤ volume s
      apply (hν _).trans
      rw [← Measure.map_apply (by fun_prop) hs, Measure.IsAddLeftInvariant.map_add_left_eq_self]
    _ = _ := by simp

/-- A second-moment bound controls the positive part of the log-likelihood
ratio for a law with density at most one. Its negative part is controlled
by the reverse Radon–Nikodym derivative. -/
theorem finite_of_le_volume (hμ : μ ≤ volume) (hv : 0 < v)
    (hi : Integrable (fun x ↦ ‖x‖ ^ 2) μ) : klDiv μ (white E v) ≠ ∞ := by
  let q : E → ℝ := quadratic (1 / (2 * v))
  let γ := (volume : Measure E).tilted q
  have hexp : Integrable (fun x ↦ Real.exp (q x)) volume :=
    integrable_exp_quadratic (by positivity)
  have : IsProbabilityMeasure γ := isProbabilityMeasure_tilted hexp
  have ha : μ ≪ volume := Measure.absolutelyContinuous_of_le hμ
  have hac : μ ≪ γ := ha.trans (absolutelyContinuous_tilted hexp)
  have hq : Integrable q μ := hi.const_mul _
  have hh : Integrable (fun x ↦ (γ.rnDeriv μ x).toReal) μ :=
    Measure.integrable_toReal_rnDeriv
  rw [white_eq_tilted hv]
  refine klDiv_ne_top hac (integrable_of_le_of_le (measurable_llr μ γ).aestronglyMeasurable
    ?_ ?_ hh.neg (hq.neg.add (integrable_const (Real.log (∫ x, Real.exp (q x))))))
  · filter_upwards [neg_llr hac] with x hx
    change -llr μ γ x = Real.log (γ.rnDeriv μ x).toReal at hx
    exact neg_le.mp (hx.trans_le (Real.log_le_self ENNReal.toReal_nonneg))
  · filter_upwards [llr_tilted_right ha hexp, ha.ae_le (Measure.rnDeriv_le_one_of_le hμ)]
      with x hx hle
    rw [hx]
    apply add_le_of_nonpos_right
    apply Real.log_nonpos ENNReal.toReal_nonneg
    exact (ENNReal.toReal_mono ENNReal.one_ne_top hle).trans_eq ENNReal.toReal_one

/-- A centered input of exact total power. No density is required and the
coordinates may be dependent. -/
structure Centered (ρ : Measure E) (P : ℝ) : Prop where
  first : Integrable (fun x ↦ x) ρ
  mean : ∫ x, x ∂ρ = 0
  second : Integrable (fun x ↦ ‖x‖ ^ 2) ρ
  power : ∫ x, ‖x‖ ^ 2 ∂ρ = (Module.finrank ℝ E : ℝ) * P

variable {P Q : ℝ}

theorem stdGaussian_centered : Centered (stdGaussian E) 1 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  exact ⟨IsGaussian.integrable_id, integral_id_stdGaussian, stdGaussian_power.1,
    by simpa using stdGaussian_power (E := E) |>.2⟩

omit [IsProbabilityMeasure μ] in
theorem Centered.scale (hμ : Centered μ P) (g : ℝ) :
    Centered (μ.map (fun x ↦ g • x)) (g ^ 2 * P) := by
  constructor
  · rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    exact hμ.first.smul g
  · rw [integral_map (by fun_prop) (by fun_prop), integral_smul, hμ.mean, smul_zero]
  · rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    simpa only [Function.comp_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      using hμ.second.const_mul (g ^ 2)
  · rw [integral_map (by fun_prop) (by fun_prop)]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [integral_const_mul, hμ.power, mul_left_comm]

/-- Independence is represented by the product measure underlying
convolution. The mixed moment vanishes by Fubini and centering. -/
theorem Centered.conv (hμ : Centered μ P) (hν : Centered ν Q) : Centered (μ ∗ ν) (P + Q) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hc : Integrable (fun z : E × E ↦ ⟪z.1, z.2⟫) (μ.prod ν) := by
    exact (hμ.first.norm.mul_prod hν.first.norm).mono' (by fun_prop)
      (ae_of_all _ fun z => norm_inner_le_norm _ _)
  have he : (∫ z : E × E, ⟪z.1, z.2⟫ ∂μ.prod ν) = 0 := by
    rw [integral_prod _ hc]
    simp only [integral_inner hν.first, hν.mean, inner_zero_right, integral_zero]
  rw [Measure.conv]
  constructor
  · rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    exact (hμ.first.comp_fst ν).add (hν.first.comp_snd μ)
  · rw [integral_map (by fun_prop) (by fun_prop),
      integral_add (hμ.first.comp_fst ν) (hν.first.comp_snd μ),
      integral_fun_fst (fun x : E => x), integral_fun_snd (fun x : E => x), hμ.mean, hν.mean]
    simp
  · rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    simp only [Function.comp_def, norm_add_sq_real]
    exact ((hμ.second.comp_fst ν).add (hc.const_mul 2)).add (hν.second.comp_snd μ)
  · rw [integral_map (by fun_prop) (by fun_prop)]
    simp only [norm_add_sq_real]
    have hx : Integrable (fun z : E × E => ‖z.1‖ ^ 2 + 2 * ⟪z.1, z.2⟫) (μ.prod ν) :=
      (hμ.second.comp_fst ν).add (hc.const_mul 2)
    rw [integral_add hx (hν.second.comp_snd μ),
      integral_add (hμ.second.comp_fst ν) (hc.const_mul 2), integral_const_mul, he,
      integral_fun_fst (fun x : E => ‖x‖ ^ 2), integral_fun_snd (fun x : E => ‖x‖ ^ 2),
      hμ.power, hν.power]
    simp [mul_add]

theorem Centered.noisy (hμ : Centered μ P) (g : ℝ) :
    Centered (KernelDPI.noisy g μ) (1 + g ^ 2 * P) := by
  have : IsProbabilityMeasure (μ.map (fun x ↦ g • x)) := by infer_instance
  rw [add_comm]
  exact (hμ.scale g).conv stdGaussian_centered

theorem Centered.matched (hμ : Centered μ P) (hp : 0 < P) (hle : μ ≤ volume) :
    Matched μ P :=
  matched_of_finite hp hμ.second hμ.power (finite_of_le_volume hle hp hμ.second)

/-- All four noisy observations meet the analytic requirements in (11)
from the input means and total powers alone. -/
theorem channel_matched {g₁ g₂ : ℝ} (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    (hμ : Centered μ c.P₁) (hν : Centered ν c.P₂) :
    Matched (μ ∗ noisy g₂ ν) c.S₁ ∧ Matched (ν ∗ noisy g₁ μ) c.S₂ ∧
    Matched (noisy g₂ ν) c.B₁ ∧ Matched (noisy g₁ μ) c.B₂ := by
  have : IsProbabilityMeasure (noisy g₁ μ) := by unfold noisy; infer_instance
  have : IsProbabilityMeasure (noisy g₂ ν) := by unfold noisy; infer_instance
  have hV₁ : Centered (noisy g₂ ν) c.B₁ := by
    rw [Channel.B₁, ← hg₂]
    exact hν.noisy g₂
  have hV₂ : Centered (noisy g₁ μ) c.B₂ := by
    rw [Channel.B₂, ← hg₁]
    exact hμ.noisy g₁
  have hle₁ : noisy g₂ ν ≤ volume := by
    unfold noisy
    exact conv_le_volume _ stdGaussian_le_volume
  have hle₂ : noisy g₁ μ ≤ volume := by
    unfold noisy
    exact conv_le_volume _ stdGaussian_le_volume
  exact ⟨(hμ.conv hV₁).matched c.S₁_pos (conv_le_volume μ hle₁),
    (hν.conv hV₂).matched c.S₂_pos (conv_le_volume ν hle₂),
    hV₁.matched c.B₁_pos hle₁, hV₂.matched c.B₂_pos hle₂⟩

/-- Independent input laws, with transmitter-indexed outgoing gains.
The returned block contains raw differential entropies, in nats. -/
def channelBlock (μ ν : Measure E) (g₁ g₂ : ℝ) : Block :=
  block (μ ∗ noisy g₂ ν) (ν ∗ noisy g₁ μ) (noisy g₂ ν) (noisy g₁ μ)

/-- Actual-law hypotheses needed for the positive-gain part of (23).
No nonnegativity, axis, entropy or density assumptions occur here. -/
def PositiveComparisons (c : Channel) (μ ν : Measure E) (g₁ g₂ : ℝ) : Prop :=
  0 < c.q₁ → 0 < c.q₂ →
    Chord.Comparison (c.q₁ * c.P₁) (c.q₁ * c.B₁)
      (divWhite (μ ∗ noisy g₂ ν) c.S₁) (divWhite (noisy g₁ μ) c.B₂) (divWhite (noisy g₂ ν) c.B₁) ∧
    Chord.Comparison (c.q₂ * c.P₂) (c.q₂ * c.B₂)
      (divWhite (ν ∗ noisy g₁ μ) c.S₂) (divWhite (noisy g₂ ν) c.B₁) (divWhite (noisy g₁ μ) c.B₂)

/-- The block facts used in the converse, reduced to a single missing
analytic implication for each receiver when both cross gains are nonzero. -/
theorem centered_block_facts {g₁ g₂ : ℝ} (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    (hμ : Centered μ c.P₁) (hν : Centered ν c.P₂)
    (hc : PositiveComparisons c μ ν g₁ g₂) :
    Chord.BlockFacts c (Module.finrank ℝ E) (channelBlock μ ν g₁ g₂) := by
  obtain ⟨hy₁, hy₂, hv₁, hv₂⟩ := channel_matched hg₁ hg₂ hμ hν
  exact channel_block_facts hg₁ hg₂ hy₁ hy₂ hv₁ hv₂
    (fun h k => (hc h k).1) (fun h k => (hc h k).2)

/-- For either weak Z channel the full-power entropy bound needs no
positive-gain comparison and no density assumptions on either input. -/
theorem axis_block_bound {g₁ g₂ : ℝ} (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    (hμ : Centered μ c.P₁) (hν : Centered ν c.P₂)
    (hz : c.q₁ = 0 ∨ c.q₂ = 0) (hle : c.q₁ + c.q₂ ≤ 1) :
    (channelBlock μ ν g₁ g₂).sumI ≤ Module.finrank ℝ E * c.rate := by
  have hc : PositiveComparisons c μ ν g₁ g₂ := by
    intro h₁ h₂
    exact False.elim (hz.elim h₁.ne' h₂.ne')
  have hf := centered_block_facts hg₁ hg₂ hμ hν hc
  apply (sum_bound_iff c _ _).mpr
  rcases hz with hz | hz
  · obtain ⟨he, hn, hd⟩ := hf.axis₁ hz (by simpa [hz] using hle)
    exact add_nonneg (sub_nonneg.mpr (he.le.trans hn)) (sub_nonneg.mpr hd)
  · obtain ⟨he, hn, hd⟩ := hf.axis₂ hz (by simpa [hz] using hle)
    exact add_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr (he.le.trans hn))

end
end TIN.EntropyKL
