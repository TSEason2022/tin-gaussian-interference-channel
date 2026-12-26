import TIN.ScalarMMSE
import TIN.MatrixKL
import TIN.FiniteReceiver

/-!
# The deficit profile of a finite signal in white Gaussian noise

For signal power P per coordinate and noise variance s, the fraction P/(P+s)
is strictly below one. This lets the two-level proof use profile convexity
without any limiting assumption at a noiseless endpoint.
-/

namespace TIN.TwoOutput
noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory KernelDPI EntropyKL
open scoped ENNReal

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {p : ι → ℝ} {x : ι → E} {P s : ℝ}

/-- The finite signal is standardized by its root mean power per coordinate. -/
def profile (P : ℝ) (p : ι → ℝ) (x : ι → E) : ℝ → ℝ :=
  ScalarMMSE.deficit p (fun i => (Real.sqrt P)⁻¹ • x i)

omit [BorelSpace E] in
theorem profile_zero (h1 : ∑ i, p i = 1) (x : ι → E) (P : ℝ) :
    profile P p x 0 = 0 := ScalarMMSE.deficit_zero h1 _

variable [Nonempty ι]

theorem profile_convex (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    (hn : 0 < (Module.finrank ℝ E : ℝ)) (x : ι → E) (P : ℝ) :
    ConvexOn ℝ (Set.Ico 0 1) (profile P p x) :=
  ScalarMMSE.deficit_convex hp h1 hn _

omit [Nonempty ι] [Fintype ι] in
/-- Rescaling by the noise standard deviation preserves the divergence
to the matched Gaussian. The divergence is finite. -/
theorem normalize {μ : Measure E} [IsProbabilityMeasure μ] (hμ : Centered μ P)
    (hP : 0 < P) (hs : 0 < s) :
    let g := (Real.sqrt s)⁻¹
    klDiv (μ ∗ white E s) (white E (P + s)) ≠ ∞ ∧
    divWhite (μ ∗ white E s) (P+s) =
      standardEntropy (Module.finrank ℝ E) -
        Deficits.h (Module.finrank ℝ E) (entropy (noisy g μ)) (1 + g^2 * P) := by
  intro g
  have hg : g ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hs).ne'
  have hv : 0 < 1 + g^2 * P := by positivity
  have hlin : (μ ∗ white E s).map (fun y => g • y) =
      μ.map (fun y => g • y) ∗ (white E s).map (fun y => g • y) :=
    Measure.map_conv_continuousLinearMap (g • ContinuousLinearMap.id ℝ E)
  have he : g^2 * (P+s) = 1 + g^2 * P := by
    rw [mul_add, add_comm, show g^2 * s = 1 by
      rw [show g = (Real.sqrt s)⁻¹ by rfl, inv_pow, Real.sq_sqrt hs.le, inv_mul_cancel₀ hs.ne']]
  have hkl := FiniteReceiver.kl_scale (μ ∗ white E s) hg (add_pos hP hs).le
  rw [hlin, he, show (white E s).map (fun y => g • y) = stdGaussian E from normalize_white hs]
    at hkl
  have : IsProbabilityMeasure (noisy g μ) := by unfold noisy; infer_instance
  have hl : noisy g μ ≤ volume := by
    unfold noisy
    exact conv_le_volume _ stdGaussian_le_volume
  rw [divWhite, ← hkl]
  exact klDiv_matched hv ((hμ.noisy g).matched hv hl)

/-- Gaussian addition turns the scalar profile into the exact divergence
of the output from its matched Gaussian, in nats. -/
theorem profile_eq (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    (hμ : Centered (MatrixKL.law p x) P) (hP : 0 < P) (hs : 0 < s) :
    profile P p x (P/(P+s)) = divWhite (MatrixKL.law p x ∗ white E s) (P+s) := by
  have := MatrixKL.law_prob hp h1 x
  let g := (Real.sqrt s)⁻¹
  have hv : 0 < 1 + g^2 * P := by positivity
  have hr : ScalarMMSE.snr (P/(P+s)) = P/s := by
    unfold ScalarMMSE.snr
    rw [show 1-P/(P+s) = s/(P+s) by field_simp; ring, div_div_div_cancel_right₀
      (add_pos hP hs).ne']
  have he : ScalarMMSE.signal (fun i => (Real.sqrt P)⁻¹ • x i)
      (Real.sqrt (ScalarMMSE.snr (P/(P+s)))) = fun i => g • x i := by
    funext i
    rw [ScalarMMSE.signal, hr, Real.sqrt_div hP.le, smul_smul]
    congr 1
    unfold g
    have := Real.sqrt_pos.mpr hP
    field_simp
  have hlog : 1-P/(P+s) = (1+g^2 * P)⁻¹ := by
    unfold g
    rw [inv_pow, Real.sq_sqrt hs.le]
    field_simp
    ring
  rw [profile, ScalarMMSE.deficit, he, MatrixKL.scaled_entropy hp h1 x g, entropy_stdGaussian,
    (normalize hμ hP hs).2, Deficits.h, hlog, Real.log_inv, Real.log_sqrt hv.le]
  change _ = _ - (entropy (noisy g (MatrixKL.law p x)) - _ * (Real.log (1 + g ^ 2 * P) / 2))
  ring

end
end TIN.TwoOutput
