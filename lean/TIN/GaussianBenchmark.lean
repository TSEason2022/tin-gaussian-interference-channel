import TIN.AdditiveMI
import TIN.GaussianDet
import TIN.Threshold

/-!
# Proposition 1 for independent Gaussian input laws

The input measures are arbitrary Gaussians under separate second-moment
constraints. Neither invertibility nor zero means are required. Outgoing
gains are signed and have the same square. The two marginal additive
channels use independent disturbances, each with the law induced by
the other input and independent standard Gaussian noise.

The converse witness spends all the energy of each user. If the scalar margin is negative, the witness strictly improves the
sum for every sufficiently large block length.
The threshold in this file concerns Gaussian input laws only.
-/

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped ENNReal Topology MatrixOrder

namespace TIN.GaussianBenchmark

open GaussianDet EntropyKL KernelDPI

noncomputable section

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {P g₁ g₂ : ℝ} {A C : Matrix (Fin n) (Fin n) ℝ}

def target (n : ℕ) (P q : ℝ) : ℝ :=
  n * Real.log (Gaussian.S P q / Gaussian.B P q)

theorem target_nonneg (hP : 0 ≤ P) {q : ℝ} (hq : 0 ≤ q) (n : ℕ) :
    0 ≤ target n P q := by
  have hb : 0 < Gaussian.B P q := by unfold Gaussian.B; positivity
  exact mul_nonneg (Nat.cast_nonneg _)
    (Real.log_nonneg ((one_le_div hb).mpr (le_add_of_nonneg_left hP)))

/-- Spectrum.logdetRate counts twice the sum for a real block. -/
theorem entropy_logdet (hg : g₂ ^ 2 = g₁ ^ 2) (a b : Space n)
    (hA : A.PosSemidef) (hC : C.PosSemidef) :
    (channelBlock (multivariateGaussian a A) (multivariateGaussian b C) g₁ g₂).sumI =
      Spectrum.logdetRate (g₁ ^ 2) A C / 2 := by
  rw [block_sum _ _ _ _ hA hC, hg]
  rfl

/-- The diagonal covariance used in the single exceptional coordinate construction. -/
def allocated (P x : ℝ) (n : ℕ) : Measure (Space (n + 1)) :=
  multivariateGaussian 0 (diagonal (Gaussian.allocation P x n))

instance allocated_isGaussian (P x : ℝ) (n : ℕ) : IsGaussian (allocated P x n) := by
  unfold allocated
  infer_instance

theorem exceptional_entropy (hP : 0 < P) (hg : g₂ ^ 2 = g₁ ^ 2) :
    let q := g₁ ^ 2
    let x := Gaussian.B P q * Gaussian.S P q - 1
    ∀ᶠ n : ℕ in atTop,
      (∫ t, ‖t‖ ^ 2 ∂allocated P x n) = ((n + 1 : ℕ) : ℝ) * P ∧
      (∫ t, ‖t‖ ^ 2 ∂allocated P 0 n) = ((n + 1 : ℕ) : ℝ) * P ∧
      |2 * (target (n + 1) P q -
          (channelBlock (allocated P x n) (allocated P 0 n) g₁ g₂).sumI) -
        Gaussian.J P q| ≤ Gaussian.remainder P q (P - x) P / n := by
  intro q x
  have hq : 0 ≤ q := sq_nonneg _
  have hb : 1 ≤ Gaussian.B P q := le_add_of_nonneg_right (mul_nonneg hq hP.le)
  have hs : 1 ≤ Gaussian.S P q := hb.trans (le_add_of_nonneg_left hP.le)
  have hx : 0 ≤ x := sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le hb hs)
  filter_upwards [Gaussian.allocation_feasible hP hx, Gaussian.allocation_feasible hP le_rfl,
    Gaussian.exceptional_coordinate hP hq] with n ha hc h
  have hA := Matrix.posSemidef_diagonal_iff.mpr ha.1
  have hC := Matrix.posSemidef_diagonal_iff.mpr hc.1
  unfold allocated
  rw [power _ hA, power _ hC, Matrix.trace_diagonal, Matrix.trace_diagonal, ha.2, hc.2,
    norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
  refine ⟨rfl, rfl, ?_⟩
  rw [entropy_logdet hg _ _ hA hC, Spectrum.logdetRate_diagonal hq ha.1 hc.1,
    mul_sub, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  unfold Gaussian.loss at h
  rw [Gaussian.rate_diag, mul_left_comm] at h
  exact h

/-- When J < 0, the exceptional-coordinate construction gives a strict
improvement in every sufficiently large dimension, with exact full powers. -/
theorem exceptional_improvement (hP : 0 < P) (hg : g₂ ^ 2 = g₁ ^ 2)
    (hj : Gaussian.J P (g₁ ^ 2) < 0) :
    let q := g₁ ^ 2
    let x := Gaussian.B P q * Gaussian.S P q - 1
    ∀ᶠ n : ℕ in atTop,
      (∫ t, ‖t‖ ^ 2 ∂allocated P x n) = ((n + 1 : ℕ) : ℝ) * P ∧
      (∫ t, ‖t‖ ^ 2 ∂allocated P 0 n) = ((n + 1 : ℕ) : ℝ) * P ∧
      target (n + 1) P q < (channelBlock (allocated P x n) (allocated P 0 n) g₁ g₂).sumI := by
  intro q x
  have ht : Tendsto (fun n : ℕ => Gaussian.remainder P q (P - x) P / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [exceptional_entropy hP hg, ht.eventually (eventually_lt_nhds
      (show 0 < -Gaussian.J P q from neg_pos.mpr hj))] with n h hn
  refine ⟨h.1, h.2.1, ?_⟩
  have hs := (abs_le.mp h.2.2).2.trans_lt hn
  exact sub_neg.mp (neg_of_mul_neg_right (by linarith only [hs] :
    2 * (target (n+1) P q - (channelBlock (allocated P x n) (allocated P 0 n) g₁ g₂).sumI)
      < 0) (by norm_num))

/-- The two KL divergences between a joint input-output law and the
product of its marginals, with the interfering transmitter independent. -/
def sumInfo (μ ν : Measure (Space n)) (g₁ g₂ : ℝ) : ℝ≥0∞ :=
  AdditiveMI.mutualInfo μ (noisy g₂ ν) + AdditiveMI.mutualInfo ν (noisy g₁ μ)

/-- A single receiver with arbitrary, possibly singular Gaussian inputs.
The independent standard Gaussian makes the relevant entropies finite. -/
theorem receiver_info (μ ν : Measure (Space n)) [IsGaussian μ] [IsGaussian ν] (g : ℝ) :
    AdditiveMI.mutualInfo μ (noisy g ν) ≠ ∞ ∧
    (AdditiveMI.mutualInfo μ (noisy g ν)).toReal =
      entropy (μ ∗ noisy g ν) - entropy (noisy g ν) := by
  obtain ⟨a, M, hM, rfl⟩ := gaussian_representation μ
  obtain ⟨b, N, hN, rfl⟩ := gaussian_representation ν
  have hr := receiver g a b hM hN
  let _ : IsProbabilityMeasure (noisy g (multivariateGaussian b N)) := by
    unfold noisy
    infer_instance
  exact AdditiveMI.mutualInfo_eq hr.2.1.1 hr.1.1 hr.2.1.2 hr.1.2

/-- The sum of mutual informations is finite, and only after checking
finiteness do we pass to its real value. -/
theorem info_identity (μ ν : Measure (Space n)) [IsGaussian μ] [IsGaussian ν]
    (g₁ g₂ : ℝ) :
    sumInfo μ ν g₁ g₂ ≠ ∞ ∧
    (sumInfo μ ν g₁ g₂).toReal = (channelBlock μ ν g₁ g₂).sumI := by
  obtain ⟨h₁, e₁⟩ := receiver_info μ ν g₂
  obtain ⟨h₂, e₂⟩ := receiver_info ν μ g₁
  refine ⟨ENNReal.add_ne_top.mpr ⟨h₁,h₂⟩, ?_⟩
  rw [sumInfo, ENNReal.toReal_add h₁ h₂, e₁, e₂]
  rfl

/-- Direct link to the covariance optimization, with both signed gains
and completely arbitrary means. -/
theorem info_logdet (hg : g₂ ^ 2 = g₁ ^ 2) (a b : Space n)
    (hA : A.PosSemidef) (hC : C.PosSemidef) :
    (sumInfo (multivariateGaussian a A) (multivariateGaussian b C) g₁ g₂).toReal =
      Spectrum.logdetRate (g₁ ^ 2) A C / 2 :=
  (info_identity _ _ _ _).2.trans (entropy_logdet hg a b hA hC)

/-- Every independent Gaussian pair under the separate second-moment
budgets, in every positive block length. The bound is in nats per block. -/
def Bound (P g₁ g₂ : ℝ) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ μ ν : Measure (Space n), IsGaussian μ → IsGaussian ν →
    (∫ x, ‖x‖ ^ 2 ∂μ) ≤ n * P → (∫ x, ‖x‖ ^ 2 ∂ν) ≤ n * P →
      sumInfo μ ν g₁ g₂ ≤ ENNReal.ofReal (target n P (g₁ ^ 2))

/-- Explicit witnesses to a negative margin. Both users meet their exact
power budgets, and the strict inequality holds for all large block lengths. -/
theorem strict_witness (hP : 0 < P) (hg : g₂ ^ 2 = g₁ ^ 2)
    (hj : Gaussian.J P (g₁ ^ 2) < 0) :
    let q := g₁ ^ 2
    let x := Gaussian.B P q * Gaussian.S P q - 1
    ∀ᶠ n : ℕ in atTop,
      (∫ t, ‖t‖ ^ 2 ∂allocated P x n) = ((n + 1 : ℕ) : ℝ) * P ∧
      (∫ t, ‖t‖ ^ 2 ∂allocated P 0 n) = ((n + 1 : ℕ) : ℝ) * P ∧
      ENNReal.ofReal (target (n + 1) P q) <
        sumInfo (allocated P x n) (allocated P 0 n) g₁ g₂ := by
  intro q x
  filter_upwards [exceptional_improvement hP hg hj] with n h
  refine ⟨h.1, h.2.1, ?_⟩
  have hi := info_identity (allocated P x n) (allocated P 0 n) g₁ g₂
  rw [← ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hi.1,
    ENNReal.toReal_ofReal (target_nonneg hP.le (sq_nonneg g₁) _), hi.2]
  exact h.2.2

/-- Proposition 1. The sign of J is necessary and sufficient for the bound
on the actual two KL mutual informations. The proof of necessity uses
full-power diagonal Gaussian witnesses with one exceptional coordinate. -/
theorem benchmark_iff (hP : 0 < P) (hg : g₂ ^ 2 = g₁ ^ 2) :
    Bound P g₁ g₂ ↔ 0 ≤ Gaussian.J P (g₁ ^ 2) := by
  constructor
  · intro hb
    by_contra! hj
    obtain ⟨n, h₁, h₂, hstrict⟩ := (strict_witness hP hg hj).exists
    exact hstrict.not_ge (hb (n + 1) (Nat.succ_pos _)
      (allocated P _ n) (allocated P 0 n) inferInstance inferInstance h₁.le h₂.le)
  · intro hj m _ μ ν hμ hν h₁ h₂
    have hi := info_identity μ ν g₁ g₂
    rw [← ENNReal.toReal_le_toReal hi.1 ENNReal.ofReal_ne_top, hi.2,
      ENNReal.toReal_ofReal (target_nonneg hP.le (sq_nonneg g₁) m)]
    exact (entropy_bound_iff hP hg).mpr hj m μ ν hμ hν h₁ h₂

/-- For each choice of signs, the largest positive power at which
the bound holds is the positive root P_G. -/
theorem threshold {g : ℝ} (hg : 0 < g) (hg' : g < 1 / Real.sqrt 2)
    (h₁ : g₁ ^ 2 = g ^ 2) (h₂ : g₂ ^ 2 = g ^ 2) :
    {p : ℝ | 0 < p ∧ Bound p g₁ g₂} = Set.Ioc 0 (Threshold.P_G g) ∧
    Gaussian.J (Threshold.P_G g) (g ^ 2) = 0 ∧
    0 < Asymptotic.P_W g ∧ Asymptotic.P_W g < Threshold.P_G g := by
  have hq := pow_lt_pow_left₀ hg' hg.le (by norm_num : (2 : ℕ) ≠ 0)
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hq
  obtain ⟨hw, hsep, _, _, hr⟩ := Threshold.strict_thresholds hg hg'
  refine ⟨?_, hr, hw, hsep⟩
  rw [← (Threshold.P_G_spec hg hq).2.2]
  ext p
  exact and_congr_right fun hp => by rw [benchmark_iff hp (h₂.trans h₁.symm), h₁]

end
end TIN.GaussianBenchmark
