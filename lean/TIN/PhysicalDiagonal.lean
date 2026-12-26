import TIN.Weighted
import TIN.PhysicalCode
import TIN.GaussianDet

/-!
# Realizing every diagonal test on the physical channel

For each allocation we use one pair of centered Gaussian laws with
diagonal covariance matrices. Input covariances may be singular. The
identity receiver noise makes each observed covariance positive definite.
The same pair of laws gives both output deficits and both disturbance
deficits. Only the squared outgoing gains enter the resulting formulas.
-/

namespace TIN.PhysicalDiagonal

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open EntropyKL KernelDPI PhysicalCode Deficits Weighted Sharp
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {n : ℕ} {x y : Fin n → ℝ} {P Q : ℝ}

/-- A zero-mean Gaussian block with the specified coordinate variances. -/
def input (x : Fin n → ℝ) : Measure (Space n) :=
  multivariateGaussian 0 (diagonal x)

instance input_probability (x : Fin n → ℝ) : IsProbabilityMeasure (input x) := by
  unfold input
  infer_instance

/-- The prescribed trace gives exactly the total power of this input,
including when some entries of the allocation vanish. -/
theorem input_centered (hx : ∀ i, 0 ≤ x i) (ht : (∑ i, x i) = n * P) :
    Centered (input x) P := by
  have hd : (diagonal x).PosSemidef := posSemidef_diagonal_iff.mpr hx
  unfold input
  refine ⟨IsGaussian.integrable_id, integral_id_multivariateGaussian, ?_, ?_⟩
  · exact (memLp_two_iff_integrable_sq_norm (by fun_prop)).mp
      IsGaussian.memLp_two_id
  · rw [GaussianDet.power _ hd, trace_diagonal, ht, finrank_euclideanSpace,
      Fintype.card_fin, norm_zero]
    ring

/-- If the sum of the variances is `n * V`, the linear terms of `psi`
cancel. This leaves the difference between the white reference entropy
and the Gaussian log determinant after normalization. -/
theorem deficit_product {z : Fin n → ℝ} {V : ℝ}
    (hz : ∀ i, 0 < z i) (hV : 0 < V) (ht : (∑ i, z i) = n * V) :
    2 * (entropy (stdGaussian (Space n)) -
      Deficits.h n (standardEntropy n + Real.log (∏ i, z i) / 2) V) =
      ∑ i, psi (z i / V) := by
  have he (i : Fin n) : psi (z i / V) =
      z i / V - 1 - (Real.log (z i) - Real.log V) := by
    rw [psi, Real.log_div (hz i).ne' hV.ne']
  rw [entropy_stdGaussian, finrank_euclideanSpace, Fintype.card_fin, Deficits.h,
    Real.log_sqrt hV.le, Real.log_prod (fun i _ => (hz i).ne')]
  simp only [he, Finset.sum_sub_distrib, ← Finset.sum_div, ht,
    mul_div_cancel_right₀ _ hV.ne', Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- One receiver. The desired user allocates `x` and the interfering
user allocates `y`. The disturbance deficit here belongs to that
interfering transmitter. -/
theorem receiver_profiles (g : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (htx : (∑ i, x i) = n * P) (hty : (∑ i, y i) = n * Q) :
    let V := noisy g (input y)
    let Y := input x ∗ V
    2 * (entropy (stdGaussian (Space n)) -
      Deficits.h n (entropy Y) (P + (1 + g ^ 2 * Q))) = outputCost P (g ^ 2) Q x y ∧
    2 * (entropy (stdGaussian (Space n)) -
      Deficits.h n (entropy V) (1 + g ^ 2 * Q)) = disturbanceCost (g ^ 2) Q y := by
  have hA : (diagonal x).PosSemidef := posSemidef_diagonal_iff.mpr hx
  have hC : (diagonal y).PosSemidef := posSemidef_diagonal_iff.mpr hy
  have hB (i : Fin n) : 0 < 1 + g ^ 2 * y i :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (sq_nonneg _) (hy i))
  have hS (i : Fin n) : 0 < x i + (1 + g ^ 2 * y i) :=
    add_pos_of_nonneg_of_pos (hx i) (hB i)
  have hb : (∑ i, (1 + g ^ 2 * y i)) = n * (1 + g ^ 2 * Q) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hty, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hs : (∑ i, (x i + (1 + g ^ 2 * y i))) = n * (P + (1 + g ^ 2 * Q)) := by
    rw [Finset.sum_add_distrib, htx, hb, ← mul_add]
  dsimp only [input]
  constructor
  · have he := (GaussianDet.entropy_multivariateGaussian
      ((0 : Space n) + g • (0 : Space n))
      (Covariance.output_posDef (sq_nonneg g) hA hC)).2
    rw [Fintype.card_fin, Covariance.det_output_diagonal] at he
    have hadd (i : Fin n) : 1 + x i + g ^ 2 * y i = x i + (1 + g ^ 2 * y i) := by ring
    simp_rw [hadd] at he
    unfold Covariance.output at he
    rw [GaussianDet.output_gaussian g _ _ hA hC, he]
    exact deficit_product hS (by positivity) hs
  · have he := (GaussianDet.entropy_multivariateGaussian (g • (0 : Space n))
      (PosDef.one.add_posSemidef (hC.smul (sq_nonneg g)))).2
    rw [Fintype.card_fin, Spectrum.det_disturbance_diagonal] at he
    rw [GaussianDet.noisy_gaussian g _ hC, he]
    exact deficit_product hB (by positivity) hb

variable {c : Channel} {g₁ g₂ : ℝ}

/-- All four diagonal tests occur in the full class of actual input
laws, for any signs of the two gains. Zero powers and gains are allowed. -/
theorem contains_diagonal (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂) :
    ContainsDiagonal c (Full c g₁ g₂) := by
  intro n _ x y hx hy htx hty
  have hr₁ := receiver_profiles g₂ c.hp₁ c.hp₂ hx hy htx hty
  have hr₂ := receiver_profiles g₁ c.hp₂ c.hp₁ hy hx hty htx
  rw [hg₂] at hr₁
  rw [hg₁] at hr₂
  refine ⟨channelBlock (input x) (input y) g₁ g₂, ?_, hr₁.1, hr₂.1, hr₂.2, hr₁.2⟩
  exact ⟨⟨input x, inferInstance⟩, ⟨input y, inferInstance⟩,
    input_centered hx htx, input_centered hy hty, rfl⟩

open Coordinates Weights

/-- Necessity in Theorem 3 holds on the actual channel without any
interpolation hypotheses. -/
theorem necessary (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    (h₁ : 0 < c.P₁) (h₂ : 0 < c.P₂) (hq₁ : 0 < c.q₁) (hq₂ : 0 < c.q₂)
    (hw : W c (Full c g₁ g₂)) : Test c.q₁ c.q₂ c.P₁ c.P₂ :=
  Weighted.test_of_W h₁ h₂ hq₁ hq₂ (contains_diagonal hg₁ hg₂) hw

/-- Necessity in the ordered closed form of (16)–(17). -/
theorem closed_necessary (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    (h₁ : 0 < c.P₁) (h₂ : 0 < c.P₂) (hq₁ : 0 < c.q₁) (hq₂ : 0 < c.q₂)
    (hord : signalFraction c.P₂ c.q₁ c.P₁ ≤ signalFraction c.P₁ c.q₂ c.P₂)
    (hw : W c (Full c g₁ g₂)) :
    closedTest (signalFraction c.P₁ c.q₂ c.P₂) (signalFraction c.P₂ c.q₁ c.P₁)
      (gainRatio c.q₁ c.q₂ c.P₁ c.P₂) (gainRatio c.q₂ c.q₁ c.P₂ c.P₁) :=
  (test_iff_closedTest hq₁ hq₂ h₁ h₂ hord).mp (necessary hg₁ hg₂ h₁ h₂ hq₁ hq₂ hw)

/-- For the converse direction the only additional input here is
`PhysicalCode.Paths`, the analytic realization for positive gains. -/
theorem theorem_three (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    (h₁ : 0 < c.P₁) (h₂ : 0 < c.P₂) (hq₁ : 0 < c.q₁) (hq₂ : 0 < c.q₂)
    (hord : signalFraction c.P₂ c.q₁ c.P₁ ≤ signalFraction c.P₁ c.q₂ c.P₂)
    (hp : PhysicalCode.Paths c g₁ g₂) :
    W c (Full c g₁ g₂) ↔
      closedTest (signalFraction c.P₁ c.q₂ c.P₂) (signalFraction c.P₂ c.q₁ c.P₁)
        (gainRatio c.q₁ c.q₂ c.P₁ c.P₂) (gainRatio c.q₂ c.q₁ c.P₂ c.P₁) :=
  Weighted.theorem_three h₁ h₂ hq₁ hq₂ hord (full_facts hg₁ hg₂ hp)
    (contains_diagonal hg₁ hg₂)

end
end TIN.PhysicalDiagonal
