import TIN.FiniteCost
import TIN.VarianceKL

/-!
# Orthogonal summation of the stationary score identities

A receiver coordinate contributes its squared score and one reference
variance term. Parseval converts the coordinate second moments to powers
before summing the finite mixture. The number of variance terms is the real
dimension of the output space, independent of the number of input atoms.
-/

namespace TIN.ScoreEnergy
noncomputable section

open MeasureTheory
open scoped RealInnerProductSpace

variable {ι J E : Type*} [Fintype ι] [Fintype J] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
theorem parseval (B : OrthonormalBasis ι ℝ E) (y : E) :
    ∑ i, ⟪y, B i⟫ ^ 2 = ‖y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← B.sum_inner_mul_inner]
  exact Finset.sum_congr rfl fun i _ => by rw [sq, real_inner_comm (B i) y]

variable [FiniteDimensional ℝ E]
open KernelDPI

/-- Parseval inside a conditional second moment, with the density taken
relative to a fixed Gaussian law. The fourth Gaussian moment and L² of
the density justify each of the coordinate integrals. -/
theorem power_sum (B : OrthonormalBasis ι ℝ E) {W : ℝ} {r : E → ℝ}
    (hr : MemLp r 2 (white E W)) (c : E) :
    (∑ i, ∫ y, r y * ⟪y - c, B i⟫ ^ 2 ∂white E W) =
      ∫ y, r y * ‖y - c‖ ^ 2 ∂white E W := by
  have hi (i : ι) : Integrable (fun y => r y * ⟪y - c, B i⟫ ^ 2) (white E W) := by
    suffices hm : MemLp (fun y => ⟪y - c, B i⟫ ^ 2) 2 (white E W) from hr.integrable_mul hm
    refine (FiniteCost.shifted_norm_sq_memLp_two W c).mono (by fun_prop) ?_
    filter_upwards with y
    simp only [Real.norm_eq_abs, abs_pow, sq_abs]
    rw [← parseval B]
    exact Finset.single_le_sum (f := fun j => ⟪y - c, B j⟫ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [← Finset.mul_sum, parseval]

/-- Average output score energy. -/
def F (μ : Measure E) (q : E → ℝ) (f : ι → E → ℝ) :=
  ∑ i, ∫ y, q y * f i y ^ 2 ∂μ

/-- Average conditional-noise score energy. -/
def G (μ : Measure E) (α : J → ℝ) (r : J → E → ℝ) (g : J → ι → E → ℝ) :=
  ∑ j, α j * F μ (r j) (g j)

/-- Squared energy of the conditional mean score. -/
def meanEnergy (α : J → ℝ) (b : J → ι → ℝ) := ∑ j, α j * ∑ i, b j i ^ 2

/-- Signed energy difference in the frozen-reference derivative. -/
def shift (W : ℝ) (q : E → ℝ) (c : E) (v : ℝ) :=
  (∫ y, q y * ‖y - c‖ ^ 2 ∂white E W) / v ^ 2 - (Module.finrank ℝ E : ℝ) / v

theorem weighted (B : OrthonormalBasis ι ℝ E) {α : J → ℝ} {W R t k : ℝ}
    {q : E → ℝ} {r : J → E → ℝ} {x : J → E}
    (hq : MemLp q 2 (white E W)) (hr : ∀ j, MemLp (r j) 2 (white E W))
    (ha : ∑ j, α j = 1)
    {f : ι → E → ℝ} {g : J → ι → E → ℝ} {b : J → ι → ℝ}
    (h : ∀ i, let μ := white E W
      ((∫ y, q y * f i y ^ 2 ∂μ) + k * (∑ j, α j * ∫ y, r j y * g j i y ^ 2 ∂μ) =
        (∫ y, q y * ⟪y - 0, B i⟫ ^ 2 ∂μ) / R ^ 2 - 1 / R +
        k * ((∑ j, α j * ∫ y, r j y * ⟪y - x j, B i⟫ ^ 2 ∂μ) / t ^ 2 - 1 / t)) ∧
      ((∫ y, q y * f i y ^ 2 ∂μ) = (∑ j, α j * b j i ^ 2) +
        k ^ 2 * (∑ j, α j * ∫ y, r j y * g j i y ^ 2 ∂μ))) :
    let μ := white E W
    F μ q f + k * G μ α r g = shift W q 0 R + k * (∑ j, α j * shift W (r j) (x j) t) ∧
    F μ q f = meanEnergy α b + k ^ 2 * G μ α r g := by
  intro μ
  have h₁ := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => (h i).1)
  have h₂ := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => (h i).2)
  have eg : (∑ i, ∑ j, α j * (∫ y, r j y * g j i y ^ 2 ∂μ)) = G μ α r g := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, G, F]
  have eb : (∑ i, ∑ j, α j * b j i ^ 2) = meanEnergy α b := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, meanEnergy]
  constructor
  · have ep : (∑ i, ∑ j, α j * (∫ y, r j y * ⟪y - x j, B i⟫ ^ 2 ∂μ)) =
        ∑ j, α j * (∫ y, r j y * ‖y - x j‖ ^ 2 ∂μ) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by
        rw [← Finset.mul_sum, power_sum B (hr j) (x j)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, eg,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_div, ep,
      power_sum B hq 0] at h₁
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Module.finrank_eq_card_basis B.toBasis, ← mul_div_assoc, mul_one] at h₁
    unfold shift
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ha, one_mul]
    simp only [← mul_div_assoc, ← Finset.sum_div]
    rw [mul_sub k, ← mul_div_assoc, ← mul_div_assoc] at h₁
    exact h₁
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, eg, eb] at h₂
    exact h₂

end
end TIN.ScoreEnergy
