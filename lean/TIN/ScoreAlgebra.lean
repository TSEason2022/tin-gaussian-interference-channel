import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Finiteness

/-!
# A scalar coordinate of the two relative scores

The relative scores f and g obey the affine relation f + k g = b at
each fixed input. Conditional centering gives the energy splitting.
The two scalar Stein identities suffice for the weighted information
identity by testing the pointwise mixture derivative with f.
-/

namespace TIN.ScoreAlgebra

noncomputable section
open MeasureTheory
open scoped ENNReal

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {k R t : ℝ}

section Coordinate

variable {p f g u : Ω → ℝ} {b : ℝ}

private local instance : ENNReal.HolderTriple 4 4 2 := by
  constructor
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

omit [IsProbabilityMeasure μ] in
private theorem int_sq (hp : MemLp p 2 μ) (hg : MemLp g 4 μ) :
    Integrable (fun y => p y * g y ^ 2) μ := by
  have hh : MemLp (fun y => g y * g y) 2 μ := hg.fun_mul hg
  simp_rw [sq]
  exact hp.integrable_mul hh

omit [IsProbabilityMeasure μ] in
private theorem int_test (hp : MemLp p 2 μ) (hg : MemLp g 4 μ) (hu : MemLp u 4 μ)
    (hf : MemLp f 4 μ) (t : ℝ) :
    Integrable (fun y => f y * (p y * (g y - u y / t))) μ := by
  have hv : MemLp (fun y => g y - u y / t) 4 μ := by
    simp_rw [div_eq_mul_inv]
    exact hg.sub (hu.mul_const _)
  have hh : MemLp (fun y => f y * (g y - u y / t)) 2 μ := hf.fun_mul hv
  simp_rw [mul_left_comm (f _) (p _)]
  exact hp.integrable_mul hh

omit [IsProbabilityMeasure μ] in
/-- Energy of a relative score in terms of the raw score and the
coordinate Stein identity. -/
theorem energy (hp : MemLp p 2 μ) (hg : MemLp g 4 μ) (hu : MemLp u 4 μ)
    (h₁ : (∫ y, u y * (p y * (g y - u y / t)) ∂μ) = -1) :
    (∫ y, p y * g y ^ 2 ∂μ) =
      (∫ y, p y * u y ^ 2 ∂μ) / t ^ 2 - 1 / t +
      (∫ y, g y * (p y * (g y - u y / t)) ∂μ) := by
  have he (y : Ω) : p y * g y ^ 2 =
      p y * u y ^ 2 / t ^ 2 + (u y * (p y * (g y - u y / t))) / t +
      g y * (p y * (g y - u y / t)) := by ring
  have hi := (int_sq hp hu).div_const (t ^ 2)
  have hj := (int_test hp hg hu hu t).div_const t
  have hh : Integrable (fun y => p y * u y ^ 2 / t ^ 2 +
      u y * (p y * (g y - u y / t)) / t) μ := hi.add hj
  simp_rw [he]
  rw [integral_add hh (int_test hp hg hu hg t), integral_add hi hj,
    integral_div, integral_div, h₁]
  ring

/-- Squared norms split because the conditional noise score is centered. -/
theorem split (hp : MemLp p 2 μ) (hg : MemLp g 4 μ) (hm : (∫ y, p y ∂μ) = 1)
    (hz : (∫ y, p y * g y ∂μ) = 0) (ha : ∀ y, f y + k * g y = b) :
    (∫ y, p y * f y ^ 2 ∂μ) = b ^ 2 + k ^ 2 * (∫ y, p y * g y ^ 2 ∂μ) := by
  have he (y : Ω) : p y * f y ^ 2 = b ^ 2 * p y - (2 * b * k) * (p y * g y) +
      k ^ 2 * (p y * g y ^ 2) := by rw [← ha y]; ring
  have hi := (hp.integrable (by norm_num)).const_mul (b ^ 2)
  have hpg : Integrable (fun y => p y * g y) μ :=
    hp.integrable_mul (hg.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4))
  have hj := hpg.const_mul (2 * b * k)
  have hh : Integrable (fun y => b ^ 2 * p y - (2 * b * k) * (p y * g y)) μ := hi.sub hj
  simp_rw [he]
  rw [integral_add hh ((int_sq hp hg).const_mul _), integral_sub hi hj,
    integral_const_mul, integral_const_mul, integral_const_mul, hm, hz]
  ring

/-- The affine part of the score cancels against the raw score's zeroth
moment. -/
theorem cancel (hp : MemLp p 2 μ) (hg : MemLp g 4 μ) (hu : MemLp u 4 μ)
    (hz : (∫ y, p y * (g y - u y / t) ∂μ) = 0) (ha : ∀ y, f y + k * g y = b) :
    (∫ y, f y * (p y * (g y - u y / t)) ∂μ) =
      -k * (∫ y, g y * (p y * (g y - u y / t)) ∂μ) := by
  have he (y : Ω) : f y * (p y * (g y - u y / t)) = b * (p y * (g y - u y / t)) -
      k * (g y * (p y * (g y - u y / t))) := by rw [← ha y]; ring
  have hv : MemLp (fun y => g y - u y / t) 4 μ := by
    simp_rw [div_eq_mul_inv]
    exact hg.sub (hu.mul_const _)
  have hi : Integrable (fun y => p y * (g y - u y / t)) μ :=
    hp.integrable_mul (hv.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4))
  simp_rw [he]
  rw [integral_sub (hi.const_mul _) ((int_test hp hg hu hg t).const_mul _),
    integral_const_mul, integral_const_mul, hz]
  ring

end Coordinate

section Mixture
variable [Fintype ι] {α b : ι → ℝ} {q f Y : Ω → ℝ} {r g N : ι → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
private theorem integrate_sum {u : Ω → ℝ} {w : ι → Ω → ℝ}
    (he : ∀ y, u y = ∑ i, α i * w i y) (hi : ∀ i, Integrable (w i) μ) :
    (∫ y, u y ∂μ) = ∑ i, α i * ∫ y, w i y ∂μ := by
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => (hi i).const_mul (α i))]
  simp_rw [integral_const_mul]

/-- One-coordinate information identity and orthogonal score decomposition.
The derivative of the mixture is tested only against the output score. -/
theorem weighted (hq : MemLp q 2 μ) (hr : ∀ i, MemLp (r i) 2 μ)
    (hY : MemLp Y 4 μ) (hN : ∀ i, MemLp (N i) 4 μ)
    (hf : MemLp f 4 μ) (hg : ∀ i, MemLp (g i) 4 μ)
    (hs : ∑ i, α i = 1) (hmix : ∀ y, q y = ∑ i, α i * r i y)
    (hpost : ∀ y, q y * (f y - Y y / R) = ∑ i, α i * (r i y * (g i y - N i y / t)))
    (ha : ∀ i y, f y + k * g i y = b i)
    (hmass : ∀ i, (∫ y, r i y ∂μ) = 1)
    (hcg : ∀ i, (∫ y, r i y * g i y ∂μ) = 0)
    (hzero : ∀ i, (∫ y, r i y * (g i y - N i y / t) ∂μ) = 0)
    (hout : (∫ y, Y y * (q y * (f y - Y y / R)) ∂μ) = -1)
    (hnoise : ∀ i, (∫ y, N i y * (r i y * (g i y - N i y / t)) ∂μ) = -1) :
    ((∫ y, q y * f y ^ 2 ∂μ) + k * (∑ i, α i * ∫ y, r i y * g i y ^ 2 ∂μ) =
      (∫ y, q y * Y y ^ 2 ∂μ) / R ^ 2 - 1 / R +
        k * ((∑ i, α i * ∫ y, r i y * N i y ^ 2 ∂μ) / t ^ 2 - 1 / t)) ∧
    ((∫ y, q y * f y ^ 2 ∂μ) = (∑ i, α i * b i ^ 2) +
      k ^ 2 * (∑ i, α i * ∫ y, r i y * g i y ^ 2 ∂μ)) := by
  constructor
  · have he : (∫ y, f y * (q y * (f y - Y y / R)) ∂μ) =
        ∑ i, α i * (∫ y, f y * (r i y * (g i y - N i y / t)) ∂μ) := by
      refine integrate_sum (w := fun i y => f y * (r i y * (g i y - N i y / t)))
        ?_ (fun i => int_test (hr i) (hg i) (hN i) hf t)
      intro y
      rw [hpost, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [energy hq hf hY hout, he]
    have hsum : (∑ i, α i * (∫ y, f y * (r i y * (g i y - N i y / t)) ∂μ)) +
        k * (∑ i, α i * ∫ y, r i y * g i y ^ 2 ∂μ) =
        k * ((∑ i, α i * ∫ y, r i y * N i y ^ 2 ∂μ) / t ^ 2 - 1 / t) := by
      have ht : (1 : ℝ) / t = ∑ i, α i * (1 / t) := by
        rw [← Finset.sum_mul, hs, one_mul]
      rw [ht, Finset.sum_div, ← Finset.sum_sub_distrib,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [energy (hr i) (hg i) (hN i) (hnoise i),
        cancel (hr i) (hg i) (hN i) (hzero i) (ha i)]
      ring
    rw [add_assoc,hsum]
  · have he : (∫ y, q y * f y ^ 2 ∂μ) = ∑ i, α i * (∫ y, r i y * f y ^ 2 ∂μ) := by
      refine integrate_sum (w := fun i y => r i y * f y ^ 2) ?_
        (fun i => int_sq (hr i) hf)
      intro y
      rw [hmix, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [he, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [split (hr i) (hg i) (hmass i) (hcg i) (ha i)]
    ring

end Mixture
end
end TIN.ScoreAlgebra
