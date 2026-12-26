import TIN.Endpoint

/-!
# KL control of bounded tests

A Hellinger estimate suffices to discharge the bounded-test condition
in Appendix A. The constant obtained here is 2. The proof works with
probability measures on arbitrary measurable spaces and makes the
finite-divergence condition explicit before taking a real value.
-/

namespace TIN.Pinsker

open MeasureTheory InformationTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

noncomputable section

/-- The squared Hellinger integrand is bounded by the KL integrand. -/
theorem hellinger_le_klFun {x : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt x - 1) ^ 2 ≤ klFun x := by
  have h (s : ℝ) : klFun (s ^ 2) = (s - 1) ^ 2 + 2 * s * klFun s := by
    rw [klFun, klFun, Real.log_pow]
    push_cast
    ring
  have he := h (Real.sqrt x)
  rw [Real.sq_sqrt hx] at he
  rw [he]
  exact le_add_of_nonneg_right
    (mul_nonneg (by positivity) (klFun_nonneg (Real.sqrt_nonneg _)))

/-- A pointwise Young inequality. Optimizing the free scalar after
integration avoids dividing by the square root of the divergence. -/
theorem density_bound {x : ℝ} (hx : 0 ≤ x) (r : ℝ) :
    r * |x - 1| ≤ klFun x + r ^ 2 / 2 * (x + 1) := by
  let s := Real.sqrt x
  have hs : s ^ 2 = x := Real.sq_sqrt hx
  have hplus : 0 ≤ s + 1 := add_nonneg (Real.sqrt_nonneg x) zero_le_one
  have hfactor : |x - 1| = |s - 1| * (s + 1) := by
    rw [show x - 1 = (s - 1) * (s + 1) by linarith only [hs], abs_mul, abs_of_nonneg hplus]
  rw [hfactor]
  have hsq : (s + 1) ^ 2 ≤ 2 * (x + 1) := by linarith only [hs, sq_nonneg (s - 1)]
  have hsmall : |s - 1| ^ 2 ≤ klFun x := by rw [sq_abs]; exact hellinger_le_klFun hx
  linarith only [sq_nonneg (|s - 1| - r * (s + 1) / 2), hsmall,
    mul_le_mul_of_nonneg_left hsq (sq_nonneg r)]

variable {E : Type*} [MeasurableSpace E]

/-- L¹ distance of the density from one, including identical laws. -/
theorem density_l1 {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hf : klDiv μ ν ≠ ∞) :
    (∫ x, |(μ.rnDeriv ν x).toReal - 1| ∂ν) ≤ 2 * Real.sqrt (klDiv μ ν).toReal := by
  obtain ⟨hac, hllr⟩ := klDiv_ne_top_iff.mp hf
  have hkl := (integrable_klFun_rnDeriv_iff hac).mpr hllr
  have hρ : Integrable (fun x => (μ.rnDeriv ν x).toReal) ν :=
    Measure.integrable_toReal_rnDeriv
  have hone : Integrable (fun _ => (1 : ℝ)) ν := integrable_const _
  let r := (∫ x, |(μ.rnDeriv ν x).toReal - 1| ∂ν) / 2
  have h := integral_mono ((hρ.sub hone).abs.const_mul r)
    (hkl.add ((hρ.add hone).const_mul (r ^ 2 / 2)))
    (fun x => density_bound ENNReal.toReal_nonneg r)
  have hsum : Integrable (fun x => r ^ 2 / 2 * ((μ.rnDeriv ν x).toReal + 1)) ν :=
    (hρ.add hone).const_mul _
  simp only [Pi.add_apply, Pi.sub_apply] at h
  rw [integral_const_mul, integral_add hkl hsum,
    integral_const_mul, integral_add hρ hone, Measure.integral_toReal_rnDeriv hac,
    ← toReal_klDiv_eq_integral_klFun hac] at h
  simp only [probReal_univ, integral_const, smul_eq_mul, one_mul] at h
  have hs : r ^ 2 ≤ (klDiv μ ν).toReal := by
    unfold r at *
    linarith only [h]
  exact (div_le_iff₀' (by norm_num : (0 : ℝ) < 2)).mp (Real.le_sqrt_of_sq_le hs)

variable [TopologicalSpace E] [OpensMeasurableSpace E]

/-- Every bounded continuous real test satisfies an explicit square-root bound. -/
theorem bounded_test {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : E →ᵇ ℝ) (hf : klDiv μ ν ≠ ∞) :
    ‖(∫ x, f x ∂μ) - ∫ x, f x ∂ν‖ ≤ 2 * ‖f‖ * Real.sqrt (klDiv μ ν).toReal := by
  have hac := (klDiv_ne_top_iff.mp hf).1
  have hρ : Integrable (fun x => (μ.rnDeriv ν x).toReal) ν :=
    Measure.integrable_toReal_rnDeriv
  have hmul := (integrable_toReal_rnDeriv_mul_iff hac).mpr (f.integrable μ)
  rw [← integral_toReal_rnDeriv_mul hac, ← integral_sub hmul (f.integrable ν)]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ x, |(μ.rnDeriv ν x).toReal - 1| * ‖f‖ ∂ν := by
      refine integral_mono (hmul.sub (f.integrable ν)).norm
        ((hρ.sub (integrable_const 1)).abs.mul_const ‖f‖) ?_
      intro x
      change ‖(μ.rnDeriv ν x).toReal * f x - f x‖ ≤ |(μ.rnDeriv ν x).toReal - 1| * ‖f‖
      rw [← sub_one_mul, norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm x) (abs_nonneg _)
    _ ≤ 2 * Real.sqrt (klDiv μ ν).toReal * ‖f‖ := by
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (density_l1 hf) (norm_nonneg _)
    _ = _ := by ring

/-- The test hypothesis of `TIN.Endpoint.endpoint` holds for every pair of
families, uniformly over its index filter. -/
theorem testControl {ι : Type*} (L : Filter ι) (Y N : ι → ProbabilityMeasure E) :
    TIN.Endpoint.TestControl L Y N := by
  intro f
  exact ⟨2 * ‖f‖, Eventually.of_forall fun i hi =>
    bounded_test (μ := (Y i : Measure E)) (ν := (N i : Measure E)) f hi⟩

open TIN.Endpoint TIN.Sharp

/-- Weak convergence transfers under vanishing KL discrepancy without a
separate test-function estimate. -/
theorem weak_of_kl {ι : Type*} {L : Filter ι} {Y N : ι → ProbabilityMeasure E}
    {P : ProbabilityMeasure E} (hN : Tendsto N L (𝓝 P))
    (hfin : ∀ᶠ i in L, D (Y i, N i) ≠ ∞)
    (hD : Tendsto (fun i => (D (Y i, N i)).toReal) L (𝓝 0)) :
    Tendsto Y L (𝓝 P) :=
  TIN.Endpoint.weak_of_kl hN (testControl L Y N) hfin hD

/-- The finite-input endpoint with the bounded-test hypothesis discharged.
The assumptions on the cost, the two reference limits and local weak
lower semicontinuity of KL remain explicit. -/
theorem endpoint [Add E] [MeasurableAdd₂ E] {τ a m : ℝ} {K V : ℝ → ℝ}
    {J R : ℝ → ProbabilityMeasure (E × E)} {G : ℝ → ProbabilityMeasure E}
    {P Q : ProbabilityMeasure E}
    (hm : 0 < m) (hτ : 0 < τ) (hτ1 : τ < 1) (ha : 1 ≤ a)
    (hK : ∀ t ∈ Set.Ico τ 1, 0 < K t ∧ weight τ a t * H m t (K t) = a * h0 m)
    (hV : AntitoneOn V (Set.Ico τ 1))
    (hcost : ∀ t ∈ Set.Ico τ 1, D (output (J t), G t) ≠ ∞ ∧ D (J t, R t) ≠ ∞ ∧
      V t = weight τ a t * (D (output (J t), G t)).toReal +
        weight τ a t * K t * (D (J t, R t)).toReal)
    (hN : Tendsto (fun t => output (R t)) (𝓝[<] 1) (𝓝 P))
    (hG : Tendsto G (𝓝[<] 1) (𝓝 Q)) (hlsc : LowerSemicontinuousAt D (P, Q)) :
    D (P, Q) ≠ ∞ ∧ a * (D (P, Q)).toReal ≤ V τ :=
  TIN.Endpoint.endpoint hm hτ hτ1 ha hK hV hcost (testControl _ _ _) hN hG hlsc

end
end TIN.Pinsker
