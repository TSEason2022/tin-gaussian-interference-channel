import TIN.EntropyKL
import TIN.Stationary

/-!
# Finite costs of the finite-support Gaussian tilt

The common measure is the centered white Gaussian of variance v. Its
density relative to itself is one. We use square integrability of the
mixture, its components and the two log reference ratios to control each
log-likelihood contribution. The argument holds at every finite parameter
vector and in particular at the dual minimizer.

`minimizes` proves the exact cost split for feasible densities of finite
cost. `measure_minimum` gives the value and an optimizer for arbitrary
conditional probability laws of prescribed mean. The comparison retains
infinite costs in ℝ≥0∞. A finite cost implies domination by the common
Gaussian and yields the density representation used for the split.
-/

namespace TIN.FiniteCost

noncomputable section

open MeasureTheory ProbabilityTheory TIN.Coercive TIN.KernelDPI TIN.Stationary
open scoped RealInnerProductSpace ENNReal

/-! ## An integrability criterion on a finite measure space -/

section Criterion

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- The negative part of p log p is bounded by one, and the positive part
is bounded by p². The estimate also applies at p = 0. -/
theorem self_log_bound {p : ℝ} (hp : 0 ≤ p) :
    ‖p * Real.log p‖ ≤ 1 + p ^ 2 := by
  have hl := Variational.term_lower hp (show (0 : ℝ) < 1 from zero_lt_one)
  simp only [Variational.term, div_one] at hl
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨by linarith only [hl, hp, sq_nonneg p], ?_⟩
  rcases hp.eq_or_lt with h | h
  · simp [← h]
  · linarith only [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h) hp, hp]

theorem integrable_self_log {p : Ω → ℝ} (hp : ∀ᵐ y ∂μ, 0 ≤ p y) (h₂ : MemLp p 2 μ) :
    Integrable (fun y => p y * Real.log (p y)) μ := by
  have hm := h₂.aestronglyMeasurable
  exact ((integrable_const (1 : ℝ)).add h₂.integrable_sq).mono'
    (hm.mul hm.aemeasurable.log.aestronglyMeasurable)
    (hp.mono fun _ hy => self_log_bound hy)

/-- Cauchy-Schwarz controls the change of reference. No lower bound on
the reference density away from zero is needed. -/
theorem integrable_term {p q : Ω → ℝ} (hp : ∀ᵐ y ∂μ, 0 ≤ p y)
    (hq : ∀ᵐ y ∂μ, 0 < q y) (hp₂ : MemLp p 2 μ)
    (hq₂ : MemLp (fun y => Real.log (q y)) 2 μ) :
    Integrable (fun y => Variational.term (p y) (q y)) μ := by
  refine ((integrable_self_log hp hp₂).sub (hp₂.integrable_mul hq₂)).congr ?_
  filter_upwards [hq] with y hy
  simp only [Pi.sub_apply, Pi.mul_apply, Variational.term]
  by_cases he : p y = 0
  · simp [he]
  · rw [Real.log_div he hy.ne', mul_sub]

end Criterion

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {α : ι → ℝ} {v ω : ℝ}

/-! ## Square integrability of the reference logarithms -/

/-- The Gaussian fourth moment remains finite after a fixed translation. -/
theorem shifted_norm_sq_memLp_two (v : ℝ) (z : E) :
    MemLp (fun y : E => ‖y - z‖ ^ 2) 2 (white E v) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : IsGaussian (white E v) :=
    isGaussian_map (μ := stdGaussian E) (Real.sqrt v • ContinuousLinearMap.id ℝ E)
  have h₄ := IsGaussian.memLp_id (white E v) ((4 : ℕ) : ℝ≥0∞) (by simp)
  have hi := (h₄.sub (memLp_const z)).integrable_norm_pow (by norm_num)
  refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_
  simpa only [Pi.sub_apply, id_eq, ← pow_mul, show 2 * 2 = (4 : ℕ) by rfl] using hi

variable (E) in
theorem norm_sq_memLp_two (v : ℝ) :
    MemLp (fun y : E => ‖y‖ ^ 2) 2 (white E v) := by
  simpa using shifted_norm_sq_memLp_two v (0 : E)

variable (E) in
theorem outRef_log_memLp_two (v R C : ℝ) :
    MemLp (fun y : E => Real.log (outRef v R C y)) 2 (white E v) := by
  simp only [outRef, Real.log_exp]
  exact (memLp_const C).add ((norm_sq_memLp_two E v).const_mul _)

omit [Fintype ι] in
theorem condRef_log_memLp_two (x : ι → E) (v t D : ℝ) (i : ι) :
    MemLp (fun y : E => Real.log (condRef x v t D i y)) 2 (white E v) := by
  simp only [condRef, Real.log_exp]
  exact ((memLp_const D).add ((norm_sq_memLp_two E v).const_mul _)).sub
    ((shifted_norm_sq_memLp_two v (x i)).const_mul _)

/-! ## Square integrability of the tilted family -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem mix_eq (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
    (x : ι → E) (ω : ℝ) (p : Params ι E) (y : E) :
    Variational.mix α (density α x ω p) y = integrand α x ω p y := by
  have : Nonempty ι := by by_contra! he; simp at hs
  simpa only [Variational.mix, density, integrand, Dual.output, one_mul] using
    Dual.mixture hα (affine x p y) 1 ω

/-- The same Gaussian estimate as in the dual problem applies at twice
the exponent, even when 2ω exceeds one. -/
theorem mix_memLp_two (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
    (hω : 0 ≤ ω) (x : ι → E) (v : ℝ) (p : Params ι E) :
    MemLp (Variational.mix α (density α x ω p)) 2 (white E v) := by
  have : Nonempty ι := by by_contra! he; simp at hs
  rw [show Variational.mix α (density α x ω p) = integrand α x ω p from
    funext (mix_eq hα hs x ω p)]
  refine (memLp_two_iff_integrable_sq
    (integrable_integrand hα hs hω x v p).aestronglyMeasurable).mpr ?_
  have he (y : E) : integrand α x ω p y ^ 2 = integrand α x (ω + ω) p y := by
    rw [integrand, integrand, Real.rpow_add (Dual.sumExp_pos hα _), sq]
  simp_rw [he]
  exact integrable_integrand hα hs (add_nonneg hω hω) x v p

/-- A positive mixture bounds each weighted component pointwise. -/
theorem component_memLp_two (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
    (hω : 0 ≤ ω) (x : ι → E) (v : ℝ) (p : Params ι E) (i : ι) :
    MemLp (density α x ω p i) 2 (white E v) := by
  have : Nonempty ι := ⟨i⟩
  have hm := mix_memLp_two hα hs hω x v p
  refine (hm.const_mul (α i)⁻¹).mono' (density_continuous hα x ω p i).aestronglyMeasurable ?_
  apply ae_of_all
  intro y
  have hpos (j : ι) : 0 < density α x ω p j y :=
    (Dual.density_pos hα (affine x p y) zero_lt_one ω).2 j
  rw [Real.norm_eq_abs, abs_of_pos (hpos i), ← div_eq_inv_mul, le_div_iff₀ (hα i), mul_comm]
  exact Finset.single_le_sum (fun j _ => (mul_pos (hα j) (hpos j)).le) (Finset.mem_univ i)

/-- Every parameter gives finite output cost and finite cost for each
conditional density. No optimality or moment constraints are required. -/
theorem finiteCost (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
    (hω : 0 ≤ ω) (x : ι → E) (p : Params ι E) (v R t C D : ℝ) :
    Variational.FiniteCost (white E v) α (density α x ω p)
      (outRef v R C) (condRef x v t D) := by
  have : Nonempty ι := by by_contra! he; simp at hs
  have hp (y : E) (i : ι) : 0 < density α x ω p i y :=
    (Dual.density_pos hα (affine x p y) zero_lt_one ω).2 i
  exact ⟨integrable_term (ae_of_all _ fun y => (Variational.mix_pos hα (hp y)).le)
      (ae_of_all _ fun _ => Real.exp_pos _) (mix_memLp_two hα hs hω x v p)
      (outRef_log_memLp_two E v R C),
    fun i => integrable_term (ae_of_all _ fun y => (hp y i).le)
      (ae_of_all _ fun _ => Real.exp_pos _) (component_memLp_two hα hs hω x v p i)
      (condRef_log_memLp_two x v t D i)⟩

/-! ## The excess identity without a separate cross-integrability assumption -/

section Excess

variable {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
  {μ : Measure Ω} {z : ι → κ → Ω → ℝ}
  {q u G : ι → Ω → ℝ} {R : Ω → ℝ} {k : ℝ}
  {c : ι → ℝ} {θ : ι → κ → ℝ}

private def gap (r s : ℝ) : ℝ := Variational.term r s - (r - s)

private theorem gap_meas {r s : Ω → ℝ} (hr : Integrable r μ) (hs : Integrable s μ) :
    AEStronglyMeasurable (fun y => gap (r y) (s y)) μ :=
  (hr.aestronglyMeasurable.mul
    (hr.aemeasurable.div hs.aemeasurable).log.aestronglyMeasurable).sub
      (hr.aestronglyMeasurable.sub hs.aestronglyMeasurable)

private theorem term_of_gap {r s : Ω → ℝ} (hr : Integrable r μ) (hs : Integrable s μ)
    (h : Integrable (fun y => gap (r y) (s y)) μ) :
    Integrable (fun y => Variational.term (r y) (s y)) μ := by
  exact (h.add (hr.sub hs)).congr (ae_of_all _ fun _ => sub_add_cancel _ _)

/-- For a feasible competitor of finite original cost, its divergences
relative to the proposed family are automatically finite. Indeed, remove
the mass differences to make every individual integrand nonnegative.
Their sum is integrable by the affine score identity. -/
theorem finite_excess [Nonempty ι] (hα : ∀ i, 0 < α i) (hk : 0 < k)
    (hscore : Variational.AffineScore μ α k u R G z c θ)
    (hu : Variational.Feasible μ z u) (hq : Variational.Feasible μ z q)
    (hc : Variational.FiniteCost μ α q R G) :
    Variational.FiniteCost μ α q (Variational.mix α u) u := by
  let f := fun y => gap (Variational.mix α q y) (Variational.mix α u y)
  let g := fun i y => gap (q i y) (u i y)
  let H := fun y => f y + k * ∑ i, α i * g i y
  have iq := (hq.integral_mix α).1
  have iu := (hu.integral_mix α).1
  have ih : Integrable H μ := by
    have ia := (hq.integral_affine α c 1 θ).1
    have it := (hc.integral 1 k).1
    refine ((it.sub ia).sub ((iq.sub iu).const_mul (1 + k))).congr ?_
    filter_upwards [hscore.split hα 1 q] with y hy
    simp only [Pi.sub_apply, hy, add_sub_cancel_left]
    have he : (∑ i, α i * g i y) =
        (∑ i, α i * Variational.term (q i y) (u i y)) -
          (Variational.mix α q y - Variational.mix α u y) := by
      simp only [g, gap, mul_sub, Finset.sum_sub_distrib, Variational.mix]
    unfold H f gap Variational.density
    rw [he]
    ring
  have hn : ∀ᵐ y ∂μ, 0 ≤ f y ∧ ∀ i, 0 ≤ g i y := by
    filter_upwards [hscore, hq.nonneg] with y h hy
    have hpos (i : ι) : 0 < u i y := (h.2 i).2.1
    have hm : 0 ≤ Variational.mix α q y :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hα i).le (hy i)
    exact ⟨sub_nonneg.mpr (Variational.term_lower hm (Variational.mix_pos hα hpos)),
      fun i => sub_nonneg.mpr (Variational.term_lower (hy i) (hpos i))⟩
  constructor
  · apply term_of_gap iq iu
    refine ih.mono' (gap_meas iq iu) ?_
    filter_upwards [hn] with y hy
    change ‖f y‖ ≤ H y
    rw [Real.norm_eq_abs, abs_of_nonneg hy.1]
    exact le_add_of_nonneg_right (mul_nonneg hk.le (Finset.sum_nonneg fun j _ =>
      mul_nonneg (hα j).le (hy.2 j)))
  · intro i
    apply term_of_gap (hq.int i) (hu.int i)
    refine (ih.div_const (k * α i)).mono' (gap_meas (hq.int i) (hu.int i)) ?_
    filter_upwards [hn] with y hy
    change ‖g i y‖ ≤ H y / (k * α i)
    rw [Real.norm_eq_abs, abs_of_nonneg (hy.2 i), le_div_iff₀ (mul_pos hk (hα i)),
      mul_comm, mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (fun j _ => mul_nonneg (hα j).le (hy.2 j)) (Finset.mem_univ i)) hk.le)
      (le_add_of_nonneg_left hy.1)

end Excess

/-! ## Attainment and the exact optimum in Appendix A -/

variable {κ : Type*} [Fintype κ] {k : ℝ}

/-- The optimizer has finite cost. The comparison and the attained value
hold for all choices of log normalizers. Only the competitor is required
to have finite original cost. Both excess terms are then integrable. -/
theorem minimizes (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
    {a R t : ℝ} (ha : 0 ≤ a) (hk : 0 < k) (hR : 0 < R) (ht : 0 < t)
    (C D : ℝ) (x : ι → E) (B : OrthonormalBasis κ ℝ E) :
    let W := (1 + k) / (1 / R + k / t)
    let ω := k / (1 + k)
    let μ := white E W
    let z := fun i j y => ⟪B j, y - x i⟫
    let F := outRef (E := E) W R C
    let G := condRef x W t D
    ∃ p : Params ι E,
      let u := density α x ω p
      (∀ q, objective α x W ω p ≤ objective α x W ω q) ∧
      Variational.Feasible μ z u ∧ Variational.FiniteCost μ α u F G ∧
      Variational.cost μ α a k u F G =
        a * ∑ i, α i * (k * p.1 i - C - k * D - k * (1 / (2 * t)) * ‖x i‖ ^ 2) ∧
      ∀ q, Variational.Feasible μ z q → Variational.FiniteCost μ α q F G →
        Variational.cost μ α a k u F G ≤ Variational.cost μ α a k q F G ∧
        Variational.FiniteCost μ α q (Variational.mix α u) u ∧
        Variational.cost μ α a k q F G =
          Variational.cost μ α a k u F G + Variational.cost μ α a k q (Variational.mix α u) u := by
  intro W ω μ z F G
  have : Nonempty ι := by by_contra! he; simp at hs
  have hw : 0 ≤ ω := by unfold ω; positivity
  obtain ⟨p, hp, hf, hmin⟩ := Stationary.minimizes hα hs ha hk hR ht C D x B
  have hc := finiteCost hα hs hw x p W R t C D
  have hscore := affine_score hα hk hR ht C D x p B μ
  have hvalue := Variational.attained_value hα hscore hf hc a
  refine ⟨p, hp, hf, hc, hvalue, fun q hq hqc => ?_⟩
  have hex := finite_excess hα hk hscore hf hq hqc
  refine ⟨hmin hc q hq hqc, hex, ?_⟩
  exact (Variational.excess hα hscore hq hqc hex a).trans
    (congrArg (fun r => r + _) hvalue.symm)

/-! ## Normalized reference ratios -/

/-- The ratio of the normalizing factors at variances v and t, in logs. -/
def logRatio (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v t : ℝ) : ℝ :=
  Real.log ((2 * Real.pi * v) ^ ((Module.finrank ℝ E : ℝ) / 2)) -
  Real.log ((2 * Real.pi * t) ^ ((Module.finrank ℝ E : ℝ) / 2))

/-- A real density regarded as a measure with respect to the common white law. -/
def law (v : ℝ) (r : E → ℝ) : Measure E :=
  (white E v).withDensity fun y => ENNReal.ofReal (r y)

private theorem ratio_cancel {Z Z' : ℝ} (hZ : 0 < Z) (hZ' : 0 < Z') (A B : ℝ) :
    Real.exp A / Z * Real.exp (Real.log Z - Real.log Z' + (B - A)) = Real.exp B / Z' := by
  rw [Real.exp_add, Real.exp_sub, Real.exp_log hZ, Real.exp_log hZ', Real.exp_sub]
  field_simp

private theorem translate_density (r : E → ℝ≥0∞) (d : E) :
    ((volume : Measure E).withDensity r).map (fun y => y + d) =
      (volume : Measure E).withDensity (fun y => r (y - d)) := by
  have hm : MeasurePreserving (fun y => y + d) (volume : Measure E) volume :=
    ⟨by fun_prop, Measure.IsAddRightInvariant.map_add_right_eq_self d⟩
  have he : MeasurableEmbedding (fun y : E => y + d) :=
    (MeasurableEquiv.addRight d).measurableEmbedding
  ext1 s hs
  rw [Measure.map_apply hm.measurable hs, withDensity_apply _ (hm.measurable hs),
    withDensity_apply _ hs, ← hm.setLIntegral_comp_preimage_emb he (fun y => r (y - d)) s]
  simp only [add_sub_cancel_right]

omit [Fintype ι] in
/-- Changing the reference variance and translating the mean via the
quadratic density ratio produces precisely the shifted white Gaussian. -/
theorem condRef_law {t : ℝ} (hv : 0 < v) (ht : 0 < t) (x : ι → E) (i : ι) :
    law v (condRef x v t (logRatio E v t) i) =
      (white E t).map (fun y => y + x i) := by
  rw [law, EntropyKL.white_withDensity hv, EntropyKL.white_withDensity ht,
    translate_density, ← withDensity_mul _ (by unfold EntropyKL.quadratic; fun_prop)
      (by unfold condRef; fun_prop)]
  apply withDensity_congr_ae
  apply ae_of_all
  intro y
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold condRef logRatio EntropyKL.quadratic
  rw [show ∀ (l b c : ℝ), l + b * ‖y‖ ^ 2 - c * ‖y - x i‖ ^ 2 =
      l + (-c * ‖y - x i‖ ^ 2 - -b * ‖y‖ ^ 2) by intros; ring]
  exact ratio_cancel (by positivity) (by positivity) _ _

variable (E) in
/-- The normalized output reference represents the centered Gaussian at R. -/
theorem outRef_law {R : ℝ} (hv : 0 < v) (hR : 0 < R) :
    law v (outRef (E := E) v R (logRatio E v R)) = white E R := by
  have h := condRef_law hv hR (fun _ : Unit => (0 : E)) ()
  have he : outRef v R (logRatio E v R) =
      condRef (fun _ : Unit => (0 : E)) v R (logRatio E v R) () := by
    funext y
    rw [outRef, condRef, sub_zero]
    congr 1
    ring
  rw [he, h]
  simp

open InformationTheory

omit [BorelSpace E] in
/-- Unit mass in the real-density formulation gives a probability measure. -/
theorem law_prob {r : E → ℝ} (hi : Integrable r (white E v))
    (hn : ∀ᵐ y ∂white E v, 0 ≤ r y) (hm : (∫ y, r y ∂white E v) = 1) :
    IsProbabilityMeasure (law v r) := by
  constructor
  rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi hn, hm, ENNReal.ofReal_one]

omit [BorelSpace E] in
/-- Exact conversion of a real-density integral to KL of probability
measures. The equivalence of finiteness conditions prevents a divergent
integral from being interpreted as a vanishing divergence. -/
theorem kl_law {r s : E → ℝ} (hi : Integrable r (white E v))
    (hn : ∀ᵐ y ∂white E v, 0 ≤ r y) (hm : (∫ y, r y ∂white E v) = 1)
    (hs : Measurable s) (hp : ∀ y, 0 < s y) (hprob : IsProbabilityMeasure (law v s)) :
    (klDiv (law v r) (law v s) ≠ ∞ ↔
       Integrable (fun y => Variational.term (r y) (s y)) (white E v)) ∧
      (klDiv (law v r) (law v s)).toReal = Variational.kl (white E v) r s := by
  have := law_prob hi hn hm
  have hr : AEMeasurable (fun y => ENNReal.ofReal (r y)) (white E v) :=
    hi.aemeasurable.ennreal_ofReal
  have hs' : AEMeasurable (fun y => ENNReal.ofReal (s y)) (white E v) :=
    hs.ennreal_ofReal.aemeasurable
  have hs₀ : ∀ᵐ y ∂white E v, ENNReal.ofReal (s y) ≠ 0 :=
    ae_of_all _ fun y => ENNReal.ofReal_ne_zero_iff.mpr (hp y)
  have hr' : ∀ᵐ y ∂white E v, ENNReal.ofReal (r y) < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hac : law v r ≪ law v s :=
    (withDensity_absolutelyContinuous _ _).trans (withDensity_absolutelyContinuous' hs' hs₀)
  have he : (fun y => (ENNReal.ofReal (r y)).toReal • llr (law v r) (law v s) y)
      =ᵐ[white E v] fun y => Variational.term (r y) (s y) := by
    filter_upwards [Measure.rnDeriv_withDensity_right (law v r) (white E v) hs' hs₀
      (ae_of_all _ fun _ => ENNReal.ofReal_ne_top),
      Measure.rnDeriv_withDensity₀ (white E v) hr, hn] with y h₁ h₂ h₀
    change (law v r).rnDeriv (law v s) y =
      (ENNReal.ofReal (s y))⁻¹ * (law v r).rnDeriv (white E v) y at h₁
    change (law v r).rnDeriv (white E v) y = ENNReal.ofReal (r y) at h₂
    rw [llr, h₁, h₂, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal h₀, ENNReal.toReal_ofReal (hp y).le, smul_eq_mul,
      ← div_eq_inv_mul, Variational.term]
  constructor
  · rw [klDiv_ne_top_iff, and_iff_right hac]
    have h := integrable_withDensity_iff_integrable_smul₀' hr hr'
      (g := llr (law v r) (law v s))
    exact h.trans (integrable_congr he)
  · rw [toReal_klDiv_of_measure_eq hac (by simp)]
    exact (integral_withDensity_eq_integral_toReal_smul₀ hr hr'
      (llr (law v r) (law v s))).trans (integral_congr_ae he)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Recenter the conditional observation to recover the conditional noise.
The identity holds even for infinite KL, by data processing both ways. -/
theorem noise_kl (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (d : E) :
    klDiv (μ.map (fun y => y - d)) ν = klDiv μ (ν.map (fun y => y + d)) := by
  apply le_antisymm
  · have h := klDiv_map_le μ (ν.map (fun y => y + d))
      (show Measurable (fun y : E => y - d) by fun_prop)
    rwa [Measure.map_map (by fun_prop) (by fun_prop),
      show (fun y : E => y - d) ∘ (fun y => y + d) = id from
        funext fun y => add_sub_cancel_right y d, Measure.map_id] at h
  · have h := klDiv_map_le (μ.map (fun y => y - d)) ν
      (show Measurable (fun y : E => y + d) by fun_prop)
    rwa [Measure.map_map (by fun_prop) (by fun_prop),
      show (fun y : E => y + d) ∘ (fun y => y - d) = id from
        funext fun y => sub_add_cancel y d, Measure.map_id] at h

/-- The physical cost with output law and centered conditional noises.
The reference variance v is used only to represent the input densities.
The extended nonnegative reals retain competitors of infinite cost. -/
def physicalCost (α : ι → ℝ) (x : ι → E) (v a k R t : ℝ) (q : ι → E → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal a * klDiv (law v (Variational.mix α q)) (white E R) +
    ENNReal.ofReal (a * k) * ∑ i, ENNReal.ofReal (α i) *
      klDiv ((law v (q i)).map (fun y => y - x i)) (white E t)

private theorem scale_finite {b : ℝ} (hb : 0 < b) (d : ℝ≥0∞) :
    ENNReal.ofReal b * d ≠ ∞ ↔ d ≠ ∞ := by
  constructor
  · intro h he
    exact h (he.symm ▸ ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hb))
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top

omit [Fintype κ] in
/-- For every feasible competitor, the probability-measure and density
formulations agree, with equivalent finiteness criteria. -/
theorem physical_cost_eq (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
    {a R t : ℝ} (hv : 0 < v) (ha : 0 < a) (hk : 0 < k) (hR : 0 < R) (ht : 0 < t)
    (x : ι → E) {q : ι → E → ℝ} {z : ι → κ → E → ℝ}
    (hq : Variational.Feasible (white E v) z q) :
    let F := outRef (E := E) v R (logRatio E v R)
    let G := condRef x v t (logRatio E v t)
    (physicalCost α x v a k R t q ≠ ∞ ↔ Variational.FiniteCost (white E v) α q F G) ∧
    (physicalCost α x v a k R t q ≠ ∞ →
      (physicalCost α x v a k R t q).toReal = Variational.cost (white E v) α a k q F G) := by
  intro F G
  have hF : law v F = white E R := outRef_law E hv hR
  have hG (i : ι) : law v (G i) = (white E t).map (fun y => y + x i) :=
    condRef_law hv ht x i
  have hpos : ∀ᵐ y ∂white E v, 0 ≤ Variational.mix α q y :=
    hq.nonneg.mono fun _ hy => Finset.sum_nonneg fun i _ => mul_nonneg (hα i).le (hy i)
  obtain ⟨him, hm⟩ := hq.integral_mix α
  have ho := kl_law him hpos (hm.trans hs) (s := F)
    (by unfold F outRef; fun_prop) (fun _ => Real.exp_pos _) (by rw [hF]; infer_instance)
  rw [hF] at ho
  have hc (i : ι) :
      (klDiv ((law v (q i)).map (fun y => y - x i)) (white E t) ≠ ∞ ↔
        Integrable (fun y => Variational.term (q i y) (G i y)) (white E v)) ∧
      (klDiv ((law v (q i)).map (fun y => y - x i)) (white E t)).toReal =
        Variational.kl (white E v) (q i) (G i) := by
    have hn := hq.nonneg.mono fun _ hy => hy i
    have := law_prob (hq.int i) hn (hq.mass i)
    have h := kl_law (hq.int i) hn (hq.mass i) (s := G i)
      (by unfold G condRef; fun_prop) (fun _ => Real.exp_pos _) (by rw [hG]; infer_instance)
    rw [hG, ← noise_kl] at h
    exact h
  unfold physicalCost
  constructor
  · rw [ENNReal.add_ne_top, scale_finite ha, scale_finite (mul_pos ha hk),
      ENNReal.sum_ne_top, ho.1]
    refine ⟨fun h => ⟨h.1, fun i => (hc i).1.mp
      ((scale_finite (hα i) _).mp (h.2 i (Finset.mem_univ _)))⟩, ?_⟩
    exact fun h => ⟨h.out, fun i _ => (scale_finite (hα i) _).mpr ((hc i).1.mpr (h.cond i))⟩
  · intro hf
    obtain ⟨h₁, h₂⟩ := ENNReal.add_ne_top.mp hf
    have hi := ENNReal.sum_ne_top.mp ((scale_finite (mul_pos ha hk) _).mp h₂)
    rw [ENNReal.toReal_add h₁ h₂, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal ha.le, ENNReal.toReal_ofReal (mul_pos ha hk).le,
      ENNReal.toReal_sum hi, ho.2, Variational.cost]
    congr 2
    exact Finset.sum_congr rfl fun i _ => by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hα i).le, (hc i).2]

/-- A finite Gaussian dual minimizer delivers an attained, finite
physical KL minimum. No finite-cost restriction is needed on competitors
in this extended-real formulation. -/
theorem physical_minimum (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
    {a R t : ℝ} (ha : 0 < a) (hk : 0 < k) (hR : 0 < R) (ht : 0 < t)
    (x : ι → E) (B : OrthonormalBasis κ ℝ E) :
    let W := (1 + k) / (1 / R + k / t)
    let ω := k / (1 + k)
    let z := fun i j y => ⟪B j, y - x i⟫
    ∃ p : Params ι E, (∀ q, objective α x W ω p ≤ objective α x W ω q) ∧
      Variational.Feasible (white E W) z (density α x ω p) ∧
      physicalCost α x W a k R t (density α x ω p) ≠ ∞ ∧
      (physicalCost α x W a k R t (density α x ω p)).toReal =
        a * ∑ i, α i * (k * p.1 i - logRatio E W R - k * logRatio E W t -
          k * (1 / (2 * t)) * ‖x i‖ ^ 2) ∧
      ∀ q, Variational.Feasible (white E W) z q →
        physicalCost α x W a k R t (density α x ω p) ≤ physicalCost α x W a k R t q := by
  intro W ω z
  have hv : 0 < W := by unfold W; positivity
  obtain ⟨p, hp, hf, hc, hval, hmin⟩ := minimizes hα hs ha.le hk hR ht
    (logRatio E W R) (logRatio E W t) x B
  have hu := physical_cost_eq hα hs hv ha hk hR ht x hf
  have hfin := hu.1.mpr hc
  refine ⟨p, hp, hf, hfin, (hu.2 hfin).trans hval, fun q hq => ?_⟩
  by_cases h : physicalCost α x W a k R t q = ∞
  · exact h.symm ▸ le_top
  have hq' := physical_cost_eq hα hs hv ha hk hR ht x hq
  rw [← ENNReal.toReal_le_toReal hfin h, hu.2 hfin, hq'.2 h]
  exact (hmin q hq (hq'.1.mp h)).1

/-! ## Comparison with arbitrary probability laws -/

/-- The observation law at each label is a probability with prescribed mean. -/
def Admissible (x : ι → E) (Q : ι → Measure E) : Prop :=
  ∀ i, IsProbabilityMeasure (Q i) ∧ Integrable (fun y => y) (Q i) ∧ (∫ y, y ∂Q i) = x i

/-- The finite-support Gaussian variation problem on arbitrary laws.
The output is the mixture of the conditional observation laws. -/
def measureCost (α : ι → ℝ) (x : ι → E) (a k R t : ℝ) (Q : ι → Measure E) : ℝ≥0∞ :=
  ENNReal.ofReal a * klDiv (∑ i, ENNReal.ofReal (α i) • Q i) (white E R) +
    ENNReal.ofReal (a * k) * ∑ i, ENNReal.ofReal (α i) *
      klDiv ((Q i).map (fun y => y - x i)) (white E t)

omit [BorelSpace E] in
theorem law_mix_of_nonneg (hα : ∀ i, 0 < α i) {q : ι → E → ℝ}
    (hn : ∀ᵐ y ∂white E v, ∀ i, 0 ≤ q i y) (hi : ∀ i, Integrable (q i) (white E v)) :
    law v (Variational.mix α q) = ∑ i, ENNReal.ofReal (α i) • law v (q i) := by
  ext1 s hs
  rw [law, withDensity_apply _ hs, sum_apply]
  let f := fun i y => ENNReal.ofReal (α i) * ENNReal.ofReal (q i y)
  have he : ∀ᵐ y ∂(white E v).restrict s,
      ENNReal.ofReal (Variational.mix α q y) = ∑ i, f i y := by
    filter_upwards [ae_restrict_of_ae hn] with y hy
    rw [Variational.mix, ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hα i).le (hy i))]
    exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_mul (hα i).le
  have hf (i : ι) (_ : i ∈ Finset.univ) : AEMeasurable (f i) ((white E v).restrict s) :=
    aemeasurable_const.mul (hi i).aemeasurable.ennreal_ofReal.restrict
  rw [lintegral_congr_ae he, lintegral_finsetSum' _ hf]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_apply, law, withDensity_apply _ hs]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

omit [BorelSpace E] [Fintype κ] in
theorem law_mix (hα : ∀ i, 0 < α i) {q : ι → E → ℝ} {z : ι → κ → E → ℝ}
    (hq : Variational.Feasible (white E v) z q) :
    law v (Variational.mix α q) = ∑ i, ENNReal.ofReal (α i) • law v (q i) := by
  exact law_mix_of_nonneg hα hq.nonneg hq.int

omit [BorelSpace E] [Fintype κ] in
theorem measure_cost_law (hα : ∀ i, 0 < α i) (x : ι → E) (a k R t : ℝ)
    {q : ι → E → ℝ} {z : ι → κ → E → ℝ}
    (hq : Variational.Feasible (white E v) z q) :
    measureCost α x a k R t (fun i => law v (q i)) = physicalCost α x v a k R t q := by
  rw [measureCost, physicalCost, law_mix hα hq]

theorem admissible_law (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
    (hω : 0 < ω) (hω₁ : ω ≤ 1) {x : ι → E} {p : Params ι E}
    (hp : ∀ z, objective α x v ω p ≤ objective α x v ω z) :
    Admissible x (fun i => law v (density α x ω p i)) := by
  intro i
  obtain ⟨hn, hi, hm⟩ := mass hα hs hω hω₁ hp i
  obtain ⟨hi', hm'⟩ := Stationary.mean hα hs hω hω₁ hp i
  refine ⟨law_prob hi (ae_of_all _ fun y => (hn y).le) hm, ?_⟩
  have hr := hi.aemeasurable.ennreal_ofReal
  have ht : ∀ᵐ y ∂white E v, ENNReal.ofReal (density α x ω p i y) < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  simp only [law]
  rw [integrable_withDensity_iff_integrable_smul₀' hr ht,
    integral_withDensity_eq_integral_toReal_smul₀ hr ht]
  simp only [ENNReal.toReal_ofReal (hn _).le]
  exact ⟨hi', hm'⟩

theorem law_integrable_shifted_sq {q : E → ℝ} (hq : MemLp q 2 (white E v))
    (hr : ∀ᵐ y ∂white E v, 0 ≤ q y) (z : E) :
    Integrable (fun y => ‖y - z‖ ^ 2) (law v q) := by
  have ht : ∀ᵐ y ∂white E v, ENNReal.ofReal (q y) < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [law, integrable_withDensity_iff_integrable_smul₀' hq.aemeasurable.ennreal_ofReal ht]
  exact (hq.integrable_mul (shifted_norm_sq_memLp_two v z)).congr (hr.mono fun y hy => by
    simp only [Pi.mul_apply, smul_eq_mul, ENNReal.toReal_ofReal hy])

theorem law_integrable_sq {q : E → ℝ} (hq : MemLp q 2 (white E v))
    (hr : ∀ᵐ y ∂white E v, 0 ≤ q y) :
    Integrable (fun y => ‖y‖ ^ 2) (law v q) := by
  simpa using law_integrable_shifted_sq hq hr (0 : E)

/-- Finite cost forces each conditional law to be absolutely continuous
with respect to the same positive-variance Gaussian. -/
theorem dominated_of_finite (hα : ∀ i, 0 < α i) {a R t : ℝ} (hv : 0 < v)
    (ha : 0 < a) (hk : 0 < k) (ht : 0 < t) {x : ι → E} {Q : ι → Measure E}
    (hQ : Admissible x Q) (hc : measureCost α x a k R t Q ≠ ∞) (i : ι) :
    Q i ≪ white E v := by
  have := (hQ i).1
  have hsum := (scale_finite (mul_pos ha hk) _).mp (ENNReal.add_ne_top.mp hc).2
  have hi := (scale_finite (hα i) _).mp (ENNReal.sum_ne_top.mp hsum i (Finset.mem_univ _))
  rw [noise_kl, ← condRef_law hv ht x i] at hi
  exact (klDiv_ne_top_iff.mp hi).1.trans (withDensity_absolutelyContinuous _ _)

omit [BorelSpace E] [Fintype ι] [Fintype κ] in
/-- Express an arbitrary dominated competitor as feasible densities with
all prescribed directional moments. No density positivity is assumed. -/
theorem represent {x : ι → E} {Q : ι → Measure E}
    (hQ : Admissible x Q) (hd : ∀ i, Q i ≪ white E v) (e : κ → E) :
    ∃ q : ι → E → ℝ, (fun i => law v (q i)) = Q ∧
      Variational.Feasible (white E v) (fun i j y => ⟪e j, y - x i⟫) q := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have (i : ι) : IsProbabilityMeasure (Q i) := (hQ i).1
  let q := fun i y => ((Q i).rnDeriv (white E v) y).toReal
  have hrep (i : ι) : law v (q i) = Q i := by
    refine Eq.trans (withDensity_congr_ae ?_) (Measure.withDensity_rnDeriv_eq _ _ (hd i))
    exact (Measure.rnDeriv_lt_top (Q i) (white E v)).mono fun y hy =>
      ENNReal.ofReal_toReal hy.ne
  have hmon (i : ι) (j : κ) :
      Integrable (fun y => ⟪e j, y - x i⟫ * q i y) (white E v) ∧
      (∫ y, ⟪e j, y - x i⟫ * q i y ∂white E v) = 0 := by
    have hi : Integrable (fun y => y - x i) (Q i) := (hQ i).2.1.sub (integrable_const (x i))
    simp only [q, mul_comm _ (ENNReal.toReal _)]
    rw [integrable_toReal_rnDeriv_mul_iff (hd i), integral_toReal_rnDeriv_mul (hd i)]
    refine ⟨hi.const_inner _, ?_⟩
    rw [integral_inner hi, integral_sub (hQ i).2.1 (integrable_const _), (hQ i).2.2]
    simp
  refine ⟨q, funext hrep, ae_of_all _ fun _ _ => ENNReal.toReal_nonneg,
    fun _ => Measure.integrable_toReal_rnDeriv, ?_, fun i j => (hmon i j).1, fun i j => (hmon i j).2⟩
  intro i
  simpa using Measure.integral_toReal_rnDeriv (hd i)

/-- The finite-support minimization over all probability laws is attained
by a Gaussian tilt with its exact finite value. Infinite costs are retained,
and the competitor is subject only to the prescribed means. -/
theorem measure_minimum (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
    {a R t : ℝ} (ha : 0 < a) (hk : 0 < k) (hR : 0 < R) (ht : 0 < t) (x : ι → E) :
    let W := (1 + k) / (1 / R + k / t)
    let ω := k / (1 + k)
    ∃ p : Params ι E,
      let u := fun i => law W (density α x ω p i)
      (∀ q, objective α x W ω p ≤ objective α x W ω q) ∧
      Admissible x u ∧ measureCost α x a k R t u ≠ ∞ ∧
      (measureCost α x a k R t u).toReal =
        a * ∑ i, α i * (k * p.1 i - logRatio E W R - k * logRatio E W t -
          k * (1 / (2 * t)) * ‖x i‖ ^ 2) ∧
      ∀ Q, Admissible x Q → measureCost α x a k R t u ≤ measureCost α x a k R t Q := by
  intro W ω
  let B := stdOrthonormalBasis ℝ E
  have hv : 0 < W := by unfold W; positivity
  have hw : 0 < ω := by unfold ω; positivity
  have hw' : ω ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  obtain ⟨p, hp, hf, hc, hval, hmin⟩ := physical_minimum hα hs ha hk hR ht x B
  refine ⟨p, hp, admissible_law hα hs hw hw' hp, ?_⟩
  rw [measure_cost_law hα x a k R t hf]
  refine ⟨hc, hval, fun Q hQ => ?_⟩
  by_cases h : measureCost α x a k R t Q = ∞
  · exact h.symm ▸ le_top
  obtain ⟨q, he, hq⟩ := represent hQ (dominated_of_finite hα hv ha hk ht hQ h) (fun j => B j)
  rw [← he, measure_cost_law hα x a k R t hq]
  exact hmin q hq

/-- Each component of the tilt has a finite second moment, including
at arbitrary parameter vectors before normalization. -/
theorem component_moments (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
    (hω : 0 ≤ ω) (x : ι → E) (v : ℝ) (p : Params ι E) (i : ι) :
    MemLp id 2 (law v (density α x ω p i)) := by
  have : Nonempty ι := ⟨i⟩
  exact (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr <|
    law_integrable_sq (component_memLp_two hα hs hω x v p i) (ae_of_all _ fun y =>
      ((Dual.density_pos hα (affine x p y) zero_lt_one ω).2 i).le)

theorem noise_moments (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
    (hω : 0 ≤ ω) (x : ι → E) (v : ℝ) (p : Params ι E) (i : ι) :
    MemLp id 2 ((law v (density α x ω p i)).map (fun y => y - x i)) := by
  have : Nonempty ι := ⟨i⟩
  rw [memLp_map_measure_iff (by fun_prop) (by fun_prop)]
  exact (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr <|
    law_integrable_shifted_sq (component_memLp_two hα hs hω x v p i) (ae_of_all _ fun y =>
      ((Dual.density_pos hα (affine x p y) zero_lt_one ω).2 i).le) (x i)

theorem output_moments (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
    (hω : 0 ≤ ω) (x : ι → E) (v : ℝ) (p : Params ι E) :
    MemLp id 2 (∑ i, ENNReal.ofReal (α i) • law v (density α x ω p i)) := by
  have : Nonempty ι := by by_contra! he; simp at hs
  have hp (y : E) (i : ι) : 0 < density α x ω p i y :=
    (Dual.density_pos hα (affine x p y) zero_lt_one ω).2 i
  have hi (i : ι) := (component_memLp_two hα hs hω x v p i).integrable (by norm_num)
  rw [← law_mix_of_nonneg hα (ae_of_all _ fun y i => (hp y i).le) hi]
  exact (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr <|
    law_integrable_sq (mix_memLp_two hα hs hω x v p)
      (ae_of_all _ fun y => (Variational.mix_pos hα (hp y)).le)

/-- The Gaussian written in the log form used on the heat path. -/
def logGaussianDensity (v : ℝ) (y : E) : ℝ :=
  Real.exp (-((Module.finrank ℝ E : ℝ) / 2) * Real.log (2 * Real.pi * v) - ‖y‖ ^ 2 / (2 * v))

/-- Equivalent Lebesgue density representation of the tilted law. -/
theorem law_volume (hv : 0 < v) {q : E → ℝ} (hq : Measurable q) :
    (volume : Measure E).withDensity (fun y => ENNReal.ofReal (logGaussianDensity v y * q y)) = law v q := by
  rw [law, EntropyKL.white_withDensity hv, ← withDensity_mul _
    (by unfold EntropyKL.quadratic; fun_prop) hq.ennreal_ofReal]
  apply withDensity_congr_ae
  apply ae_of_all
  intro y
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (by positivity)]
  have he : logGaussianDensity v y = Real.exp (EntropyKL.quadratic (1 / (2 * v)) y) /
      (2 * Real.pi * v) ^ ((Module.finrank ℝ E : ℝ) / 2) := by
    unfold logGaussianDensity EntropyKL.quadratic
    rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_sub]
    apply congrArg Real.exp
    ring
  exact congrArg (fun z => ENNReal.ofReal (z * q y)) he

theorem volume_integrable_sq (hv : 0 < v) {q : E → ℝ} (hq : Measurable q)
    (hn : ∀ y, 0 ≤ q y) (h₂ : MemLp q 2 (white E v)) :
    Integrable (fun y => logGaussianDensity v y * q y * ‖y‖ ^ 2) volume := by
  have h := law_integrable_sq h₂ (ae_of_all _ hn)
  rw [← law_volume hv hq, integrable_withDensity_iff_integrable_smul'
    (by unfold logGaussianDensity; fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h
  have hp (y : E) : 0 ≤ logGaussianDensity v y * q y := mul_nonneg (Real.exp_pos _).le (hn y)
  simpa only [ENNReal.toReal_ofReal (hp _), smul_eq_mul] using h

end

end TIN.FiniteCost
