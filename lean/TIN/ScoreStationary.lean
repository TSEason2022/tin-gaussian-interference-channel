import TIN.FiniteCost
import TIN.Stein
import TIN.ScoreAlgebra
import TIN.Hessian
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Relative scores of the stationary finite-support kernel

All integrals use the common white Gaussian reference. Differentiating
the exponential family in the observation variable gives a bounded
logarithmic derivative. Adding the two Gaussian score corrections gives
the relative score of the Lebesgue density. In the weighted combination
the nonlinear terms cancel. This lets us integrate by parts using only
the first derivative of each density.
-/

namespace TIN.ScoreStationary

noncomputable section

open MeasureTheory ProbabilityTheory TIN.Coercive TIN.KernelDPI TIN.Stationary
open scoped RealInnerProductSpace ENNReal

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {α : ι → ℝ} {W R t k ω : ℝ} {x : ι → E} {p : Params ι E} {e : E}

/-- The score relative to the Gaussian of mean c and variance u,
when q is given relative to the centered Gaussian of variance W. -/
def rel (W u : ℝ) (c e : E) (q : E → ℝ) (y : E) : ℝ :=
  lineDeriv ℝ q y e / q y - ⟪e,y⟫ / W + ⟪y-c,e⟫ / u

/-- The projection of the posterior average of the slope vectors. -/
def avg (α : ι → ℝ) (x : ι → E) (p : Params ι E) (e y : E) : ℝ :=
  (∑ i, α i * Real.exp (affine x p y i) * ⟪p.2 i,e⟫) /
    Dual.sumExp α (affine x p y)

private theorem power_obs [Nonempty ι] (hα : ∀ i, 0 < α i)
    (x : ι → E) (p : Params ι E) (u : ℝ) (e y : E) :
    HasLineDerivAt ℝ (integrand α x u p)
      (integrand α x u p y * (u * avg α x p e y)) y e := by
  let ℓ := affine x p y
  let b := fun i => ⟪p.2 i,e⟫
  have he : (fun s : ℝ => integrand α x u p (y + s • e)) = Dual.power α ℓ b u := by
    funext s
    have ha : affine x p (y + s • e) = Dual.line ℓ b s := by
      funext i
      simp only [Dual.line, ℓ, b, affine, inner_sub_right, inner_add_right, real_inner_smul_right]
      ring
    rw [integrand, ha]
    rfl
  change HasDerivAt (fun s : ℝ => integrand α x u p (y + s • e)) _ 0
  rw [he]
  convert Dual.power_deriv hα ℓ b u 0 using 1
  have hz : Dual.line ℓ b 0 = ℓ := by ext; simp [Dual.line]
  rw [Dual.S, Dual.D, hz, Real.rpow_sub_one (Dual.sumExp_pos hα ℓ).ne']
  dsimp only [integrand, avg, ℓ, b]
  ring

theorem output_deriv [Nonempty ι] (hα : ∀ i, 0 < α i)
    (x : ι → E) (ω : ℝ) (p : Params ι E) (e y : E) :
    HasLineDerivAt ℝ (integrand α x ω p)
      (integrand α x ω p y * (0 + ω * avg α x p e y)) y e := by
  rw [zero_add]
  exact power_obs hα x p ω e y

theorem component_deriv (hα : ∀ i, 0 < α i)
    (x : ι → E) (ω : ℝ) (p : Params ι E) (i : ι) (e y : E) :
    HasLineDerivAt ℝ (density α x ω p i)
      (density α x ω p i y * (⟪p.2 i,e⟫ + (ω-1) * avg α x p e y)) y e := by
  have : Nonempty ι := ⟨i⟩
  have ha : HasDerivAt (fun s : ℝ => affine x p (y + s • e) i) ⟪p.2 i,e⟫ 0 := by
    simp only [affine, inner_sub_right, inner_add_right, real_inner_smul_right]
    simpa using ((((hasDerivAt_id' (0 : ℝ)).mul_const ⟪p.2 i,e⟫).const_add
      ⟪p.2 i,y⟫).sub_const ⟪p.2 i,x i⟫).const_add (p.1 i)
  have hd := power_obs hα x p (ω-1) e y
  change HasDerivAt (fun s : ℝ => integrand α x (ω-1) p (y+s • e)) _ 0 at hd
  change HasDerivAt (fun s : ℝ => density α x ω p i (y+s • e)) _ 0
  simp only [density, Dual.component, one_mul]
  convert ha.exp.fun_mul hd using 1
  · rfl
  simp only [zero_smul, add_zero, integrand]
  ring



/-- The nonlinear posterior score cancels between the mixture and every row. -/
theorem relative (hα : ∀ i, 0 < α i)
    (hωk : ω + k * (ω - 1) = 0) (hw : (1 + k) / W = 1 / R + k / t)
    (i : ι) (e y : E) :
    rel W R 0 e (integrand α x ω p) y +
      k * rel W t (x i) e (density α x ω p i) y =
        k * ⟪p.2 i,e⟫ - k * ⟪x i,e⟫ / t := by
  have : Nonempty ι := ⟨i⟩
  have h₁ : 0 < integrand α x ω p y :=
    Real.rpow_pos_of_pos (Dual.sumExp_pos hα _) _
  have h₂ : 0 < density α x ω p i y :=
    (Dual.density_pos hα _ zero_lt_one ω).2 i
  rw [rel, rel, (output_deriv hα x ω p e y).lineDeriv,
    (component_deriv hα x ω p i e y).lineDeriv,
    mul_div_cancel_left₀ _ h₁.ne', mul_div_cancel_left₀ _ h₂.ne',
    sub_zero, inner_sub_left, real_inner_comm e y]
  linear_combination avg α x p e y * hωk - ⟪e,y⟫ * hw

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Regularity with respect to the white reference, in one direction. -/
structure Regular (W : ℝ) (e : E) (q : E → ℝ) : Prop where
  pos : ∀ y, 0 < q y
  mem : MemLp q 2 (white E W)
  diff : ∀ y, HasLineDerivAt ℝ q (lineDeriv ℝ q y e) y e
  dmem : MemLp (fun y => lineDeriv ℝ q y e) 2 (white E W)
  bounded : MemLp (fun y => lineDeriv ℝ q y e / q y) ∞ (white E W)

private theorem avg_bdd [Nonempty ι] (hα : ∀ i, 0 < α i)
    (x : ι → E) (p : Params ι E) (W : ℝ) (e : E) :
    MemLp (avg α x p e) ∞ (white E W) := by
  let b := fun i => ⟪p.2 i,e⟫
  have hc : Continuous (avg α x p e) := by
    have hw (i : ι) : Continuous (fun y => α i * Real.exp (affine x p y i)) := by
      unfold affine
      fun_prop
    have hn : Continuous (fun y => ∑ i, α i * Real.exp (affine x p y i) * ⟪p.2 i,e⟫) :=
      continuous_finsetSum _ fun i _ => (hw i).mul continuous_const
    have hd : Continuous (fun y => Dual.sumExp α (affine x p y)) :=
      continuous_finsetSum _ fun i _ => hw i
    exact hn.div hd fun y => (Dual.sumExp_pos hα (affine x p y)).ne'
  refine MemLp.of_bound hc.aestronglyMeasurable (Hessian.size b) (ae_of_all _ fun y => ?_)
  have hS := Dual.sumExp_pos hα (affine x p y)
  rw [avg, norm_div, Real.norm_eq_abs (Dual.sumExp _ _), abs_of_pos hS,
    div_le_iff₀ hS, mul_comm (Hessian.size b), Dual.sumExp, Finset.sum_mul]
  apply norm_sum_le_of_le
  intro i _
  have hw := mul_pos (hα i) (Real.exp_pos (affine x p y i))
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw]
  exact mul_le_mul_of_nonneg_left (Hessian.size_component b i).1 hw.le

private theorem regular_of_avg [Nonempty ι] (hα : ∀ i, 0 < α i)
    (x : ι → E) (p : Params ι E) (a b : ℝ) (e : E)
    {q : E → ℝ} (hq : ∀ y, 0 < q y) (hm : MemLp q 2 (white E W))
    (hd : ∀ y, HasLineDerivAt ℝ q (q y * (a + b * avg α x p e y)) y e) :
    Regular W e q := by
  have hb : MemLp (fun y => a + b * avg α x p e y) ∞ (white E W) :=
    (memLp_const a).add ((avg_bdd hα x p W e).const_mul b)
  refine ⟨hq, hm, fun y => (hd y).lineDifferentiableAt.hasLineDerivAt, ?_, ?_⟩
  · simp_rw [fun y => (hd y).lineDeriv]
    exact hm.mul hb
  · simp_rw [fun y => (hd y).lineDeriv, fun y => mul_div_cancel_left₀ (a + b * avg α x p e y) (hq y).ne']
    exact hb

theorem component_regular (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
    (hω : 0 ≤ ω) (x : ι → E) (W : ℝ) (p : Params ι E) (i : ι) (e : E) :
    Regular W e (density α x ω p i) := by
  have : Nonempty ι := ⟨i⟩
  exact regular_of_avg hα x p ⟪p.2 i,e⟫ (ω-1) e
    (fun y => (Dual.density_pos hα (affine x p y) zero_lt_one ω).2 i)
    (FiniteCost.component_memLp_two hα hs hω x W p i) (component_deriv hα x ω p i e)

theorem output_regular (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
    (hω : 0 ≤ ω) (x : ι → E) (W : ℝ) (p : Params ι E) (e : E) :
    Regular W e (integrand α x ω p) := by
  have : Nonempty ι := by by_contra! he; simp at hs
  have hm := FiniteCost.mix_memLp_two hα hs hω x W p
  rw [show Variational.mix α (density α x ω p) = integrand α x ω p from
    funext (FiniteCost.mix_eq hα hs x ω p)] at hm
  exact regular_of_avg hα x p 0 ω e
    (fun y => Real.rpow_pos_of_pos (Dual.sumExp_pos hα (affine x p y)) ω)
    hm (output_deriv hα x ω p e)


theorem proj_mem (hW : 0 < W) (c e : E) :
    MemLp (fun y => ⟪y-c,e⟫) 4 (white E W) := by
  have hl := projection_law hW.le e
  have hp : MemLp (fun y : E => ⟪e,y⟫) 4 (white E W) := by
    apply (memLp_map_measure_iff (g := id)
      measurable_id.aestronglyMeasurable hl.aemeasurable).mp
    rw [hl.map_eq]
    exact memLp_id_gaussianReal' _ ENNReal.ofNat_ne_top
  simp only [fun y => real_inner_comm e (y-c), inner_sub_right]
  exact hp.sub (memLp_const ⟪e,c⟫)

variable {q : E → ℝ}

theorem Regular.rel_mem (hq : Regular W e q) (hW : 0 < W) (c : E) (u : ℝ) :
    MemLp (rel W u c e q) 4 (white E W) := by
  have hu := proj_mem hW 0 e
  simp only [sub_zero, fun y => real_inner_comm e y] at hu
  unfold rel
  simp only [div_eq_inv_mul (⟪e,_⟫ : ℝ) W, div_eq_inv_mul (⟪_ - c,e⟫ : ℝ) u]
  exact ((hq.bounded.mono_exponent le_top).sub (hu.const_mul W⁻¹)).add
    ((proj_mem hW c e).const_mul u⁻¹)

omit [BorelSpace E] in
theorem Regular.drift (hq : Regular W e q) (c : E) (u : ℝ) (y : E) :
    q y * (rel W u c e q y - ⟪y-c,e⟫ / u) =
      lineDeriv ℝ q y e - ⟪e,y⟫ / W * q y := by
  rw [rel, add_sub_cancel_right, mul_sub, mul_div_cancel₀ _ (hq.pos y).ne', mul_comm (q y)]

theorem Regular.mean (hq : Regular W e q) (hW : 0 < W) (he : ‖e‖ = 1)
    (c : E) (u : ℝ) :
    (∫ y, q y * (rel W u c e q y - ⟪y-c,e⟫ / u) ∂white E W) = 0 := by
  simp_rw [hq.drift c u]
  exact Stein.first hW he hq.mem hq.dmem hq.diff

theorem Regular.first_moment (hq : Regular W e q) (hW : 0 < W) (he : ‖e‖ = 1)
    (hm : (∫ y, q y ∂white E W) = 1) (c : E) (u : ℝ) :
    (∫ y, ⟪y-c,e⟫ * (q y * (rel W u c e q y - ⟪y-c,e⟫ / u)) ∂white E W) = -1 := by
  simp_rw [hq.drift c u, fun y => real_inner_comm e (y-c), inner_sub_right, sub_mul]
  rw [integral_sub (Stein.second_integrable hW he hq.mem hq.dmem)
    ((Stein.first_integrable hW he hq.mem hq.dmem).const_mul _),
    integral_const_mul, Stein.first hW he hq.mem hq.dmem hq.diff,
    Stein.second hW he hq.mem hq.dmem hq.diff, hm]
  ring

/-- The relative conditional score has zero conditional mean. -/
theorem center_score (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
    (hω : 0 < ω) (hω₁ : ω ≤ 1)
    (hp : ∀ z, objective α x W ω p ≤ objective α x W ω z)
    (hW : 0 < W) (he : ‖e‖ = 1) (i : ι) (t : ℝ) :
    (∫ y, density α x ω p i y * rel W t (x i) e (density α x ω p i) y
      ∂white E W) = 0 := by
  let r := density α x ω p i
  have hr := component_regular hα hs hω.le x W p i e
  have hc : Integrable (fun y => r y * ⟪y-x i,e⟫) (white E W) ∧
      (∫ y, r y * ⟪y-x i,e⟫ ∂white E W) = 0 := by
    simpa only [variation, zero_add, r, fun y => real_inner_comm e (y-x i)] using
      moment hα hs hω hω₁ hp i 0 e
  have hz := hr.mean hW he (x i) t
  simp_rw [mul_sub, ← mul_div_assoc] at hz
  have hi : Integrable (fun y => r y * rel W t (x i) e r y) (white E W) :=
    hr.mem.integrable_mul ((hr.rel_mem hW (x i) t).mono_exponent
      (by norm_num : (2 : ℝ≥0∞) ≤ 4))
  rw [integral_sub hi (hc.1.div_const t), integral_div, hc.2, zero_div, sub_zero] at hz
  exact hz


/-- Differentiation through the finite mixture, in the common
Gaussian reference. The Gaussian score is linear in the density. -/
theorem posterior (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
    (hω : 0 ≤ ω) (x : ι → E) (W R t : ℝ) (p : Params ι E) (e y : E) :
    let q := integrand α x ω p
    let r := density α x ω p
    q y * (rel W R 0 e q y - ⟪y-0,e⟫ / R) =
      ∑ i, α i * (r i y * (rel W t (x i) e (r i) y - ⟪y-x i,e⟫ / t)) := by
  intro q r
  have hq : Regular W e q := output_regular hα hs hω x W p e
  have hr (i : ι) : Regular W e (r i) := component_regular hα hs hω x W p i e
  have hm : q = Variational.mix α r := (funext (FiniteCost.mix_eq hα hs x ω p)).symm
  have hd : HasLineDerivAt ℝ q (∑ i, α i * lineDeriv ℝ (r i) y e) y e := by
    rw [hm]
    exact HasDerivAt.fun_sum (A := fun i s => α i * r i (y + s • e))
      (fun i _ => ((hr i).diff y : HasDerivAt
        (fun s : ℝ => r i (y + s • e)) _ (0 : ℝ)).const_mul (α i))
  simp_rw [hq.drift, fun i => (hr i).drift (x i) t y]
  rw [hd.lineDeriv, hm, Variational.mix, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Information balance and the conditional energy decomposition for
one unit coordinate of the stationary minimizer. Neither conclusion
postulates a score identity or an integration-by-parts formula. -/
theorem scalar (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
    (hω : 0 < ω) (hω₁ : ω ≤ 1)
    (hp : ∀ z, objective α x W ω p ≤ objective α x W ω z)
    (hW : 0 < W) (he : ‖e‖ = 1)
    (hωk : ω + k * (ω - 1) = 0) (hw : (1 + k) / W = 1 / R + k / t) :
    let μ := white E W
    let q := integrand α x ω p
    let r := density α x ω p
    let f := rel W R 0 e q
    let g := fun i => rel W t (x i) e (r i)
    let b := fun i => k * ⟪p.2 i,e⟫ - k * ⟪x i,e⟫ / t
    let Y := fun y => ⟪y-0,e⟫
    let N := fun i y => ⟪y-x i,e⟫
    ((∫ y, q y * f y ^ 2 ∂μ) + k * (∑ i, α i * ∫ y, r i y * g i y ^ 2 ∂μ) =
      (∫ y, q y * Y y ^ 2 ∂μ) / R ^ 2 - 1 / R +
        k * ((∑ i, α i * ∫ y, r i y * N i y ^ 2 ∂μ) / t ^ 2 - 1 / t)) ∧
    ((∫ y, q y * f y ^ 2 ∂μ) = (∑ i, α i * b i ^ 2) +
      k ^ 2 * (∑ i, α i * ∫ y, r i y * g i y ^ 2 ∂μ)) := by
  intro μ q r f g b Y N
  have hq := output_regular hα hs hω.le x W p e
  have hr (i : ι) := component_regular hα hs hω.le x W p i e
  have hm (i : ι) := (mass hα hs hω hω₁ hp i).2.2
  exact ScoreAlgebra.weighted (μ := μ) (q := q) (r := r) (f := f) (g := g)
    (Y := Y) (N := N) (α := α) (b := b) (k := k) (R := R) (t := t)
    hq.mem (fun i => (hr i).mem) (proj_mem hW 0 e) (fun i => proj_mem hW (x i) e)
    (hq.rel_mem hW 0 R) (fun i => (hr i).rel_mem hW (x i) t) hs
    (fun y => (FiniteCost.mix_eq hα hs x ω p y).symm) (posterior hα hs hω.le x W R t p e)
    (fun i y => relative hα hωk hw i e y) hm
    (fun i => center_score hα hs hω hω₁ hp hW he i t)
    (fun i => (hr i).mean hW he (x i) t)
    (hq.first_moment hW he (output_mass hα hs hω hω₁ hp) 0 R)
    (fun i => (hr i).first_moment hW he (hm i) (x i) t)

end
end TIN.ScoreStationary

