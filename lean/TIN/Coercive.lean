import TIN.Dual
import TIN.KernelDPI
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Existence of a minimizer of the finite-support dual

The parameter is a pair of fields β and θ on a finite support. A shifted
lower bound controls each parameter norm directly. The sublevel radius is
explicit. For the Gaussian objective we obtain the supporting lower bound
by integrating Jensen's inequality. Fernique's theorem supplies a local
majorant for continuity under the integral. The conclusion concerns
existence, without claims about uniqueness or smooth dependence on t.
-/

namespace TIN.Coercive

noncomputable section

open Filter
open scoped RealInnerProductSpace

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Intercepts and slope vectors of the affine functions in Appendix A. -/
abbrev Params (ι E : Type*) := (ι → ℝ) × (ι → E)

/-- Shifted intercept obtained by completing the Gaussian square. -/
def delta (v ω : ℝ) (x : E) (β : ℝ) (θ : E) : ℝ :=
  β - ⟪θ, x⟫ + v * ω * ‖θ‖ ^ 2 / 2

/-- One summand in the lower bound after the Gaussian integral. -/
def cost (v ω : ℝ) (x : E) (β : ℝ) (θ : E) : ℝ :=
  let d := delta v ω x β θ
  Real.exp (ω * d) / ω - d + v * ω / 2 * ‖θ‖ ^ 2 - ⟪θ, x⟫

/-- The shift is independent of the optimization variables. -/
def shift (v ω : ℝ) (x : E) : ℝ := (‖x‖ + 1) ^ 2 / (v * ω)

variable {v ω : ℝ}

/-- A uniform linear lower bound obtained from the exponential at half
the argument and the identity (1 + z/2)² - 2z = (1 - z/2)². -/
private theorem twice_le_exp (z : ℝ) : 2 * z ≤ Real.exp z := by
  rcases le_total z 0 with h | h
  · linarith only [h, Real.exp_pos z]
  have h₁ := Real.add_one_le_exp (z / 2)
  have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
  rw [show Real.exp z = Real.exp (z / 2) ^ 2 by
    rw [sq, ← Real.exp_add, add_halves]]
  linarith only [h₂, sq_nonneg (1 - z / 2)]

theorem cost_eq (v ω : ℝ) (x : E) (β : ℝ) (θ : E) :
    cost v ω x β θ = Real.exp (ω * delta v ω x β θ) / ω - β := by
  dsimp [cost, delta]
  ring

/-- Complete the square after Cauchy-Schwarz to absorb both the linear
inner product and one full norm of θ. -/
theorem quadratic_bound (hv : 0 < v) (hω : 0 < ω) (x θ : E) :
    2 * ‖θ‖ ≤ v * ω * ‖θ‖ ^ 2 - 2 * ⟪θ, x⟫ + shift v ω x := by
  have hw := mul_pos hv hω
  have hinner := (le_abs_self _).trans (abs_real_inner_le_norm θ x)
  have hs : 2 * ‖θ‖ * (‖x‖ + 1) - v * ω * ‖θ‖ ^ 2 ≤ shift v ω x := by
    rw [shift, le_div_iff₀ hw]
    linarith only [sq_nonneg (v * ω * ‖θ‖ - (‖x‖ + 1))]
  linarith only [hinner, hs]

/-- Each shifted cost simultaneously dominates the absolute intercept and
the slope norm, including when a large negative β compensates a large θ. -/
theorem coordinate_bound (hv : 0 < v) (hω : 0 < ω) (x : E) (β : ℝ) (θ : E) :
    max ‖β‖ ‖θ‖ ≤ cost v ω x β θ + shift v ω x := by
  have h₀ : 0 ≤ shift v ω x := by unfold shift; positivity
  have h₁ : 2 * delta v ω x β θ ≤ Real.exp (ω * delta v ω x β θ) / ω := by
    rw [le_div_iff₀ hω]
    linarith only [twice_le_exp (ω * delta v ω x β θ)]
  have h₂ : 0 ≤ Real.exp (ω * delta v ω x β θ) / ω := by positivity
  have h₃ := quadratic_bound hv hω x θ
  have h₄ : β + 2 * ‖θ‖ ≤ cost v ω x β θ + shift v ω x := by
    rw [cost_eq]
    unfold delta at h₁ ⊢
    linarith only [h₁, h₃]
  have h₅ : -β ≤ cost v ω x β θ + shift v ω x := by
    rw [cost_eq]
    linarith only [h₀, h₂]
  rw [Real.norm_eq_abs, max_le_iff, abs_le]
  exact ⟨⟨by linarith only [h₅], by linarith only [h₄, norm_nonneg θ]⟩,
    by linarith only [h₄, h₅]⟩

/-- The explicit lower bound in Appendix A, summed over the support. -/
def lower (α : ι → ℝ) (x : ι → E) (v ω : ℝ) (p : Params ι E) : ℝ :=
  ∑ i, α i * cost v ω (x i) (p.1 i) (p.2 i)

/-- A radius for every sublevel set whose objective is bounded below by
`lower`. No uniform positive lower bound on the weights is required. -/
def radius (α : ι → ℝ) (x : ι → E) (v ω b : ℝ) : ℝ :=
  ∑ i, |b + ∑ j, α j * shift v ω (x j)| / α i

variable {α : ι → ℝ} {x : ι → E} {F : Params ι E → ℝ}

theorem norm_le_radius (hα : ∀ i, 0 < α i) (hv : 0 < v) (hω : 0 < ω)
    {p : Params ι E} {b : ℝ} (hb : lower α x v ω p ≤ b) : ‖p‖ ≤ radius α x v ω b := by
  let A := b + ∑ i, α i * shift v ω (x i)
  let w := fun i => α i * (cost v ω (x i) (p.1 i) (p.2 i) + shift v ω (x i))
  have hw : ∑ i, w i ≤ A := by
    simp only [w, mul_add, Finset.sum_add_distrib]
    exact add_le_add_left hb _
  have hc (i : ι) := coordinate_bound hv hω (x i) (p.1 i) (p.2 i)
  have hw0 (i : ι) : 0 ≤ w i := mul_nonneg (hα i).le
    (((norm_nonneg _).trans (le_max_left _ _)).trans (hc i))
  have hR (i : ι) : 0 ≤ |A| / α i := div_nonneg (abs_nonneg _) (hα i).le
  have hi (i : ι) : max ‖p.1 i‖ ‖p.2 i‖ ≤ radius α x v ω b := by
    refine (hc i).trans ((le_trans ?_ (Finset.single_le_sum
      (fun j _ => hR j) (Finset.mem_univ i))))
    rw [le_div_iff₀ (hα i), mul_comm]
    exact (Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_univ i)).trans
      (hw.trans (le_abs_self A))
  have hr : 0 ≤ radius α x v ω b := Finset.sum_nonneg fun i _ => hR i
  rw [Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg hr, pi_norm_le_iff_of_nonneg hr]
  exact ⟨fun i => (le_max_left _ _).trans (hi i), fun i => (le_max_right _ _).trans (hi i)⟩

variable [FiniteDimensional ℝ E]

/-- The objective tends to infinity off compact sets. -/
theorem coercive (hα : ∀ i, 0 < α i) (hv : 0 < v) (hω : 0 < ω)
    (hF : ∀ p, lower α x v ω p ≤ F p) :
    Tendsto F (cocompact (Params ι E)) atTop := by
  have := FiniteDimensional.proper ℝ E
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [tendsto_norm_cocompact_atTop.eventually
    (eventually_gt_atTop (radius α x v ω b))] with p hp
  exact le_of_not_gt fun h => hp.not_ge
    (norm_le_radius hα hv hω ((hF p).trans h.le))

/-- All sublevel sets are compact in the finite-dimensional parameter space. -/
theorem compact_sublevel (hα : ∀ i, 0 < α i) (hv : 0 < v) (hω : 0 < ω)
    (hc : Continuous F) (hF : ∀ p, lower α x v ω p ≤ F p) (b : ℝ) :
    IsCompact {p | F p ≤ b} := by
  have := FiniteDimensional.proper ℝ E
  exact Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_le hc continuous_const,
    isBounded_iff_forall_norm_le.mpr ⟨radius α x v ω b, fun p hp =>
      norm_le_radius hα hv hω ((hF p).trans hp)⟩⟩

/-- The continuous objective attains a global minimum. -/
theorem exists_minimizer (hα : ∀ i, 0 < α i) (hv : 0 < v) (hω : 0 < ω)
    (hc : Continuous F) (hF : ∀ p, lower α x v ω p ≤ F p) :
    ∃ p, ∀ z, F p ≤ F z :=
  hc.exists_forall_le (coercive hα hv hω hF)

open ProbabilityTheory MeasureTheory
open scoped NNReal Topology

open TIN.KernelDPI

variable [MeasurableSpace E] [BorelSpace E]

/-- Every scalar projection of white Gaussian noise has the corresponding
one-dimensional normal law, including a zero slope vector. -/
theorem projection_law (hv : 0 ≤ v) (θ : E) :
    HasLaw (fun y : E => ⟪θ, y⟫)
      (gaussianReal 0 (v * ‖θ‖ ^ 2).toNNReal) (white E v) := by
  refine ⟨by fun_prop, Measure.ext_of_charFun ?_⟩
  funext t
  have he : charFun ((white E v).map (fun y => ⟪θ, y⟫)) t =
      charFun (white E v) (t • θ) := by
    rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop), charFun_apply]
    simp_rw [real_inner_smul_right, real_inner_comm θ, Complex.ofReal_mul]
  rw [he, charFun_white hv, charFun_gaussianReal, norm_smul, Real.norm_eq_abs,
    ← Complex.ofReal_pow, mul_pow, sq_abs]
  simp only [Real.coe_toNNReal _ (by positivity : 0 ≤ v * ‖θ‖ ^ 2), Complex.ofReal_zero, Complex.ofReal_mul, Complex.ofReal_pow]
  congr 1
  ring

/-- Evaluate each exponential in the Jensen lower bound by the real MGF. -/
theorem gaussian_exp_affine (hv : 0 ≤ v) (ω β : ℝ) (x θ : E) :
    (∫ y, Real.exp (ω * (β + ⟪θ, y - x⟫)) ∂white E v) =
      Real.exp (ω * delta v ω x β θ) := by
  have hmgf := mgf_gaussianReal (projection_law hv θ) ω
  unfold mgf at hmgf
  have he (y : E) : Real.exp (ω * (β + ⟪θ, y - x⟫)) =
      Real.exp (ω * (β - ⟪θ, x⟫)) * Real.exp (ω * ⟪θ, y⟫) := by
    rw [inner_sub_right, ← Real.exp_add]
    congr 1
    ring
  simp_rw [he]
  rw [integral_const_mul, hmgf, ← Real.exp_add]
  simp only [Real.coe_toNNReal _ (by positivity : 0 ≤ v * ‖θ‖ ^ 2), delta]
  congr 1
  ring

private theorem white_exp_sq (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (v : ℝ) :
    ∃ C : ℝ, 0 < C ∧ Integrable (fun y : E => Real.exp (C * ‖y‖ ^ 2)) (white E v) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : IsGaussian (white E v) :=
    isGaussian_map (μ := stdGaussian E) (Real.sqrt v • ContinuousLinearMap.id ℝ E)
  exact IsGaussian.exists_integrable_exp_sq (white E v)

/-- The vector of affine log weights at y. -/
def affine (x : ι → E) (p : Params ι E) (y : E) (i : ι) : ℝ :=
  p.1 i + ⟪p.2 i, y - x i⟫

/-- The integrand relative to the Gaussian reference measure. -/
def integrand (α : ι → ℝ) (x : ι → E) (ω : ℝ) (p : Params ι E) (y : E) : ℝ :=
  Dual.sumExp α (affine x p y) ^ ω

/-- The finite-support dual objective in Appendix A. -/
def objective (α : ι → ℝ) (x : ι → E) (v ω : ℝ) (p : Params ι E) : ℝ :=
  (∫ y, integrand α x ω p y ∂white E v) / ω - ∑ i, α i * p.1 i

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem affine_le {p : Params ι E} {R : ℝ} (hp : ‖p‖ ≤ R)
    (x : ι → E) (y : E) (i : ι) : affine x p y i ≤ R + R * (‖y‖ + ‖x‖) := by
  have hβ := (norm_le_pi_norm p.1 i).trans ((norm_fst_le p).trans hp)
  have hθ := (norm_le_pi_norm p.2 i).trans ((norm_snd_le p).trans hp)
  have hsub := (norm_sub_le y (x i)).trans
    (add_le_add_right (norm_le_pi_norm x i) ‖y‖)
  exact add_le_add ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans hβ))
    (((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
      (mul_le_mul hθ hsub (norm_nonneg _) ((norm_nonneg _).trans hp)))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem growth (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1) (hω : 0 ≤ ω)
    (x : ι → E) {p : Params ι E} {R C : ℝ} (hp : ‖p‖ ≤ R) (hC : 0 < C) (y : E) :
    ‖integrand α x ω p y‖ ≤
      Real.exp (ω * R * (1 + ‖x‖) + (ω * R) ^ 2 / (4 * C)) * Real.exp (C * ‖y‖ ^ 2) := by
  have hn : 0 ≤ Dual.sumExp α (affine x p y) :=
    Finset.sum_nonneg fun i _ => (mul_pos (hα i) (Real.exp_pos _)).le
  have hsum : Dual.sumExp α (affine x p y) ≤ Real.exp (R + R * (‖y‖ + ‖x‖)) := by
    calc
      _ ≤ ∑ i, α i * Real.exp (R + R * (‖y‖ + ‖x‖)) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (affine_le hp x y i)) (hα i).le
      _ = _ := by rw [← Finset.sum_mul, hs, one_mul]
  have hy : ω * R * ‖y‖ - C * ‖y‖ ^ 2 ≤ (ω * R) ^ 2 / (4 * C) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [sq_nonneg (ω * R - 2 * C * ‖y‖)]
  rw [integrand, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hn ω)]
  refine (Real.rpow_le_rpow hn hsum hω).trans ?_
  rw [← Real.exp_mul, ← Real.exp_add, Real.exp_le_exp]
  linarith only [hy]

omit [FiniteDimensional ℝ E] [BorelSpace E] [MeasurableSpace E] in
private theorem integrand_continuous (α : ι → ℝ) (x : ι → E) (hω : 0 ≤ ω) :
    Continuous (fun z : Params ι E × E => integrand α x ω z.1 z.2) := by
  unfold integrand Dual.sumExp affine
  apply Continuous.rpow_const _ (fun _ => Or.inr hω)
  apply continuous_finsetSum
  intros
  fun_prop

/-- Fernique's bound gives one integrable majorant on each bounded set of
parameters. The argument works for any nonnegative exponent. -/
theorem local_majorant (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1) (hω : 0 ≤ ω)
    (x : ι → E) (v R : ℝ) :
    ∃ g : E → ℝ, Integrable g (white E v) ∧
      ∀ p : Params ι E, ‖p‖ ≤ R → ∀ y, ‖integrand α x ω p y‖ ≤ g y := by
  obtain ⟨C, hC, hi⟩ := white_exp_sq E v
  exact ⟨_, hi.const_mul (Real.exp (ω * R * (1 + ‖x‖) + (ω * R) ^ 2 / (4 * C))),
    fun _ hp => growth hα hs hω x hp hC⟩

theorem integrable_integrand (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1) (hω : 0 ≤ ω)
    (x : ι → E) (v : ℝ) (p : Params ι E) : Integrable (integrand α x ω p) (white E v) := by
  obtain ⟨g, hi, hb⟩ := local_majorant hα hs hω x v ‖p‖
  have hc : Continuous (integrand α x ω p) :=
    Continuous.uncurry_left (f := integrand α x ω) p (integrand_continuous α x hω)
  exact hi.mono' hc.aestronglyMeasurable (ae_of_all _ (hb p le_rfl))

theorem objective_continuous (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
    (hω : 0 ≤ ω) (x : ι → E) (v : ℝ) : Continuous (objective α x v ω) := by
  have hc : Continuous (fun p => ∫ y, integrand α x ω p y ∂white E v) := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    obtain ⟨g, hi, hb⟩ := local_majorant hα hs hω x v (‖p‖ + 1)
    refine continuousAt_of_dominated (F := integrand α x ω)
      (Eventually.of_forall fun z => (integrable_integrand hα hs hω x v z).aestronglyMeasurable)
      ?_ hi ?_
    · have hn : ContinuousAt (fun z : Params ι E => ‖z‖) p := continuous_norm.continuousAt
      filter_upwards [hn.eventually_lt_const
        (lt_add_of_pos_right ‖p‖ zero_lt_one)] with z hz
      exact ae_of_all _ (hb z hz.le)
    · exact ae_of_all _ fun y =>
        ((integrand_continuous α x hω).comp (continuous_id.prodMk continuous_const)).continuousAt
  exact (hc.div_const ω).sub (continuous_finsetSum _ fun _ _ => by fun_prop)

/-- Integrate Jensen's inequality, using the exact Gaussian moment generating
function of each affine component. -/
theorem objective_lower (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
    (hv : 0 < v) (hω : 0 < ω) (hω₁ : ω ≤ 1) (x : ι → E) (p : Params ι E) :
    lower α x v ω p ≤ objective α x v ω p := by
  let g := fun (i : ι) (y : E) => α i * Real.exp (ω * affine x p y i)
  have hi (i : ι) (_ : i ∈ Finset.univ) : Integrable (g i) (white E v) := by
    have h : Integrable (fun y => Real.exp (ω * affine x p y i)) (white E v) := by
      by_contra hn
      have he := integral_undef hn
      unfold affine at he
      rw [gaussian_exp_affine hv.le] at he
      exact (Real.exp_pos _).ne' he
    exact h.const_mul _
  have hcmp : (∫ y, ∑ i, g i y ∂white E v) ≤ ∫ y, integrand α x ω p y ∂white E v :=
    integral_mono (integrable_finsetSum _ hi) (integrable_integrand hα hs hω.le x v p)
      (fun y => Dual.jensen (fun i => (hα i).le) hs hω.le hω₁ (affine x p y))
  rw [integral_finsetSum _ hi] at hcmp
  have he (i : ι) : (∫ y, g i y ∂white E v) =
      α i * Real.exp (ω * delta v ω (x i) (p.1 i) (p.2 i)) := by
    unfold g affine
    rw [integral_const_mul, gaussian_exp_affine hv.le]
  simp_rw [he] at hcmp
  unfold objective lower
  refine le_trans ?_ (sub_le_sub (div_le_div_of_nonneg_right hcmp hω.le) le_rfl)
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  exact (Finset.sum_le_sum fun i _ => by rw [cost_eq]; exact le_of_eq (by ring))

/-- The actual dual on the full affine parameter space is coercive. -/
theorem objective_coercive (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
    (hv : 0 < v) (hω : 0 < ω) (hω₁ : ω ≤ 1) (x : ι → E) :
    Tendsto (objective α x v ω) (cocompact (Params ι E)) atTop :=
  coercive hα hv hω (objective_lower hα hs hv hω hω₁ x)

/-- The actual objective has compact sublevel sets at every height. -/
theorem objective_compact_sublevel (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
    (hv : 0 < v) (hω : 0 < ω) (hω₁ : ω ≤ 1) (x : ι → E) (b : ℝ) :
    IsCompact {p | objective α x v ω p ≤ b} :=
  compact_sublevel hα hv hω (objective_continuous hα hs hω.le x v)
    (objective_lower hα hs hv hω hω₁ x) b

/-- For any finite support with positive masses, positive reference
variance and exponent in (0,1], the Gaussian dual attains its minimum. -/
theorem dual_minimum (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
    (hv : 0 < v) (hω : 0 < ω) (hω₁ : ω ≤ 1) (x : ι → E) :
    ∃ p : Params ι E, ∀ z, objective α x v ω p ≤ objective α x v ω z :=
  (objective_continuous hα hs hω.le x v).exists_forall_le
    (objective_coercive hα hs hv hω hω₁ x)

/-- Substitution of the paper's reference variance and exponent with
R = m + t and k > 0. -/
theorem comparison_minimum (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
    {m t k : ℝ} (hm : 0 < m) (ht : 0 < t) (hk : 0 < k) (x : ι → E) :
    let v₀ := (1 + k) / (1 / (m + t) + k / t)
    let ω := k / (1 + k)
    ∃ p : Params ι E, ∀ z, objective α x v₀ ω p ≤ objective α x v₀ ω z := by
  dsimp only
  exact dual_minimum hα hs (by positivity) (by positivity)
    ((div_le_iff₀ (by positivity)).mpr (by linarith)) x

end

end TIN.Coercive
