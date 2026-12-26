import TIN.Variational
import TIN.Coercive
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Mass and centering at a finite-support dual minimum

The densities in this file are relative to the white Gaussian reference.
We differentiate the dual in one component, varying its intercept and
slope vector together. The derivative is dominated using convexity on
the parameter line and the integrable values at two fixed endpoints.
-/

namespace TIN.Stationary

noncomputable section

open Filter MeasureTheory TIN.Coercive TIN.KernelDPI
open scoped RealInnerProductSpace Topology Classical

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {α : ι → ℝ} {v ω : ℝ}

/-- For a nonnegative differentiable convex function, the two outer
values dominate each derivative in the inner interval. -/
private theorem deriv_bound {f : ℝ → ℝ} (hd : Differentiable ℝ f)
    (hm : Monotone (deriv f)) (hp : ∀ t, 0 ≤ f t) {t : ℝ}
    (ht : t ∈ Set.Ioo (-1 : ℝ) 1) : ‖deriv f t‖ ≤ f (-2) + f 2 := by
  have hl : -2 < t := by linarith [ht.1]
  have hr : t < 2 := by linarith [ht.2]
  obtain ⟨a, ⟨_, hat⟩, ha⟩ := exists_deriv_eq_slope f hl hd.continuous.continuousOn
    hd.differentiableOn
  obtain ⟨b, ⟨htb, _⟩, hb⟩ := exists_deriv_eq_slope f hr hd.continuous.continuousOn
    hd.differentiableOn
  have ha' := hm hat.le
  have hb' := hm htb.le
  rw [ha, div_le_iff₀ (sub_pos.mpr hl)] at ha'
  rw [hb, le_div_iff₀ (sub_pos.mpr hr)] at hb'
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · rcases le_total (deriv f t) 0 with h | h
    · linarith only [hp t, hp 2, ha', mul_nonpos_of_nonpos_of_nonneg h (sub_pos.mpr ht.1).le]
    · linarith only [hp (-2), hp 2, h]
  · rcases le_total (deriv f t) 0 with h | h
    · linarith only [hp (-2), hp 2, h]
    · linarith only [hp (-2), hp t, hb', mul_nonneg h (sub_pos.mpr ht.2).le]

private theorem power_mono [Nonempty ι] (hα : ∀ i, 0 < α i) (hω : 0 < ω)
    (hω₁ : ω ≤ 1) (ℓ b : ι → ℝ) : Monotone (deriv (Dual.power α ℓ b ω)) := by
  apply monotone_of_deriv_nonneg
    (fun u => (Dual.power_second_deriv hα ℓ b ω u).differentiableAt)
  intro u
  have hS : 0 < Dual.S α ℓ b u := Dual.sumExp_pos hα _
  have hDD : 0 ≤ Dual.DD α ℓ b u := Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_pos (hα i) (Real.exp_pos _)).le (sq_nonneg _)
  exact le_trans (mul_nonneg (mul_nonneg (sq_nonneg ω)
    (Real.rpow_pos_of_pos hS _).le) hDD) (Dual.hessian_lower hα ℓ b hω hω₁ u)

/-- Change only the affine parameters of component i. -/
def move (p : Params ι E) (i : ι) (b : ℝ) (h : E) (u : ℝ) : Params ι E :=
  (fun j => p.1 j + u * (if j = i then b else 0),
   fun j => p.2 j + u • (if j = i then h else 0))

omit [Fintype ι] in
@[simp] theorem move_zero (p : Params ι E) (i : ι) (b : ℝ) (h : E) :
    move p i b h 0 = p := by simp [move]

/-- Density of component i with respect to the white Gaussian reference. -/
def density (α : ι → ℝ) (x : ι → E) (ω : ℝ) (p : Params ι E) (i : ι) (y : E) : ℝ :=
  Dual.component α (affine x p y) 1 ω i

def variation (x : ι → E) (i : ι) (b : ℝ) (h y : E) : ℝ := b + ⟪h, y - x i⟫

omit [Fintype ι] in
private theorem affine_move (x : ι → E) (p : Params ι E) (i : ι)
    (b : ℝ) (h : E) (u : ℝ) (y : E) :
    affine x (move p i b h u) y =
      Dual.line (affine x p y) (fun j => if j = i then variation x i b h y else 0) u := by
  funext j
  by_cases he : j = i
  · subst j
    simp [affine, move, Dual.line, variation, inner_add_left, real_inner_smul_left]
    ring
  · simp [affine, move, Dual.line, he]

/-- The line integrand includes the factor 1/ω from the dual objective. -/
def value (α : ι → ℝ) (x : ι → E) (ω : ℝ) (p : Params ι E)
    (i : ι) (b : ℝ) (h : E) (u : ℝ) (y : E) : ℝ :=
  integrand α x ω (move p i b h u) y / ω

def gradient (α : ι → ℝ) (x : ι → E) (ω : ℝ) (p : Params ι E)
    (i : ι) (b : ℝ) (h : E) (u : ℝ) (y : E) : ℝ :=
  α i * density α x ω (move p i b h u) i y * variation x i b h y

theorem value_deriv (hα : ∀ i, 0 < α i) (hω : 0 < ω)
    (x : ι → E) (p : Params ι E) (i : ι) (b : ℝ) (h : E) (u : ℝ) (y : E) :
    HasDerivAt (fun t => value α x ω p i b h t y) (gradient α x ω p i b h u y) u := by
  have : Nonempty ι := ⟨i⟩
  let d := fun j => if j = i then variation x i b h y else 0
  have hd := Dual.gradient hα (affine x p y) d hω 1 u
  rw [Finset.sum_eq_single i] at hd
  · simp only [one_mul, d, ↓reduceIte, Dual.power, Dual.S] at hd
    simp only [value, integrand, gradient, density, affine_move]
    exact hd
  · intro j _ hj
    simp [d, hj]
  · simp

theorem gradient_bound (hα : ∀ i, 0 < α i) (hω : 0 < ω) (hω₁ : ω ≤ 1)
    (x : ι → E) (p : Params ι E) (i : ι) (b : ℝ) (h : E)
    {u : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) (y : E) :
    ‖gradient α x ω p i b h u y‖ ≤
      value α x ω p i b h (-2) y + value α x ω p i b h 2 y := by
  have : Nonempty ι := ⟨i⟩
  rw [← (value_deriv hα hω x p i b h u y).deriv]
  refine deriv_bound (fun t => (value_deriv hα hω x p i b h t y).differentiableAt) ?_ ?_ hu
  · let d := fun j => if j = i then variation x i b h y else 0
    have he : (fun t => value α x ω p i b h t y) =
        fun t => Dual.power α (affine x p y) d ω t / ω := by
      funext t
      rw [value, integrand, affine_move]
      rfl
    rw [he]
    intro a c hac
    rw [deriv_div_const, deriv_div_const]
    exact div_le_div_of_nonneg_right (power_mono hα hω hω₁ _ _ hac) hω.le
  · intro t
    exact div_nonneg (Real.rpow_pos_of_pos (Dual.sumExp_pos hα _) _).le hω.le

theorem density_continuous (hα : ∀ i, 0 < α i)
    (x : ι → E) (ω : ℝ) (p : Params ι E) (i : ι) :
    Continuous (density α x ω p i) := by
  have : Nonempty ι := ⟨i⟩
  have hc : Continuous (fun y => Dual.sumExp α (affine x p y)) := by
    unfold Dual.sumExp affine
    apply continuous_finsetSum
    intros
    fun_prop
  have hp := hc.rpow_const (p := ω - 1) (fun _ => Or.inl (Dual.sumExp_pos hα _).ne')
  unfold density Dual.component
  have he : Continuous (fun y : E => (1 : ℝ) * Real.exp (affine x p y i)) := by
    unfold affine
    fun_prop
  exact he.mul hp

private theorem linear_deriv (α : ι → ℝ) (p : Params ι E) (i : ι) (b : ℝ) (h : E) :
    HasDerivAt (fun u => ∑ j, α j * (move p i b h u).1 j) (α i * b) 0 := by
  have he : (fun u => ∑ j, α j * (move p i b h u).1 j) =
      fun u => (∑ j, α j * p.1 j) + α i * (u * b) := by
    funext u
    simp only [move, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  rw [he]
  simpa only [one_mul] using (((hasDerivAt_id' (0 : ℝ)).mul_const b).const_mul
    (α i)).const_add (∑ j, α j * p.1 j)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Directional derivative of the integral and integrability of the
derivative. Neither interchange nor a growth condition is assumed. -/
theorem integral_deriv (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
    (hω : 0 < ω) (hω₁ : ω ≤ 1) (x : ι → E) (v : ℝ)
    (p : Params ι E) (i : ι) (b : ℝ) (h : E) :
    Integrable (gradient α x ω p i b h 0) (white E v) ∧
      HasDerivAt (fun u => (∫ y, integrand α x ω (move p i b h u) y ∂white E v) / ω)
        (∫ y, gradient α x ω p i b h 0 y ∂white E v) 0 := by
  have hi (u : ℝ) : Integrable (value α x ω p i b h u) (white E v) :=
    (integrable_integrand hα hs hω.le x v _).div_const ω
  have hc : Continuous (gradient α x ω p i b h 0) :=
    (continuous_const.mul (density_continuous hα x ω _ i)).mul (by unfold variation; fun_prop)
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := value α x ω p i b h) (F' := gradient α x ω p i b h)
    (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one)
    (Eventually.of_forall fun u => (hi u).aestronglyMeasurable) (hi 0)
    hc.aestronglyMeasurable
    (ae_of_all _ fun y _ hu => gradient_bound hα hω hω₁ x p i b h hu y)
    ((hi (-2)).add (hi 2))
    (ae_of_all _ fun y u _ => value_deriv hα hω x p i b h u y)
  simpa only [value, integral_div] using hd

/-- Differentiate the actual dual, with b the intercept direction and h
the slope direction. This returns the mass and centering constraints
as scalar linear functionals of the two directions. -/
theorem objective_deriv (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
    (hω : 0 < ω) (hω₁ : ω ≤ 1) (x : ι → E) (v : ℝ)
    (p : Params ι E) (i : ι) (b : ℝ) (h : E) :
    Integrable (fun y => density α x ω p i y * variation x i b h y) (white E v) ∧
      HasDerivAt (fun u => objective α x v ω (move p i b h u))
        (α i * ((∫ y, density α x ω p i y * variation x i b h y ∂white E v) - b)) 0 := by
  obtain ⟨hi, hd⟩ := integral_deriv hα hs hω hω₁ x v p i b h
  have he : gradient α x ω p i b h 0 =
      fun y => α i * (density α x ω p i y * variation x i b h y) := by
    funext y
    rw [gradient, move_zero, mul_assoc]
  rw [he] at hi hd
  rw [integral_const_mul] at hd
  rw [mul_sub]
  exact ⟨(integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (hα i).ne') _).mp hi,
    hd.sub (linear_deriv α p i b h)⟩

theorem moment (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
    (hω : 0 < ω) (hω₁ : ω ≤ 1) {x : ι → E} {p : Params ι E}
    (hp : ∀ z, objective α x v ω p ≤ objective α x v ω z) (i : ι) (b : ℝ) (h : E) :
    Integrable (fun y => density α x ω p i y * variation x i b h y) (white E v) ∧
      (∫ y, density α x ω p i y * variation x i b h y ∂white E v) = b := by
  obtain ⟨hi, hd⟩ := objective_deriv hα hs hω hω₁ x v p i b h
  have hmin : IsLocalMin (fun u => objective α x v ω (move p i b h u)) 0 :=
    Eventually.of_forall fun u => by
      change objective α x v ω (move p i b h 0) ≤ objective α x v ω (move p i b h u)
      rw [move_zero]
      exact hp _
  exact ⟨hi, sub_eq_zero.mp ((mul_eq_zero.mp
    (hmin.hasDerivAt_eq_zero hd)).resolve_left (hα i).ne')⟩

/-- Each component is a positive normalized density relative to the
reference Gaussian. -/
theorem mass (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
    (hω : 0 < ω) (hω₁ : ω ≤ 1) {x : ι → E} {p : Params ι E}
    (hp : ∀ z, objective α x v ω p ≤ objective α x v ω z) (i : ι) :
    (∀ y, 0 < density α x ω p i y) ∧ Integrable (density α x ω p i) (white E v) ∧
      (∫ y, density α x ω p i y ∂white E v) = 1 := by
  have : Nonempty ι := ⟨i⟩
  refine ⟨fun y => (Dual.density_pos hα (affine x p y) zero_lt_one ω).2 i, ?_⟩
  simpa [variation] using moment hα hs hω hω₁ hp i 1 0

/-- The centered vector is integrable and has integral zero. Finite
dimensionality lets us reconstruct the vector from its scalar projections. -/
theorem centered (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
    (hω : 0 < ω) (hω₁ : ω ≤ 1) {x : ι → E} {p : Params ι E}
    (hp : ∀ z, objective α x v ω p ≤ objective α x v ω z) (i : ι) :
    Integrable (fun y => density α x ω p i y • (y - x i)) (white E v) ∧
      (∫ y, density α x ω p i y • (y - x i) ∂white E v) = 0 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let f := fun y : E => density α x ω p i y • (y - x i)
  have hc (c : E) : Integrable (fun y => ⟪c, f y⟫) (white E v) ∧
      (∫ y, ⟪c, f y⟫ ∂white E v) = 0 := by
    simpa only [f, real_inner_smul_right, variation, zero_add] using
      moment hα hs hω hω₁ hp i 0 c
  have hf : Integrable f (white E v) := by
    let B := stdOrthonormalBasis ℝ E
    have he : f = fun y => ∑ j, ⟪B j, f y⟫ • B j := by
      funext y
      simpa only [OrthonormalBasis.repr_apply_apply] using (B.sum_repr (f y)).symm
    rw [he]
    exact integrable_finsetSum _ fun j _ => (hc (B j)).1.smul_const (B j)
  exact ⟨hf, integral_eq_zero_of_forall_integral_inner_eq_zero ℝ f hf fun c => (hc c).2⟩

/-- Equivalently, the uncentered component mean equals the input atom. -/
theorem mean (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
    (hω : 0 < ω) (hω₁ : ω ≤ 1) {x : ι → E} {p : Params ι E}
    (hp : ∀ z, objective α x v ω p ≤ objective α x v ω z) (i : ι) :
    Integrable (fun y => density α x ω p i y • y) (white E v) ∧
      (∫ y, density α x ω p i y • y ∂white E v) = x i := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨_, hi, hm⟩ := mass hα hs hω hω₁ hp i
  obtain ⟨hc, hz⟩ := centered hα hs hω hω₁ hp i
  have he : (fun y => density α x ω p i y • y) =
      (fun y => density α x ω p i y • (y - x i)) +
        (fun y => density α x ω p i y • x i) := by
    funext y
    simp [smul_sub]
  rw [he]
  refine ⟨hc.add (hi.smul_const (x i)), ?_⟩
  change (∫ y, density α x ω p i y • (y - x i) + density α x ω p i y • x i ∂white E v) = x i
  rw [integral_add hc (hi.smul_const (x i)), hz, integral_smul_const, hm, one_smul, zero_add]

/-- The output is the mixture of the component densities and integrates to one. -/
theorem output_mass (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
    (hω : 0 < ω) (hω₁ : ω ≤ 1) {x : ι → E} {p : Params ι E}
    (hp : ∀ z, objective α x v ω p ≤ objective α x v ω z) :
    (∫ y, integrand α x ω p y ∂white E v) = 1 := by
  have : Nonempty ι := by
    by_contra! he
    simp at hs
  have he (y : E) : integrand α x ω p y = ∑ i, α i * density α x ω p i y := by
    simpa only [integrand, density, Dual.output, one_mul] using
      (Dual.mixture hα (affine x p y) 1 ω).symm
  have hi (i : ι) (_ : i ∈ Finset.univ) :
      Integrable (fun y => α i * density α x ω p i y) (white E v) :=
    (mass hα hs hω hω₁ hp i).2.1.const_mul _
  simp_rw [he]
  rw [integral_finsetSum _ hi]
  simp_rw [integral_const_mul, fun i => (mass hα hs hω hω₁ hp i).2.2, mul_one]
  exact hs

/-- Simultaneous attainment, normalization and the prescribed means.
The only assumptions are the data of the finite Gaussian dual. -/
theorem feasible_minimum (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
    (hv : 0 < v) (hω : 0 < ω) (hω₁ : ω ≤ 1) (x : ι → E) :
    ∃ p : Params ι E, (∀ z, objective α x v ω p ≤ objective α x v ω z) ∧
      (∫ y, integrand α x ω p y ∂white E v) = 1 ∧
      ∀ i, (∀ y, 0 < density α x ω p i y) ∧
        Integrable (density α x ω p i) (white E v) ∧
        (∫ y, density α x ω p i y ∂white E v) = 1 ∧
        Integrable (fun y => density α x ω p i y • y) (white E v) ∧
        (∫ y, density α x ω p i y • y ∂white E v) = x i := by
  obtain ⟨p, hp⟩ := dual_minimum hα hs hv hω hω₁ x
  refine ⟨p, hp, output_mass hα hs hω hω₁ hp, fun i => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := mass hα hs hω hω₁ hp i
  exact ⟨h₁, h₂, h₃, mean hα hs hω hω₁ hp i⟩

/-- The moment constraints in the variational comparison, for any finite
list of centered directional statistics. -/
theorem feasible (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
    (hω : 0 < ω) (hω₁ : ω ≤ 1) {x : ι → E} {p : Params ι E}
    (hp : ∀ z, objective α x v ω p ≤ objective α x v ω z)
    {κ : Type*} [Fintype κ] (e : κ → E) :
    Variational.Feasible (white E v) (fun i j y => ⟪e j, y - x i⟫)
      (density α x ω p) := by
  have hm := mass hα hs hω hω₁ hp
  have hd (i : ι) (j : κ) :
      Integrable (fun y => ⟪e j, y - x i⟫ * density α x ω p i y) (white E v) ∧
      (∫ y, ⟪e j, y - x i⟫ * density α x ω p i y ∂white E v) = 0 := by
    simpa only [variation, zero_add, mul_comm] using moment hα hs hω hω₁ hp i 0 (e j)
  exact ⟨ae_of_all _ fun y i => ((hm i).1 y).le, fun i => (hm i).2.1, fun i => (hm i).2.2,
    fun i j => (hd i j).1, fun i j => (hd i j).2⟩

variable {κ : Type*} [Fintype κ] {k : ℝ}

/-- Log ratios of the two Gaussian references against the common white
base differ from the common-reference equation by an affine statistic. -/
def outRef (v R C : ℝ) (y : E) : ℝ :=
  Real.exp (C + (1 / (2 * v) - 1 / (2 * R)) * ‖y‖ ^ 2)

def condRef (x : ι → E) (v t D : ℝ) (i : ι) (y : E) : ℝ :=
  Real.exp (D + 1 / (2 * v) * ‖y‖ ^ 2 - 1 / (2 * t) * ‖y - x i‖ ^ 2)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem affine_score (hα : ∀ i, 0 < α i) (hk : 0 < k)
    {R t : ℝ} (hR : 0 < R) (ht : 0 < t)
    (C D : ℝ) (x : ι → E) (p : Params ι E) (B : OrthonormalBasis κ ℝ E)
    (μ : Measure E) :
    let W := (1 + k) / (1 / R + k / t)
    let ω := k / (1 + k)
    Variational.AffineScore μ α k (density α x ω p) (outRef W R C) (condRef x W t D)
      (fun i j y => ⟪B j, y - x i⟫)
      (fun i => k * p.1 i - C - k * D - k * (1 / (2 * t)) * ‖x i‖ ^ 2)
      (fun i j => ⟪k • p.2 i - (k / t) • x i, B j⟫) := by
  intro W ω
  apply ae_of_all
  intro y
  refine ⟨Real.exp_pos _, fun i => ?_⟩
  have : Nonempty ι := ⟨i⟩
  have hR' : 0 < outRef W R C y := Real.exp_pos _
  have hG' : 0 < condRef x W t D i y := Real.exp_pos _
  have hρ : 0 < density α x ω p i y :=
    (Dual.density_pos hα (affine x p y) zero_lt_one ω).2 i
  have hmix : Variational.mix α (density α x ω p) y =
      Dual.output α (affine x p y) 1 ω := Dual.mixture hα _ _ _
  have ho := (Dual.density_pos hα (affine x p y) zero_lt_one ω).1
  have hlog := Dual.log_stationarity hα (affine x p y) zero_lt_one hk i
  have hs : Real.log (Dual.output α (affine x p y) 1 ω) +
      k * Real.log (density α x ω p i y) = k * affine x p y i := by
    simp only [div_one] at hlog
    exact hlog
  refine ⟨hG', hρ, ?_⟩
  rw [hmix, Real.log_div ho.ne' hR'.ne', Real.log_div hρ.ne' hG'.ne',
    outRef, condRef, Real.log_exp, Real.log_exp, B.sum_inner_mul_inner,
    inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  have hprec : (1 + k) * (1 / (2 * W)) = 1 / (2 * R) + k * (1 / (2 * t)) :=
    Variational.precision_identity hR ht hk
  have hnorm : ‖y - x i‖ ^ 2 = ‖y‖ ^ 2 - ‖x i‖ ^ 2 - 2 * ⟪x i, y - x i⟫ := by
    rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm (x i)]
    ring
  have he : k / t = 2 * k * (1 / (2 * t)) := by field_simp
  rw [hnorm, he]
  change _ + k * _ = k * (p.1 i + ⟪p.2 i, y - x i⟫) at hs
  linarith only [hs, congrArg (fun a => a * ‖y‖ ^ 2) hprec]

/-- Apply the variational comparison to a dual minimizer. Only the two
finite-cost conditions remain explicit. The references are density ratios
relative to the common Gaussian measure. -/
theorem minimizes (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
    {a R t : ℝ} (ha : 0 ≤ a) (hk : 0 < k) (hR : 0 < R) (ht : 0 < t)
    (C D : ℝ) (x : ι → E) (B : OrthonormalBasis κ ℝ E) :
    let W := (1 + k) / (1 / R + k / t)
    let ω := k / (1 + k)
    let μ := white E W
    let z := fun i j y => ⟪B j, y - x i⟫
    let F := outRef (E := E) W R C
    let G := condRef x W t D
    ∃ p : Params ι E, (∀ q, objective α x W ω p ≤ objective α x W ω q) ∧
      Variational.Feasible μ z (density α x ω p) ∧
      (Variational.FiniteCost μ α (density α x ω p) F G →
        ∀ q, Variational.Feasible μ z q → Variational.FiniteCost μ α q F G →
          Variational.cost μ α a k (density α x ω p) F G ≤ Variational.cost μ α a k q F G) := by
  intro W ω μ z F G
  have hw : 0 < ω := by unfold ω; positivity
  have hw₁ : ω ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hv : 0 < W := by unfold W; positivity
  obtain ⟨p, hp⟩ := dual_minimum hα hs hv hw hw₁ x
  have hf := feasible hα hs hw hw₁ hp (fun j => B j)
  have : Nonempty ι := by by_contra! he; simp at hs
  refine ⟨p, hp, hf, fun hc _ hq hqc => ?_⟩
  exact Variational.minimizes hα ha hk.le
    (affine_score hα hk hR ht C D x p B μ) hf hc hq hqc

end

end TIN.Stationary
