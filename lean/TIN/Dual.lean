import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential family and curvature of the pointwise dual integrand

At a fixed output point y, g is the positive Gaussian reference density,
ℓ i is the value of the affine function for component i, and b i is its
directional change. The results are pointwise. No differentiation under
an integral, existence of a minimizer, or null-set claim is assumed.
-/

namespace TIN.Dual

noncomputable section

variable {ι : Type*} [Fintype ι]

def sumExp (α ℓ : ι → ℝ) : ℝ := ∑ i, α i * Real.exp (ℓ i)

def output (α ℓ : ι → ℝ) (g ω : ℝ) : ℝ := g * sumExp α ℓ ^ ω

def component (α ℓ : ι → ℝ) (g ω : ℝ) (i : ι) : ℝ :=
  g * Real.exp (ℓ i) * sumExp α ℓ ^ (ω - 1)

theorem jensen {α : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hsum : ∑ i, α i = 1)
    {ω : ℝ} (hω : 0 ≤ ω) (hω1 : ω ≤ 1) (ℓ : ι → ℝ) :
    (∑ i, α i * Real.exp (ω * ℓ i)) ≤ sumExp α ℓ ^ ω := by
  have h := (Real.concaveOn_rpow hω hω1).le_map_sum
    (p := fun i => Real.exp (ℓ i)) (fun i _ => hα i) hsum
    (fun i _ => Set.mem_Ici.mpr (Real.exp_pos _).le)
  simpa only [sumExp, smul_eq_mul, ← Real.exp_mul, mul_comm ω] using h

variable [Nonempty ι] {α : ι → ℝ}

theorem sumExp_pos (hα : ∀ i, 0 < α i) (ℓ : ι → ℝ) : 0 < sumExp α ℓ :=
  Finset.sum_pos (fun i _ => mul_pos (hα i) (Real.exp_pos _)) Finset.univ_nonempty

theorem density_pos (hα : ∀ i, 0 < α i) (ℓ : ι → ℝ) {g : ℝ} (hg : 0 < g)
    (ω : ℝ) : 0 < output α ℓ g ω ∧ ∀ i, 0 < component α ℓ g ω i :=
  ⟨mul_pos hg (Real.rpow_pos_of_pos (sumExp_pos hα ℓ) _), fun _ =>
    mul_pos (mul_pos hg (Real.exp_pos _)) (Real.rpow_pos_of_pos (sumExp_pos hα ℓ) _)⟩

/-- The densities in the family average to the proposed output. -/
theorem mixture (hα : ∀ i, 0 < α i) (ℓ : ι → ℝ) (g ω : ℝ) :
    (∑ i, α i * component α ℓ g ω i) = output α ℓ g ω := by
  calc
    _ = g * sumExp α ℓ * sumExp α ℓ ^ (ω - 1) := by
      unfold component sumExp
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Real.rpow_sub_one (sumExp_pos hα ℓ).ne', output]
      field_simp [(sumExp_pos hα ℓ).ne']

/-- The common-reference stationarity equation at every point. -/
theorem stationarity (hα : ∀ i, 0 < α i) (ℓ : ι → ℝ) {g k : ℝ} (hg : 0 < g)
    (hk : 0 < k) (i : ι) :
    let ω := k / (1 + k)
    (output α ℓ g ω / g) ^ (1 / k) * (component α ℓ g ω i / g) = Real.exp (ℓ i) := by
  intro ω
  have hS := sumExp_pos hα ℓ
  have hex : ω * (1 / k) + (ω - 1) = 0 := by
    unfold ω
    field_simp
    ring
  have hc : component α ℓ g ω i / g = Real.exp (ℓ i) * sumExp α ℓ ^ (ω - 1) := by
    rw [component, mul_assoc, mul_div_cancel_left₀ _ hg.ne']
  rw [hc, output, mul_div_cancel_left₀ _ hg.ne', ← Real.rpow_mul hS.le, mul_left_comm,
    ← Real.rpow_add hS, hex, Real.rpow_zero, mul_one]


/-- The direction b represents β̇ᵢ + ⟪θ̇ᵢ, y − xᵢ⟫ at a fixed y. -/
def line (ℓ b : ι → ℝ) (u : ℝ) (i : ι) := ℓ i + u * b i

def S (α ℓ b : ι → ℝ) (u : ℝ) := sumExp α (line ℓ b u)

def D (α ℓ b : ι → ℝ) (u : ℝ) :=
  ∑ i, α i * Real.exp (line ℓ b u i) * b i

def DD (α ℓ b : ι → ℝ) (u : ℝ) :=
  ∑ i, α i * Real.exp (line ℓ b u i) * b i ^ 2

def power (α ℓ b : ι → ℝ) (ω u : ℝ) := S α ℓ b u ^ ω

omit [Nonempty ι] in
theorem S_deriv (α ℓ b : ι → ℝ) (u : ℝ) :
    HasDerivAt (S α ℓ b) (D α ℓ b u) u := by
  unfold S sumExp D
  refine HasDerivAt.fun_sum (A := fun i t => α i * Real.exp (line ℓ b t i)) ?_
  intro i _
  simpa only [one_mul, mul_assoc, line] using
    ((((hasDerivAt_id' u).mul_const (b i)).const_add (ℓ i)).exp.const_mul (α i))

omit [Nonempty ι] in
theorem D_deriv (α ℓ b : ι → ℝ) (u : ℝ) :
    HasDerivAt (D α ℓ b) (DD α ℓ b u) u := by
  unfold D DD
  refine HasDerivAt.fun_sum (A := fun i t => α i * Real.exp (line ℓ b t i) * b i) ?_
  intro i _
  simpa only [one_mul, sq, mul_assoc, line] using
    (((((hasDerivAt_id' u).mul_const (b i)).const_add (ℓ i)).exp.const_mul (α i)).mul_const (b i))

theorem power_deriv (hα : ∀ i, 0 < α i) (ℓ b : ι → ℝ) (ω u : ℝ) :
    HasDerivAt (power α ℓ b ω) (D α ℓ b u * ω * S α ℓ b u ^ (ω - 1)) u :=
  (S_deriv α ℓ b u).rpow_const (Or.inl (sumExp_pos hα (line ℓ b u)).ne')

/-- Directional gradient of g S^ω / ω, expressed via the component densities. -/
theorem gradient (hα : ∀ i, 0 < α i) (ℓ b : ι → ℝ) {ω : ℝ} (hω : 0 < ω) (g u : ℝ) :
    HasDerivAt (fun t => g * power α ℓ b ω t / ω)
      (∑ i, α i * component α (line ℓ b u) g ω i * b i) u := by
  have hd := ((power_deriv hα ℓ b ω u).const_mul g).div_const ω
  convert hd using 1
  unfold D component S
  rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  field_simp


/-- Weighted Cauchy–Schwarz, by summing squares of S bᵢ − D. -/
theorem cauchy (hα : ∀ i, 0 < α i) (ℓ b : ι → ℝ) (u : ℝ) :
    D α ℓ b u ^ 2 ≤ S α ℓ b u * DD α ℓ b u := by
  let w := fun i => α i * Real.exp (line ℓ b u i)
  let s := S α ℓ b u
  let d := D α ℓ b u
  have hs : 0 < s := sumExp_pos hα _
  have h : 0 ≤ ∑ i, (s^2 * (w i * b i ^ 2) - (2 * s * d) * (w i * b i) + d^2 * w i) := by
    apply Finset.sum_nonneg
    intro i _
    have hw : 0 < w i := mul_pos (hα i) (Real.exp_pos _)
    have hterm := mul_nonneg hw.le (sq_nonneg (s * b i - d))
    linarith only [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at h
  change 0 ≤ s^2 * DD α ℓ b u - 2 * s * d * d + d^2 * s at h
  change d ^ 2 ≤ s * DD α ℓ b u
  apply (mul_le_mul_iff_right₀ hs).mp
  linarith only [h]

omit [Nonempty ι] in
theorem DD_pos (hα : ∀ i, 0 < α i) (ℓ b : ι → ℝ) (hb : ∃ i, b i ≠ 0) (u : ℝ) :
    0 < DD α ℓ b u := by
  obtain ⟨i, hi⟩ := hb
  refine Finset.sum_pos' (fun j _ => mul_nonneg
    (mul_pos (hα j) (Real.exp_pos _)).le (sq_nonneg _)) ?_
  exact ⟨i, Finset.mem_univ _, mul_pos (mul_pos (hα i) (Real.exp_pos _)) (sq_pos_of_ne_zero hi)⟩

/-- Exact second derivative of the pointwise power. -/
theorem power_second_deriv (hα : ∀ i, 0 < α i) (ℓ b : ι → ℝ) (ω u : ℝ) :
    HasDerivAt (deriv (power α ℓ b ω))
      (DD α ℓ b u * ω * S α ℓ b u ^ (ω - 1) +
        D α ℓ b u * ω * (D α ℓ b u * (ω - 1) * S α ℓ b u ^ (ω - 1 - 1))) u := by
  have he : deriv (power α ℓ b ω) =
      fun x => D α ℓ b x * ω * S α ℓ b x ^ (ω - 1) :=
    funext fun x => (power_deriv hα ℓ b ω x).deriv
  rw [he]
  exact ((D_deriv α ℓ b u).mul_const ω).mul
    ((S_deriv α ℓ b u).rpow_const (Or.inl (sumExp_pos hα (line ℓ b u)).ne'))


/-- Cauchy–Schwarz leaves the strictly positive term from Appendix A. -/
theorem hessian_lower (hα : ∀ i, 0 < α i) (ℓ b : ι → ℝ) {ω : ℝ}
    (hω : 0 < ω) (hω1 : ω ≤ 1) (u : ℝ) :
    ω ^ 2 * S α ℓ b u ^ (ω - 1) * DD α ℓ b u ≤
      deriv (deriv (power α ℓ b ω)) u := by
  have hs : 0 < S α ℓ b u := sumExp_pos hα _
  have hr := Real.rpow_pos_of_pos hs (ω - 1)
  rw [(power_second_deriv hα ℓ b ω u).deriv,
    Real.rpow_sub_one hs.ne' (ω - 1), ← sub_nonneg]
  have hid : DD α ℓ b u * ω * S α ℓ b u ^ (ω - 1) +
      D α ℓ b u * ω * (D α ℓ b u * (ω - 1) * (S α ℓ b u ^ (ω - 1) / S α ℓ b u)) -
      ω ^ 2 * S α ℓ b u ^ (ω - 1) * DD α ℓ b u =
      (ω * (1 - ω) * S α ℓ b u ^ (ω - 1) / S α ℓ b u) *
        (S α ℓ b u * DD α ℓ b u - D α ℓ b u ^ 2) := by
    field_simp
    ring
  rw [hid]
  exact mul_nonneg
    (div_nonneg (mul_nonneg (mul_nonneg hω.le (sub_nonneg.mpr hω1)) hr.le) hs.le)
    (sub_nonneg.mpr (cauchy hα ℓ b u))

/-- Strict positivity at every point where at least one affine directional
change is nonzero. Here u is arbitrary along the whole parameter line. -/
theorem hessian_pos (hα : ∀ i, 0 < α i) (ℓ b : ι → ℝ) (hb : ∃ i, b i ≠ 0)
    {ω : ℝ} (hω : 0 < ω) (hω1 : ω ≤ 1) (u : ℝ) :
    0 < deriv (deriv (power α ℓ b ω)) u := by
  have hs : 0 < S α ℓ b u := sumExp_pos hα _
  exact lt_of_lt_of_le (mul_pos (mul_pos (pow_pos hω 2)
    (Real.rpow_pos_of_pos hs _)) (DD_pos hα ℓ b hb u))
    (hessian_lower hα ℓ b hω hω1 u)

/-- For a single component r the multiplier c is 1 for a mass derivative
or a coordinate of y − xᵣ for a mean derivative. -/
theorem gradient_coordinate [DecidableEq ι] (hα : ∀ i, 0 < α i) (ℓ : ι → ℝ)
    {ω : ℝ} (hω : 0 < ω) (g c : ℝ) (r : ι) :
    HasDerivAt (fun t => g * power α ℓ (fun i => if i = r then c else 0) ω t / ω)
      (α r * component α ℓ g ω r * c) 0 := by
  let b := fun i => if i = r then c else (0 : ℝ)
  have h := gradient hα ℓ b hω g 0
  have he : line ℓ b 0 = ℓ := by ext i; simp [line]
  rw [he, Finset.sum_eq_single r] at h
  · simpa only [b, ↓reduceIte] using h
  · intro i _ hi
    simp [b, hi]
  · simp


/-- Logarithmic stationarity with the same reference g in the two ratios. -/
theorem log_stationarity (hα : ∀ i, 0 < α i) (ℓ : ι → ℝ) {g k : ℝ} (hg : 0 < g)
    (hk : 0 < k) (i : ι) :
    let ω := k / (1 + k)
    Real.log (output α ℓ g ω / g) + k * Real.log (component α ℓ g ω i / g) =
      k * ℓ i := by
  intro ω
  obtain ⟨ho, hc⟩ := density_pos hα ℓ hg ω
  have hlog := congrArg Real.log (stationarity hα ℓ hg hk i)
  have hp := div_pos ho hg
  have hp' := div_pos (hc i) hg
  rw [Real.log_mul (Real.rpow_pos_of_pos hp (1 / k)).ne' hp'.ne',
    Real.log_rpow hp, Real.log_exp] at hlog
  rw [← hlog]
  field_simp

end

end TIN.Dual
