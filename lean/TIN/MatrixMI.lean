import TIN.EntropyKL
import TIN.Gram
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Fréchet derivative of finite-input Gaussian channel information

The input takes finitely many values with probabilities pᵢ. Its output has
mean aᵢ given atom i, and independent standard Gaussian noise. Differentiation
takes place in the noise coordinates. Resampling the atom from its posterior
and exchanging the two indices cancels the random part of the score.
-/

namespace TIN.MatrixMI

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace

noncomputable section

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def likelihood (z : E) : ℝ := Real.exp (-‖z‖ ^ 2 / 2)

def mix (p : ι → ℝ) (a : ι → E) (y : E) : ℝ := ∑ i, p i * likelihood (y - a i)

def posterior (p : ι → ℝ) (a : ι → E) (y : E) (i : ι) : ℝ :=
  p i * likelihood (y - a i) / mix p a y

def line (a b : ι → E) (t : ℝ) (i : ι) : E := a i + t • b i

def infoDensity (p : ι → ℝ) (a : ι → E) (i : ι) (z : E) : ℝ :=
  -‖z‖ ^ 2 / 2 - Real.log (mix p a (z + a i))

def term (p : ι → ℝ) (a b : ι → E) (i j : ι) (z : E) : ℝ :=
  posterior p a (z + a i) j * ⟪z + a i - a j, b i - b j⟫

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def pairMass (p : ι → ℝ) (a : ι → E) (i j : ι) : ℝ :=
  p i * ∫ z, posterior p a (z + a i) j ∂stdGaussian E

/-- Expected log likelihood ratio in nats, with the white normalizer canceled. -/
def information (p : ι → ℝ) (a : ι → E) : ℝ :=
  ∑ i, p i * ∫ z, infoDensity p a i z ∂stdGaussian E

variable {p : ι → ℝ} {a b : ι → E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] in
theorem likelihood_pos (z : E) : 0 < likelihood z := Real.exp_pos _

/-- Shift the white-noise integral to the common output coordinate. -/
theorem translate (v : E) (F : E → ℝ) :
    (∫ z, F (z + v) ∂stdGaussian E) =
      ∫ y, likelihood (y - v) / (∫ z : E, likelihood z) * F y := by
  rw [← KernelDPI.white_one, EntropyKL.white_eq_tilted (by norm_num : (0 : ℝ) < 1),
    integral_tilted, ← integral_add_right_eq_self
      (fun y => likelihood (y - v) / (∫ z : E, likelihood z) * F y) v]
  have he : ∀ z : E, Real.exp (EntropyKL.quadratic (1 / (2 * 1)) z) = likelihood z := by
    intro z
    unfold likelihood EntropyKL.quadratic
    congr 1
    ring
  simp only [he, smul_eq_mul, add_sub_cancel_right]

/-- Exchangeability of the transmitted atom and a posterior draw at a common
output. Translation identifies the two joint densities pointwise. -/
theorem exchange (p : ι → ℝ) (a : ι → E) (i j : ι) (F : E → ℝ) :
    p i * (∫ z, posterior p a (z + a i) j * F (z + a i) ∂stdGaussian E) =
    p j * (∫ z, posterior p a (z + a j) i * F (z + a j) ∂stdGaussian E) := by
  rw [translate (a i) (fun y => posterior p a y j * F y),
      translate (a j) (fun y => posterior p a y i * F y), ← integral_const_mul,
      ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [posterior, div_eq_mul_inv]
  ring

theorem pairMass_comm (p : ι → ℝ) (a : ι → E) (i j : ι) :
    pairMass p a i j = pairMass p a j i := by
  simpa only [pairMass, mul_one] using exchange p a i j (fun _ => 1)

section
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E]

variable [Nonempty ι]

theorem mix_pos (hp : ∀ i, 0 < p i) (a : ι → E) (y : E) : 0 < mix p a y :=
  Finset.sum_pos (fun i _ => mul_pos (hp i) (likelihood_pos _)) Finset.univ_nonempty

theorem posterior_nonneg (hp : ∀ i, 0 < p i) (a : ι → E) (y : E) (i : ι) :
    0 ≤ posterior p a y i :=
  div_nonneg (mul_pos (hp i) (likelihood_pos _)).le (mix_pos hp a y).le

theorem posterior_le_one (hp : ∀ i, 0 < p i) (a : ι → E) (y : E) (i : ι) :
    posterior p a y i ≤ 1 := by
  apply (div_le_one (mix_pos hp a y)).2
  exact Finset.single_le_sum (f := fun j => p j * likelihood (y - a j))
    (fun j _ => (mul_pos (hp j) (likelihood_pos _)).le) (Finset.mem_univ i)

theorem posterior_sum (hp : ∀ i, 0 < p i) (a : ι → E) (y : E) :
    ∑ i, posterior p a y i = 1 := by
  unfold posterior
  rw [← Finset.sum_div]
  exact div_self (mix_pos hp a y).ne'

omit [Nonempty ι] in
theorem mix_continuous (p : ι → ℝ) (a : ι → E) : Continuous (mix p a) := by
  unfold mix likelihood
  fun_prop

theorem posterior_continuous (hp : ∀ i, 0 < p i) (a : ι → E) (i : ι) :
    Continuous fun y => posterior p a y i := by
  have h : Continuous (fun y : E => p i * likelihood (y - a i)) := by
    unfold likelihood
    fun_prop
  exact h.div (mix_continuous p a) (fun y => (mix_pos hp a y).ne')

end

variable [Nonempty ι]

section
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [Nonempty ι] [Fintype ι] in
theorem line_deriv (a b : ι → E) (i : ι) (t : ℝ) :
    HasDerivAt (fun s => line a b s i) (b i) t := by
  simpa only [line, one_smul] using ((hasDerivAt_id' t).smul_const (b i)).const_add (a i)

omit [Nonempty ι] [Fintype ι] in
theorem atom_deriv (p : ι → ℝ) (a b : ι → E) (i j : ι) (z : E) (t : ℝ) :
    HasDerivAt (fun s => p j * likelihood (z + line a b s i - line a b s j))
      (p j * likelihood (z + line a b t i - line a b t j) *
        (-⟪z + line a b t i - line a b t j, b i - b j⟫)) t := by
  have hv := ((line_deriv a b i t).const_add z).sub (line_deriv a b j t)
  apply (((hv.norm_sq.neg.div_const 2).exp).const_mul (p j)).congr_deriv
  simp only [likelihood, Pi.sub_apply, Pi.neg_apply]
  ring

theorem density_deriv (hp : ∀ i, 0 < p i) (a b : ι → E) (i : ι) (z : E) (t : ℝ) :
    HasDerivAt (fun s => infoDensity p (line a b s) i z)
      (∑ j, term p (line a b t) b i j z) t := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => atom_deriv p a b i j z t
  have h := hd.log (mix_pos hp (line a b t) (z + line a b t i)).ne'
  apply (h.const_sub (-‖z‖ ^ 2 / 2)).congr_deriv
  simp only [term, posterior, mix, Finset.sum_div, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [InnerProductSpace ℝ E] in
theorem density_continuous (hp : ∀ i, 0 < p i) (a : ι → E) (i : ι) :
    Continuous (infoDensity p a i) := by
  have h : Continuous (fun z : E => -‖z‖ ^ 2 / 2) := by fun_prop
  have hm : Continuous (fun z : E => mix p a (z + a i)) :=
    (mix_continuous p a).comp (continuous_id.add continuous_const)
  exact h.sub (hm.log (fun z => (mix_pos hp a _).ne'))

theorem term_continuous (hp : ∀ i, 0 < p i) (a b : ι → E) (i j : ι) :
    Continuous (term p a b i j) := by
  unfold term
  exact ((posterior_continuous hp a j).comp (continuous_id.add continuous_const)).mul
    (Continuous.inner (by fun_prop) continuous_const)

omit [InnerProductSpace ℝ E] in
theorem density_bound (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    (a : ι → E) (i : ι) (z : E) :
    ‖infoDensity p a i z‖ ≤ ‖z‖ ^ 2 / 2 + |Real.log (p i)| := by
  have hu : mix p a (z + a i) ≤ 1 := by
    refine le_trans (Finset.sum_le_sum (g := p) fun j _ => ?_) h1.le
    exact mul_le_of_le_one_right (hp j).le (Real.exp_le_one_iff.mpr (by
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)))
  have hl : p i * likelihood z ≤ mix p a (z + a i) := by
    simpa only [mix, add_sub_cancel_right] using
      Finset.single_le_sum (f := fun j => p j * likelihood (z + a i - a j))
        (fun j _ => (mul_pos (hp j) (likelihood_pos _)).le) (Finset.mem_univ i)
  have hlo := Real.log_le_log (mul_pos (hp i) (likelihood_pos z)) hl
  rw [Real.log_mul (hp i).ne' (likelihood_pos _).ne', likelihood, Real.log_exp] at hlo
  have hhi := Real.log_nonpos (mix_pos hp a _).le hu
  rw [infoDensity, Real.norm_eq_abs, abs_le]
  constructor
  · linarith only [hhi, abs_nonneg (Real.log (p i))]
  · linarith only [hlo, neg_le_abs (Real.log (p i)), sq_nonneg ‖z‖]

end

theorem density_integrable (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    (a : ι → E) (i : ι) : Integrable (infoDensity p a i) (stdGaussian E) := by
  exact ((EntropyKL.stdGaussian_power.1.div_const 2).add (integrable_const _)).mono'
    (density_continuous hp a i).aestronglyMeasurable (ae_of_all _ (density_bound hp h1 a i))

/-- A local L¹ bound for a single summand of the information derivative. -/
def envelope (a b : ι → E) (i j : ι) (z : E) : ℝ :=
  (‖z‖ + (‖a i‖ + ‖b i‖) + (‖a j‖ + ‖b j‖)) * ‖b i - b j‖

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem term_bound (hp : ∀ i, 0 < p i) (a b : ι → E) (i j : ι)
    {t : ℝ} (ht : |t| ≤ 1) (z : E) :
    ‖term p (line a b t) b i j z‖ ≤ envelope a b i j z := by
  have hline (k : ι) : ‖line a b t k‖ ≤ ‖a k‖ + ‖b k‖ := by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) ht
  rw [term, norm_mul, Real.norm_eq_abs, abs_of_nonneg (posterior_nonneg hp _ _ _),
      Real.norm_eq_abs]
  refine (mul_le_of_le_one_left (abs_nonneg _) (posterior_le_one hp _ _ _)).trans
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add le_rfl (hline i))) (hline j))

omit [Nonempty ι] [Fintype ι] in
theorem envelope_int (a b : ι → E) (i j : ι) :
    Integrable (envelope a b i j) (stdGaussian E) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hz : Integrable (fun z : E => ‖z‖) (stdGaussian E) := IsGaussian.integrable_id.norm
  exact ((hz.add (integrable_const _)).add (integrable_const _)).mul_const _

omit [Fintype ι] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nonempty ι] in
@[simp] theorem line_zero (a b : ι → E) : line a b 0 = a := by
  funext i
  simp [line]

theorem term_integrable (hp : ∀ i, 0 < p i) (a b : ι → E) (i j : ι) :
    Integrable (term p a b i j) (stdGaussian E) := by
  apply (envelope_int a b i j).mono' (term_continuous hp a b i j).aestronglyMeasurable
  exact ae_of_all _ fun z => by
    simpa only [line_zero] using term_bound hp a b i j (t := 0) (by norm_num) z

theorem density_integral_deriv (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    (a b : ι → E) (i : ι) :
    HasDerivAt (fun s : ℝ => ∫ z, infoDensity p (line a b s) i z ∂stdGaussian E)
      (∑ j, ∫ z, term p a b i j z ∂stdGaussian E) 0 := by
  let F := fun s => infoDensity p (line a b s) i
  let D := fun s z => ∑ j, term p (line a b s) b i j z
  have hF : Integrable (F 0) (stdGaussian E) := density_integrable hp h1 _ _
  have hD : Continuous (D 0) :=
    continuous_finsetSum _ fun j _ => term_continuous hp _ _ _ j
  have hdom : ∀ᵐ z ∂stdGaussian E, ∀ s ∈ Metric.ball (0 : ℝ) 1, ‖D s z‖ ≤
      ∑ j, envelope a b i j z := by
    refine ae_of_all _ fun z s hs => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
      term_bound hp a b i j ?_ z)
    simpa [Metric.mem_ball, Real.dist_eq] using
      (le_of_lt (show dist s (0 : ℝ) < 1 from hs))
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    (Eventually.of_forall fun s => (density_continuous hp _ _).aestronglyMeasurable)
    hF hD.aestronglyMeasurable hdom
    (integrable_finsetSum _ fun j _ => envelope_int a b i j)
    (ae_of_all _ fun z t _ => density_deriv hp a b i z t)).2
  apply h.congr_deriv
  simp only [D, line_zero]
  exact integral_finsetSum _ fun j _ => term_integrable hp a b i j

theorem posterior_integrable (hp : ∀ i, 0 < p i) (a : ι → E) (i j : ι) :
    Integrable (fun z => posterior p a (z + a i) j) (stdGaussian E) := by
  refine (integrable_const (1 : ℝ)).mono'
    ((posterior_continuous hp a j).comp (continuous_id.add continuous_const)).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (posterior_nonneg hp _ _ _)]
  exact posterior_le_one hp a _ j

def contribution (p : ι → ℝ) (a b : ι → E) (i j : ι) : ℝ :=
  p i * ∫ z, term p a b i j z ∂stdGaussian E

/-- Symmetrization removes the output coordinate, leaving only the two
differences of conditional means and their velocities. -/
theorem contribution_symm (hp : ∀ i, 0 < p i) (a b : ι → E) (i j : ι) :
    contribution p a b i j + contribution p a b j i =
      pairMass p a i j * ⟪a i - a j, b i - b j⟫ := by
  let c := ⟪a i - a j, b i - b j⟫
  have hx := exchange p a j i (fun y => ⟪y - a i, b j - b i⟫)
  have he : contribution p a b j i =
      p i * ∫ z, posterior p a (z + a i) j * c - term p a b i j z ∂stdGaussian E := by
    refine hx.trans (congrArg (p i * ·) (integral_congr_ae (ae_of_all _ fun z => ?_)))
    simp only [c, term, inner_sub_left, inner_sub_right]
    ring
  rw [he, integral_sub ((posterior_integrable hp a i j).mul_const c)
    (term_integrable hp a b i j), integral_mul_const]
  unfold contribution pairMass
  dsimp only [c]
  ring

/-- Directional derivative of expected log likelihood ratio. This is
unconditional for a finite support with positive normalized probabilities. -/
theorem information_deriv (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    (a b : ι → E) :
    HasDerivAt (fun t => information p (line a b t))
      ((∑ i, ∑ j, pairMass p a i j * ⟪a i - a j, b i - b j⟫) / 2) 0 := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (density_integral_deriv hp h1 a b i).const_mul (p i)
  apply h.congr_deriv
  simp_rw [← contribution_symm hp a b, Finset.sum_add_distrib, Finset.mul_sum]
  change (∑ i, ∑ j, contribution p a b i j) =
    ((∑ i, ∑ j, contribution p a b i j) + ∑ i, ∑ j, contribution p a b j i) / 2
  rw [Finset.sum_comm (f := fun i j => contribution p a b j i)]
  ring

section MatrixChannel
open Matrix

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Means in the Gaussian channel Y = A X + Z at the support points xᵢ. -/
def means (A : Matrix m n ℝ) (x : ι → n → ℝ) (i : ι) : EuclideanSpace ℝ m :=
  WithLp.toLp 2 (A *ᵥ x i)

/-- Half the second moment of the difference of the transmitted input and
a conditionally independent posterior resample. -/
def errorMatrix (p : ι → ℝ) (A : Matrix m n ℝ) (x : ι → n → ℝ) : Matrix n n ℝ :=
  (1 / 2 : ℝ) • ∑ i, ∑ j, pairMass p (means A x) i j •
    vecMulVec (x i - x j) (x i - x j)

def matrixInfo (p : ι → ℝ) (x : ι → n → ℝ) (A : Matrix m n ℝ) : ℝ :=
  information p (means A x)

omit [Nonempty ι] in
theorem errorMatrix_symm (p : ι → ℝ) (A : Matrix m n ℝ) (x : ι → n → ℝ) :
    (errorMatrix p A x).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
  simp only [errorMatrix, Matrix.transpose_smul, Matrix.transpose_sum, transpose_vecMulVec]

omit [Nonempty ι] [Fintype ι] in
theorem outer_pair (A B : Matrix m n ℝ) (x : ι → n → ℝ) (i j : ι) :
    ⟪means A x i - means A x j, means B x i - means B x j⟫ =
    trace ((A * vecMulVec (x i - x j) (x i - x j))ᵀ * B) := by
  rw [mul_vecMulVec, transpose_vecMulVec, Matrix.trace_mul_comm, mul_vecMulVec,
    trace_vecMulVec, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [means, ← WithLp.toLp_sub, WithLp.ofLp_toLp, Matrix.mulVec_sub, star_trivial]

/-- Real directional derivative in any rectangular channel matrix. No rank
condition or restriction on the signal constellation is needed. -/
theorem matrix_deriv (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    (x : ι → n → ℝ) (A B : Matrix m n ℝ) :
    HasDerivAt (fun t : ℝ => matrixInfo p x (A + t • B))
      (trace ((A * errorMatrix p A x)ᵀ * B)) 0 := by
  have hline : ∀ t : ℝ, means (A + t • B) x = line (means A x) (means B x) t := by
    intro t
    funext i
    simp only [means, line, Matrix.add_mulVec, Matrix.smul_mulVec,
      WithLp.toLp_add, WithLp.toLp_smul]
  simp only [matrixInfo, hline]
  apply (information_deriv hp h1 (means A x) (means B x)).congr_deriv
  simp only [outer_pair, errorMatrix, Matrix.mul_smul, Matrix.mul_sum,
    Matrix.transpose_smul, Matrix.transpose_sum, Matrix.smul_mul, Matrix.sum_mul,
    Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
  ring

/-- Equivalently one obtains the half trace against the derivative of
the Gram matrix. This is the real normalization used in Appendix D. -/
theorem gram_direction (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    (x : ι → n → ℝ) (A B : Matrix n n ℝ) :
    HasDerivAt (fun t : ℝ => matrixInfo p x (A + t • B))
      (Gram.pairing (errorMatrix p A x) (Bᵀ * A + Aᵀ * B) / 2) 0 := by
  classical
  apply (matrix_deriv hp h1 x A B).congr_deriv
  rw [← Gram.observation_pairing A B _ (errorMatrix_symm p A x), Gram.pairing]
  ring

end MatrixChannel

/-- Posterior mean of a real statistic u of the transmitted atom. -/
def estimate (p : ι → ℝ) (a : ι → E) (u : ι → ℝ) (y : E) : ℝ :=
  ∑ j, posterior p a y j * u j

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] in
theorem estimate_continuous (hp : ∀ i, 0 < p i) (a : ι → E) (u : ι → ℝ) :
    Continuous (estimate p a u) :=
  continuous_finsetSum _ fun j _ => (posterior_continuous hp a j).mul continuous_const

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] in
theorem estimate_bound (hp : ∀ i, 0 < p i) (a : ι → E) (u : ι → ℝ) (y : E) :
    ‖estimate p a u y‖ ≤ ∑ j, ‖u j‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (posterior_nonneg hp a y j)]
  exact mul_le_of_le_one_left (norm_nonneg _) (posterior_le_one hp a y j)

def residualTerm (p : ι → ℝ) (a : ι → E) (u v : ι → ℝ) (i j : ι) (z : E) : ℝ :=
  posterior p a (z + a i) j * ((u i - u j) * (v i - estimate p a v (z + a i)))

def residualContribution (p : ι → ℝ) (a : ι → E) (u v : ι → ℝ) (i j : ι) : ℝ :=
  p i * ∫ z, residualTerm p a u v i j z ∂stdGaussian E

theorem residualTerm_int (hp : ∀ i, 0 < p i) (a : ι → E) (u v : ι → ℝ) (i j : ι) :
    Integrable (residualTerm p a u v i j) (stdGaussian E) := by
  have hi : Integrable (fun z => estimate p a v (z + a i)) (stdGaussian E) :=
    (integrable_const (∑ k, ‖v k‖)).mono'
      ((estimate_continuous hp a v).comp (continuous_id.add continuous_const)).aestronglyMeasurable
      (ae_of_all _ fun z => estimate_bound hp a v _)
  apply (((integrable_const (v i)).sub hi).const_mul (u i - u j)).bdd_mul (c := 1)
    ((posterior_continuous hp a j).comp (continuous_id.add continuous_const)).aestronglyMeasurable
  exact ae_of_all _ fun z => by
    change ‖posterior p a (z + a i) j‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (posterior_nonneg hp _ _ _)]
    exact posterior_le_one hp a _ j

theorem residual_symm (hp : ∀ i, 0 < p i) (a : ι → E) (u v : ι → ℝ) (i j : ι) :
    residualContribution p a u v i j + residualContribution p a u v j i =
      pairMass p a i j * ((u i - u j) * (v i - v j)) := by
  let c := (u i - u j) * (v i - v j)
  have hx := exchange p a j i (fun y => (u j - u i) * (v j - estimate p a v y))
  have he : residualContribution p a u v j i =
      p i * ∫ z, posterior p a (z + a i) j * c - residualTerm p a u v i j z
        ∂stdGaussian E := by
    refine hx.trans (congrArg (p i * ·) (integral_congr_ae (ae_of_all _ fun z => ?_)))
    simp only [residualTerm, c]
    ring
  rw [he, integral_sub ((posterior_integrable hp a i j).mul_const c)
    (residualTerm_int hp a u v i j), integral_mul_const]
  unfold residualContribution pairMass
  dsimp only [c]
  ring

/-- Cross-moment of the two centered residuals under the actual observation law. -/
def errorMoment (p : ι → ℝ) (a : ι → E) (u v : ι → ℝ) : ℝ :=
  ∑ i, p i * ∫ z, (u i - estimate p a u (z + a i)) *
    (v i - estimate p a v (z + a i)) ∂stdGaussian E

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] in
theorem residual_sum (hp : ∀ i, 0 < p i) (a : ι → E) (u v : ι → ℝ) (i : ι) (z : E) :
    ∑ j, residualTerm p a u v i j z = (u i - estimate p a u (z + a i)) *
      (v i - estimate p a v (z + a i)) := by
  simp only [residualTerm, ← mul_assoc]
  rw [← Finset.sum_mul]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, posterior_sum hp, one_mul,
    estimate]

theorem errorMoment_eq (hp : ∀ i, 0 < p i) (a : ι → E) (u v : ι → ℝ) :
    errorMoment p a u v = (∑ i, ∑ j, pairMass p a i j * ((u i - u j) * (v i - v j))) / 2 := by
  have he : errorMoment p a u v = ∑ i, ∑ j, residualContribution p a u v i j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [← residual_sum hp a u v i]
    rw [integral_finsetSum _ (fun j _ => residualTerm_int hp a u v i j), Finset.mul_sum]
    rfl
  simp_rw [he, ← residual_symm hp a u v, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => residualContribution p a u v j i)]
  ring

open Matrix in
/-- Every entry of the matrix in the derivative is the expected product
of two errors of the posterior mean estimator. -/
theorem errorMatrix_eq {m n : Type*} [Fintype m] [Fintype n]
    (hp : ∀ i, 0 < p i) (A : Matrix m n ℝ) (x : ι → n → ℝ) (k l : n) :
    errorMatrix p A x k l = errorMoment p (means A x) (fun i => x i k) (fun i => x i l) := by
  rw [errorMoment_eq hp]
  simp only [errorMatrix, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    Pi.sub_apply, smul_eq_mul]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] in
/-- Bayes' formula recovers the pointwise information density as the log
posterior-to-prior ratio for the actual transmitted atom. -/
theorem log_ratio (hp : ∀ i, 0 < p i) (a : ι → E) (i : ι) (z : E) :
    infoDensity p a i z = Real.log (posterior p a (z + a i) i / p i) := by
  rw [posterior, add_sub_cancel_right, div_right_comm, mul_div_cancel_left₀ _ (hp i).ne',
    Real.log_div (likelihood_pos _).ne' (mix_pos hp _ _).ne', likelihood, Real.log_exp]
  rfl

omit [BorelSpace E] in
theorem information_eq_log_ratio (hp : ∀ i, 0 < p i) (a : ι → E) :
    information p a = ∑ i, p i *
      ∫ z, Real.log (posterior p a (z + a i) i / p i) ∂stdGaussian E := by
  simp only [information, log_ratio hp]

section Differentiability

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem density_diff (hp : ∀ i, 0 < p i) (i : ι) (z : E) :
    Differentiable ℝ (fun w : ι → E => infoDensity p w i z) := by
  unfold infoDensity
  apply Differentiable.sub (differentiable_const _)
  apply Differentiable.log _ (fun w => (mix_pos hp w _).ne')
  unfold mix likelihood
  refine Differentiable.fun_sum fun j _ => Differentiable.const_mul ?_ _
  have h : Differentiable ℝ (fun w : ι → E => z + w i - w j) := by fun_prop
  simp_rw [div_eq_mul_inv]
  exact ((h.norm_sq ℝ).neg.mul_const ((2 : ℝ)⁻¹)).exp

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem density_apply (hp : ∀ i, 0 < p i) (i : ι) (z : E) (a b : ι → E) :
    fderiv ℝ (fun w => infoDensity p w i z) a b = ∑ j, term p a b i j z := by
  have hl : HasDerivAt (line a b) b 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0 : ℝ)).smul_const b).const_add a
  have hd := ((density_diff hp i z) a).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl
    (line_zero a b).symm
  exact hd.unique (by simpa only [line_zero] using! density_deriv hp a b i z 0)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem density_norm (hp : ∀ i, 0 < p i) (i : ι) (z : E) {a w : ι → E}
    (hw : w ∈ Metric.ball a 1) :
    ‖fderiv ℝ (fun u => infoDensity p u i z) w‖ ≤ (‖z‖ + 2 * (‖a‖ + 1)) * 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro b
  rw [density_apply hp]
  have hw' : ‖w‖ ≤ ‖a‖ + 1 := by
    have h := (show dist w a < 1 from hw)
    rw [dist_eq_norm] at h
    linarith [norm_sub_norm_le w a]
  let K := (‖z‖ + 2 * (‖a‖ + 1)) * 2 * ‖b‖
  calc
    _ ≤ ∑ j, ‖term p w b i j z‖ := norm_sum_le _ _
    _ ≤ ∑ j, posterior p w (z + w i) j * K := by
      apply Finset.sum_le_sum
      intro j _
      rw [term, norm_mul, Real.norm_eq_abs, abs_of_nonneg (posterior_nonneg hp _ _ _),
        Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_left _ (posterior_nonneg hp _ _ _)
      have h₁ : ‖z + w i - w j‖ ≤ ‖z‖ + 2 * (‖a‖ + 1) := by
        linarith only [hw', norm_sub_le (z + w i) (w j), norm_add_le z (w i),
          norm_le_pi_norm w i, norm_le_pi_norm w j]
      have h₂ : ‖b i - b j‖ ≤ 2 * ‖b‖ := by
        linarith only [norm_sub_le (b i) (b j), norm_le_pi_norm b i, norm_le_pi_norm b j]
      unfold K
      rw [mul_assoc]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity))
    _ = _ := by rw [← Finset.sum_mul, posterior_sum hp, one_mul]

theorem density_meas (hp : ∀ i, 0 < p i) (i : ι) (a : ι → E) :
    AEStronglyMeasurable (fun z => fderiv ℝ (fun w => infoDensity p w i z) a) (stdGaussian E) := by
  have hc : Continuous (Function.uncurry (fun (z : E) (w : ι → E) => infoDensity p w i z)) := by
    have hz : Continuous (fun u : E × (ι → E) => -‖u.1‖ ^ 2 / 2) := by fun_prop
    have hmix : Continuous (fun u : E × (ι → E) => mix p u.2 (u.1 + u.2 i)) := by
      unfold mix likelihood
      fun_prop
    exact hz.sub (hmix.log (fun u => (mix_pos hp u.2 _).ne'))
  have hm := measurable_fderiv_with_param ℝ (f := fun z w => infoDensity p w i z) hc
  exact (hm.comp (measurable_id.prodMk (measurable_const (a := a)))).aestronglyMeasurable

/-- Differentiability in the full tuple of conditional means. Thus no
regularity in a punctured neighborhood is needed of an outer path. -/
theorem info_diff (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) :
    Differentiable ℝ (information (E := E) p) := by
  intro a
  refine DifferentiableAt.fun_sum fun i _ => DifferentiableAt.const_mul ?_ _
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hz : Integrable (fun z : E => ‖z‖) (stdGaussian E) := IsGaussian.integrable_id.norm
  let D := fun (u : ι → E) z => fderiv ℝ (fun w => infoDensity p w i z) u
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun w => infoDensity p w i) (F' := D) (Metric.ball_mem_nhds a zero_lt_one)
    (Eventually.of_forall fun w => (density_continuous hp w i).aestronglyMeasurable)
    (density_integrable hp h1 a i) (density_meas hp i a)
    (ae_of_all _ fun z _ hw => density_norm hp i z hw)
    ((hz.add (integrable_const (2 * (‖a‖ + 1)))).mul_const 2)
    (ae_of_all _ fun z w _ => (density_diff hp i z w).hasFDerivAt)
  exact h.differentiableAt

end Differentiability

section Paths
open Matrix
open scoped Matrix.Norms.Operator
variable {m n : Type*} [Fintype m] [Fintype n]

private def meansLinear (x : ι → n → ℝ) : Matrix m n ℝ →ₗ[ℝ] (ι → EuclideanSpace ℝ m) where
  toFun A := means A x
  map_add' A B := by
    funext i
    simp only [means, Matrix.add_mulVec, WithLp.toLp_add, Pi.add_apply]
  map_smul' t A := by
    funext i
    simp only [means, Matrix.smul_mulVec, WithLp.toLp_smul, Pi.smul_apply, RingHom.id_apply]

theorem matrix_diff (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (x : ι → n → ℝ) :
    Differentiable ℝ (matrixInfo (m := m) p x) := by
  exact (info_diff (E := EuclideanSpace ℝ m) hp h1).comp
    ((meansLinear (m := m) x).toContinuousLinearMap.differentiable)

/-- Fréchet derivative evaluated on an arbitrary rectangular matrix. -/
theorem matrix_fderiv (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (x : ι → n → ℝ)
    (A B : Matrix m n ℝ) :
    fderiv ℝ (matrixInfo p x) A B = trace ((A * errorMatrix p A x)ᵀ * B) := by
  have hd := (matrix_diff hp h1 x A).hasFDerivAt
  have hl : HasDerivAt (fun s : ℝ => A + s • B) B 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0 : ℝ)).smul_const B).const_add A
  have h := hd.comp_hasDerivAt_of_eq 0 hl (by simp)
  exact h.unique (matrix_deriv hp h1 x A B)

/-- Derivative at a single differentiability point along any channel path. -/
theorem matrix_path (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (x : ι → n → ℝ)
    {A : ℝ → Matrix m n ℝ} {B : Matrix m n ℝ} {t : ℝ} (ha : HasDerivAt A B t) :
    HasDerivAt (fun s => matrixInfo p x (A s)) (trace ((A t * errorMatrix p (A t) x)ᵀ * B)) t := by
  have hd := (matrix_diff hp h1 x (A t)).hasFDerivAt
  exact (hd.comp_hasDerivAt t ha).congr_deriv (matrix_fderiv hp h1 x (A t) B)

/-- Gram path version of the real Gaussian I-MMSE identity. -/
theorem gram_path (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (x : ι → n → ℝ)
    {A : ℝ → Matrix n n ℝ} {B : Matrix n n ℝ} {t : ℝ} (ha : HasDerivAt A B t) :
    HasDerivAt (fun s => matrixInfo p x (A s))
      (Gram.pairing (errorMatrix p (A t) x) (Bᵀ * A t + (A t)ᵀ * B) / 2) t := by
  classical
  apply (matrix_path hp h1 x ha).congr_deriv
  rw [← Gram.observation_pairing (A t) B _ (errorMatrix_symm p (A t) x), Gram.pairing]
  ring

end Paths

/-- Posterior pair probabilities depend continuously on the entire tuple of
means, even when two or more means coincide. -/
theorem pairMass_continuous (hp : ∀ i, 0 < p i) (i j : ι) :
    Continuous (fun a : ι → E => pairMass p a i j) := by
  let F := fun (a : ι → E) (z : E) => posterior p a (z + a i) j
  have hm (a : ι → E) : AEStronglyMeasurable (F a) (stdGaussian E) :=
    (posterior_integrable hp a i j).aestronglyMeasurable
  have hb (a : ι → E) : ∀ᵐ z ∂stdGaussian E, ‖F a z‖ ≤ 1 := by
    filter_upwards with z
    unfold F
    rw [Real.norm_eq_abs, abs_of_nonneg (posterior_nonneg hp _ _ _)]
    exact posterior_le_one hp _ _ _
  have hc : ∀ᵐ z ∂stdGaussian E, Continuous fun a => F a z := by
    filter_upwards with z
    have hnum : Continuous (fun a : ι → E => p j * likelihood (z + a i - a j)) := by
      unfold likelihood
      fun_prop
    have hden : Continuous (fun a : ι → E => mix p a (z + a i)) := by
      unfold mix likelihood
      fun_prop
    exact hnum.div hden (fun a => (mix_pos hp a _).ne')
  exact continuous_const.mul (continuous_of_dominated hm hb (integrable_const _) hc)

theorem info_fderiv (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (a b : ι → E) :
    fderiv ℝ (information p) a b =
      (∑ i, ∑ j, pairMass p a i j * ⟪a i - a j, b i - b j⟫) / 2 := by
  have hl : HasDerivAt (line a b) b 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0 : ℝ)).smul_const b).const_add a
  have hd := ((info_diff hp h1) a).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl
    (line_zero a b).symm
  exact hd.unique (information_deriv hp h1 a b)

/-- A path of moving means, including non-linear parameterizations. -/
theorem means_path (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    {a : ℝ → ι → E} {b : ι → E} {t : ℝ} (ha : HasDerivAt a b t) :
    HasDerivAt (fun s => information p (a s))
      ((∑ i, ∑ j, pairMass p (a t) i j * ⟪a t i - a t j, b i - b j⟫) / 2) t := by
  have hd := (info_diff hp h1 (a t)).hasFDerivAt
  exact (hd.comp_hasDerivAt t ha).congr_deriv (info_fderiv hp h1 (a t) b)

/-- Continuous differentiability for arbitrary finite constellations. -/
theorem info_c1 (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) :
    ContDiff ℝ 1 (information (E := E) p) := by
  refine contDiff_one_iff_fderiv.mpr ⟨info_diff hp h1, continuous_clm_apply.mpr ?_⟩
  intro b
  simp_rw [info_fderiv hp h1]
  exact (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (pairMass_continuous hp i j).mul (((continuous_apply i).sub (continuous_apply j)).inner
      continuous_const)).div_const _

section Regularity
open Matrix
open scoped Matrix.Norms.Operator
variable {m n : Type*} [Fintype m] [Fintype n]

theorem matrix_c1 (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (x : ι → n → ℝ) :
    ContDiff ℝ 1 (matrixInfo (m := m) p x) := by
  exact (info_c1 (E := EuclideanSpace ℝ m) hp h1).comp
    ((meansLinear (m := m) x).toContinuousLinearMap.contDiff)

theorem errorMatrix_continuous (hp : ∀ i, 0 < p i) (x : ι → n → ℝ) :
    Continuous (fun A : Matrix m n ℝ => errorMatrix p A x) := by
  have hc : Continuous fun A : Matrix m n ℝ => means A x :=
    (meansLinear (m := m) x).toContinuousLinearMap.continuous
  unfold errorMatrix
  apply Continuous.fun_smul
  · exact continuous_const
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  apply Continuous.fun_smul
  · exact (pairMass_continuous hp i j).comp hc
  · exact continuous_const

/-- Includes one-sided derivatives whenever the observation matrix has one. -/
theorem matrix_path_within (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (x : ι → n → ℝ)
    {A : ℝ → Matrix m n ℝ} {B : Matrix m n ℝ} {t : ℝ} {s : Set ℝ}
    (ha : HasDerivWithinAt A B s t) :
    HasDerivWithinAt (fun u => matrixInfo p x (A u))
      (trace ((A t * errorMatrix p (A t) x)ᵀ * B)) s t := by
  have hd := (matrix_diff hp h1 x (A t)).hasFDerivAt
  exact (hd.comp_hasDerivWithinAt t ha).congr_deriv (matrix_fderiv hp h1 x (A t) B)

theorem gram_path_within (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (x : ι → n → ℝ)
    {A : ℝ → Matrix n n ℝ} {B : Matrix n n ℝ} {t : ℝ} {s : Set ℝ}
    (ha : HasDerivWithinAt A B s t) :
    HasDerivWithinAt (fun u => matrixInfo p x (A u))
      (Gram.pairing (errorMatrix p (A t) x) (Bᵀ * A t + (A t)ᵀ * B) / 2) s t := by
  classical
  apply (matrix_path_within hp h1 x ha).congr_deriv
  rw [← Gram.observation_pairing (A t) B _ (errorMatrix_symm p (A t) x), Gram.pairing]
  ring

end Regularity

end

end TIN.MatrixMI
