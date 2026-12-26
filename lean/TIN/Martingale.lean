import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Gradient increments from a coupled pair of observations

Each user block is a square-integrable random vector in a real Hilbert space E.
For the two-user channel take I = Fin 2 and E = EuclideanSpace ℝ (Fin n).
The inner products in L² take exactly the block traces of second moments.

The differential of mutual information and the Gaussian coupling, including
sufficiency of the second observation for the joint posterior mean, are external.
The covariance-to-estimator identity follows from the observation and its second
moments. The increment proof uses the L² tower property, cancellation of the
observation increment, and positivity of the resulting Gram matrix.
-/

noncomputable section

open MeasureTheory
open scoped RealInnerProductSpace MatrixOrder

namespace TIN.Martingale

variable {I E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {m m' m₀ : MeasurableSpace Ω} {μ : Measure Ω}

local notation "U" => Ω →₂[μ] E

/-- Each entry is the expectation of the inner product of the two blocks. -/
theorem blockTrace_entry (X : I → U) (i j : I) :
    Matrix.gram ℝ X i j = ∫ ω, ⟪X i ω, X j ω⟫ ∂μ := by
  rw [Matrix.gram_apply, L2.inner_def]

/-- In finite dimension this is the sum of the diagonal entries of the
(i,j)-block of the second moment matrix, with no factor of 1/n. -/
theorem blockTrace_coordinates {J : Type*} [Fintype J]
    (X : I → Ω →₂[μ] EuclideanSpace ℝ J) (i j : I) :
    Matrix.gram ℝ X i j = ∑ k, ∫ ω, (X i ω) k * (X j ω) k ∂μ := by
  have hcoord (a : I) (k : J) : MemLp (fun ω => (X a ω) k) 2 μ :=
    (Lp.memLp (X a)).continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) k)
  simp only [blockTrace_entry, PiLp.inner_apply, Real.inner_apply]
  exact integral_finsetSum (f := fun k ω => (X i ω) k * (X j ω) k)
    Finset.univ fun k _ => (hcoord i k).integrable_mul (hcoord j k)

variable [CompleteSpace E]

/-- Conditional expectation as a continuous linear operator with values in the ambient L². -/
def project (hm : m ≤ m₀) : U →L[ℝ] U :=
  (lpMeas E ℝ m 2 μ).subtypeL.comp (condExpL2 E ℝ hm)

/-- The vector of conditional means, with the sigma algebra specified by hm. -/
def posterior (hm : m ≤ m₀) (X : I → U) : I → U :=
  fun i => project hm (X i)

/-- Nested sigma algebras give the usual tower property in L². -/
theorem tower (hm : m ≤ m₀) (hm' : m' ≤ m₀) (hle : m ≤ m') (X : I → U) :
    posterior hm (posterior hm' X) = posterior hm X := by
  have : Fact (m ≤ m₀) := ⟨hm⟩
  have : Fact (m' ≤ m₀) := ⟨hm'⟩
  have hsub : lpMeas E ℝ m 2 μ ≤ lpMeas E ℝ m' 2 μ := by
    intro f hf
    exact mem_lpMeas_iff_aestronglyMeasurable.mpr
      ((mem_lpMeas_iff_aestronglyMeasurable.mp hf).mono hle)
  funext i
  exact DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le hsub) (X i)

/-- Conditioning a measurable block fixes it. -/
theorem project_measurable (hm : m ≤ m₀) {X : U} (h : AEStronglyMeasurable[m] X μ) :
    project hm X = X := by
  have : Fact (m ≤ m₀) := ⟨hm⟩
  change (lpMeas E ℝ m 2 μ).starProjection X = X
  exact Submodule.starProjection_eq_self_iff.mpr (mem_lpMeas_iff_aestronglyMeasurable.mpr h)

/-- A martingale step gives orthogonality of every old block to every new residual. -/
theorem orthogonal_increment (hm : m ≤ m₀) {B B' : I → U}
    (h : posterior hm B' = B) (i j : I) : ⟪B' i - B i, B j⟫ = 0 := by
  subst B
  rw [inner_sub_left]
  exact sub_eq_zero.mpr (inner_condExpL2_eq_inner_fun hm (B' i) (posterior hm B' j)
    (aestronglyMeasurable_condExpL2 (𝕜 := ℝ) hm (B' j))).symm

/-- Matrix Pythagoras, retaining all off-diagonal entries. -/
theorem gram_increment (hm : m ≤ m₀) {B B' : I → U} (h : posterior hm B' = B) :
    Matrix.gram ℝ B' - Matrix.gram ℝ B = Matrix.gram ℝ (B' - B) := by
  ext i j
  have hx := orthogonal_increment hm h i j
  have hy := orthogonal_increment hm h j i
  rw [inner_sub_left] at hx
  rw [real_inner_comm, inner_sub_right] at hy
  simp only [Matrix.sub_apply, Matrix.gram_apply, Pi.sub_apply, inner_sub_left, inner_sub_right]
  rw [sub_eq_zero.mp hx, sub_eq_zero.mp hy, sub_self, sub_zero]

theorem posterior_add (hm : m ≤ m₀) (X Y : I → U) :
    posterior hm (X + Y) = posterior hm X + posterior hm Y := by
  funext i
  simp [posterior]

theorem posterior_sub (hm : m ≤ m₀) (X Y : I → U) :
    posterior hm (X - Y) = posterior hm X - posterior hm Y := by
  funext i
  simp [posterior]

variable [Fintype I]

/-- Action on the user index, leaving the within-block coordinate unchanged. -/
def act (H : Matrix I I ℝ) (X : I → U) : I → U :=
  fun i => ∑ j, H i j • X j

/-- b_H = z + Π (H z − R_H), where z is the posterior mean. -/
def estimate (P H : Matrix I I ℝ) (z R : I → U) : I → U :=
  z + act P (act H z - R)

omit [CompleteSpace E] in
theorem act_sub (G H : Matrix I I ℝ) (X : I → U) :
    act (G - H) X = act G X - act H X := by
  funext i
  simp [act, sub_smul, Finset.sum_sub_distrib]

theorem posterior_act (hm : m ≤ m₀) (H : Matrix I I ℝ) (X : I → U) :
    posterior hm (act H X) = act H (posterior hm X) := by
  funext i
  simp [posterior, act, map_sum]

section Covariance

open Matrix

omit [CompleteSpace E] in
/-- Block traces transform by congruence under a change of user coordinates. -/
theorem gram_act (A : Matrix I I ℝ) (X : I → U) :
    Matrix.gram ℝ (act A X) = A * Matrix.gram ℝ X * Aᵀ := by
  ext i j
  simp only [gram_apply, act, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, Matrix.mul_apply, transpose_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

omit [CompleteSpace E] in
private theorem act_vec_sub (A : Matrix I I ℝ) (X Y : I → U) :
    act A (X - Y) = act A X - act A Y := by
  funext i
  simp [act, smul_sub, Finset.sum_sub_distrib]

omit [CompleteSpace E] in
private theorem act_mul (A B : Matrix I I ℝ) (X : I → U) :
    act (A * B) X = act A (act B X) := by
  funext i
  simp only [act, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]

omit [CompleteSpace E] in
private theorem gram_noise (P : Matrix I I ℝ) (T N : I → U)
    (hTN : ∀ i j, ⟪T i, N j⟫ = 0) :
    Matrix.gram ℝ (T - act P N) = Matrix.gram ℝ T + P * Matrix.gram ℝ N * Pᵀ := by
  have hz (i j : I) : ⟪T i, act P N j⟫ = 0 := by
    simp [act, inner_sum, real_inner_smul_right, hTN]
  rw [← gram_act]
  ext i j
  have hz' : ⟪act P N i, T j⟫ = 0 := (real_inner_comm ..).trans (hz j i)
  simp [inner_sub_left, inner_sub_right, hz, hz']

variable [DecidableEq I]

omit [CompleteSpace E] in
private theorem estimate_residual (P H : Matrix I I ℝ) (T z R : I → U) :
    estimate P H T R - estimate P H z R = act (1 + P * H) (T - z) := by
  have hid (A : Matrix I I ℝ) (X : I → U) : act (1 + A) X = X + act A X := by
    funext i
    simp [act, Matrix.one_apply, add_smul, Finset.sum_add_distrib, ite_smul]
  rw [hid, act_mul, act_vec_sub, act_vec_sub, estimate, estimate, act_vec_sub, act_vec_sub]
  abel

omit [CompleteSpace E] in
private theorem reference_covariance (n : ℕ) {P H : Matrix I I ℝ}
    (hp : P.PosDef) (hh : H.PosSemidef) :
    (1 + P * H) * ((n : ℝ) • (P⁻¹ + H)⁻¹) * (1 + H * P) =
      (n : ℝ) • P + P * ((n : ℝ) • H) * Pᵀ := by
  have hp' : Pᵀ = P := by rw [← conjTranspose_eq_transpose_of_trivial, hp.isHermitian.eq]
  have hf : 1 + P * H = P * (P⁻¹ + H) := by
    rw [mul_add, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit)]
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (hp.inv.add_posSemidef hh).isUnit
  rw [hp', hf, Matrix.mul_smul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu,
    mul_one, Matrix.smul_mul, mul_add, mul_one, smul_add, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_assoc]

/-- The covariance expression in the differential is the Gram matrix of b_H.
Before conditioning, the same affine expression equals T − Π N. After
conditioning it equals b_H. Orthogonality accounts for their Gram difference. -/
theorem covariance_estimate (hm : m ≤ m₀) (n : ℕ) {P H : Matrix I I ℝ}
    (hp : P.PosDef) (hh : H.PosSemidef) (T R N : I → U)
    (hR : ∀ i, AEStronglyMeasurable[m] (R i) μ) (hc : R = act H T + N)
    (hT : Matrix.gram ℝ T = (n : ℝ) • P) (hNoise : Matrix.gram ℝ N = (n : ℝ) • H)
    (hTN : ∀ i j, ⟪T i, N j⟫ = 0) :
    (1 + P * H) * ((n : ℝ) • (P⁻¹ + H)⁻¹ - Matrix.gram ℝ (T - posterior hm T)) *
      (1 + H * P) = Matrix.gram ℝ (estimate P H (posterior hm T) R) := by
  have hobs : posterior hm R = R := funext fun i => project_measurable hm (hR i)
  have hproj : posterior hm (estimate P H T R) = estimate P H (posterior hm T) R := by
    rw [estimate, estimate, posterior_add, posterior_act, posterior_sub, posterior_act, hobs]
  have hpre : estimate P H T R = T - act P N := by
    rw [estimate, hc, act_vec_sub]
    have hadd : act P (act H T + N) = act P (act H T) + act P N := by
      funext i
      simp [act, smul_add, Finset.sum_add_distrib]
    rw [hadd]
    abel
  have ht : (1 + P * H)ᵀ = 1 + H * P := by
    rw [transpose_add, transpose_one, transpose_mul,
      ← conjTranspose_eq_transpose_of_trivial, hh.isHermitian.eq,
      ← conjTranspose_eq_transpose_of_trivial, hp.isHermitian.eq]
  have he := gram_increment hm hproj
  rw [estimate_residual, gram_act, ht, hpre, gram_noise P T N hTN, hT, hNoise] at he
  rw [mul_sub, sub_mul, reference_covariance n hp hh, ← he]
  abel

end Covariance

/-- The two observation sigma algebras need not be nested. We first project onto
their join. The sufficiency assumption identifies this projection of T with
the new posterior mean. The fresh noise has zero conditional mean given m. -/
theorem estimate_martingale (hm : m ≤ m₀) (hm' : m' ≤ m₀)
    (P H H' : Matrix I I ℝ) (T R R' N : I → U)
    (hR : ∀ i, AEStronglyMeasurable[m] (R i) μ)
    (hN : posterior hm N = 0)
    (hc : R' = R + act (H' - H) T + N)
    (hs : posterior (sup_le hm hm') T = posterior hm' T) :
    posterior hm (estimate P H' (posterior hm' T) R') =
      estimate P H (posterior hm T) R := by
  have hpost : posterior hm (posterior hm' T) = posterior hm T := by
    rw [← hs]
    exact tower hm (sup_le hm hm') le_sup_left T
  have hobs : posterior hm R = R := funext fun i => project_measurable hm (hR i)
  have hstep : posterior hm R' = R + (act H' (posterior hm T) - act H (posterior hm T)) := by
    rw [hc, posterior_add, posterior_add, hobs, hN, add_zero, posterior_act, act_sub]
  rw [estimate, estimate, posterior_add, posterior_act, posterior_sub, posterior_act,
    hpost, hstep]
  congr 2
  abel

/-- The increment identity and Loewner monotonicity for the gradients G and G'.
Their representations hg and hg' follow from the differential formula by
applying covariance_estimate at each channel. -/
theorem gradient_increment (hm : m ≤ m₀) (hm' : m' ≤ m₀)
    (P H H' G G' : Matrix I I ℝ) (T R R' N : I → U)
    (hR : ∀ i, AEStronglyMeasurable[m] (R i) μ)
    (hN : posterior hm N = 0)
    (hc : R' = R + act (H' - H) T + N)
    (hs : posterior (sup_le hm hm') T = posterior hm' T)
    (hg : (2 : ℝ) • G = Matrix.gram ℝ (estimate P H (posterior hm T) R))
    (hg' : (2 : ℝ) • G' = Matrix.gram ℝ (estimate P H' (posterior hm' T) R')) :
    (2 : ℝ) • (G' - G) =
      Matrix.gram ℝ (estimate P H' (posterior hm' T) R' - estimate P H (posterior hm T) R) ∧
    G ≤ G' := by
  have h := gram_increment hm (estimate_martingale hm hm' P H H' T R R' N hR hN hc hs)
  rw [← hg', ← hg, ← smul_sub] at h
  refine ⟨h, Matrix.le_iff.mpr ?_⟩
  have hp : ((2 : ℝ) • (G' - G)).PosSemidef := h.symm ▸ Matrix.posSemidef_gram ℝ _
  have hhalf := hp.smul (show 0 ≤ (2 : ℝ)⁻¹ from inv_nonneg.mpr zero_le_two)
  rwa [inv_smul_smul₀ two_ne_zero] at hhalf

end TIN.Martingale
