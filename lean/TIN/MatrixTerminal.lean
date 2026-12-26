import TIN.MatrixProductLaw
import TIN.RankOne

/-!
# Rank-one terminal observations of matrix paths

For a finite prior the geometry of the channel means determines mutual
information. We compare the laws of all Gaussian inner products against
the means. This identifies the informative block without choosing an
orthogonal completion, also for a degenerate constellation. A common
Gaussian attenuation kernel then bounds the terminal entropy deficit by
the output divergence.
-/

namespace TIN.MatrixTerminal

open MeasureTheory ProbabilityTheory InformationTheory Matrix
open MatrixMI EntropyKL KernelDPI Gram
open scoped RealInnerProductSpace MatrixOrder ENNReal

noncomputable section

variable {ι : Type*} [Fintype ι] {p : ι → ℝ}

section Geometry

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def scores (a : ι → E) (z : E) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ ⟪z, a i⟫)

private theorem scores_inner (a : ι → E) (z : E) (t : EuclideanSpace ℝ ι) :
    ⟪scores a z, t⟫ = ⟪z, ∑ i, t i • a i⟫ := by
  simp [scores, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    inner_sum, real_inner_smul_right]

private theorem sum_norm_sq {a : ι → E} {b : ι → F}
    (h : ∀ i j, ⟪a i, a j⟫ = ⟪b i, b j⟫) (t : EuclideanSpace ℝ ι) :
    ‖∑ i, t i • a i‖ ^ 2 = ‖∑ i, t i • b i‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, h]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

omit [Fintype ι] [FiniteDimensional ℝ E] in
@[fun_prop]
theorem scores_measurable (a : ι → E) : Measurable (scores a) := by
  unfold scores
  fun_prop

private theorem scores_char (a : ι → E) (t : EuclideanSpace ℝ ι) :
    charFun ((stdGaussian E).map (scores a)) t =
      charFun (stdGaussian E) (∑ i, t i • a i) := by
  rw [charFun_apply, charFun_apply, integral_map (scores_measurable a).aemeasurable
    (by fun_prop)]
  simp_rw [scores_inner]

/-- Equality of the Gram matrices gives equality of all projected
Gaussian scores even when the two ambient dimensions differ. -/
theorem scores_eq {a : ι → E} {b : ι → F}
    (h : ∀ i j, ⟪a i, a j⟫ = ⟪b i, b j⟫) :
    (stdGaussian E).map (scores a) = (stdGaussian F).map (scores b) := by
  apply Measure.ext_of_charFun
  funext t
  rw [scores_char, scores_char, charFun_stdGaussian, charFun_stdGaussian,
    ← Complex.ofReal_pow, ← Complex.ofReal_pow, sum_norm_sq h t]

private def scoreInfo (p : ι → ℝ) (D : ι → ι → ℝ) (i : ι) (s : EuclideanSpace ℝ ι) : ℝ :=
  -Real.log (∑ j, p j * Real.exp (-(D i j) / 2 - (s i - s j)))

variable [Nonempty ι]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem info_scores (hp : ∀ i, 0 < p i) (a : ι → E) (i : ι) (z : E) :
    infoDensity p a i z = scoreInfo p (fun i j ↦ ‖a i - a j‖ ^ 2) i (scores a z) := by
  let U (j : ι) := p j * Real.exp (-‖a i - a j‖ ^ 2 / 2 - (⟪z, a i⟫ - ⟪z, a j⟫))
  have hu : 0 < ∑ j, U j :=
    Finset.sum_pos (fun j _ ↦ mul_pos (hp j) (Real.exp_pos _)) Finset.univ_nonempty
  have hm : mix p a (z + a i) = Real.exp (-‖z‖ ^ 2 / 2) * ∑ j, U j := by
    rw [mix, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    unfold U likelihood
    rw [mul_left_comm, ← Real.exp_add, add_sub_assoc, norm_add_sq_real, inner_sub_right]
    ring_nf
  rw [infoDensity, hm, Real.log_mul (Real.exp_pos _).ne' hu.ne', Real.log_exp]
  change _ = -Real.log (∑ j, U j)
  ring

private theorem info_integral (hp : ∀ i, 0 < p i) (a : ι → E) (i : ι) :
    (∫ z, infoDensity p a i z ∂stdGaussian E) =
      ∫ s, scoreInfo p (fun i j ↦ ‖a i - a j‖ ^ 2) i s ∂(stdGaussian E).map (scores a) := by
  rw [integral_map (scores_measurable a).aemeasurable (by
    apply Measurable.aestronglyMeasurable
    unfold scoreInfo
    fun_prop)]
  simp_rw [info_scores hp]

/-- Mutual information is invariant under an arbitrary isometric
embedding of the means. Pure-noise coordinates have disappeared. -/
theorem information_eq_of_inner (hp : ∀ i, 0 < p i) {a : ι → E} {b : ι → F}
    (h : ∀ i j, ⟪a i, a j⟫ = ⟪b i, b j⟫) :
    information p a = information p b := by
  have hd (i j : ι) : ‖a i - a j‖ ^ 2 = ‖b i - b j‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, h]
  simp_rw [information, info_integral hp, hd, scores_eq h]

end Geometry

variable {n : ℕ}
local notation "Vec" => EuclideanSpace ℝ (Fin n)

/-- Signal in the single informative block of a rank-one observation. -/
def row (u v : ℝ) (x : ι → Fin 2 × Fin n → ℝ) (i : ι) : Vec :=
  WithLp.toLp 2 fun k ↦ u * x i (0, k) + v * x i (1, k)

private theorem rank_psd (u v : ℝ) :
    0 ≤ (show Mat2 from !![u^2,u*v;u*v,v^2]) := by
  have he : (show Mat2 from !![u^2,u*v;u*v,v^2]) = vecMulVec ![u,v] (star ![u,v]) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [vecMulVec, sq, mul_comm]
  rw [he]
  exact (Matrix.posSemidef_vecMulVec_self_star _).nonneg

omit [Fintype ι] in
private theorem rank_inner (u v : ℝ) (x : ι → Fin 2 × Fin n → ℝ) (i j : ι) :
    let H : Mat2 := !![u^2,u*v;u*v,v^2]
    let m := means (Observation.block (Fin n) (CFC.sqrt H)) x
    ⟪m i, m j⟫ = ⟪row u v x i, row u v x j⟫ := by
  dsimp only
  simp only [EuclideanSpace.inner_eq_star_dotProduct, means, row, star_trivial]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
    MatrixCurve.root_gram (rank_psd u v), ← Matrix.dotProduct_mulVec]
  simp [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Observation.block,
    Matrix.one_apply, Fin.sum_univ_two]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

variable [Nonempty ι]

/-- Rotation of the canonical square root leaves a single informative
block. This includes the zero Gram and arbitrary repeated input atoms. -/
theorem rank_information (hp : ∀ i, 0 < p i) (u v : ℝ)
    (x : ι → Fin 2 × Fin n → ℝ) :
    let H : Mat2 := !![u^2,u*v;u*v,v^2]
    matrixInfo p x (Observation.block (Fin n) (CFC.sqrt H)) =
      information p (row u v x) :=
  information_eq_of_inner hp (rank_inner u v x)

section Degradation

variable {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
  {R d : ℝ}

private theorem noisy_kl (hc : Centered μ R) (hR : 0 ≤ R) (d : ℝ) :
    klDiv (noisy d μ) (white Vec (1 + d^2 * R)) ≠ ∞ ∧
      (klDiv (noisy d μ) (white Vec (1 + d^2 * R))).toReal =
        entropy (stdGaussian Vec) - Deficits.h n (entropy (noisy d μ)) (1 + d^2 * R) := by
  have hd : 0 < 1 + d^2 * R := by positivity
  have : IsProbabilityMeasure (noisy d μ) := by unfold noisy; infer_instance
  have hm := (hc.noisy d).matched hd (conv_le_volume (μ.map (fun x ↦ d • x)) stdGaussian_le_volume)
  rw [entropy_stdGaussian, finrank_euclideanSpace, Fintype.card_fin]
  simpa only [finrank_euclideanSpace, Fintype.card_fin] using klDiv_matched hd hm

/-- Directly attenuate the unnormalized noisy signal by d and replenish
the noise to unit variance. The reference power changes in the same way. -/
theorem degradation (hc : Centered μ R) (hR : 0 ≤ R) (hd : d ^ 2 ≤ 1) :
    (n : ℝ) / 2 * Real.log (1 + d^2 * R) -
        (entropy (noisy d μ) - entropy (stdGaussian Vec)) ≤
      entropy (stdGaussian Vec) - Deficits.h n (entropy (μ ∗ stdGaussian Vec)) (1 + R) := by
  have h := (axis_interference_le_output μ hd hR
    (by simpa only [one_pow, one_mul] using (noisy_kl hc hR 1).1)).2
  have h1 := (noisy_kl hc hR 1).2
  simp only [one_pow, one_mul, noisy_one] at h1
  rw [noisy_one, h1, (noisy_kl hc hR d).2, Deficits.h, Deficits.h, Real.log_sqrt (by positivity)] at h
  unfold Deficits.h
  linarith only [h]

end Degradation

/-- Convert the rank-one joint deficit to a single Gaussian channel and
then apply data processing. R is the power per coordinate of the entire
noiseless receiver signal before attenuation. -/
theorem rank_bound (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    (x : ι → Fin 2 × Fin n → ℝ) (z : ι → Vec) {P : Mat2}
    {a b c u v d R : ℝ}
    (hG : gram P !![a,b;b,c] = !![u^2,u*v;u*v,v^2])
    (hD : reference P (gram P !![a,b;b,c]) = Real.log (1 + d^2 * R))
    (hs : row u v x = fun i ↦ d • z i)
    (hz : Centered (MatrixKL.law p z) R) (hR : 0 ≤ R) (hd : d ^ 2 ≤ 1) :
    MatrixContinuity.joint P p x a b c ≤
      entropy (stdGaussian Vec) -
        Deficits.h n (entropy (MatrixKL.law p z ∗ stdGaussian Vec)) (1 + R) := by
  let := MatrixKL.law_prob hp h1 z
  have hi := rank_information hp u v x
  dsimp only at hi
  rw [MatrixContinuity.joint, deficit, hD, hG, hi, hs, MatrixKL.scaled_entropy hp h1 z d]
  exact degradation hz hR hd

variable {κ : Type*} [Fintype κ] [Nonempty κ] {q : κ → ℝ}

open MatrixDiagonal (weights points weights_pos weights_sum)
open Scaling (fraction rho)

omit [Nonempty ι] [Nonempty κ] [Fintype ι] [Fintype κ] in
private theorem row_scaling (x : ι → Vec) (y : κ → Vec) {u v d g A B : ℝ}
    (hu : u * A = d) (hv : v / B = d) :
    row u v (points (fun i ↦ A • x i) (fun j ↦ (g / B) • y j)) =
      fun ij ↦ d • (x ij.1 + g • y ij.2) := by
  have he : v * (g / B) = d * g := by rw [← hv]; ring
  funext ij
  ext k
  simp [row, points, ← mul_assoc, hu, he]

/-- Terminal comparison for two independent centered full-power inputs.
The sign of g is included in the second block of each noiseless input. -/
theorem terminal (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    (hq : ∀ j, 0 < q j) (h2 : ∑ j, q j = 1) (x : ι → Vec) (y : κ → Vec)
    {P q₀ Q r a g : ℝ} (hP : 0 < P) (hr₁ : 0 < q₀) (hQ : 0 < Q) (hr : 0 < r)
    (hg : g^2 = r) (hx : Centered (MatrixKL.law p x) P) (hy : Centered (MatrixKL.law q y) Q)
    (ha : 0 < a) (hax : a ≤ 1 / (fraction (q₀*P) + rho P q₀ Q r)) :
    let c := rho P q₀ Q r * a
    MatrixContinuity.joint !![fraction (q₀*P),0;0,fraction (r*Q)] (weights p q)
      (points (fun i ↦ Real.sqrt (q₀/(1+q₀*P)) • x i)
        (fun j ↦ (g / Real.sqrt (1+r*Q)) • y j)) a (Real.sqrt (a*c)) c ≤
      entropy (stdGaussian Vec) -
        Deficits.h n (entropy (MatrixKL.law p x ∗ noisy g (MatrixKL.law q y))) (P+(1+r*Q)) := by
  let := MatrixKL.law_prob hp h1 x
  let := MatrixKL.law_prob hq h2 y
  let z : ι × κ → Vec := fun ij ↦ x ij.1 + g • y ij.2
  have hl : MatrixKL.law (weights p q) z =
      MatrixKL.law p x ∗ (MatrixKL.law q y).map (fun v ↦ g • v) := by
    rw [MatrixKL.map_law q y (measurable_const_smul g)]
    exact MatrixProductLaw.add p q x (fun j ↦ g • y j)
      (fun i ↦ (hp i).le) (fun j ↦ (hq j).le)
  have hz : Centered (MatrixKL.law (weights p q) z) ((P + (1+r*Q))-1) := by
    rw [hl, show (P + (1+r*Q))-1 = P + g^2 * Q by rw [hg]; ring]
    exact hx.conv (hy.scale g)
  have hR : 0 ≤ P + (1+r*Q) - 1 := by linarith [mul_pos hr hQ]
  obtain ⟨d, u, v, hd, hd1, hu, hv, hG, hD⟩ := RankOne.endpoint hP hr₁ hQ hr ha hax
  have hb := rank_bound (weights_pos hp hq) (weights_sum h1 h2) _ z hG hD
    (row_scaling (g := g) x y hu hv) hz hR (by nlinarith)
  rw [hl, Measure.conv_assoc, add_sub_cancel] at hb
  exact hb

end
end TIN.MatrixTerminal
