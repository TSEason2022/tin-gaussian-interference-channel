import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conditional score contraction in the weighted comparison proof

We use real Hilbert spaces for the L² argument in Appendix A. In the
application K consists of functions of (N,X) centered given X, and S
consists of functions of (Yₛ,X) centered given X. Orthogonal projections
represent conditional expectations on this centered part. The space D
for each gradient coordinate allows noncentered functions of (N,X).

The analytic inputs are explicit. They include Gaussian integration by
parts on a dense test class, the isometry and orthogonality identities
for multiplication by independent Gaussian coordinates, and the
conditional Poincaré inequality. The results below derive the gradient
bound, the two projection bounds and the prediction inequality.
-/

namespace TIN.Contraction

open scoped RealInnerProductSpace
open Finset Submodule

variable {H D ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    {K S : Submodule ℝ H}
    {s v : ℝ}

theorem total_variance (K : Submodule ℝ H) [K.HasOrthogonalProjection] (F : H) :
    ‖F‖ ^ 2 = ‖K.starProjection F‖ ^ 2 + ‖F - K.starProjection F‖ ^ 2 := by
  simpa using K.norm_sq_eq_add_norm_sq_starProjection F

section Gradient

variable [Fintype ι]

/-- In L², Uᵢ maps h(N,X) to Z'ᵢ h(N,X). The first condition is orthogonality
to functions of (N,X). The second expresses orthogonality of distinct
coordinates even after multiplication by such test functions. -/
structure Coordinates (K : Submodule ℝ H) (U : ι → D →ₗᵢ[ℝ] H) : Prop where
  centered : ∀ i h, U i h ∈ Kᗮ
  orthogonal : ∀ i j, i ≠ j → ∀ h k, ⟪U i h, U j k⟫ = 0

variable {U : ι → D →ₗᵢ[ℝ] H}

/-- Squared norm of a sum of orthogonal coordinate components. -/
theorem Coordinates.energy (hU : Coordinates K U) (d : ι → D) :
    ‖∑ i, U i (d i)‖ ^ 2 = ∑ i, ‖d i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_sum, sum_eq_single i]
  · rw [real_inner_self_eq_norm_sq, LinearIsometry.norm_map]
  · exact fun j _ hji => hU.orthogonal i j hji.symm _ _
  · exact fun hi => (hi (mem_univ i)).elim

variable [K.HasOrthogonalProjection]

/-- Bessel estimate from the integration by parts identities. The proof
subtracts the first Gaussian coordinate components from the residual and
uses nonnegativity of the remaining squared norm. -/
theorem gradient_bound (hU : Coordinates K U) (hs : 0 ≤ s) (F : H) (d : ι → D)
    (ibp : ∀ i h, ⟪F, U i h⟫ = Real.sqrt s * ⟪d i, h⟫) :
    s * ∑ i, ‖d i‖ ^ 2 ≤ ‖F - K.starProjection F‖ ^ 2 := by
  let V := ∑ i, U i (d i)
  have hV : ‖V‖ ^ 2 = ∑ i, ‖d i‖ ^ 2 := hU.energy d
  have cross : ⟪F - K.starProjection F, V⟫ = Real.sqrt s * ∑ i, ‖d i‖ ^ 2 := by
    dsimp only [V]
    rw [inner_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have hz := (mem_orthogonal K _).mp (hU.centered i (d i)) _ (K.starProjection_apply_mem F)
    rw [inner_sub_left, hz, sub_zero, ibp, real_inner_self_eq_norm_sq]
  have h := sq_nonneg ‖F - K.starProjection F - Real.sqrt s • V‖
  rw [norm_sub_sq_real, real_inner_smul_right, cross, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg s), mul_pow, Real.sq_sqrt hs, hV,
    ← mul_assoc (Real.sqrt s), ← sq, Real.sq_sqrt hs] at h
  linarith only [h]

/-- Smooth test data. The inclusion in the closure is the density input.
Only the smooth tests require a gradient, not their L² limits. -/
structure SmoothTests (K S : Submodule ℝ H) [K.HasOrthogonalProjection]
    (U : ι → D →ₗᵢ[ℝ] H) (v s : ℝ) where
  coordinates : Coordinates K U
  tests : Set H
  dense : (S : Set H) ⊆ closure tests
  grad : H → ι → D
  ibp : ∀ F ∈ tests, ∀ i h, ⟪F, U i h⟫ = Real.sqrt s * ⟪grad F i, h⟫
  poincare : ∀ F ∈ tests, ‖K.starProjection F‖ ^ 2 ≤ v * ∑ i, ‖grad F i‖ ^ 2

/-- First direction of the contraction, from noisy to original observables.
The closed inequality extends from the smooth test class by density. -/
theorem SmoothTests.forward (h : SmoothTests K S U v s) (hv : 0 ≤ v) (hs : 0 < s)
    {F : H} (hF : F ∈ S) :
    ‖K.starProjection F‖ ^ 2 ≤ v / (v + s) * ‖F‖ ^ 2 := by
  have htest : h.tests ⊆ {y | ‖K.starProjection y‖ ^ 2 ≤ v / (v + s) * ‖y‖ ^ 2} := by
    intro y hy
    change ‖K.starProjection y‖ ^ 2 ≤ v / (v + s) * ‖y‖ ^ 2
    have hb := gradient_bound h.coordinates hs.le y (h.grad y) (h.ibp y hy)
    rw [div_mul_eq_mul_div, le_div_iff₀ (add_pos_of_nonneg_of_pos hv hs)]
    linarith only [mul_le_mul_of_nonneg_left (h.poincare y hy) hs.le,
      mul_le_mul_of_nonneg_left hb hv, congrArg (fun t => v * t) (total_variance K y)]
  exact closure_minimal htest (isClosed_le (K.starProjection.continuous.norm.pow 2)
    (continuous_const.mul (continuous_norm.pow 2))) (h.dense hF)

end Gradient

variable [K.HasOrthogonalProjection] [S.HasOrthogonalProjection]

/-- Duality for the two projections. With F = Pₛ u the identity
⟪u,Pₖ F⟫ = ‖F‖² and Cauchy–Schwarz transfer the bound in the reverse
direction. No strict positivity assumption on the score norm is needed. -/
theorem reverse_projection {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ F ∈ S, ‖K.starProjection F‖ ^ 2 ≤ c * ‖F‖ ^ 2)
    {u : H} (hu : u ∈ K) :
    ‖S.starProjection u‖ ^ 2 ≤ c * ‖u‖ ^ 2 := by
  have hF := S.starProjection_apply_mem u
  have hinner : ⟪u, K.starProjection (S.starProjection u)⟫ = ‖S.starProjection u‖ ^ 2 := by
    rw [← K.inner_starProjection_left_eq_right, starProjection_eq_self_iff.mpr hu]
    have horth := starProjection_inner_eq_zero u _ hF
    rw [inner_sub_left, real_inner_self_eq_norm_sq, sub_eq_zero] at horth
    exact horth
  have hcs := real_inner_mul_inner_self_le u (K.starProjection (S.starProjection u))
  rw [hinner, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hcs
  rcases (sq_nonneg ‖S.starProjection u‖).eq_or_lt with hz | hp
  · exact hz.ge.trans (mul_nonneg hc (sq_nonneg ‖u‖))
  · apply le_of_mul_le_mul_right _ hp
    exact hcs.trans (by
      have hle := mul_le_mul_of_nonneg_left (h _ hF) (sq_nonneg ‖u‖)
      rwa [← mul_assoc, mul_comm (‖u‖ ^ 2) c] at hle)

/-- Contraction of the centered score, coordinate by coordinate. -/
theorem SmoothTests.score [Fintype ι] {U : ι → D →ₗᵢ[ℝ] H}
    (h : SmoothTests K S U v s) (hv : 0 ≤ v) (hs : 0 < s)
    {u : H} (hu : u ∈ K) :
    ‖S.starProjection u‖ ^ 2 ≤ v / (v + s) * ‖u‖ ^ 2 :=
  reverse_projection (div_nonneg hv (add_nonneg hv hs.le))
    (fun _ hF => h.forward hv hs hF) hu

section Prediction

variable {B Q : Submodule ℝ H} [Q.HasOrthogonalProjection]

omit [K.HasOrthogonalProjection] in
/-- B contains observables of X. These are orthogonal to both centered
subspaces. Every Q-observable of Yₛ is also observable given (Yₛ,X),
i.e. Q ≤ B ⊔ S. Projecting the centered score onto S first therefore
leaves its prediction from Q unchanged. -/
theorem tower (hBK : B ≤ Kᗮ) (hBS : B ≤ Sᗮ) (hQ : Q ≤ B ⊔ S)
    {u : H} (hu : u ∈ K) :
    Q.starProjection u = Q.starProjection (S.starProjection u) := by
  rw [← sub_eq_zero, ← map_sub, Q.starProjection_apply_eq_zero_iff, mem_orthogonal]
  intro x hx
  obtain ⟨b, hb, z, hz, rfl⟩ := mem_sup.mp (hQ hx)
  rw [inner_add_left, inner_sub_right,
    (mem_orthogonal' K b).mp (hBK hb) u hu,
    (mem_orthogonal' S b).mp (hBS hb) _ (S.starProjection_apply_mem u),
    (mem_orthogonal S _).mp (sub_starProjection_mem_orthogonal u) z hz]
  simp

/-- Orthogonal splitting of the output score from the stationary relation. -/
theorem split_norm {b u : H} (k : ℝ) (h : ⟪b, u⟫ = 0) :
    ‖b - k • u‖ ^ 2 = ‖b‖ ^ 2 + k ^ 2 * ‖u‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, h, mul_zero, mul_zero, sub_zero,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

omit [K.HasOrthogonalProjection] in
/-- Revealing X can only improve prediction. Orthogonality removes the
mixed term between b(X) and the revealed centered estimate. -/
theorem reveal (hBK : B ≤ Kᗮ) (hBS : B ≤ Sᗮ) (hQ : Q ≤ B ⊔ S)
    {b u : H} (hb : b ∈ B) (hu : u ∈ K) (k : ℝ) :
    ‖Q.starProjection (b - k • u)‖ ^ 2 ≤ ‖b‖ ^ 2 + k ^ 2 * ‖S.starProjection u‖ ^ 2 := by
  have he : Q.starProjection (b - k • u) =
      Q.starProjection (b - k • S.starProjection u) := by
    rw [map_sub, map_sub, map_smul, map_smul, tower hBK hBS hQ hu]
  rw [he]
  calc
    _ ≤ ‖b - k • S.starProjection u‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (Q.norm_starProjection_apply_le _) _
    _ = ‖b‖ ^ 2 + k ^ 2 * ‖S.starProjection u‖ ^ 2 :=
      split_norm k ((mem_orthogonal' S b).mp (hBS hb) _ (S.starProjection_apply_mem u))

variable [Fintype ι] {U : ι → D →ₗᵢ[ℝ] H}

/-- Output prediction using only the conditional Poincaré bound. -/
theorem SmoothTests.prediction (h : SmoothTests K S U v s) (hv : 0 ≤ v) (hs : 0 < s)
    (hBK : B ≤ Kᗮ) (hBS : B ≤ Sᗮ) (hQ : Q ≤ B ⊔ S)
    {b u : H} (hb : b ∈ B) (hu : u ∈ K) (k : ℝ) :
    ‖Q.starProjection (b - k • u)‖ ^ 2 ≤ ‖b‖ ^ 2 + k ^ 2 * (v / (v + s)) * ‖u‖ ^ 2 := by
  rw [mul_assoc (k ^ 2)]
  exact (reveal hBK hBS hQ hb hu k).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h.score hv hs hu) (sq_nonneg k)))

/-- Summing the coordinates, with arbitrary nonnegative weights. The
auxiliary P,W are scalar feasibility witnesses for the heat-flow estimates.
They need not identify the gradient of a nonsmooth limit. -/
theorem SmoothTests.score_data {J : Type*} [Fintype J]
    (h : SmoothTests K S U v s) (hv : 0 ≤ v) (hs : 0 < s)
    (hBK : B ≤ Kᗮ) (hBS : B ≤ Sᗮ) (hQ : Q ≤ B ⊔ S)
    {b u : J → H} (hb : ∀ j, b j ∈ B) (hu : ∀ j, u j ∈ K)
    (k : ℝ) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) :
    let F := ∑ j, w j * ‖Q.starProjection (b j - k • u j)‖ ^ 2
    let G := ∑ j, w j * ‖u j‖ ^ 2
    let N := ∑ j, w j * ‖S.starProjection (u j)‖ ^ 2
    F ≤ (∑ j, w j * ‖b j‖ ^ 2) + k ^ 2 * N ∧
      ∃ P W : ℝ, s * P ≤ N - W ∧ W ≤ v * P ∧ N ^ 2 ≤ G * W := by
  intro F G N
  constructor
  · dsimp only [F, N]
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [mul_left_comm (k ^ 2), ← mul_add]
    exact mul_le_mul_of_nonneg_left (reveal hBK hBS hQ (hb j) (hu j) k) (hw j)
  · have hn : 0 ≤ N := sum_nonneg fun j _ => mul_nonneg (hw j) (sq_nonneg _)
    have hn' : N ≤ v / (v + s) * G := by
      dsimp only [N, G]
      rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [mul_left_comm (v / (v + s))]
      exact mul_le_mul_of_nonneg_left (h.score hv hs (hu j)) (hw j)
    refine ⟨N / (v + s), v * (N / (v + s)), ?_, le_rfl, ?_⟩
    · have he := mul_div_cancel₀ N (add_pos_of_nonneg_of_pos hv hs).ne'
      rw [add_mul] at he
      linarith only [he]
    · calc
        N ^ 2 = N * N := sq _
        _ ≤ (v / (v + s) * G) * N := mul_le_mul_of_nonneg_right hn' hn
        _ = G * (v * (N / (v + s))) := by ring

end Prediction

section ConditionalExpectation

open MeasureTheory

variable {Ω : Type*} {mX mY m : MeasurableSpace Ω} {μ : @Measure Ω m}

/-- Real L² specialization. The larger sigma-algebra mX describes (Yₛ,X),
the smaller mY describes Yₛ. The split of the large observation space
is into functions of X and conditionally centered observables. -/
theorem condExp_bounds [Fintype ι]
    {A R B : Submodule ℝ (Ω →₂[μ] ℝ)} [A.HasOrthogonalProjection] [R.HasOrthogonalProjection]
    {U : ι → D →ₗᵢ[ℝ] (Ω →₂[μ] ℝ)}
    (h : SmoothTests A R U v s) (hv : 0 ≤ v) (hs : 0 < s)
    (hBA : B ≤ Aᗮ) (hBR : B ≤ Rᗮ) (hY : mY ≤ mX) (hX : mX ≤ m)
    (hsplit : lpMeas ℝ ℝ mX 2 μ = B ⊔ R)
    {b u : Ω →₂[μ] ℝ} (hb : b ∈ B) (hu : u ∈ A) (k : ℝ) :
    ‖condExpL2 ℝ ℝ hX u‖ ^ 2 ≤ v / (v + s) * ‖u‖ ^ 2 ∧
    ‖condExpL2 ℝ ℝ (hY.trans hX) (b - k • u)‖ ^ 2 ≤
      ‖b‖ ^ 2 + k ^ 2 * (v / (v + s)) * ‖u‖ ^ 2 := by
  let : Fact (mX ≤ m) := ⟨hX⟩
  let : Fact (mY ≤ m) := ⟨hY.trans hX⟩
  have hsmall : lpMeas ℝ ℝ mY 2 μ ≤ B ⊔ R := by
    rw [← hsplit]
    intro z hz
    exact mem_lpMeas_iff_aestronglyMeasurable.mpr
      ((mem_lpMeas_iff_aestronglyMeasurable.mp hz).mono hY)
  constructor
  · have he : (lpMeas ℝ ℝ mX 2 μ).starProjection u = R.starProjection u := by
      rw [tower hBA hBR hsplit.le hu, starProjection_eq_self_iff]
      rw [hsplit]
      exact (show R ≤ B ⊔ R from le_sup_right) (R.starProjection_apply_mem u)
    change ‖(lpMeas ℝ ℝ mX 2 μ).starProjection u‖ ^ 2 ≤ _
    rw [he]
    exact h.score hv hs hu
  · change ‖(lpMeas ℝ ℝ mY 2 μ).starProjection (b - k • u)‖ ^ 2 ≤ _
    exact h.prediction hv hs hBA hBR hsmall hb hu k

end ConditionalExpectation

end TIN.Contraction
