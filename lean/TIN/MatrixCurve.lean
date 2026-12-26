import TIN.MatrixContinuity
import TIN.MatrixMI
import TIN.PathIntegral
import TIN.Observation
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace TIN.MatrixCurve

open Matrix Gram Filter Topology
open scoped MatrixOrder Matrix.Norms.Operator

noncomputable section

/-- The real two-dimensional matrix square root on the positive definite cone. -/
def root (H : Mat2) : Mat2 :=
  (Real.sqrt (H.trace + 2 * Real.sqrt H.det))⁻¹ •
    (H + Real.sqrt H.det • (1 : Mat2))

private theorem quadratic (H : Mat2) (r : ℝ) (hr : r ^ 2 = H.det) :
    (H + r • (1 : Mat2)) * (H + r • (1 : Mat2)) = (H.trace + 2 * r) • H := by
  rw [Matrix.det_fin_two] at hr
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two] <;>
    linarith only [hr]

theorem sqrt_eq_root {H : Mat2} (hH : H.PosDef) : CFC.sqrt H = root H := by
  have hn : 0 ≤ root H :=
    ((hH.add_posSemidef (PosSemidef.one.smul (Real.sqrt_nonneg H.det))).posSemidef.smul
      (inv_nonneg.mpr (Real.sqrt_nonneg _))).nonneg
  have hd : 0 < H.trace + 2 * Real.sqrt H.det :=
    add_pos_of_pos_of_nonneg hH.trace_pos (by positivity)
  apply (CFC.sqrt_eq_iff _ _ hH.posSemidef.nonneg hn).mpr
  rw [root, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, inv_pow,
    Real.sq_sqrt hd.le, quadratic _ _ (Real.sq_sqrt hH.det_pos.le), inv_smul_smul₀ hd.ne']

/-- The explicit square root is needed only locally, on the interior. -/
theorem sqrt_differentiable {H : ℝ → Mat2} {t : ℝ} (hH : DifferentiableAt ℝ H t)
    (hp : ∀ᶠ u in 𝓝 t, (H u).PosDef) :
    DifferentiableAt ℝ (fun u => CFC.sqrt (H u)) t := by
  have he (i j : Fin 2) : DifferentiableAt ℝ (fun u => H u i j) t :=
    (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.differentiableAt.comp t hH
  have hd : DifferentiableAt ℝ (fun u => (H u).det) t := by
    simp only [Matrix.det_fin_two]
    exact ((he 0 0).mul (he 1 1)).sub ((he 0 1).mul (he 1 0))
  have ht : DifferentiableAt ℝ (fun u => (H u).trace) t := by
    simp only [Matrix.trace_fin_two]
    exact (he 0 0).add (he 1 1)
  have h := hp.self_of_nhds
  have hr := hd.sqrt h.det_pos.ne'
  have hpos : 0 < (H t).trace + 2 * Real.sqrt (H t).det :=
    add_pos_of_pos_of_nonneg h.trace_pos (by positivity)
  have hroot : DifferentiableAt ℝ (fun u => root (H u)) t :=
    (((ht.add (hr.const_mul 2)).sqrt hpos.ne').inv (Real.sqrt_pos.2 hpos).ne').smul
      (hH.add (hr.smul (differentiableAt_const _)))
  exact hroot.congr_of_eventuallyEq (hp.mono fun _ hpd => sqrt_eq_root hpd)

theorem gram_posDef {P M : Mat2} (hp : P.PosDef) (hm : M.PosDef)
    (hu : (P⁻¹ - M).PosDef) : (gram P M).PosDef := by
  have hh := Matrix.nonneg_iff_posSemidef.mp (gram_nonneg hp hm.posSemidef.nonneg hu)
  exact hh.posDef_iff_isUnit.mpr
    ((Matrix.isUnit_nonsing_inv_iff.mpr (resolvent_unit hp hu)).mul hm.isUnit)

private theorem transpose_deriv {J : Type*} [Fintype J] {A : ℝ → Matrix J J ℝ}
    {B : Matrix J J ℝ} {t : ℝ} (ha : HasDerivAt A B t) :
    HasDerivAt (fun u => (A u)ᵀ) Bᵀ t :=
  (Matrix.transposeLinearEquiv J J ℝ ℝ).toLinearMap.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t ha

theorem root_gram {J : Type*} [Fintype J] [DecidableEq J] {H : Mat2} (hh : 0 ≤ H) :
    (Observation.block J (CFC.sqrt H))ᵀ * Observation.block J (CFC.sqrt H) =
      Observation.block J H := by
  rw [← Observation.block_gram, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian.eq,
    CFC.sqrt_mul_sqrt_self H hh]

variable {ι : Type*} [Fintype ι] {p : ι → ℝ} {n : ℕ}

/-- The unnormalized block trace of the input error covariance. -/
def error (p : ι → ℝ) (x : ι → Fin 2 × Fin n → ℝ) (H : Mat2) : Mat2 :=
  Observation.blockTrace (MatrixMI.errorMatrix p (Observation.block (Fin n) (CFC.sqrt H)) x)

/-- Twice the matrix gradient. The factor n in the Gaussian term uses the
same unnormalized block trace as the finite-input error term. -/
def twice (P : Mat2) (p : ι → ℝ) (x : ι → Fin 2 × Fin n → ℝ) (M : Mat2) : Mat2 :=
  let H := gram P M
  (1 + P * H) * ((n : ℝ) • (P⁻¹ + H)⁻¹ - error p x H) * (1 + H * P)

/-- The upper triangle of the symmetric gradient in the edge coordinates. -/
def gradient (P : Mat2) (p : ι → ℝ) (x : ι → Fin 2 × Fin n → ℝ) (a b c : ℝ) :
    PathIntegral.Gradient :=
  let D := twice P p x !![a,b;b,c]
  ⟨D 0 0 / 2, D 0 1 / 2, D 1 1 / 2⟩

theorem error_hermitian (p : ι → ℝ) (x : ι → Fin 2 × Fin n → ℝ) (H : Mat2) :
    (error p x H).IsHermitian := by
  have h := MatrixMI.errorMatrix_symm p (Observation.block (Fin n) (CFC.sqrt H)) x
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [error, Observation.blockTrace, Matrix.of_apply, star_sum]
  exact Finset.sum_congr rfl fun k _ => h.apply (i,k) (j,k)

variable {P M : Mat2}

theorem twice_hermitian (hP : P.PosDef) (hm : 0 ≤ M) (hu : (P⁻¹ - M).PosDef)
    (p : ι → ℝ) (x : ι → Fin 2 × Fin n → ℝ) : (twice P p x M).IsHermitian := by
  have hh := (Matrix.nonneg_iff_posSemidef.mp (gram_nonneg hP hm hu)).isHermitian
  have hd : ((n : ℝ) • (P⁻¹ + gram P M)⁻¹ - error p x (gram P M)).IsHermitian :=
    (((hP.inv.isHermitian.add hh).inv).smul (by exact star_trivial _)).sub (error_hermitian _ _ _)
  have he : (1 + P * gram P M)ᴴ = 1 + gram P M * P := by
    rw [conjTranspose_add, conjTranspose_one, conjTranspose_mul, hh.eq, hP.isHermitian.eq]
  unfold twice
  dsimp only
  rw [← he]
  exact Matrix.isHermitian_mul_mul_conjTranspose (1 + P * gram P M) hd

variable [Nonempty ι]

/-- Derivative along an arbitrary positive definite two-by-two Gram path.
Differentiating the Gram identity avoids differentiating eigenvectors. -/
theorem info_path (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    (x : ι → Fin 2 × Fin n → ℝ) {H : ℝ → Mat2} {t : ℝ} (hH : DifferentiableAt ℝ H t)
    (hh : ∀ᶠ u in 𝓝 t, (H u).PosDef) :
    HasDerivAt (fun u => MatrixMI.matrixInfo p x (Observation.block (Fin n) (CFC.sqrt (H u))))
      (pairing (error p x (H t)) (deriv H t) / 2) t := by
  have ha := Observation.block_deriv (Fin n) (sqrt_differentiable hH hh).hasDerivAt
  have hd := (transpose_deriv ha).mul ha
  have he := hd.unique ((Observation.block_deriv (Fin n) hH.hasDerivAt).congr_of_eventuallyEq
    (hh.mono fun _ h => root_gram h.posSemidef.nonneg))
  apply (MatrixMI.gram_path hp h1 x ha).congr_deriv
  rw [he, Observation.block_pairing]
  rfl

/-- The log determinant term and the finite-input information term in the
same parameterization, for a general symmetric matrix curve. -/
theorem deficit_path (hP : P.PosDef) (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    (x : ι → Fin 2 × Fin n → ℝ) {T : ℝ → Mat2} {t : ℝ} {X : Mat2}
    (ht : HasDerivAt T X t) (hs : ∀ᶠ u in 𝓝 t, (T u).IsHermitian)
    (hm : (T t).PosDef) (hu : (P⁻¹ - T t).PosDef) :
    HasDerivAt (fun u => deficit n P
      (fun H => MatrixMI.matrixInfo p x (Observation.block (Fin n) (CFC.sqrt H))) (T u))
      (pairing (twice P p x (T t)) X / 2) t := by
  have hT := MatrixContinuity.eventually_posDef ht.continuousAt hs hm
  have hU : ∀ᶠ u in 𝓝 t, (P⁻¹ - T u).PosDef :=
    MatrixContinuity.eventually_posDef (continuousAt_const.sub ht.continuousAt)
      (hs.mono fun _ h => hP.inv.isHermitian.sub h) hu
  have hh : ∀ᶠ u in 𝓝 t, (gram P (T u)).PosDef := by
    filter_upwards [hT, hU] with u ht' hu' using gram_posDef hP ht' hu'
  have hi := info_path hp h1 x ((gram_deriv hP hu).comp_hasDerivAt t ht).differentiableAt hh
  exact Gram.deficit_path (I := fun H =>
    MatrixMI.matrixInfo p x (Observation.block (Fin n) (CFC.sqrt H)))
    (S := error p x (gram P (T t))) n hP ht hm.posSemidef.nonneg hu hi

private theorem symm_deriv {a b c : ℝ → ℝ} {u da db dc : ℝ}
    (ha : HasDerivAt a da u) (hb : HasDerivAt b db u) (hc : HasDerivAt c dc u) :
    HasDerivAt (fun t => (show Mat2 from !![a t,b t;b t,c t])) !![da,db;db,dc] u := by
  have he (a b c : ℝ) :
      a • (show Mat2 from !![1,0;0,0]) + b • (show Mat2 from !![0,1;1,0]) +
      c • (show Mat2 from !![0,0;0,1]) = !![a,b;b,c] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  simpa only [Pi.add_def, he] using!
    ((ha.smul_const (show Mat2 from !![1,0;0,0])).add
      (hb.smul_const (show Mat2 from !![0,1;1,0]))).add
      (hc.smul_const (show Mat2 from !![0,0;0,1]))

private theorem pairing_eq {D : Mat2} (h : D.IsHermitian) (a b c : ℝ) :
    pairing D !![a,b;b,c] / 2 =
      a * (D 0 0 / 2) + 2 * b * (D 0 1 / 2) + c * (D 1 1 / 2) := by
  have he : D 1 0 = D 0 1 := by simpa using h.apply 0 1
  simp [pairing, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, he]
  ring

/-- The chain rule in `PathIntegral.Calculus`. The finite support consists of
the two real signal blocks, allowing arbitrary signed scalings. Independence is
not required for this differential identity. -/
theorem chain {L R : ℝ} (hP : P.PosDef) (hdiag : P⁻¹ = !![L,0;0,R])
    (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (x : ι → Fin 2 × Fin n → ℝ)
    {a b c : ℝ → ℝ} {u da db dc : ℝ} (hi : PathIntegral.interior L R (a u) (b u) (c u))
    (ha : HasDerivAt a da u) (hb : HasDerivAt b db u) (hc : HasDerivAt c dc u) :
    let g := gradient P p x (a u) (b u) (c u)
    HasDerivAt (fun t => MatrixContinuity.joint P p x (a t) (b t) (c t))
      (da * g.a + 2 * db * g.b + dc * g.c) u := by
  have hm := MatrixContinuity.matrix_pd hi.1
  have hu := MatrixContinuity.upper_gap hdiag hi.2
  have hs : ∀ᶠ t in 𝓝 u, (show Mat2 from !![a t,b t;b t,c t]).IsHermitian := by
    apply Eventually.of_forall
    intro t
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  apply (deficit_path hP hp h1 x (symm_deriv ha hb hc) hs hm hu).congr_deriv
  exact pairing_eq (twice_hermitian hP hm.posSemidef.nonneg hu p x) da db dc

end
end TIN.MatrixCurve
