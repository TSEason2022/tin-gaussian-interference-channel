import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

/-!
# The covariance argument of Proposition 1

For real covariance matrices of any finite size, the trace stationarity
condition for the first output forces the two covariances to commute.
We also show attainment on the orthogonal orbit, the common eigenspace
decomposition and the optimal ordering of both diagonal determinants.
Differentiation along the orthogonal orbit and existence of a common
orthonormal eigenbasis are proved below. Relating the basis to the sorted
spectra and the Gaussian information formula are separate steps.
-/

open Matrix

namespace TIN.Covariance

noncomputable section

section Stationarity

variable {n : Type*} [Fintype n]

/-- A skew-symmetric matrix annihilating every skew-symmetric test matrix
under the trace pairing is zero. Use its transpose as the test matrix. -/
theorem skew_eq_zero_of_trace {B : Matrix n n ℝ} (hB : Bᵀ = -B)
    (h : ∀ K : Matrix n n ℝ, Kᵀ = -K → (B * K).trace = 0) : B = 0 := by
  apply Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  exact h Bᵀ (by rw [Matrix.transpose_transpose, hB, neg_neg])

variable [DecidableEq n]

/-- The covariance of the output with desired covariance `A`, interfering
covariance `C` and squared cross gain `q`. -/
def output (q : ℝ) (A C : Matrix n n ℝ) : Matrix n n ℝ :=
  1 + A + q • C

omit [Fintype n] in
/-- The identity noise makes the output positive definite even when one or
both input covariances are singular. -/
theorem output_posDef {A C : Matrix n n ℝ} {q : ℝ}
    (hq : 0 ≤ q) (hA : A.PosSemidef) (hC : C.PosSemidef) :
    (output q A C).PosDef :=
  (PosDef.one.add_posSemidef hA).add_posSemidef (hC.smul hq)

/-- Compactness of the orthogonal matrices in arbitrary finite dimension. -/
theorem compact_orthogonal (n : Type*) [Fintype n] [DecidableEq n] :
    IsCompact {U : Matrix n n ℝ | U * Uᵀ = 1} := by
  refine (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).matrix.of_isClosed_subset ?_ ?_
  · exact isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_transpose) continuous_const
  intro U hU
  change U * Uᵀ = 1 at hU
  apply Set.mem_matrix.mpr
  intro i j
  apply abs_le.mp
  apply (sq_le_one_iff_abs_le_one _).mp
  have hrow : ∑ k, (U i k) ^ 2 = 1 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, sq] using
      congrArg (fun B : Matrix n n ℝ => B i i) hU
  exact (Finset.single_le_sum (f := fun k => U i k ^ 2)
    (fun k _ => sq_nonneg _) (Finset.mem_univ j)).trans hrow.le

/-- The first output log determinant attains a maximum on the orthogonal
orbit of the second covariance, including for singular inputs. -/
theorem exists_max_logdet {A C : Matrix n n ℝ} {q : ℝ}
    (hq : 0 ≤ q) (hA : A.PosSemidef) (hC : C.PosSemidef) :
    ∃ U : Matrix n n ℝ, U * Uᵀ = 1 ∧ ∀ V : Matrix n n ℝ, V * Vᵀ = 1 →
      Real.log (output q A (V * C * Vᵀ)).det ≤ Real.log (output q A (U * C * Uᵀ)).det := by
  have hcont : Continuous (fun U : Matrix n n ℝ => (output q A (U * C * Uᵀ)).det) := by
    apply Continuous.matrix_det
    have horbit : Continuous (fun U : Matrix n n ℝ => U * C * Uᵀ) :=
      (continuous_id.matrix_mul continuous_const).matrix_mul continuous_id.matrix_transpose
    exact continuous_const.add (horbit.const_smul q)
  obtain ⟨U, hU, hmax⟩ := (compact_orthogonal n).exists_isMaxOn
    ⟨1, by simp⟩ hcont.continuousOn
  refine ⟨U, hU, fun V hV => Real.log_le_log ?_ (hmax hV)⟩
  have hp : (V * C * Vᵀ).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hC.mul_mul_conjTranspose_same V
  exact (output_posDef hq hA hp).det_pos

/-- Trace stationarity in the paper's commutator form implies commutation.
Only the output covariance is inverted. -/
theorem commute_of_trace_stationary {A C : Matrix n n ℝ} {q : ℝ}
    (hq : 0 ≤ q) (hA : A.PosSemidef) (hC : C.PosSemidef)
    (hstat : ∀ K : Matrix n n ℝ, Kᵀ = -K →
      ((C * (output q A C)⁻¹ - (output q A C)⁻¹ * C) * K).trace = 0) :
    A * C = C * A := by
  let D := output q A C
  have hD : D.PosDef := output_posDef hq hA hC
  have hunit : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hD.isUnit
  have hCt : Cᵀ = C := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hC.isHermitian.eq]
  have hDt : (D⁻¹)ᵀ = D⁻¹ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hD.isHermitian.inv.eq]
  have hskew : (C * D⁻¹ - D⁻¹ * C)ᵀ = -(C * D⁻¹ - D⁻¹ * C) := by
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hCt, hDt, neg_sub]
  have hcomm : C * D⁻¹ = D⁻¹ * C := sub_eq_zero.mp (skew_eq_zero_of_trace hskew hstat)
  have hDC : D * C = C * D := by
    calc
      D * C = D * (C * D⁻¹) * D := by
        rw [Matrix.mul_assoc, D.nonsing_inv_mul_cancel_right C hunit]
      _ = C * D := by rw [hcomm, D.mul_nonsing_inv_cancel_left C hunit]
  simpa only [D, output, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, add_right_cancel_iff, add_left_cancel_iff] using hDC

/-- The same inference starting with the directional trace before cyclically
permuting the factors. The positive factor `q` is cancelled here. -/
theorem commute_of_directional_trace {A C : Matrix n n ℝ} {q : ℝ}
    (hq : 0 < q) (hA : A.PosSemidef) (hC : C.PosSemidef)
    (hdir : ∀ K : Matrix n n ℝ, Kᵀ = -K →
      ((output q A C)⁻¹ * (q • (K * C - C * K))).trace = 0) :
    A * C = C * A := by
  apply commute_of_trace_stationary hq.le hA hC
  intro K hK
  have heq := hdir K hK
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at heq
  have hzero := (mul_eq_zero.mp heq).resolve_left hq.ne'
  rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_mul_cycle' _ K C] at hzero
  rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_assoc, Matrix.mul_assoc]
  exact hzero

/-- In the Euclidean realization, commutation gives the internal direct
sum of the common eigenspaces. This also allows repeated eigenvalues. -/
theorem joint_eigenspaces_of_commute {A C : Matrix n n ℝ}
    (hA : A.PosSemidef) (hC : C.PosSemidef) (h : A * C = C * A) :
    DirectSum.IsInternal (fun p : ℝ × ℝ =>
      Module.End.eigenspace A.toEuclideanLin p.2 ⊓ Module.End.eigenspace C.toEuclideanLin p.1) := by
  apply (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian).directSum_isInternal_of_commute
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hC.isHermitian)
  change A.toEuclideanLin.comp C.toEuclideanLin = C.toEuclideanLin.comp A.toEuclideanLin
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, ← Matrix.toLin_mul, ← Matrix.toLin_mul, h]

/-- The trace test gives the joint eigenspace decomposition. -/
theorem joint_eigenspaces_of_trace_stationary {A C : Matrix n n ℝ} {q : ℝ}
    (hq : 0 ≤ q) (hA : A.PosSemidef) (hC : C.PosSemidef)
    (hstat : ∀ K : Matrix n n ℝ, Kᵀ = -K →
      ((C * (output q A C)⁻¹ - (output q A C)⁻¹ * C) * K).trace = 0) :
    DirectSum.IsInternal (fun p : ℝ × ℝ =>
      Module.End.eigenspace A.toEuclideanLin p.2 ⊓ Module.End.eigenspace C.toEuclideanLin p.1) :=
  joint_eigenspaces_of_commute hA hC (commute_of_trace_stationary hq hA hC hstat)

set_option maxHeartbeats 600000 in
/-- Choose an orthonormal basis adapted to the orthogonal family of joint eigenspaces. -/
theorem common_eigenbasis {A C : Matrix n n ℝ}
    (hA : A.PosSemidef) (hC : C.PosSemidef) (h : A * C = C * A) :
    ∃ e : OrthonormalBasis (Fin (Fintype.card n)) ℝ (EuclideanSpace ℝ n),
      ∀ i, ∃ a c : ℝ, A.toEuclideanLin (e i) = a • e i ∧ C.toEuclideanLin (e i) = c • e i := by
  classical
  let V := fun p : ℝ × ℝ =>
    Module.End.eigenspace A.toEuclideanLin p.2 ⊓ Module.End.eigenspace C.toEuclideanLin p.1
  have hfull : DirectSum.IsInternal V := joint_eigenspaces_of_commute hA hC h
  have hs : {p | V p ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep hfull.submodule_iSupIndep
  let _ : Fintype {p // V p ≠ ⊥} := hs.fintype
  have hd := DirectSum.isInternal_ne_bot_iff.mpr hfull
  have horth :=  (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
    ).orthogonalFamily_eigenspace_inf_eigenspace
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hC.isHermitian)
  have hort := horth.comp (Subtype.coe_injective (p := fun p => V p ≠ ⊥))
  have hn : Module.finrank ℝ (EuclideanSpace ℝ n) = Fintype.card n := finrank_euclideanSpace
  refine ⟨hd.subordinateOrthonormalBasis hn hort, fun i => ?_⟩
  let p := hd.subordinateOrthonormalBasisIndex hn i hort
  have hi := hd.subordinateOrthonormalBasis_subordinate hn i hort
  exact ⟨p.val.2, p.val.1, Module.End.mem_eigenspace_iff.mp hi.1, Module.End.mem_eigenspace_iff.mp hi.2⟩

/-- A common orthogonal change of basis preserves the output determinant. -/
theorem det_output_orthogonal (q : ℝ) (A C U : Matrix n n ℝ) (hU : U * Uᵀ = 1) :
    (output q (U * A * Uᵀ) (U * C * Uᵀ)).det = (output q A C).det := by
  have h : output q (U * A * Uᵀ) (U * C * Uᵀ) = U * output q A C * Uᵀ := by
    simp only [output, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, hU]
  rw [h, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hU,
    Matrix.det_one, one_mul]

/-- A diagonal output determinant is the product of its coordinate factors. -/
theorem det_output_diagonal (q : ℝ) (a c : n → ℝ) :
    (output q (diagonal a) (diagonal c)).det = ∏ i, (1 + a i + q * c i) := by
  rw [output, ← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_add,
    Matrix.diagonal_add, Matrix.det_diagonal]
  rfl

/-- The determinant of a disturbance covariance depends only on the spectrum. -/
theorem det_disturbance_perm (q : ℝ) (c : n → ℝ) (σ : Equiv.Perm n) :
    (1 + q • diagonal (c ∘ σ)).det = (1 + q • diagonal c).det := by
  simp only [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_add,
    Matrix.det_diagonal, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  exact Equiv.prod_comp σ (fun i => 1 + q * c i)

end Stationarity

section Differentiation

open NormedSpace
open scoped Matrix.Norms.Operator
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- At the identity, only the identity permutation contributes to the
derivative of the Leibniz formula. -/
theorem hasDerivAt_det_one {F : ℝ → Matrix n n ℝ} {B : Matrix n n ℝ}
    (hF : HasDerivAt F B 0) (h0 : F 0 = 1) :
    HasDerivAt (fun t => (F t).det) B.trace 0 := by
  have he (i j : n) : HasDerivAt (fun t => F t i j) (B i j) 0 :=
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)).hasFDerivAt.comp_hasDerivAt 0 hF
  have hp (σ : Equiv.Perm n) := HasDerivAt.fun_finsetProd
    (u := Finset.univ) (f := fun i t => F t (σ i) i) (f' := fun i => B (σ i) i)
    (fun i _ => he (σ i) i)
  have hh := HasDerivAt.fun_sum (u := Finset.univ) (fun σ _ =>
    (hp σ).const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ))
  simp only [← Matrix.det_apply', h0] at hh
  rw [Finset.sum_eq_single_of_mem (1 : Equiv.Perm n) (Finset.mem_univ _)] at hh
  · have hone (i : n) : (1 : Matrix n n ℝ) ((1 : Equiv.Perm n) i) i = 1 :=
      Matrix.one_apply_eq i
    simp only [hone] at hh
    simpa [Matrix.trace] using hh
  intro σ _ hσ
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro i _
  obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ σ j ≠ j := by
    by_contra! h
    apply hσ
    ext j
    by_cases hji : j = i
    · subst j
      by_cases hi : σ i = i
      · exact hi
      exact σ.injective (h _ hi)
    · exact h _ hji
  rw [Finset.prod_eq_zero (f := fun x => (1 : Matrix n n ℝ) (σ x) x) (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
    (Matrix.one_apply_ne hj), zero_smul]

/-- Jacobi's formula for the log determinant along a differentiable matrix
curve at any invertible real matrix. -/
theorem hasDerivAt_logdet {F : ℝ → Matrix n n ℝ} {B : Matrix n n ℝ}
    (hF : HasDerivAt F B 0) (hu : IsUnit (F 0).det) :
    HasDerivAt (fun t => Real.log (F t).det) ((F 0)⁻¹ * B).trace 0 := by
  have h := (hasDerivAt_det_one (hF.const_mul (F 0)⁻¹)
    ((F 0).nonsing_inv_mul hu)).const_mul (F 0).det
  simp only [← Matrix.det_mul, (F 0).mul_nonsing_inv_cancel_left _ hu] at h
  convert h.log hu.ne_zero using 1
  rw [mul_div_cancel_left₀ _ hu.ne_zero]

/-- A log-determinant maximum over orthogonal conjugations forces
commutation. The path in direction `K` is `exp(tK) C exp(-tK)`. -/
theorem commute_of_max_logdet {A C : Matrix n n ℝ} {q : ℝ}
    (hq : 0 < q) (hA : A.PosSemidef) (hC : C.PosSemidef)
    (hmax : ∀ U : Matrix n n ℝ, U * Uᵀ = 1 →
      Real.log (output q A (U * C * Uᵀ)).det ≤ Real.log (output q A C).det) :
    A * C = C * A := by
  apply commute_of_directional_trace hq hA hC
  intro K hK
  let F : ℝ → Matrix n n ℝ := fun t => output q A (exp (t • K) * C * exp (t • (-K)))
  have hF0 : F 0 = output q A C := by simp [F]
  have hFd : HasDerivAt F (q • (K * C - C * K)) 0 := by
    have h := (((hasDerivAt_exp_smul_const K (0 : ℝ)).mul_const C).mul
      (hasDerivAt_exp_smul_const (-K) (0 : ℝ))).const_smul q
    simpa only [F, output, Pi.smul_apply, Pi.mul_apply, zero_smul, exp_zero, one_mul, mul_one,
      mul_neg, sub_eq_add_neg] using! h.const_add (1 + A)
  have hu : IsUnit (F 0).det := by
    rw [hF0]
    exact isUnit_iff_ne_zero.mpr (output_posDef hq.le hA hC).det_pos.ne'
  have hloc : IsLocalMax (fun t => Real.log (F t).det) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    have ht : (exp (t • K))ᵀ = exp (t • (-K)) := by
      rw [← Matrix.exp_transpose, Matrix.transpose_smul, hK]
    have horth : exp (t • K) * (exp (t • K))ᵀ = 1 := by
      rw [ht, smul_neg, ← Matrix.exp_add_of_commute (t • K) (-(t • K)) (Commute.refl (t • K)).neg_right,
        add_neg_cancel, exp_zero]
    change Real.log (F t).det ≤ Real.log (F 0).det
    rw [hF0]
    simpa only [F, ht] using hmax _ horth
  have hzero := hloc.hasDerivAt_eq_zero (hasDerivAt_logdet hFd hu)
  rwa [hF0] at hzero

/-- The first log determinant has a maximizing orthogonal conjugate of
the second covariance which commutes with the first covariance. -/
theorem exists_commuting_max_logdet {A C : Matrix n n ℝ} {q : ℝ}
    (hq : 0 < q) (hA : A.PosSemidef) (hC : C.PosSemidef) :
    ∃ U : Matrix n n ℝ, U * Uᵀ = 1 ∧ A * (U * C * Uᵀ) = (U * C * Uᵀ) * A ∧
      ∀ V : Matrix n n ℝ, V * Vᵀ = 1 →
        Real.log (output q A (V * C * Vᵀ)).det ≤ Real.log (output q A (U * C * Uᵀ)).det := by
  obtain ⟨U, hU, hm⟩ := exists_max_logdet hq.le hA hC
  refine ⟨U, hU, ?_, hm⟩
  have hp : (U * C * Uᵀ).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hC.mul_mul_conjTranspose_same U
  apply commute_of_max_logdet hq hA hp
  intro V hV
  have hVU : V * U * (V * U)ᵀ = 1 := by
    rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc V U, hU, Matrix.mul_one, hV]
  simpa only [Matrix.transpose_mul, Matrix.mul_assoc] using hm (V * U) hVU

end Differentiation

section Ordering

/-- Exact gain when the two larger eigenvalues are moved to different
coordinates. Use `(r,t) = (1,q)` or `(q,1)` for the two receivers. -/
theorem swap_gain (a b x y r t : ℝ) :
    (1 + r * a + t * y) * (1 + r * b + t * x) -
    (1 + r * a + t * x) * (1 + r * b + t * y) = r * t * (a - b) * (x - y) := by
  ring

/-- One exchange has the same nonnegative pairwise gain at both outputs. -/
theorem swap_both {a b x y q : ℝ} (hq : 0 ≤ q) (ha : b ≤ a) (hx : y ≤ x) :
    (1 + a + q * y) * (1 + b + q * x) - (1 + a + q * x) * (1 + b + q * y) =
        q * (a - b) * (x - y) ∧
    (1 + q * a + y) * (1 + q * b + x) - (1 + q * a + x) * (1 + q * b + y) =
        q * (a - b) * (x - y) ∧
    0 ≤ q * (a - b) * (x - y) := by
  refine ⟨?_, ?_, mul_nonneg (mul_nonneg hq (sub_nonneg.mpr ha)) (sub_nonneg.mpr hx)⟩
  · simpa only [one_mul] using swap_gain a b x y 1 q
  · simpa only [one_mul, mul_one] using swap_gain a b x y q 1

variable {n : Type*} [LinearOrder n] {a c : n → ℝ} {r t : ℝ}

/-- Move the smallest remaining eigenvalue of `c` to the position of
the largest remaining eigenvalue of `a`, then recurse on the other indices.
The permutation fixes every index outside the finite set under consideration. -/
theorem prod_perm_le_opposite_on (ha : Monotone a) (hc : Antitone c)
    (ha0 : ∀ i, 0 ≤ a i) (hc0 : ∀ i, 0 ≤ c i) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (s : Finset n) (σ : Equiv.Perm n) (hσ : ∀ i, i ∉ s → σ i = i) :
    (∏ i ∈ s, (1 + r * a i + t * c (σ i))) ≤ ∏ i ∈ s, (1 + r * a i + t * c i) := by
  let F : n → n → ℝ := fun i j => 1 + r * a i + t * c j
  have hF (i j : n) : 0 ≤ F i j :=
    add_nonneg (add_nonneg zero_le_one (mul_nonneg hr (ha0 i))) (mul_nonneg ht (hc0 j))
  change (∏ i ∈ s, F i (σ i)) ≤ ∏ i ∈ s, F i i
  induction s using Finset.induction_on_max generalizing σ with
  | empty => simp
  | insert i s his ih =>
    have hi : i ∉ s := fun h => (his i h).false
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    by_cases hfix : σ i = i
    · rw [hfix]
      refine mul_le_mul_of_nonneg_left (ih σ ?_) (hF i i)
      intro j hj
      by_cases hji : j = i
      · exact hji ▸ hfix
      · exact hσ j (by simp [hji, hj])
    let j := σ.symm i
    have hji : j ≠ i := by
      intro h
      exact hfix ((congrArg σ h.symm).trans (σ.apply_symm_apply i))
    have hj : j ∈ s := by
      by_contra h
      exact hji ((hσ j (by simp [hji, h])).symm.trans (σ.apply_symm_apply i))
    have hsi : σ i ∈ s := by
      by_contra h
      exact hfix (σ.injective (hσ (σ i) (by simp [hfix, h])))
    let τ : Equiv.Perm n := (Equiv.swap i j).trans σ
    have hτ (k : n) (hki : k ≠ i) (hkj : k ≠ j) : τ k = σ k := by
      simp [τ, Equiv.swap_apply_of_ne_of_ne hki hkj]
    have hτs : ∀ k, k ∉ s → τ k = k := by
      intro k hk
      by_cases hki : k = i
      · subst k
        simp [τ, j]
      have hkj : k ≠ j := fun h => hk (h ▸ hj)
      rw [hτ k hki hkj]
      exact hσ k (by simp [hki, hk])
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih τ hτs) (hF i i))
    rw [← Finset.mul_prod_erase s (fun k => F k (σ k)) hj,
      ← Finset.mul_prod_erase s (fun k => F k (τ k)) hj, ← mul_assoc, ← mul_assoc]
    have hrest : (∏ k ∈ s.erase j, F k (τ k)) = ∏ k ∈ s.erase j, F k (σ k) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      obtain ⟨hkj, hks⟩ := Finset.mem_erase.mp hk
      rw [hτ k (his k hks).ne hkj]
    rw [hrest, show σ j = i from σ.apply_symm_apply i, show τ j = σ i by simp [τ]]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun k _ => hF k (σ k))
    apply sub_nonneg.mp
    dsimp only [F]
    rw [swap_gain]
    exact mul_nonneg (mul_nonneg (mul_nonneg hr ht) (sub_nonneg.mpr (ha (his j hj).le)))
      (sub_nonneg.mpr (hc (his _ hsi).le))

/-- For oppositely ordered nonnegative spectra, no permutation of the
second spectrum can improve either output determinant. -/
theorem opposite_maximizes_both [Fintype n] {q : ℝ} (hq : 0 ≤ q)
    (ha : Monotone a) (hc : Antitone c) (ha0 : ∀ i, 0 ≤ a i) (hc0 : ∀ i, 0 ≤ c i)
    (σ : Equiv.Perm n) :
    (output q (diagonal a) (diagonal (c ∘ σ))).det ≤ (output q (diagonal a) (diagonal c)).det ∧
    (output q (diagonal (c ∘ σ)) (diagonal a)).det ≤ (output q (diagonal c) (diagonal a)).det := by
  have hfix : ∀ i, i ∉ (Finset.univ : Finset n) → σ i = i := by simp
  simp only [det_output_diagonal, Function.comp_apply]
  constructor
  · simpa only [one_mul] using
      prod_perm_le_opposite_on ha hc ha0 hc0 zero_le_one hq Finset.univ σ hfix
  · simpa only [one_mul, add_right_comm (1 : ℝ) (q * _) _] using
      prod_perm_le_opposite_on ha hc ha0 hc0 hq zero_le_one Finset.univ σ hfix

end Ordering

end

end TIN.Covariance
