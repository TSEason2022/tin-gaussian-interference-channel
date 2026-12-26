import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing

/-!
# The matrix parameter in Appendix D

We work on arbitrary finite real square matrices. In particular n can index
the two transmitter blocks. The order is the Loewner order and the ambient
Fréchet derivative uses the operator norm. The admissible upper bound means
that P⁻¹ − M is positive definite. We do not assume that M is invertible.
-/

namespace TIN.Gram
open Matrix
open scoped MatrixOrder Matrix.Norms.Operator

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {P A B M N : Matrix n n ℝ}

/-- H as a function of the observation parameter M, with P denoting Π. -/
def gram (P M : Matrix n n ℝ) : Matrix n n ℝ := (1 - M * P)⁻¹ * M

private theorem unitDet (h : A.PosDef) : IsUnit A.det :=
  (Matrix.isUnit_iff_isUnit_det A).mp h.isUnit

/-- Inversion reverses the Loewner order on positive definite real matrices.
This is a sum of two positive semidefinite congruences. -/
theorem inv_antitone (ha : A.PosDef) (hb : B.PosDef) (hab : A ≤ B) :
    B⁻¹ ≤ A⁻¹ := by
  have h₁ := ha.posSemidef.conjTranspose_mul_mul_same (A⁻¹ - B⁻¹)
  have h₂ := (Matrix.le_iff.mp hab).conjTranspose_mul_mul_same B⁻¹
  rw [conjTranspose_sub, ha.inv.isHermitian.eq, hb.inv.isHermitian.eq] at h₁
  rw [hb.inv.isHermitian.eq] at h₂
  have ht := h₁.add h₂
  have he :
      (A⁻¹ - B⁻¹) * A * (A⁻¹ - B⁻¹) + B⁻¹ * (B - A) * B⁻¹ = A⁻¹ - B⁻¹ := by
    rw [sub_mul, Matrix.nonsing_inv_mul _ (unitDet ha),
      sub_mul, one_mul, mul_sub, Matrix.mul_nonsing_inv_cancel_right _ _ (unitDet ha),
      mul_sub, Matrix.nonsing_inv_mul _ (unitDet hb), sub_mul, one_mul]
    abel
  rw [he] at ht
  exact Matrix.le_iff.mpr ht

theorem factor (hp : P.PosDef) (M : Matrix n n ℝ) :
    (P⁻¹ - M) * P = 1 - M * P := by
  rw [sub_mul, Matrix.nonsing_inv_mul _ (unitDet hp)]

theorem resolvent_unit (hp : P.PosDef) (hu : (P⁻¹ - M).PosDef) :
    IsUnit (1 - M * P) := by
  rw [← factor hp M]
  exact hu.isUnit.mul hp.isUnit

/-- Symmetric form of H, valid even when M is singular. -/
theorem gram_eq (hp : P.PosDef) (hu : (P⁻¹ - M).PosDef) :
    gram P M = P⁻¹ * (P⁻¹ - M)⁻¹ * P⁻¹ - P⁻¹ := by
  rw [gram, ← factor hp M, Matrix.mul_inv_rev]
  calc
    _ = P⁻¹ * (P⁻¹ - M)⁻¹ * (P⁻¹ - (P⁻¹ - M)) := by rw [sub_sub_cancel]
    _ = _ := by rw [mul_sub, Matrix.nonsing_inv_mul_cancel_right _ _ (unitDet hu)]

theorem gram_mono (hp : P.PosDef) (hu : (P⁻¹ - M).PosDef)
    (hv : (P⁻¹ - N).PosDef) (hmn : M ≤ N) : gram P M ≤ gram P N := by
  have h := inv_antitone hv hu (sub_le_sub_left hmn _)
  have hc := (Matrix.le_iff.mp h).conjTranspose_mul_mul_same P⁻¹
  rw [hp.inv.isHermitian.eq, mul_sub, sub_mul] at hc
  rw [gram_eq hp hu, gram_eq hp hv]
  exact sub_le_sub_right (Matrix.le_iff.mpr hc) _

theorem gram_nonneg (hp : P.PosDef) (hm : 0 ≤ M) (hu : (P⁻¹ - M).PosDef) :
    0 ≤ gram P M := by
  have h := gram_mono hp (by simpa using hp.inv : (P⁻¹ - 0).PosDef) hu hm
  simpa only [gram, mul_zero] using h

theorem resolvent (hp : P.PosDef) (hu : (P⁻¹ - M).PosDef) :
    (1 - M * P)⁻¹ = 1 + gram P M * P := by
  have h := Matrix.nonsing_inv_mul (1 - M * P)
    ((Matrix.isUnit_iff_isUnit_det _).mp (resolvent_unit hp hu))
  rw [mul_sub, mul_one, ← mul_assoc] at h
  exact sub_eq_iff_eq_add.mp h

/-- Genuine Fréchet derivative of the matrix inverse at a nonsingular matrix. -/
theorem inverse_deriv (hu : IsUnit A) :
    HasFDerivAt (fun X : Matrix n n ℝ => X⁻¹)
      (-(ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℝ) A⁻¹ A⁻¹)) A := by
  obtain ⟨u, rfl⟩ := hu
  simpa only [Matrix.coe_units_inv, Matrix.nonsing_inv_eq_ringInverse] using
    (hasFDerivAt_ringInverse (𝕜 := ℝ) u)

/-- The two factors in the differential dH need not commute. -/
theorem gram_deriv (hp : P.PosDef) (hu : (P⁻¹ - M).PosDef) :
    HasFDerivAt (gram P)
      (ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℝ)
        (1 + gram P M * P) (1 + P * gram P M)) M := by
  have hid := hasFDerivAt_id (𝕜 := ℝ) M
  have hinner := (hid.mul_const' P).const_sub 1
  have hi := (inverse_deriv (resolvent_unit hp hu)).comp M hinner
  have hh := hi.mul' hid
  apply hh.congr_fderiv
  apply ContinuousLinearMap.ext
  intro X
  change (1 - M * P)⁻¹ * X + (-((1 - M * P)⁻¹ * (-(X * P)) * (1 - M * P)⁻¹)) * M =
    (1 + gram P M * P) * X * (1 + P * gram P M)
  rw [← resolvent hp hu, gram]
  noncomm_ring

/-- Frobenius pairing in the real ambient matrix space. -/
def pairing (Z X : Matrix n n ℝ) : ℝ := Matrix.trace (Zᵀ * X)

theorem pairing_chain {H : Matrix n n ℝ} (hp : P.IsHermitian) (hh : H.IsHermitian)
    (Z X : Matrix n n ℝ) :
    pairing Z ((1 + H * P) * X * (1 + P * H)) =
      pairing ((1 + P * H) * Z * (1 + H * P)) X := by
  have hpt : Pᵀ = P := by rw [← conjTranspose_eq_transpose_of_trivial, hp.eq]
  have hht : Hᵀ = H := by rw [← conjTranspose_eq_transpose_of_trivial, hh.eq]
  unfold pairing
  calc
    _ = trace ((Zᵀ * (1 + H * P) * X) * (1 + P * H)) := by simp only [Matrix.mul_assoc]
    _ = trace ((1 + P * H) * (Zᵀ * (1 + H * P) * X)) := Matrix.trace_mul_comm _ _
    _ = _ := by
      simp only [transpose_mul, transpose_add, transpose_one, hpt, hht, Matrix.mul_assoc]

/-- Pull back a differential in H to a differential in M. The factor 2
matches the normalization of the real mutual information differential. -/
theorem gradient_chain (hp : P.PosDef) (hm : 0 ≤ M) (hu : (P⁻¹ - M).PosDef)
    {F : Matrix n n ℝ → ℝ} {L : Matrix n n ℝ →L[ℝ] ℝ} {Z : Matrix n n ℝ}
    (hf : HasFDerivAt F L (gram P M)) (hz : ∀ X, 2 * L X = pairing Z X)
    (X : Matrix n n ℝ) :
    2 * fderiv ℝ (F ∘ gram P) M X =
      pairing ((1 + P * gram P M) * Z * (1 + gram P M * P)) X := by
  have h := (hf.comp M (gram_deriv hp hu)).fderiv
  calc
    _ = 2 * L ((1 + gram P M * P) * X * (1 + P * gram P M)) :=
      congrArg (fun f : Matrix n n ℝ →L[ℝ] ℝ => 2 * f X) h
    _ = _ := (hz _).trans (pairing_chain hp.isHermitian
      (Matrix.nonneg_iff_posSemidef.mp (gram_nonneg hp hm hu)).isHermitian Z X)

/-- For two transmitter blocks the channel matrix has size two. -/
abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℝ

private def entry (i j : Fin 2) : Mat2 →L[ℝ] ℝ :=
  (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap

private theorem entry_deriv (A : Mat2) (i j : Fin 2) :
    HasFDerivAt (fun X : Mat2 => X i j) (entry i j) A :=
  (entry i j).hasFDerivAt

/-- Jacobi's formula for the log determinant in the two-user case. -/
theorem logdet_deriv {A : Mat2} (ha : A.det ≠ 0) :
    ∃ L : Mat2 →L[ℝ] ℝ, HasFDerivAt (fun X : Mat2 => Real.log X.det) L A ∧
      ∀ X : Mat2, L X = trace (A⁻¹ * X) := by
  have h := ((entry_deriv A 0 0).mul (entry_deriv A 1 1)).sub
    ((entry_deriv A 0 1).mul (entry_deriv A 1 0))
  have hn : A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ 0 := by rwa [← det_fin_two]
  have hl := h.log hn
  refine ⟨A.det⁻¹ • (A 0 0 • entry 1 1 + A 1 1 • entry 0 0 -
    (A 0 1 • entry 1 0 + A 1 0 • entry 0 1)), ?_, ?_⟩
  · simp_rw [det_fin_two]
    exact hl
  · intro X
    rw [det_fin_two]
    change (A 0 0 * A 1 1 - A 0 1 * A 1 0)⁻¹ *
      ((A 0 0 * X 1 1 + A 1 1 * X 0 0) - (A 0 1 * X 1 0 + A 1 0 * X 0 1)) = _
    rw [← det_fin_two, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_mul,
      Matrix.trace_smul, smul_eq_mul, Matrix.adjugate_fin_two, Matrix.trace_fin_two]
    congr 1
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring

/-- The Gaussian reference term before composing with M ↦ H. -/
def reference (P H : Mat2) : ℝ := Real.log (1 + P * H).det

theorem reference_deriv {P H : Mat2} (hp : P.PosDef) (hh : 0 ≤ H) :
    ∃ L : Mat2 →L[ℝ] ℝ, HasFDerivAt (reference P) L H ∧
      ∀ X, L X = pairing (P⁻¹ + H)⁻¹ X := by
  have hpd := hp.inv.add_posSemidef (Matrix.nonneg_iff_posSemidef.mp hh)
  have hf : 1 + P * H = P * (P⁻¹ + H) := by
    rw [mul_add, Matrix.mul_nonsing_inv _ (unitDet hp)]
  have hd : (1 + P * H).det ≠ 0 := by
    rw [hf, Matrix.det_mul]
    exact (mul_pos hp.det_pos hpd.det_pos).ne'
  obtain ⟨L, hl, hlx⟩ := logdet_deriv hd
  have hi := ((hasFDerivAt_id (𝕜 := ℝ) H).const_mul P).const_add 1
  have hd' := hl.comp H hi
  refine ⟨_, hd', ?_⟩
  intro X
  change L (P * X) = _
  rw [hlx, hf, Matrix.mul_inv_rev, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul_cancel_right _ _ (unitDet hp), pairing,
    ← conjTranspose_eq_transpose_of_trivial, hpd.inv.isHermitian.eq]

/-- Entropy deficit as a reference log determinant minus information in H.
The information functional is a parameter, with its own derivative hypothesis. -/
def deficit (n : ℕ) (P : Mat2) (I : Mat2 → ℝ) (M : Mat2) : ℝ :=
  (n : ℝ) / 2 * reference P (gram P M) - I (gram P M)

/-- First equality in (91) as a differential tested against an arbitrary matrix X.
The input is the real information derivative in H. Here S denotes the block trace
of the error covariance. No distributional theorem is used to assert this input. -/
theorem deficit_gradient {P M S : Mat2} (n : ℕ) (hp : P.PosDef)
    (hm : 0 ≤ M) (hu : (P⁻¹ - M).PosDef)
    {I : Mat2 → ℝ} {L : Mat2 →L[ℝ] ℝ}
    (hi : HasFDerivAt I L (gram P M)) (hS : ∀ X, 2 * L X = pairing S X)
    (X : Mat2) :
    2 * fderiv ℝ (deficit n P I) M X =
      pairing ((1 + P * gram P M) *
        ((n : ℝ) • (P⁻¹ + gram P M)⁻¹ - S) * (1 + gram P M * P)) X := by
  obtain ⟨K, hk, hkX⟩ := reference_deriv hp (gram_nonneg hp hm hu)
  have hf := (hk.const_mul ((n : ℝ) / 2)).sub hi
  have he : ∀ Y, 2 * (((n : ℝ) / 2) • K - L) Y =
      pairing ((n : ℝ) • (P⁻¹ + gram P M)⁻¹ - S) Y := by
    intro Y
    change 2 * ((n : ℝ) / 2 * K Y - L Y) = _
    rw [hkX, mul_sub, ← mul_assoc, hS]
    simp only [pairing, transpose_sub, transpose_smul, sub_mul, Matrix.smul_mul,
      Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    ring
  exact gradient_chain hp hm hu hf he X

/-- Pathwise version of (91). It suffices to supply the information
derivative along this path. This permits symmetric paths without prescribing
the information derivative in any nonsymmetric direction. -/
theorem deficit_path {P S X : Mat2} (n : ℕ) (hp : P.PosDef)
    {T : ℝ → Mat2} {t : ℝ} (ht : HasDerivAt T X t)
    (hm : 0 ≤ T t) (hu : (P⁻¹ - T t).PosDef)
    {I : Mat2 → ℝ}
    (hi : HasDerivAt (I ∘ gram P ∘ T) (pairing S (deriv (gram P ∘ T) t) / 2) t) :
    HasDerivAt (deficit n P I ∘ T)
      (pairing ((1 + P * gram P (T t)) *
        ((n : ℝ) • (P⁻¹ + gram P (T t))⁻¹ - S) * (1 + gram P (T t) * P)) X / 2) t := by
  have hpos := gram_nonneg hp hm hu
  have hh := (gram_deriv hp hu).comp_hasDerivAt t ht
  obtain ⟨K, hk, hkX⟩ := reference_deriv hp hpos
  have hr := hk.comp_hasDerivAt t hh
  have hd := (hr.const_mul ((n : ℝ) / 2)).sub hi
  apply hd.congr_deriv
  have hherm := (Matrix.nonneg_iff_posSemidef.mp hpos).isHermitian
  let Y := (1 + gram P (T t) * P) * X * (1 + P * gram P (T t))
  have he : deriv (gram P ∘ T) t = Y := hh.deriv
  change (n : ℝ) / 2 * K Y - pairing S (deriv (gram P ∘ T) t) / 2 = _
  rw [he, hkX, ← pairing_chain hp.isHermitian hherm]
  change (n : ℝ) / 2 * pairing (P⁻¹ + gram P (T t))⁻¹ Y - pairing S Y / 2 =
    pairing ((n : ℝ) • (P⁻¹ + gram P (T t))⁻¹ - S) Y / 2
  simp only [pairing, transpose_sub, transpose_smul, sub_mul, Matrix.smul_mul,
    Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  ring

/-- The real factor of two in passing from an A-gradient A S to the
differential of Aᵀ A. The two terms agree when S is symmetric. -/
theorem observation_pairing (A X S : Matrix n n ℝ) (hs : S.IsHermitian) :
    2 * pairing (A * S) X = pairing S (Xᵀ * A + Aᵀ * X) := by
  have hst : Sᵀ = S := by rw [← conjTranspose_eq_transpose_of_trivial, hs.eq]
  have ht : trace (S * (Xᵀ * A)) = trace (S * (Aᵀ * X)) := by
    rw [← Matrix.trace_transpose, transpose_mul, transpose_mul, transpose_transpose, hst,
      Matrix.trace_mul_comm S]
  rw [pairing, pairing, transpose_mul, hst, mul_add, trace_add, ht, Matrix.mul_assoc, two_mul]

end

end TIN.Gram
