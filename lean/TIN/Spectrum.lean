import TIN.Covariance
import TIN.Gaussian
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.List.FinRange

/-!
# From real covariance matrices to the Gaussian benchmark

For fixed spectra we maximize the two output determinants separately. The
two maximizing rotations need not agree. We compare the characteristic
polynomials, including multiplicities, and obtain a single opposite ordering
dominating both maxima. The disturbance determinants and power constraints
are unchanged. The resulting all-dimensional log-determinant criterion is
equivalent to the scalar test `Gaussian.J ≥ 0`.
-/

open Matrix TIN.Covariance

namespace TIN.Spectrum

noncomputable section

variable {n : ℕ} {q P : ℝ}


/-- Twice the Gaussian sum rate for an entire block in log-determinant form.
Each receiver subtracts the determinant of its own disturbance covariance. -/
def logdetRate (q : ℝ) (A C : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (Real.log (output q A C).det - Real.log (1 + q • C).det) +
  (Real.log (output q C A).det - Real.log (1 + q • A).det)

/-- The real covariance version of the Gaussian benchmark with separate trace budgets. -/
def CovarianceBound (P q : ℝ) : Prop :=
  ∀ (m : ℕ) (A C : Matrix (Fin m) (Fin m) ℝ), A.PosSemidef → C.PosSemidef →
    A.trace ≤ m * P → C.trace ≤ m * P → logdetRate q A C ≤ m * Gaussian.rate q P P

section Simultaneous

/-- Convert a common orthonormal eigenbasis to an orthogonal matrix.
The two eigenvalue lists initially have the common basis ordering. -/
theorem simultaneous_diagonalization {A C : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (hC : C.PosSemidef) (h : A * C = C * A) :
    ∃ (U : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ), U * Uᵀ = 1 ∧
      U * A * Uᵀ = diagonal x ∧ U * C * Uᵀ = diagonal y := by
  obtain ⟨e₀, he₀⟩ := common_eigenbasis hA hC h
  let e := e₀.reindex (finCongr (Fintype.card_fin n))
  have he (i : Fin n) : ∃ a c : ℝ,
      A.toEuclideanLin (e i) = a • e i ∧ C.toEuclideanLin (e i) = c • e i := by
    unfold e
    rw [OrthonormalBasis.reindex_apply]
    exact he₀ _
  choose x y hx hy using he
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let V : Matrix (Fin n) (Fin n) ℝ := b.toBasis.toMatrix e
  have hv : Vᵀ * V = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact b.toMatrix_orthonormalBasis_conjTranspose_mul_self e
  have diag {M : Matrix (Fin n) (Fin n) ℝ} {z : Fin n → ℝ} (hz : ∀ i, M.toEuclideanLin (e i) = z i • e i) :
      Vᵀ * M * V = diagonal z := by
    have heig : M * V = V * diagonal z := by
      ext i j
      rw [Matrix.mul_diagonal, mul_comm]
      exact congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i) (hz j)
    rw [Matrix.mul_assoc, heig, ← Matrix.mul_assoc, hv, Matrix.one_mul]
  refine ⟨Vᵀ, x, y, ?_⟩
  rw [Matrix.transpose_transpose]
  exact ⟨hv, diag hx, diag hy⟩

/-- Spectral data used in the reduction. The multiset of roots counts
repeated eigenvalues. All fields are proved for the diagonalizations below. -/
structure IsSpectrum (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ x i
  roots : A.charpoly.roots = ↑(List.ofFn x)
  sum : (∑ i, x i) = A.trace
  disturbance : ∀ q : ℝ, (1 + q • diagonal x).det = (1 + q • A).det

theorem roots_diagonal (x : Fin n → ℝ) :
    (diagonal x).charpoly.roots = ↑(List.ofFn x) := by
  rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
  · simp [Fin.univ_val_map]
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

theorem spectrum_of_diagonalization {A U : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hA : A.PosSemidef) (hU : U * Uᵀ = 1) (hx : U * A * Uᵀ = diagonal x) :
    IsSpectrum A x := by
  have hU' := (Matrix.mem_orthogonalGroup_iff' _ _).mp
    ((Matrix.mem_orthogonalGroup_iff _ _).mpr hU)
  constructor
  · apply Matrix.posSemidef_diagonal_iff.mp
    rw [← hx, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hA.mul_mul_conjTranspose_same U
  · rw [← roots_diagonal, ← hx, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU', Matrix.one_mul]
  · rw [← Matrix.trace_diagonal, ← hx, Matrix.trace_mul_cycle, hU', Matrix.one_mul]
  · intro t
    have he : 1 + t • diagonal x = U * (1 + t • A) * Uᵀ := by
      rw [← hx, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hU, Matrix.mul_smul,
        Matrix.smul_mul]
    rw [he, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hU,
      Matrix.det_one, one_mul]

/-- Every output log determinant is bounded by one for a diagonal pair
with the two original spectra. -/
theorem exists_diagonal_upper {A C : Matrix (Fin n) (Fin n) ℝ} (hq : 0 < q) (hA : A.PosSemidef) (hC : C.PosSemidef) :
    ∃ x y : Fin n → ℝ, IsSpectrum A x ∧ IsSpectrum C y ∧
      Real.log (output q A C).det ≤ Real.log (output q (diagonal x) (diagonal y)).det := by
  obtain ⟨V, hV, hcomm, hm⟩ := exists_commuting_max_logdet hq hA hC
  have hp : (V * C * Vᵀ).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hC.mul_mul_conjTranspose_same V
  obtain ⟨U, x, y, hU, hx, hy⟩ := simultaneous_diagonalization hA hp hcomm
  have hUV : U * V * (U * V)ᵀ = 1 := by
    rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc U V, hV, Matrix.mul_one, hU]
  have hy' : U * V * C * (U * V)ᵀ = diagonal y := by
    simpa only [Matrix.transpose_mul, Matrix.mul_assoc] using hy
  refine ⟨x, y, spectrum_of_diagonalization hA hU hx,
    spectrum_of_diagonalization hC hUV hy', ?_⟩
  rw [← hx, ← hy, det_output_orthogonal _ _ _ U hU]
  simpa using hm 1 (by simp)

end Simultaneous

section Ordering

variable {A C : Matrix (Fin n) (Fin n) ℝ} {a c x y : Fin n → ℝ}

theorem IsSpectrum.reindex (hx : IsSpectrum A x) (σ : Equiv.Perm (Fin n)) :
    IsSpectrum A (x ∘ σ) where
  nonneg i := hx.nonneg (σ i)
  roots := hx.roots.trans (Multiset.coe_eq_coe.mpr (σ.ofFn_comp_perm x)).symm
  sum := (Equiv.sum_comp σ x).trans hx.sum
  disturbance t := (det_disturbance_perm t x σ).trans (hx.disturbance t)

/-- Two lists for the same spectrum differ only by a permutation. Sorting
both lists first makes the argument independent of multiplicities. -/
theorem IsSpectrum.exists_perm (hx : IsSpectrum A x) (ha : IsSpectrum A a) :
    ∃ σ : Equiv.Perm (Fin n), x = a ∘ σ := by
  have hp := Multiset.coe_eq_coe.mp (hx.roots.symm.trans ha.roots)
  have hsorted : x ∘ Tuple.sort x = a ∘ Tuple.sort a := by
    apply List.ofFn_injective
    exact List.Perm.eq_of_sortedLE (Tuple.monotone_sort x).sortedLE_ofFn
      (Tuple.monotone_sort a).sortedLE_ofFn
      (((Tuple.sort x).ofFn_comp_perm x).trans (hp.trans ((Tuple.sort a).ofFn_comp_perm a).symm))
  refine ⟨(Tuple.sort x).symm.trans (Tuple.sort a), ?_⟩
  funext i
  simpa only [Function.comp_apply, Equiv.apply_symm_apply, Equiv.trans_apply] using
    congrFun hsorted ((Tuple.sort x).symm i)

theorem det_output_reindex (q : ℝ) (x y : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    (output q (diagonal (x ∘ σ)) (diagonal (y ∘ σ))).det =
      (output q (diagonal x) (diagonal y)).det := by
  rw [det_output_diagonal, det_output_diagonal]
  exact Equiv.prod_comp σ (fun i => 1 + x i + q * y i)

/-- Simultaneous comparison against an arbitrary diagonal pairing of the
given spectra. Reindex both lists to place the first one in increasing order
and apply the exchange inequality to the remaining permutation. -/
theorem opposite_dominates_pair (hq : 0 ≤ q) (hma : Monotone a) (hmc : Antitone c)
    (ha : IsSpectrum A a) (hc : IsSpectrum C c) (hx : IsSpectrum A x) (hy : IsSpectrum C y) :
    (output q (diagonal x) (diagonal y)).det ≤ (output q (diagonal a) (diagonal c)).det ∧
    (output q (diagonal y) (diagonal x)).det ≤ (output q (diagonal c) (diagonal a)).det := by
  obtain ⟨σ, hσ⟩ := hx.exists_perm ha
  obtain ⟨τ, hτ⟩ := hy.exists_perm hc
  have hx' : x ∘ σ.symm = a := by rw [hσ]; funext i; simp
  have hy' : y ∘ σ.symm = c ∘ (σ.symm.trans τ) := by rw [hτ]; rfl
  rw [← det_output_reindex q x y σ.symm, ← det_output_reindex q y x σ.symm, hx', hy']
  exact opposite_maximizes_both hq hma hmc ha.nonneg hc.nonneg (σ.symm.trans τ)

theorem IsSpectrum.output_det_pos (hq : 0 ≤ q) (hx : IsSpectrum A x) (hy : IsSpectrum C y) :
    0 < (output q (diagonal x) (diagonal y)).det :=
  (output_posDef hq (Matrix.posSemidef_diagonal_iff.mpr hx.nonneg)
    (Matrix.posSemidef_diagonal_iff.mpr hy.nonneg)).det_pos

/-- The two rotations in the two maximization problems are independent.
Nevertheless a single oppositely ordered pair of lists bounds both log
determinants. -/
theorem exists_opposite_upper (hq : 0 < q) (hA : A.PosSemidef) (hC : C.PosSemidef) :
    ∃ a c : Fin n → ℝ, Monotone a ∧ Antitone c ∧ IsSpectrum A a ∧ IsSpectrum C c ∧
      Real.log (output q A C).det ≤ Real.log (output q (diagonal a) (diagonal c)).det ∧
      Real.log (output q C A).det ≤ Real.log (output q (diagonal c) (diagonal a)).det := by
  obtain ⟨x, y, hx, hy, h₁⟩ := exists_diagonal_upper hq hA hC
  obtain ⟨v, u, hv, hu, h₂⟩ := exists_diagonal_upper hq hC hA
  let σ := Tuple.sort x
  let τ := Fin.revPerm.trans (Tuple.sort y)
  have ha := hx.reindex σ
  have hc := hy.reindex τ
  have hma : Monotone (x ∘ σ) := Tuple.monotone_sort x
  have hmc : Antitone (y ∘ τ) := (Tuple.monotone_sort y).comp_antitone Fin.rev_anti
  have hd₁ := (opposite_dominates_pair hq.le hma hmc ha hc hx hy).1
  have hd₂ := (opposite_dominates_pair hq.le hma hmc ha hc hu hv).2
  exact ⟨_, _, hma, hmc, ha, hc,
    h₁.trans (Real.log_le_log (IsSpectrum.output_det_pos hq.le hx hy) hd₁),
    h₂.trans (Real.log_le_log (IsSpectrum.output_det_pos hq.le hv hu) hd₂)⟩

/-- Reduction of both output terms and both disturbance terms with no
change in either trace budget. -/
theorem logdetRate_le_diagonal (hq : 0 < q) (hA : A.PosSemidef) (hC : C.PosSemidef) :
    ∃ a c : Fin n → ℝ, Monotone a ∧ Antitone c ∧ IsSpectrum A a ∧ IsSpectrum C c ∧
      logdetRate q A C ≤ logdetRate q (diagonal a) (diagonal c) := by
  obtain ⟨a, c, hma, hmc, ha, hc, h₁, h₂⟩ := exists_opposite_upper hq hA hC
  refine ⟨a, c, hma, hmc, ha, hc, ?_⟩
  rw [logdetRate, logdetRate, ha.disturbance, hc.disturbance]
  exact add_le_add (sub_le_sub h₁ le_rfl) (sub_le_sub h₂ le_rfl)

end Ordering

/-- At zero cross gain, the spectra alone determine both output terms. -/
theorem logdetRate_le_diagonal_nonneg {A C : Matrix (Fin n) (Fin n) ℝ}
    (hq : 0 ≤ q) (hA : A.PosSemidef) (hC : C.PosSemidef) :
    ∃ a c : Fin n → ℝ, Monotone a ∧ Antitone c ∧ IsSpectrum A a ∧ IsSpectrum C c ∧
      logdetRate q A C ≤ logdetRate q (diagonal a) (diagonal c) := by
  rcases hq.eq_or_lt with h | h
  · subst q
    obtain ⟨a, c, hma, hmc, ha, hc, _⟩ := logdetRate_le_diagonal zero_lt_one hA hC
    have h₁ := ha.disturbance 1
    have h₂ := hc.disturbance 1
    simp only [one_smul] at h₁ h₂
    refine ⟨a, c, hma, hmc, ha, hc, ?_⟩
    simp only [logdetRate, output, zero_smul, add_zero, h₁, h₂, le_refl]
  exact logdetRate_le_diagonal h hA hC

/-- The scalar disturbance factors multiply on a diagonal covariance. -/
theorem det_disturbance_diagonal (q : ℝ) (x : Fin n → ℝ) :
    (1 + q • diagonal x).det = ∏ i, Gaussian.B (x i) q := by
  rw [← Matrix.diagonal_smul, ← Matrix.diagonal_one, Matrix.diagonal_add, Matrix.det_diagonal]
  rfl

/-- Both determinants of one receiver factor over its coordinates. -/
theorem logdet_difference_diagonal (hq : 0 ≤ q) {x y : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    Real.log (output q (diagonal x) (diagonal y)).det - Real.log (1 + q • diagonal y).det =
      ∑ i, Real.log ((x i + Gaussian.B (y i) q) / Gaussian.B (y i) q) := by
  have hb (i : Fin n) : 0 < Gaussian.B (y i) q :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hq (hy i))
  have hs (i : Fin n) : 0 < x i + Gaussian.B (y i) q :=
    add_pos_of_nonneg_of_pos (hx i) (hb i)
  have he (i : Fin n) : 1 + x i + q * y i = x i + Gaussian.B (y i) q := by
    rw [add_comm 1, add_assoc]
    rfl
  rw [det_output_diagonal, det_disturbance_diagonal]
  simp_rw [he]
  rw [Real.log_prod (fun i _ => (hs i).ne'), Real.log_prod (fun i _ => (hb i).ne'),
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => (Real.log_div (hs i).ne' (hb i).ne').symm

/-- The matrix and scalar rate formulas agree exactly for diagonal covariances. -/
theorem logdetRate_diagonal (hq : 0 ≤ q) {x y : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    logdetRate q (diagonal x) (diagonal y) = ∑ i, Gaussian.rate q (x i) (y i) := by
  rw [logdetRate, logdet_difference_diagonal hq hx hy, logdet_difference_diagonal hq hy hx,
    ← Finset.sum_add_distrib]
  rfl

/-- Testing all real positive semidefinite covariance pairs at every block
length is equivalent to testing only nonnegative coordinate powers. -/
theorem covariance_iff_diagonal (hq : 0 ≤ q) : CovarianceBound P q ↔ Gaussian.DiagonalBound P q := by
  constructor
  · intro hm m x y hx hy hX hY
    rw [← logdetRate_diagonal hq hx hy]
    exact hm m (diagonal x) (diagonal y) (Matrix.posSemidef_diagonal_iff.mpr hx)
      (Matrix.posSemidef_diagonal_iff.mpr hy) (by rwa [Matrix.trace_diagonal])
      (by rwa [Matrix.trace_diagonal])
  · intro hd m A C hA hC hX hY
    obtain ⟨a, c, _, _, ha, hc, hup⟩ := logdetRate_le_diagonal_nonneg hq hA hC
    refine hup.trans ?_
    rw [logdetRate_diagonal hq ha.nonneg hc.nonneg]
    exact hd m a c ha.nonneg hc.nonneg (ha.sum.trans_le hX) (hc.sum.trans_le hY)

/-- The full covariance criterion for positive power and nonnegative squared
cross gain. The separate coordinate constraints were removed above. -/
theorem covariance_bound_iff (hP : 0 < P) (hq : 0 ≤ q) :
    CovarianceBound P q ↔ 0 ≤ Gaussian.J P q :=
  (covariance_iff_diagonal hq).trans (Gaussian.diagonal_bound_iff hP hq)

/-- Proposition 1 in explicit log-determinant form, with the factor one half
for real inputs. This statement concerns matrices and does not formalize
the Gaussian mutual-information identity or a coding theorem. -/
theorem logdet_bound_iff (hP : 0 < P) (hq : 0 ≤ q) :
    (∀ (m : ℕ) (A C : Matrix (Fin m) (Fin m) ℝ), A.PosSemidef → C.PosSemidef →
      A.trace ≤ m * P → C.trace ≤ m * P →
      ((Real.log (1 + A + q • C).det - Real.log (1 + q • C).det) +
        (Real.log (1 + C + q • A).det - Real.log (1 + q • A).det)) / 2 ≤
          m * Real.log ((P + (1 + q * P)) / (1 + q * P))) ↔
    0 ≤ 1 + Real.log ((P + (1 + q * P)) / (1 + q * P) ^ 3) -
      (1 + 2 * P) / ((1 + q * P) * (P + (1 + q * P))) := by
  refine Iff.trans ?_ (covariance_bound_iff hP hq)
  unfold CovarianceBound
  simp_rw [Gaussian.rate_diag, logdetRate, output, Gaussian.S, Gaussian.B,
    div_le_iff₀ (show (0 : ℝ) < 2 by exact zero_lt_two)]
  simp_rw [mul_assoc, mul_comm (2 : ℝ)]

/-- The positive root in the scalar test also marks the endpoint for arbitrary
covariances. Every positive power passing the logarithmic test lies strictly
below this endpoint. -/
theorem covariance_threshold (hq : 0 < q) (hq' : q < 1/2) :
    ∃ r : ℝ, 0 < r ∧ Gaussian.J r q = 0 ∧
      (∀ x : ℝ, 0 < x → (CovarianceBound x q ↔ x ≤ r)) ∧
      (∀ x : ℝ, 0 < x → 0 ≤ Gaussian.F x q → x < r) := by
  obtain ⟨r, hr, h0, hbound, hstrict⟩ := Gaussian.benchmark_threshold hq hq'
  exact ⟨r, hr, h0, fun x hx => (covariance_iff_diagonal hq.le).trans (hbound x hx), hstrict⟩

end
end TIN.Spectrum
