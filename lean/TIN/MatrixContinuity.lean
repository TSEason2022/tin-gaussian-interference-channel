import TIN.MatrixMI
import TIN.Observation
import TIN.PathIntegral
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-!
# Continuity of the joint deficit at singular signal matrices

The log-likelihood bound in the noise coordinates is independent of the
constellation. Dominated convergence gives continuity in arbitrary means,
including coincident means. The positive square root is continuous on the
entire closed cone. Only the upper gap must remain positive definite.
-/

namespace TIN.MatrixContinuity

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Matrix Gram MatrixMI
open scoped MatrixOrder

private theorem nonzero_pair {x : Fin 2 → ℝ} (hx : x ≠ 0) :
    x 0 ≠ 0 ∨ x 1 ≠ 0 := by
  by_contra! h
  apply hx
  funext i
  fin_cases i
  · exact h.1
  · exact h.2

/-- A two-dimensional positive-definiteness test, useful along smooth
curves of symmetric matrices. -/
theorem posDef_of_trace_det {A : Mat2} (h : A.IsHermitian)
    (hd : 0 < A.det) (ht : 0 < A.trace) : A.PosDef := by
  have hab : A 1 0 = A 0 1 := by simpa using h.apply 0 1
  rw [Matrix.det_fin_two, hab] at hd
  rw [Matrix.trace_fin_two] at ht
  have ha : 0 < A 0 0 := by
    by_contra! hna
    have hc : 0 < A 1 1 := by linarith only [ht, hna]
    nlinarith only [hd, mul_nonpos_of_nonpos_of_nonneg hna hc.le, sq_nonneg (A 0 1)]
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨h, fun x hx => ?_⟩
  simp only [dotProduct, mulVec, Fin.sum_univ_two, star_trivial, hab]
  by_cases h1 : x 1 = 0
  · have h0 := (nonzero_pair hx).resolve_right (not_not.mpr h1)
    rw [h1]
    nlinarith only [mul_pos ha (sq_pos_of_ne_zero h0)]
  · apply pos_of_mul_pos_right _ ha.le
    linarith only [mul_pos hd (sq_pos_of_ne_zero h1),
      sq_nonneg (A 0 0 * x 0 + A 0 1 * x 1)]

theorem eventually_posDef {A : ℝ → Mat2} {t : ℝ}
    (hc : ContinuousAt A t) (hs : ∀ᶠ u in 𝓝 t, (A u).IsHermitian)
    (hp : (A t).PosDef) : ∀ᶠ u in 𝓝 t, (A u).PosDef := by
  have hd : ContinuousAt (fun u => (A u).det) t :=
    (continuous_id.matrix_det).continuousAt.comp hc
  have ht : ContinuousAt (fun u => (A u).trace) t :=
    (continuous_id.matrix_trace).continuousAt.comp hc
  filter_upwards [hs, hd.eventually (lt_mem_nhds hp.det_pos),
    ht.eventually (lt_mem_nhds hp.trace_pos)] with u hu hdu htu
  exact posDef_of_trace_det hu hdu htu

section Information

variable {ι E : Type*} [Fintype ι] [Nonempty ι] {p : ι → ℝ}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- No separation of the atoms, injectivity or rank condition is required. -/
theorem continuous_info (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) :
    Continuous (information (E := E) p) := by
  unfold information
  refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
  refine continuous_of_dominated (F := fun a : ι → E => infoDensity p a i)
    (bound := fun z : E => ‖z‖^2/2 + |Real.log (p i)|)
    (fun a => (density_continuous hp a i).aestronglyMeasurable)
    (fun a => ae_of_all _ (density_bound hp h1 a i))
    ((EntropyKL.stdGaussian_power.1.div_const 2).add (integrable_const _)) ?_
  refine ae_of_all _ fun z => ?_
  unfold infoDensity
  refine continuous_const.sub (Continuous.log ?_ (fun a => (mix_pos hp a _).ne'))
  unfold mix likelihood
  fun_prop

theorem continuous_matrixInfo {m n : Type*} [Fintype m] [Fintype n]
    (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (x : ι → n → ℝ) :
    Continuous (matrixInfo (m := m) p x) := by
  apply (continuous_info hp h1).comp (f := fun A : Matrix m n ℝ => means A x)
  exact continuous_pi fun i =>
    (PiLp.continuous_toLp 2 _).comp (continuous_id.matrix_mulVec continuous_const)

open scoped Matrix.Norms.L2Operator in
/-- The relative topology of the full positive semidefinite cone includes
all rank-deficient signal matrices. -/
theorem continuousOn_sqrt {m : Type*} [Fintype m] [DecidableEq m] :
    ContinuousOn CFC.sqrt {A : Matrix m m ℝ | 0 ≤ A} :=
  CFC.continuousOn_sqrt

theorem continuous_block (J : Type*) [Fintype J] [DecidableEq J] :
    Continuous (fun H : Mat2 => Observation.block J H) := by
  apply continuous_matrix
  rintro ⟨i, j⟩ ⟨k, l⟩
  simp only [Observation.block, Matrix.kronecker_apply]
  exact (continuous_id.matrix_elem i k).mul continuous_const

variable {n : ℕ}

/-- The lifted white Gaussian channel information as a function of H. -/
theorem continuousOn_block_info (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    (x : ι → Fin 2 × Fin n → ℝ) :
    ContinuousOn (fun H : Mat2 =>
      matrixInfo p x (Observation.block (Fin n) (CFC.sqrt H))) {H | 0 ≤ H} :=
  ((continuous_matrixInfo hp h1 x).comp (continuous_block (Fin n))).comp_continuousOn
    continuousOn_sqrt

end Information

section Boundary

open Edges PathIntegral
open scoped Matrix.Norms.Operator

variable {A P : Mat2} {I : Mat2 → ℝ}

/-- Continuity within the physical domain. The derivative of the resolvent
requires the upper gap to be nonsingular, without inverting A. -/
theorem deficit_limit {α : Type*} {l : Filter α} {T : α → Mat2}
    (n : ℕ) (hP : P.PosDef) (hA : 0 ≤ A) (hgap : (P⁻¹ - A).PosDef)
    (hI : ContinuousOn I {H | 0 ≤ H}) (hc : Tendsto T l (𝓝 A))
    (hs : ∀ᶠ u in l, 0 ≤ T u) :
    Tendsto (fun u => deficit n P I (T u)) l (𝓝 (deficit n P I A)) := by
  have hg : Tendsto (fun u => P⁻¹ - T u) l (𝓝 (P⁻¹ - A)) :=
    tendsto_const_nhds.sub hc
  have hd := (continuous_id.matrix_det.tendsto (P⁻¹ - A)).comp hg
  have ht := (continuous_id.matrix_trace.tendsto (P⁻¹ - A)).comp hg
  have hu : ∀ᶠ u in l, (P⁻¹ - T u).PosDef := by
    filter_upwards [hs, hd.eventually (lt_mem_nhds hgap.det_pos),
      ht.eventually (lt_mem_nhds hgap.trace_pos)] with u hsu hdu htu
    exact posDef_of_trace_det
      (hP.inv.isHermitian.sub (Matrix.nonneg_iff_posSemidef.mp hsu).isHermitian) hdu htu
  have hm := gram_nonneg hP hA hgap
  have hH : Tendsto (fun u => gram P (T u)) l (𝓝 (gram P A)) :=
    (gram_deriv hP hgap).continuousAt.tendsto.comp hc
  have hH' : Tendsto (fun u => gram P (T u)) l (𝓝[{H | 0 ≤ H}] (gram P A)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hH, ?_⟩
    filter_upwards [hs, hu] with u hsu huu
    exact gram_nonneg hP hsu huu
  obtain ⟨_, href, _⟩ := reference_deriv hP hm
  exact (tendsto_const_nhds.mul (href.continuousAt.tendsto.comp hH)).sub
    ((hI (gram P A) hm).tendsto.comp hH')

private theorem hermitian (a b c : ℝ) : (show Mat2 from !![a,b;b,c]).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem quadratic (a b c : ℝ) (x : Fin 2 → ℝ) :
    star x ⬝ᵥ ((show Mat2 from !![a,b;b,c]) *ᵥ x) =
      a * x 0 ^ 2 + 2 * b * x 0 * x 1 + c * x 1 ^ 2 := by
  simp [dotProduct, mulVec, Fin.sum_univ_two]
  ring

theorem matrix_psd {a b c : ℝ} (h : PSD a b c) : 0 ≤ (show Mat2 from !![a,b;b,c]) := by
  refine Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨hermitian a b c, fun x => ?_⟩)
  rw [quadratic]
  exact h _ _

theorem matrix_pd {a b c : ℝ} (h : PD a b c) : (show Mat2 from !![a,b;b,c]).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hermitian a b c, fun x hx => ?_⟩
  rw [quadratic]
  exact h _ _ (nonzero_pair hx)


variable {L R : ℝ}

/-- Convert the strict upper quadratic-form bound into the open gap
needed by the resolvent. -/
theorem upper_gap {a b c : ℝ} (hdiag : P⁻¹ = !![L,0;0,R])
    (h : PD (L - a) (-b) (R - c)) : (P⁻¹ - !![a,b;b,c]).PosDef := by
  have he : P⁻¹ - !![a,b;b,c] = !![L-a,-b;-b,R-c] := by
    rw [hdiag]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [he]
  exact matrix_pd h

/-- The regularized vertex converges to the original vertex, including a
singular lower endpoint. This lemma takes any continuous information
functional on the closed positive semidefinite cone. -/
theorem boundary_of_continuous (n : ℕ) (hP : P.PosDef) (hdiag : P⁻¹ = !![L,0;0,R])
    (hI : ContinuousOn I {H | 0 ≤ H}) (v : Vertex) (hv : PSD v.a v.b v.c)
    (hu : PD (L-v.a) (-v.b) (R-v.c)) :
    Tendsto (fun ε => regular (fun a b c => deficit n P I !![a,b;b,c]) ε v)
      (𝓝[>] 0) (𝓝 (deficit n P I !![v.a,v.b;v.b,v.c])) := by
  let A : Mat2 := !![v.a,v.b;v.b,v.c]
  let T := fun ε : ℝ => (1-ε) • A + ε • (1 : Mat2)
  have hA : 0 ≤ A := matrix_psd hv
  have hg : (P⁻¹ - A).PosDef := upper_gap hdiag hu
  have hc : Tendsto T (𝓝[>] 0) (𝓝 A) := by
    have hc' : Continuous T := by unfold T; fun_prop
    have h0 : T 0 = A := by simp [T]
    exact tendsto_nhdsWithin_of_tendsto_nhds (h0 ▸ hc'.tendsto 0)
  have hs : ∀ᶠ ε in 𝓝[>] 0, 0 ≤ T ε := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
    exact (((Matrix.nonneg_iff_posSemidef.mp hA).smul (sub_nonneg.mpr hε.2.le)).add
      (Matrix.PosSemidef.one.smul hε.1.le)).nonneg
  refine (deficit_limit n hP hA hg hI hc hs).congr' (Eventually.of_forall fun ε => ?_)
  unfold regular
  apply congrArg (deficit n P I)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [T, A, Edges.mix]

variable {ι : Type*} [Fintype ι] [Nonempty ι] {p : ι → ℝ} {n : ℕ}

/-- Joint deficit for a finite input on two length-n blocks. -/
def joint (P : Mat2) (p : ι → ℝ) (x : ι → Fin 2 × Fin n → ℝ) (a b c : ℝ) : ℝ :=
  deficit n P (fun H => matrixInfo p x (Observation.block (Fin n) (CFC.sqrt H))) !![a,b;b,c]

/-- The boundary field of PathIntegral.Calculus for the finite-input joint
deficit. No interior derivative or monotonicity hypothesis is used here. -/
theorem boundary (hP : P.PosDef) (hdiag : P⁻¹ = !![L,0;0,R])
    (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (x : ι → Fin 2 × Fin n → ℝ) :
    ∀ v : Vertex, PSD v.a v.b v.c → PD (L-v.a) (-v.b) (R-v.c) →
      Tendsto (fun ε => regular (joint P p x) ε v) (𝓝[>] 0)
        (𝓝 (joint P p x v.a v.b v.c)) :=
  boundary_of_continuous n hP hdiag (continuousOn_block_info hp h1 x)

end Boundary

end
end TIN.MatrixContinuity
