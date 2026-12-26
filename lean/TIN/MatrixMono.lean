import TIN.MatrixCurve
import TIN.MatrixKL
import TIN.ResidualGram

/-!
# Monotonicity of the joint finite-input gradient

The edge inequalities use symmetric matrices through their three upper
entries. We pass the ordered observations through the block MMSE comparison,
then recover the scalar quadratic-form order with the factor of two from
the real Gaussian gradient.
-/

namespace TIN.MatrixMono

open MeasureTheory Matrix Gram MatrixCurve MatrixContinuity Edges PathIntegral
open Posterior Observation
open scoped MatrixOrder ENNReal

noncomputable section
variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℝ} {P : Mat2} {L R : ℝ}

theorem le_of_psd {a b c a' b' c' : ℝ}
    (hle : PSD (a' - a) (b' - b) (c' - c)) :
    (show Mat2 from !![a,b;b,c]) ≤ !![a',b';b',c'] := by
  apply sub_nonneg.mp
  have he : (show Mat2 from !![a',b';b',c']) - !![a,b;b,c] =
      !![a'-a,b'-b;b'-b,c'-c] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [he]
  exact matrix_psd hle

theorem mono_of_twice (P : Mat2) (p : ι → ℝ) (x : ι → Fin 2 × Fin n → ℝ)
    {a b c a' b' c' : ℝ} (hle : twice P p x !![a,b;b,c] ≤ twice P p x !![a',b';b',c']) :
    let g := gradient P p x a b c
    let g' := gradient P p x a' b' c'
    PSD (g'.a - g.a) (g'.b - g.b) (g'.c - g.c) := by
  let D := twice P p x !![a,b;b,c]
  let D' := twice P p x !![a',b';b',c']
  have hd : (D' - D).PosSemidef := Matrix.le_iff.mp hle
  have he : (D' - D) 1 0 = (D' - D) 0 1 := by simpa using hd.isHermitian.apply 0 1
  intro g g' u v
  have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hd).2 ![u,v]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, he] at hq
  change 0 ≤ (D' 0 0 / 2 - D 0 0 / 2) * u ^ 2 +
    2 * (D' 0 1 / 2 - D 0 1 / 2) * u * v + (D' 1 1 / 2 - D 1 1 / 2) * v ^ 2
  simp [Matrix.sub_apply] at hq
  linarith only [hq]

private theorem atom_mass [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (hp : ∀ i, 0 < p i) (i : ι) : (MatrixKL.law p id).real {i} = p i := by
  classical
  simp [Measure.real, MatrixKL.law, sum_apply, smul_apply,
    Set.indicator, ENNReal.toReal_ofReal (hp i).le]

/-- A monotone covariance expression indexed by H gives the monotone
gradient indexed by the edge parameter M. -/
theorem mono_of_error_order (hP : P.PosDef) (hdiag : P⁻¹ = !![L,0;0,R])
    (p : ι → ℝ) (x : ι → Fin 2 × Fin n → ℝ)
    (horder : ∀ {A A' : Mat2}, A.PosSemidef → A ≤ A' →
      (1 + P * A) * ((n : ℝ) • (P⁻¹ + A)⁻¹ - MatrixCurve.error p x A) * (1 + A * P) ≤
      (1 + P * A') * ((n : ℝ) • (P⁻¹ + A')⁻¹ - MatrixCurve.error p x A') * (1 + A' * P))
    {a b c a' b' c' : ℝ} (hi : interior L R a b c) (hi' : interior L R a' b' c')
    (hle : PSD (a' - a) (b' - b) (c' - c)) :
    let g := gradient P p x a b c
    let g' := gradient P p x a' b' c'
    PSD (g'.a - g.a) (g'.b - g.b) (g'.c - g.c) := by
  have hu := upper_gap hdiag hi.2
  have hv := upper_gap hdiag hi'.2
  have hH := gram_nonneg hP (matrix_pd hi.1).posSemidef.nonneg hu
  exact mono_of_twice P p x
    (horder (Matrix.nonneg_iff_posSemidef.mp hH) (gram_mono hP hu hv (le_of_psd hle)))

variable [Nonempty ι]

/-- A finite prior retains its atom labels even if several points coincide. -/
private theorem order_from_law [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ρ : Measure ι) [IsProbabilityMeasure ρ] (hp : ∀ i, 0 < ρ.real {i})
    (t : ι → Vec (Fin 2 × Fin n)) (hP : P.PosDef)
    (hm : ∀ k l : Fin 2, (∑ i, ρ.real {i} * ∑ j, t i (k,j) * t i (l,j)) = (n : ℝ) * P k l)
    {A A' : Mat2} (hA : A.PosSemidef) (hle : A ≤ A') :
    let p := fun i => ρ.real {i}
    let x := fun i => (t i).ofLp
    (1 + P * A) * ((n : ℝ) • (P⁻¹ + A)⁻¹ - MatrixCurve.error p x A) * (1 + A * P) ≤
    (1 + P * A') * ((n : ℝ) • (P⁻¹ + A')⁻¹ - MatrixCurve.error p x A') * (1 + A' * P) := by
  let ν := ρ.map t
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    (measurable_of_countable t).aemeasurable).mpr inferInstance
  have hν := finite_input_memLp ρ t
  have hmass : ∀ k l : Fin 2, (∑ j : Fin n, ∫ y, y (k,j) * y (l,j) ∂ν) =
      (Fintype.card (Fin n) : ℝ) * P k l := by
    intro k l
    simp_rw [ν, finite_input_second ρ t, Fintype.card_fin, ← hm k l, Finset.mul_sum]
    exact Finset.sum_comm
  have ht := input_memLp ν hν A A'
  let T := blocks Prod.fst ht
  have hT := blocks_ae Prod.fst ht
  have hA' := Matrix.nonneg_iff_posSemidef.mp (hA.nonneg.trans hle)
  have h := block_mmse_order ν hν hP hA hle T hT hmass
  have hold := ResidualGram.block_gram hp t hA Prod.fst (old (block (Fin n) A))
    measurable_fst (old_meas _) (map_old ν (block (Fin n) A) (block (Fin n) A')) T hT
  have hnew := ResidualGram.block_gram hp t hA' Prod.fst (new (block (Fin n) A'))
    measurable_fst (new_meas _) (map_new ν (block_psd (Fin n) hA) (block_mono (Fin n) hle)) T hT
  rw [hold, hnew, Fintype.card_fin] at h
  exact h

/-- The monotonicity field in `PathIntegral.Calculus` for arbitrary finite
inputs with the prescribed unnormalized matrix of block second moments. -/
theorem mono (hP : P.PosDef) (hdiag : P⁻¹ = !![L,0;0,R])
    (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (x : ι → Fin 2 × Fin n → ℝ)
    (hm : ∀ k l : Fin 2, (∑ i, p i * ∑ j, x i (k,j) * x i (l,j)) = (n : ℝ) * P k l)
    {a b c a' b' c' : ℝ} (hi : interior L R a b c) (hi' : interior L R a' b' c')
    (hle : PSD (a' - a) (b' - b) (c' - c)) :
    let g := gradient P p x a b c
    let g' := gradient P p x a' b' c'
    PSD (g'.a - g.a) (g'.b - g.b) (g'.c - g.c) := by
  let : MeasurableSpace ι := ⊤
  let : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  let ρ := MatrixKL.law p id
  have : IsProbabilityMeasure ρ := MatrixKL.law_prob hp h1 id
  have he : (fun i => ρ.real {i}) = p := funext (atom_mass hp)
  let t : ι → Vec (Fin 2 × Fin n) := fun i => WithLp.toLp 2 (x i)
  have hρ : ∀ i, 0 < ρ.real {i} := by simpa only [ρ, atom_mass hp] using hp
  have hmass : ∀ k l : Fin 2, (∑ i, ρ.real {i} * ∑ j, t i (k,j) * t i (l,j)) =
      (n : ℝ) * P k l := by
    simp only [ρ, atom_mass hp]
    exact hm
  refine mono_of_error_order hP hdiag p x ?_ hi hi' hle
  intro A A' hA hle'
  have h := order_from_law ρ hρ t hP hmass hA hle'
  dsimp only at h
  rw [he] at h
  exact h

end
end TIN.MatrixMono
