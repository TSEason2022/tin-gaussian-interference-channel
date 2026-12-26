import TIN.Martingale
import TIN.Gram
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Tactic.Ring

/-!
# Coupling ordered Gaussian observations

For every ordered pair of positive semidefinite Grams, the two canonical
information-form channels have a common realization using independent
Gaussian increments. A linear residual independent of the sum recovers
the earlier observation from the later one. The regression proof factors
through the range of the larger Gram and permits both Grams to be singular.

The block lift acts on all symbols of each codeword. Its adjoint under the
trace pairing is the unnormalized block trace. We give its action on L²
representatives in the form used by the martingale argument.
-/

namespace TIN.Observation
open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "V" => EuclideanSpace ℝ ι
local notation "M" => Matrix ι ι ℝ

/-- Independent old noise and fresh increment, indexed by the initial and final Grams. -/
def noisePair (H H' : M) : Measure (V × V) :=
  (multivariateGaussian 0 H).prod (multivariateGaussian 0 (H'-H))

instance noisePair_prob (H H' : M) : IsProbabilityMeasure (noisePair H H') := by
  unfold noisePair
  infer_instance

def total (p : V × V) : V := p.1+p.2

def residual (H H' : M) (p : V × V) : V :=
  p.1 - toEuclideanCLM (𝕜 := ℝ) (H * H'⁻¹) (total p)

def read (H : M) (t n : V) : V := toEuclideanCLM (𝕜 := ℝ) H t + n

omit [DecidableEq ι] in
theorem measurable_total : Measurable (total (ι := ι)) :=
  measurable_fst.add measurable_snd

theorem measurable_residual (H H' : M) : Measurable (residual H H') := by
  unfold residual total
  fun_prop

variable {H H' : Matrix ι ι ℝ}

theorem read_split (h : H'.PosDef) (H : M) (t : V) (p : V × V) :
    read H t p.1 = toEuclideanCLM (𝕜 := ℝ) (H * H'⁻¹) (read H' t (total p)) +
      residual H H' p := by
  have he : H * H'⁻¹ * H' = H := by
    rw [mul_assoc, Matrix.nonsing_inv_mul H' ((Matrix.isUnit_iff_isUnit_det _).mp h.isUnit),
      mul_one]
  unfold read residual
  rw [map_add, ← mul_apply_eq_comp, ← map_mul, he]
  abel

theorem read_increment (H H' : M) (t : V) (p : V × V) :
    read H' t (total p) = read H t p.1 + read (H'-H) t p.2 := by
  simp only [read, total, map_sub, _root_.sub_apply]
  abel

theorem map_total (hH : H.PosSemidef) (hle : H ≤ H') :
    (noisePair H H').map total = multivariateGaussian 0 H' := by
  have h' := Matrix.nonneg_iff_posSemidef.mp (hH.nonneg.trans hle)
  apply Measure.ext_of_charFun
  funext t
  unfold noisePair total
  rw [charFun_map_add_prod_eq_mul, Pi.mul_apply,
    charFun_multivariateGaussian hH, charFun_multivariateGaussian (Matrix.le_iff.mp hle),
    charFun_multivariateGaussian h', ← Complex.exp_add]
  simp only [inner_zero_right, Matrix.sub_mulVec, dotProduct_sub, Complex.ofReal_sub, Complex.ofReal_zero]
  congr 1
  ring


/-- The characteristic function of a linear image of the two independent noises
at a frequency with pullback (a,b). This form avoids any density assumption. -/
private theorem pair_char {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (hH : H.PosSemidef) (hle : H ≤ H') (X : V × V → E) (hX : Measurable X)
    (t : E) (a b : V) (h : ∀ p, ⟪X p,t⟫ = ⟪p.1,a⟫ + ⟪p.2,b⟫) :
    charFun ((noisePair H H').map X) t =
    Complex.exp (-(↑(⟪a, toEuclideanCLM (𝕜 := ℝ) H a⟫ + ⟪b, toEuclideanCLM (𝕜 := ℝ) (H'-H) b⟫) : ℂ)/2) := by
  have ht : charFun ((noisePair H H').map X) t =
      charFun ((noisePair H H').map (toLp 2)) (toLp 2 (a,b)) := by
    rw [charFun_apply, charFun_apply,
      integral_map hX.aemeasurable (by fun_prop),
      integral_map (by fun_prop) (by fun_prop)]
    simp only [prod_inner_apply, h]
  rw [ht, noisePair, charFun_prod, charFun_multivariateGaussian hH,
    charFun_multivariateGaussian (Matrix.le_iff.mp hle), ← Complex.exp_add]
  simp only [inner_zero_right, inner_toEuclideanCLM,
    Complex.ofReal_zero, Complex.ofReal_add]
  congr 1
  ring

private theorem symm_bilin (h : H.PosSemidef) (u v : V) :
    ⟪u,toEuclideanCLM (𝕜 := ℝ) H v⟫ = ⟪v,toEuclideanCLM (𝕜 := ℝ) H u⟫ := by
  have ha : IsSelfAdjoint (toEuclideanCLM (𝕜 := ℝ) H) := h.nonneg.isSelfAdjoint.map _
  rw [← ContinuousLinearMap.adjoint_inner_left, ha.adjoint_eq, real_inner_comm]

private theorem quadratic_add (h : H.PosSemidef) (u v : V) :
    ⟪u+v,toEuclideanCLM (𝕜 := ℝ) H (u+v)⟫ =
    ⟪u,toEuclideanCLM (𝕜 := ℝ) H u⟫ + ⟪v,toEuclideanCLM (𝕜 := ℝ) H v⟫ + 2 * ⟪u,toEuclideanCLM (𝕜 := ℝ) H v⟫ := by
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, symm_bilin h v u]
  ring

/-- Orthogonality of the noise residual and the precision-weighted sum.
The hypothesis on A needs no inverse when H' is singular. -/
private theorem mixed_zero {A : V →L[ℝ] V}
    (ha : ∀ t, A (toEuclideanCLM (𝕜 := ℝ) H' t) = toEuclideanCLM (𝕜 := ℝ) H t) (x y : V) :
    ⟪x - ContinuousLinearMap.adjoint A x, toEuclideanCLM (𝕜 := ℝ) H y⟫ +
    ⟪-ContinuousLinearMap.adjoint A x, toEuclideanCLM (𝕜 := ℝ) (H'-H) y⟫ = 0 := by
  rw [inner_sub_left, inner_neg_left, map_sub, _root_.sub_apply, inner_sub_right,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left, ha]
  ring

/-- Gaussian regression for any linear factor through the total covariance.
Both the first observation noise and the increment can be singular. -/
theorem residual_indep_of_factor (hH : H.PosSemidef) (hle : H ≤ H')
    (A : V →L[ℝ] V) (ha : ∀ t, A (toEuclideanCLM (𝕜 := ℝ) H' t) = toEuclideanCLM (𝕜 := ℝ) H t) :
    IndepFun (fun p : V × V => p.1 - A (total p)) total (noisePair H H') := by
  let W : V × V → V := fun p => p.1 - A (total p)
  have hw : Measurable W := measurable_fst.sub (A.measurable.comp measurable_total)
  apply (indepFun_iff_charFun_prod hw.aemeasurable measurable_total.aemeasurable).2
  intro t
  let x := t.ofLp.1
  let y := t.ofLp.2
  let z := ContinuousLinearMap.adjoint A x
  have hwx (p : V × V) : ⟪W p,x⟫ = ⟪p.1,x-z⟫ + ⟪p.2,-z⟫ := by
    simp only [W, z, inner_sub_left, inner_sub_right, inner_neg_right,
      ContinuousLinearMap.adjoint_inner_right, total, map_add, inner_add_left]
    ring
  have hsy (p : V × V) : ⟪total p,y⟫ = ⟪p.1,y⟫ + ⟪p.2,y⟫ :=
    inner_add_left _ _ _
  have hwy (p : V × V) :
      ⟪toLp 2 (W p,total p),t⟫ = ⟪p.1,x-z+y⟫ + ⟪p.2,-z+y⟫ := by
    rw [prod_inner_apply]
    change ⟪W p,x⟫ + ⟪total p,y⟫ = _
    rw [hwx, hsy, inner_add_right, inner_add_right]
    ring
  have hpair : Measurable (fun p => toLp 2 (W p, total p)) := by unfold total; fun_prop
  rw [pair_char hH hle _ hpair t _ _ hwy,
    pair_char hH hle W hw x _ _ hwx,
    pair_char hH hle total measurable_total y _ _ hsy,
    ← Complex.exp_add]
  have hmix : ⟪x-z,toEuclideanCLM (𝕜 := ℝ) H y⟫ + ⟪-z,toEuclideanCLM (𝕜 := ℝ) (H'-H) y⟫ = 0 :=
    mixed_zero ha x y
  rw [quadratic_add hH, quadratic_add (Matrix.le_iff.mp hle)]
  have hm := congrArg Complex.ofReal hmix
  simp only [Complex.ofReal_add, Complex.ofReal_zero] at hm
  push_cast
  congr 1
  rw [eq_neg_of_add_eq_zero_left hm]
  ring

theorem residual_indep (hH : H.PosSemidef) (hle : H ≤ H') (hp : H'.PosDef) :
    IndepFun (residual H H') total (noisePair H H') := by
  refine residual_indep_of_factor hH hle (toEuclideanCLM (𝕜 := ℝ) (H * H'⁻¹)) ?_
  intro t
  rw [← mul_apply_eq_comp, ← map_mul, mul_assoc,
    Matrix.nonsing_inv_mul H' ((Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit), mul_one]

/-- For any smaller nonnegative Gram matrix, its kernel contains that of
the larger one. No invertibility is needed. -/
theorem ker_mono (hH : H.PosSemidef) (hle : H ≤ H') (x : V)
    (hx : toEuclideanCLM (𝕜 := ℝ) H' x = 0) : toEuclideanCLM (𝕜 := ℝ) H x = 0 := by
  have h0 : H' *ᵥ x.ofLp = 0 := congrArg ofLp hx
  have h1 := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg x.ofLp
  rw [Matrix.sub_mulVec, h0, zero_sub, dotProduct_neg] at h1
  have h2 := le_antisymm (neg_nonneg.mp h1) (hH.dotProduct_mulVec_nonneg x.ofLp)
  exact congrArg (toLp 2) (hH.dotProduct_mulVec_zero_iff.mp h2)

/-- A linear regression coefficient exists even if H' has no inverse.
Construct it first on the range of H', then extend it to the whole space. -/
theorem exists_factor (hH : H.PosSemidef) (hle : H ≤ H') :
    ∃ A : V →L[ℝ] V, ∀ t, A (toEuclideanCLM (𝕜 := ℝ) H' t) =
      toEuclideanCLM (𝕜 := ℝ) H t := by
  let f : V →ₗ[ℝ] V := toEuclideanCLM (𝕜 := ℝ) H'
  let g : V →ₗ[ℝ] V := toEuclideanCLM (𝕜 := ℝ) H
  obtain ⟨r, hr⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨A, hA⟩ := (g.comp r).exists_extend
  refine ⟨A.toContinuousLinearMap, fun t => ?_⟩
  have ha : A (f t) = g (r (f.rangeRestrict t)) := LinearMap.congr_fun hA (f.rangeRestrict t)
  have hb : f (r (f.rangeRestrict t)) = f t :=
    congrArg Subtype.val (LinearMap.congr_fun hr (f.rangeRestrict t))
  have he : g (r (f.rangeRestrict t) - t) = 0 :=
    ker_mono hH hle _ (show f (r (f.rangeRestrict t) - t) = 0 by rw [map_sub, hb, sub_self])
  rw [map_sub] at he
  exact ha.trans (sub_eq_zero.mp he)

/-- A single Gaussian innovation independent of the total noise suffices
to generate the earlier observation, including singular terminal Grams. -/
theorem regression (hH : H.PosSemidef) (hle : H ≤ H') :
    ∃ A : V →L[ℝ] V, ∃ W : V × V → V, Measurable W ∧ IndepFun W total (noisePair H H') ∧
      ∀ t p, read H t p.1 = A (read H' t (total p)) + W p := by
  obtain ⟨A, hA⟩ := exists_factor hH hle
  refine ⟨A, fun p => p.1 - A (total p), measurable_fst.sub (A.measurable.comp measurable_total),
    residual_indep_of_factor hH hle A hA, ?_⟩
  intro t p
  unfold read
  rw [map_add, hA, add_assoc, add_sub_cancel]

/-- The square-root observation used in the Gaussian mutual information. -/
def whiteRead (H : M) (t z : V) : V := toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt H) t + z

/-- Applying the same positive square root again gives the information-form
observation exactly, with no inverse or determinant of H. -/
theorem read_from_white (hH : H.PosSemidef) (t z : V) :
    toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt H) (whiteRead H t z) =
      read H t (toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt H) z) := by
  rw [whiteRead, map_add, ← mul_apply_eq_comp, ← map_mul,
    CFC.sqrt_mul_sqrt_self H hH.nonneg, read]

theorem white_map (H : M) :
    (stdGaussian V).map (toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt H)) = multivariateGaussian 0 H := by
  simp [multivariateGaussian]

theorem map_white_read (hH : H.PosSemidef) (t : V) :
    ((stdGaussian V).map (whiteRead H t)).map (toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt H)) =
      (multivariateGaussian 0 H).map (read H t) := by
  rw [Measure.map_map (by fun_prop) (by unfold whiteRead; fun_prop), ← white_map H,
    Measure.map_map (by unfold read; fun_prop) (by fun_prop)]
  exact congrArg (fun f => Measure.map f (stdGaussian V)) (funext (read_from_white hH t))


section Joint

variable (μ : Measure (EuclideanSpace ℝ ι))

theorem map_old_noise (H H' : M) :
    (μ.prod (noisePair H H')).map (fun p => (p.1,p.2.1)) =
      μ.prod (multivariateGaussian 0 H) := by
  change (μ.prod (noisePair H H')).map (Prod.map id Prod.fst) = _
  rw [← Measure.map_prod_map μ _ measurable_id measurable_fst, Measure.map_id, noisePair,
    Measure.map_fst_prod, measure_univ, one_smul]

theorem map_new_noise (hH : H.PosSemidef) (hle : H ≤ H') :
    (μ.prod (noisePair H H')).map (fun p => (p.1,total p.2)) =
      μ.prod (multivariateGaussian 0 H') := by
  change (μ.prod (noisePair H H')).map (Prod.map id total) = _
  rw [← Measure.map_prod_map μ _ measurable_id measurable_total, Measure.map_id, map_total hH hle]

/-- The earlier joint input and observation law is unchanged in the coupling. -/
theorem map_old (H H' : M) :
    (μ.prod (noisePair H H')).map (fun p => (p.1,read H p.1 p.2.1)) =
      (μ.prod (multivariateGaussian 0 H)).map (fun p => (p.1,read H p.1 p.2)) := by
  rw [← map_old_noise μ H H', Measure.map_map (by unfold read; fun_prop) (by fun_prop)]
  rfl

/-- The later joint law is also the prescribed channel law, including singular H'. -/
theorem map_new (hH : H.PosSemidef) (hle : H ≤ H') :
    (μ.prod (noisePair H H')).map (fun p => (p.1,read H' p.1 (total p.2))) =
      (μ.prod (multivariateGaussian 0 H')).map (fun p => (p.1,read H' p.1 p.2)) := by
  rw [← map_new_noise μ hH hle, Measure.map_map (by unfold read; fun_prop)
    (by unfold total; fun_prop)]
  rfl

variable [IsProbabilityMeasure μ]

theorem map_increment (H H' : M) :
    (μ.prod (noisePair H H')).map (fun p => p.2.2) = multivariateGaussian 0 (H'-H) := by
  change (μ.prod (noisePair H H')).map (Prod.snd ∘ Prod.snd) = _
  rw [← Measure.map_map measurable_snd measurable_snd, Measure.map_snd_prod,
    measure_univ, one_smul, noisePair, Measure.map_snd_prod, measure_univ, one_smul]

/-- The fresh noise is independent of both the input and the old observation. -/
theorem increment_indep (H H' : M) :
    IndepFun (fun p => (p.1,read H p.1 p.2.1)) (fun p => p.2.2) (μ.prod (noisePair H H')) := by
  let f : V × V → V × V := fun p => (p.1,read H p.1 p.2)
  have hf : Measurable f := by unfold f read; fun_prop
  have hi := indepFun_prod (μ := μ.prod (multivariateGaussian 0 H))
    (ν := multivariateGaussian 0 (H'-H)) hf measurable_id
  apply (indepFun_iff_map_prod_eq_prod_map_map (by unfold read; fun_prop) (by fun_prop)).2
  rw [noisePair, ← Measure.prodAssoc_prod,
    Measure.map_map (by unfold read; fun_prop) MeasurableEquiv.prodAssoc.measurable,
    Measure.map_map (by unfold read; fun_prop) MeasurableEquiv.prodAssoc.measurable,
    Measure.map_map (by fun_prop) MeasurableEquiv.prodAssoc.measurable]
  exact (indepFun_iff_map_prod_eq_prod_map_map (hf.comp measurable_fst).aemeasurable
    measurable_snd.aemeasurable).1 hi

end Joint
/-- Coordinate means of the zero-mean information noise. -/
theorem noise_mean (H : M) (i : ι) :
    (∫ z, z i ∂multivariateGaussian 0 H) = 0 := by
  change (∫ z, (EuclideanSpace.proj (𝕜 := ℝ) i) z ∂multivariateGaussian 0 H) = _
  rw [(EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_id_comm IsGaussian.integrable_id,
    integral_id_multivariateGaussian, map_zero]

theorem noise_second (hH : H.PosSemidef) (i k : ι) :
    (∫ z, z i * z k ∂multivariateGaussian 0 H) = H i k := by
  simpa only [ProbabilityTheory.covariance, noise_mean, sub_zero] using
    (covariance_eval_multivariateGaussian (μ := 0) hH i k)

section Block
open scoped Kronecker
variable (J : Type*) [DecidableEq J]

/-- The blockwise action of H on a stack of length-|J| codewords. -/
def block (H : M) : Matrix (ι × J) (ι × J) ℝ := H ⊗ₖ (1 : Matrix J J ℝ)

omit [Fintype ι] [DecidableEq ι] in
theorem block_psd (hH : H.PosSemidef) : (block J H).PosSemidef :=
  hH.kronecker Matrix.PosSemidef.one

omit [Fintype ι] [DecidableEq ι] in
theorem block_sub (H H' : M) : block J (H' - H) = block J H' - block J H := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [block, sub_mul]

omit [Fintype ι] [DecidableEq ι] in
theorem block_mono (hle : H ≤ H') : block J H ≤ block J H' := by
  rw [Matrix.le_iff, ← block_sub]
  exact block_psd J (Matrix.le_iff.mp hle)

/-- The map M ↦ (I - M Π)⁻¹ M followed by the block lift gives exactly the
ordered pair required by the Gaussian construction above. -/
theorem ordered_grams {P B D : Matrix ι ι ℝ} (hP : P.PosDef) (hB : 0 ≤ B)
    (hu : (P⁻¹ - B).PosDef) (hv : (P⁻¹ - D).PosDef) (hle : B ≤ D) :
    (block J (Gram.gram P B)).PosSemidef ∧
      block J (Gram.gram P B) ≤ block J (Gram.gram P D) :=
  ⟨block_psd J (Matrix.nonneg_iff_posSemidef.mp (Gram.gram_nonneg hP hB hu)),
   block_mono J (Gram.gram_mono hP hu hv hle)⟩

variable [Fintype J]

theorem block_apply (H : M) (t : EuclideanSpace ℝ (ι × J)) (i : ι) (j : J) :
    toEuclideanCLM (𝕜 := ℝ) (block J H) t (i,j) = ∑ k, H i k * t (k,j) := by
  change ((block J H) *ᵥ t.ofLp) (i,j) = _
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, block,
    Matrix.one_apply]

/-- Block traces have the unnormalized factor |J|, even with singular H. -/
theorem block_noise_trace (hH : H.PosSemidef) (i k : ι) :
    (∑ j : J, ∫ z, z (i,j) * z (k,j) ∂multivariateGaussian 0 (block J H)) =
      Fintype.card J * H i k := by
  simp_rw [noise_second (block_psd J hH)]
  simp [block]

omit [DecidableEq ι] in
theorem block_gram (A : M) :
    block J (Aᵀ * A) = (block J A)ᵀ * block J A := by
  unfold block
  rw [← conjTranspose_eq_transpose_of_trivial, ← conjTranspose_eq_transpose_of_trivial,
    conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, one_mul]

variable {J}

/-- Unnormalized matrix of traces of the coordinate blocks. -/
def blockTrace (E : Matrix (ι × J) (ι × J) ℝ) : M :=
  Matrix.of fun i k => ∑ j, E (i,j) (k,j)

omit [DecidableEq ι] in
theorem block_pairing (E : Matrix (ι × J) (ι × J) ℝ) (X : M) :
    Gram.pairing E (block J X) = Gram.pairing (blockTrace E) X := by
  simp [Gram.pairing, Matrix.trace, Matrix.mul_apply, block, blockTrace, Fintype.sum_prod_type,
    Matrix.one_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

open scoped Matrix.Norms.Operator
variable (J)

def blockCLM : M →L[ℝ] Matrix (ι × J) (ι × J) ℝ :=
  LinearMap.toContinuousLinearMap
    ({ toFun := block J
       map_add' := fun A B => add_kronecker A B _
       map_smul' := fun c A => smul_kronecker c A _ } : M →ₗ[ℝ] Matrix (ι × J) (ι × J) ℝ)

omit [DecidableEq ι] in
theorem block_deriv {T : ℝ → Matrix ι ι ℝ} {X : Matrix ι ι ℝ} {t : ℝ}
    (hT : HasDerivAt T X t) : HasDerivAt (block J ∘ T) (block J X) t :=
  (blockCLM (ι := ι) J).hasFDerivAt.comp_hasDerivAt t hT

end Block

section L2
variable (J : Type*) [Fintype J]

/-- Coordinate projection onto a single codeword. -/
def blockProj (i : ι) : EuclideanSpace ℝ (ι × J) →L[ℝ] EuclideanSpace ℝ J :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun x => toLp 2 fun j => x (i,j)
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } :
       EuclideanSpace ℝ (ι × J) →ₗ[ℝ] EuclideanSpace ℝ J)

omit [DecidableEq ι] in
@[simp] theorem blockProj_apply (i : ι) (x : EuclideanSpace ℝ (ι × J)) (j : J) :
    blockProj J i x j = x (i,j) := rfl

variable {J} [DecidableEq J] {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
local notation "W" => EuclideanSpace ℝ (ι × J)
local notation "U" => Ω →₂[μ] EuclideanSpace ℝ J

theorem act_L2 (H : M) (T : ι → U) (t : Ω → W)
    (hT : ∀ i, ⇑(T i) =ᵐ[μ] fun ω => blockProj J i (t ω)) (i : ι) :
    ⇑(Martingale.act H T i) =ᵐ[μ] fun ω =>
      blockProj J i (toEuclideanCLM (𝕜 := ℝ) (block J H) (t ω)) := by
  refine (Lp.coeFn_fun_finsetSum Finset.univ (fun k => H i k • T k)).trans ?_
  filter_upwards [ae_all_iff.mpr hT,
    ae_all_iff.mpr (fun k => Lp.coeFn_smul (H i k) (T k))] with ω ht hs
  apply PiLp.ext
  intro j
  change EuclideanSpace.proj (𝕜 := ℝ) j (∑ k, (H i k • T k) ω) = _
  rw [map_sum, blockProj_apply, block_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hs k, Pi.smul_apply, ht k]
  rfl

theorem read_L2 (H : M) (T R N : ι → U) (t n : Ω → W)
    (hT : ∀ i, ⇑(T i) =ᵐ[μ] fun ω => blockProj J i (t ω))
    (hR : ∀ i, ⇑(R i) =ᵐ[μ] fun ω => blockProj J i (read (block J H) (t ω) (n ω)))
    (hN : ∀ i, ⇑(N i) =ᵐ[μ] fun ω => blockProj J i (n ω)) :
    R = Martingale.act H T + N := by
  funext i
  apply Lp.ext
  refine (hR i).trans (Filter.EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
  filter_upwards [act_L2 H T t hT i, hN i] with ω ht hn
  rw [Pi.add_apply, ht, hn, read, map_add]

theorem read_increment_L2 (H H' : M) (T R R' N : ι → U) (t : Ω → W) (p : Ω → W × W)
    (hT : ∀ i, ⇑(T i) =ᵐ[μ] fun ω => blockProj J i (t ω))
    (hR : ∀ i, ⇑(R i) =ᵐ[μ] fun ω => blockProj J i (read (block J H) (t ω) (p ω).1))
    (hR' : ∀ i, ⇑(R' i) =ᵐ[μ] fun ω => blockProj J i (read (block J H') (t ω) (total (p ω))))
    (hN : ∀ i, ⇑(N i) =ᵐ[μ] fun ω => blockProj J i (p ω).2) :
    R' = R + Martingale.act (H' - H) T + N := by
  rw [add_assoc]
  funext i
  apply Lp.ext
  refine (hR' i).trans (Filter.EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
  filter_upwards [hR i, Lp.coeFn_add (Martingale.act (H' - H) T i) (N i),
    act_L2 (H'-H) T t hT i, hN i] with ω hr ha ht hn
  simp only [Pi.add_apply, hr, ha, ht, hn, block_sub]
  rw [read_increment (block J H) (block J H') (t ω) (p ω), map_add]
  simp only [read, map_add]

/-- Canonical L² representatives obtained by projecting a square-integrable stack. -/
def blocks (t : Ω → W) (ht : MemLp t 2 μ) (i : ι) : U :=
  (ht.continuousLinearMap_comp (blockProj J i)).toLp _

omit [DecidableEq ι] [DecidableEq J] in
theorem blocks_ae (t : Ω → W) (ht : MemLp t 2 μ) (i : ι) :
    ⇑(blocks t ht i) =ᵐ[μ] fun ω => blockProj J i (t ω) :=
  (ht.continuousLinearMap_comp (blockProj J i)).coeFn_toLp

theorem read_memLp (H : M) {t n : Ω → W} (ht : MemLp t 2 μ) (hn : MemLp n 2 μ) :
    MemLp (fun ω => read (block J H) (t ω) (n ω)) 2 μ :=
  (ht.continuousLinearMap_comp (toEuclideanCLM (𝕜 := ℝ) (block J H))).add hn

omit [DecidableEq ι] [DecidableEq J] in
theorem gram_L2 (T : ι → U) (t : Ω → W)
    (hT : ∀ i, ⇑(T i) =ᵐ[μ] fun ω => blockProj J i (t ω)) (i k : ι) :
    Matrix.gram ℝ T i k = ∑ j : J, ∫ ω, t ω (i,j) * t ω (k,j) ∂μ := by
  rw [Martingale.blockTrace_coordinates]
  refine Finset.sum_congr rfl fun j _ => integral_congr_ae ?_
  filter_upwards [hT i, hT k] with ω hi hk
  rw [hi, hk, blockProj_apply, blockProj_apply]

theorem noise_gram_L2 (hH : H.PosSemidef) (N : ι → U) (n : Ω → W) (hn : Measurable n)
    (hLaw : μ.map n = multivariateGaussian 0 (block J H))
    (hN : ∀ i, ⇑(N i) =ᵐ[μ] fun ω => blockProj J i (n ω)) :
    Matrix.gram ℝ N = (Fintype.card J : ℝ) • H := by
  ext i k
  rw [gram_L2 N n hN i k, Matrix.smul_apply, smul_eq_mul, ← block_noise_trace J hH, ← hLaw]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_map hn.aemeasurable (by fun_prop)]

theorem orthogonal_L2 (H : M) (ν : Measure W) [IsProbabilityMeasure ν]
    (T N : ι → U) (t n : Ω → W) (ht : Measurable t) (hn : Measurable n)
    (hLaw : μ.map (fun ω => (t ω, n ω)) = ν.prod (multivariateGaussian 0 (block J H)))
    (hT : ∀ i, ⇑(T i) =ᵐ[μ] fun ω => blockProj J i (t ω))
    (hN : ∀ i, ⇑(N i) =ᵐ[μ] fun ω => blockProj J i (n ω)) (i k : ι) :
    ⟪T i, N k⟫ = 0 := by
  rw [L2.inner_def]
  have hs (x y : EuclideanSpace ℝ J) : ⟪x,y⟫ = ∑ j, x j * y j := by
    simp [PiLp.inner_apply, mul_comm]
  have hint (j : J) : Integrable (fun ω => T i ω j * N k ω j) μ :=
    ((Lp.memLp (T i)).continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) j)).integrable_mul
      ((Lp.memLp (N k)).continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) j))
  simp_rw [hs]
  rw [integral_finsetSum _ (fun j _ => hint j)]
  refine Finset.sum_eq_zero fun j _ => ?_
  calc
    _ = ∫ p : W × W, p.1 (i,j) * p.2 (k,j) ∂μ.map (fun ω => (t ω,n ω)) := by
      rw [integral_map (ht.prodMk hn).aemeasurable (by fun_prop)]
      refine integral_congr_ae ?_
      filter_upwards [hT i, hN k] with ω hi hk
      rw [hi, hk, blockProj_apply, blockProj_apply]
    _ = 0 := by
      rw [hLaw, integral_prod_mul (fun x : W => x (i,j)) (fun z : W => z (k,j)),
        noise_mean, mul_zero]


theorem noise_memLp {n : Ω → V} (hn : Measurable n)
    (hLaw : μ.map n = multivariateGaussian 0 H) : MemLp n 2 μ :=
  IsGaussian.memLp_two_id.comp_measurePreserving
    (show MeasurePreserving n μ (multivariateGaussian 0 H) from ⟨hn,hLaw⟩)

theorem noise_marginal (H : M) (ν : Measure W) [IsProbabilityMeasure ν]
    (t n : Ω → W) (ht : Measurable t) (hn : Measurable n)
    (hLaw : μ.map (fun ω => (t ω, n ω)) = ν.prod (multivariateGaussian 0 (block J H))) :
    μ.map n = multivariateGaussian 0 (block J H) := by
  have he := congrArg (Measure.map Prod.snd) hLaw
  rwa [Measure.map_map measurable_snd (ht.prodMk hn), Measure.map_snd_prod, measure_univ,
    one_smul] at he

/-- For a channel with the specified joint input/noise law, the covariance
identity needs only the second moments of the input. Gaussian integrability,
the noise covariance and all cross terms follow from the joint law. -/
theorem covariance_L2 {P : Matrix ι ι ℝ}
    (hP : P.PosDef) (hH : H.PosSemidef) (ν : Measure W) [IsProbabilityMeasure ν]
    (T R : ι → U) (t n : Ω → W) (ht : Measurable t) (hn : Measurable n)
    (hLaw : μ.map (fun ω => (t ω, n ω)) = ν.prod (multivariateGaussian 0 (block J H)))
    (hT : ∀ i, ⇑(T i) =ᵐ[μ] fun ω => blockProj J i (t ω))
    (hR : ∀ i, ⇑(R i) =ᵐ[μ] fun ω => blockProj J i (read (block J H) (t ω) (n ω)))
    {m : MeasurableSpace Ω} (hm : m ≤ m₀) (hRm : ∀ i, AEStronglyMeasurable[m] (R i) μ)
    (hGram : Matrix.gram ℝ T = (Fintype.card J : ℝ) • P) :
    (1 + P * H) * ((Fintype.card J : ℝ) • (P⁻¹ + H)⁻¹ -
      Matrix.gram ℝ (T - Martingale.posterior hm T)) * (1 + H * P) =
    Matrix.gram ℝ (Martingale.estimate P H (Martingale.posterior hm T) R) := by
  have hnm := noise_marginal H ν t n ht hn hLaw
  have hn2 := noise_memLp hn hnm
  let N := blocks n hn2
  have hN := blocks_ae n hn2
  exact Martingale.covariance_estimate hm (Fintype.card J) hP hH T R N hRm
    (read_L2 H T R N t n hT hR hN) hGram (noise_gram_L2 hH N n hn hnm hN)
    (orthogonal_L2 H ν T N t n ht hn hLaw hT hN)

end L2

section White

theorem adjoint_gram (A : M) (hA : Aᵀ * A = H) (t : V) :
    (toEuclideanCLM (𝕜 := ℝ) A).adjoint (toEuclideanCLM (𝕜 := ℝ) A t) =
      toEuclideanCLM (𝕜 := ℝ) H t := by
  have he : (toEuclideanCLM (𝕜 := ℝ) A).adjoint = toEuclideanCLM (𝕜 := ℝ) Aᵀ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (map_star (toEuclideanCLM (𝕜 := ℝ)) A).symm
  rw [he, ← mul_apply_eq_comp, ← map_mul, hA]

/-- Any square channel factor, including a singular one, sends standard
noise under its adjoint to the Gaussian with covariance equal to its Gram. -/
theorem map_adjoint_noise (A : M) (hA : Aᵀ * A = H) :
    (stdGaussian V).map (toEuclideanCLM (𝕜 := ℝ) A).adjoint =
      multivariateGaussian 0 H := by
  let L := toEuclideanCLM (𝕜 := ℝ) A
  have hH : H.PosSemidef := by
    rw [← hA, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  apply Measure.ext_of_charFun
  funext x
  have hc : charFun ((stdGaussian V).map L.adjoint) x = charFun (stdGaussian V) (L x) := by
    rw [charFun_apply, charFun_apply, integral_map L.adjoint.measurable.aemeasurable (by fun_prop)]
    simp only [ContinuousLinearMap.adjoint_inner_left]
  have hx : x ⬝ᵥ H *ᵥ x = ‖L x‖ ^ 2 := by
    rw [← Matrix.inner_toEuclideanCLM, ← adjoint_gram A hA,
      ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  rw [hc, charFun_stdGaussian, charFun_multivariateGaussian hH, hx]
  simp [neg_div]

/-- The joint input and sufficient-statistic law of a white-noise channel
equals the information-form joint law. The input map may have repeated atoms. -/
theorem map_white_joint {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (t : α → V) (ht : Measurable t) (A : M) (hA : Aᵀ * A = H) :
    (ν.prod (stdGaussian V)).map (fun p => (t p.1,
      (toEuclideanCLM (𝕜 := ℝ) A).adjoint (p.2 + toEuclideanCLM (𝕜 := ℝ) A (t p.1)))) =
      ((ν.map t).prod (multivariateGaussian 0 H)).map (fun p => (p.1,read H p.1 p.2)) := by
  rw [← map_adjoint_noise A hA, Measure.map_prod_map ν _ ht (by fun_prop),
    Measure.map_map (by unfold read; fun_prop) (by fun_prop)]
  apply congrArg (fun f => Measure.map f (ν.prod (stdGaussian V)))
  funext p
  simp [read, adjoint_gram A hA, add_comm]

end White

section Finite
variable {K : Type*} [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]

theorem finite_memLp {E : Type*} [NormedAddCommGroup E]
    (ρ : Measure K) [IsProbabilityMeasure ρ] (f : K → E) :
    MemLp f 2 ρ := by
  let := borel E
  let : BorelSpace E := ⟨rfl⟩
  have h : StronglyMeasurable f := stronglyMeasurable_iff_measurable_separable.mpr
    ⟨measurable_of_countable f, (Set.finite_range f).countable.isSeparable⟩
  exact MemLp.of_bound h.aestronglyMeasurable (∑ a, ‖f a‖) (ae_of_all _ fun a =>
    Finset.single_le_sum (f := fun a => ‖f a‖) (fun i _ => norm_nonneg _) (Finset.mem_univ a))

omit [DecidableEq ι] in
theorem finite_input_memLp (ρ : Measure K) [IsProbabilityMeasure ρ] (x : K → V) :
    MemLp id 2 (ρ.map x) := by
  rw [memLp_map_measure_iff measurable_id.aestronglyMeasurable
    (measurable_of_countable x).aemeasurable]
  exact finite_memLp ρ x

omit [DecidableEq ι] in
theorem finite_input_second (ρ : Measure K) [IsProbabilityMeasure ρ] (x : K → V) (i k : ι) :
    (∫ y, y i * y k ∂ρ.map x) = ∑ a : K, ρ.real {a} * (x a i * x a k) := by
  rw [integral_map (measurable_of_countable x).aemeasurable (by fun_prop),
    integral_fintype ((finite_memLp ρ (fun a => x a i * x a k)).integrable one_le_two)]
  simp only [smul_eq_mul]

end Finite
end
end TIN.Observation

