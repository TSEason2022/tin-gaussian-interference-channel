import TIN.MatrixCurve
import TIN.ScalarNormalize

/-!
# Independent finite inputs on the diagonal of the joint deficit

A diagonal channel splits the likelihood and posterior into two factors.
The information is therefore additive. For the cross-error term we only
exchange the first user's transmitted index with its posterior resample.
This preserves the joint mass and reverses the sign of the cross term.
-/

namespace TIN.MatrixDiagonal

open MeasureTheory ProbabilityTheory Matrix MatrixMI Gram Observation
open scoped MatrixOrder RealInnerProductSpace

noncomputable section

variable {ι κ : Type*} {n : ℕ}

abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Both (n : ℕ) := EuclideanSpace ℝ (Fin 2 × Fin n)

def weights (p : ι → ℝ) (q : κ → ℝ) (u : ι × κ) : ℝ := p u.1 * q u.2

def points (x : ι → Vec n) (y : κ → Vec n) (u : ι × κ) (t : Fin 2 × Fin n) : ℝ :=
  if t.1 = 0 then x u.1 t.2 else y u.2 t.2

def stacked (x : ι → Vec n) (y : κ → Vec n) (u : ι × κ) : Both n :=
  WithLp.toLp 2 (points x y u)

abbrev fst (z : Both n) : Vec n := blockProj (Fin n) 0 z
abbrev snd (z : Both n) : Vec n := blockProj (Fin n) 1 z

theorem norm_split (z : Both n) : ‖z‖^2 = ‖fst z‖^2 + ‖snd z‖^2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_two, fst, snd]

theorem split_noise (b : Fin 2) :
    (stdGaussian (Both n)).map (blockProj (Fin n) b) = stdGaussian (Vec n) := by
  apply Measure.ext_of_charFun
  funext t
  let u : Both n := WithLp.toLp 2 fun j => if j.1 = b then t j.2 else 0
  have hu : ‖u‖^2 = ‖t‖^2 := by
    fin_cases b <;>
      simp [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, u]
  have hi (z : Both n) : ⟪blockProj (Fin n) b z, t⟫ = ⟪z,u⟫ := by
    fin_cases b <;>
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type,
        u]
  have he : charFun ((stdGaussian (Both n)).map (blockProj (Fin n) b)) t =
      charFun (stdGaussian (Both n)) u := by
    rw [charFun_apply, charFun_apply,
      integral_map (blockProj (Fin n) b).measurable.aemeasurable (by fun_prop)]
    simp only [hi]
  rw [he, charFun_stdGaussian, charFun_stdGaussian, ← Complex.ofReal_pow,
    ← Complex.ofReal_pow, hu]

variable (x : ι → Vec n) (y : κ → Vec n)

theorem fst_stacked (u : ι × κ) : fst (stacked x y u) = x u.1 := by
  ext t
  simp [fst, stacked, points]

theorem snd_stacked (u : ι × κ) : snd (stacked x y u) = y u.2 := by
  ext t
  simp [snd, stacked, points]

theorem likelihood_split (z : Both n) (u : ι × κ) :
    likelihood (z - stacked x y u) =
    likelihood (fst z - x u.1) * likelihood (snd z - y u.2) := by
  have h₁ : fst (z - stacked x y u) = fst z - x u.1 :=
    (map_sub _ _ _).trans (congrArg (fst z - ·) (fst_stacked x y u))
  have h₂ : snd (z - stacked x y u) = snd z - y u.2 :=
    (map_sub _ _ _).trans (congrArg (snd z - ·) (snd_stacked x y u))
  rw [likelihood, norm_split, h₁, h₂, likelihood, likelihood, ← Real.exp_add]
  congr 1
  ring

variable [Fintype ι] [Fintype κ] {p : ι → ℝ} {q : κ → ℝ}

omit [Fintype ι] [Fintype κ] in
theorem weights_pos (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) (u : ι × κ) :
    0 < weights p q u := mul_pos (hp u.1) (hq u.2)

theorem weights_sum (hp : ∑ i, p i = 1) (hq : ∑ j, q j = 1) :
    ∑ u, weights p q u = 1 := by
  simp only [weights, Fintype.sum_prod_type, ← Finset.mul_sum, hq, mul_one, hp]

theorem mix_split (p : ι → ℝ) (q : κ → ℝ) (z : Both n) :
    mix (weights p q) (stacked x y) z = mix p x (fst z) * mix q y (snd z) := by
  simp only [mix, weights, likelihood_split, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem posterior_split (p : ι → ℝ) (q : κ → ℝ) (z : Both n) (u : ι × κ) :
    posterior (weights p q) (stacked x y) z u =
      posterior p x (fst z) u.1 * posterior q y (snd z) u.2 := by
  simp only [posterior, weights, mix_split, likelihood_split]
  rw [← mul_div_mul_comm]
  ring

/-- The joint posterior pair mass is invariant under a swap in one
user alone. There is no symmetry assumption on either signal law. -/
theorem pairMass_swap (p : ι → ℝ) (q : κ → ℝ) (i k : ι) (j l : κ) :
    pairMass (weights p q) (stacked x y) (i,j) (k,l) =
      pairMass (weights p q) (stacked x y) (k,j) (i,l) := by
  rw [pairMass, pairMass,
    translate (stacked x y (i,j)) (fun z => posterior (weights p q) (stacked x y) z (k,l)),
    translate (stacked x y (k,j)) (fun z => posterior (weights p q) (stacked x y) z (i,l)),
    ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [likelihood_split, posterior, weights]
  ring

private theorem cross_zero (p : ι → ℝ) (q : κ → ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, pairMass (weights p q) (stacked x y) (i,j) (k,l) *
      ((u i - u k) * (v j - v l))) = 0 := by
  let F := fun i k j l => pairMass (weights p q) (stacked x y) (i,j) (k,l) *
    ((u i - u k) * (v j - v l))
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  have he (i k : ι) (l : κ) : F i k j l = -F k i j l := by
    dsimp only [F]
    rw [pairMass_swap x y p q i k j l]
    ring
  have hs : (∑ i, ∑ k, ∑ l, F i k j l) = -(∑ i, ∑ k, ∑ l, F i k j l) := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun l _ => he i k l
  change (∑ i, ∑ k, ∑ l, F i k j l) = 0
  linarith only [hs]

variable [Nonempty ι] [Nonempty κ]

theorem density_split (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) (u : ι × κ) (z : Both n) :
    infoDensity (weights p q) (stacked x y) u z =
      infoDensity p x u.1 (fst z) + infoDensity q y u.2 (snd z) := by
  have h₁ : fst (z + stacked x y u) = fst z + x u.1 :=
    (map_add _ _ _).trans (congrArg (fst z + ·) (fst_stacked x y u))
  have h₂ : snd (z + stacked x y u) = snd z + y u.2 :=
    (map_add _ _ _).trans (congrArg (snd z + ·) (snd_stacked x y u))
  rw [infoDensity, norm_split, mix_split, h₁, h₂,
    Real.log_mul (mix_pos hp x _).ne' (mix_pos hq y _).ne', infoDensity, infoDensity]
  ring

private theorem projected_integral (b : Fin 2) {f : Vec n → ℝ}
    (hf : Integrable f (stdGaussian (Vec n))) :
    Integrable (fun z : Both n => f (blockProj (Fin n) b z)) (stdGaussian (Both n)) ∧
    (∫ z : Both n, f (blockProj (Fin n) b z) ∂stdGaussian (Both n)) =
      ∫ z, f z ∂stdGaussian (Vec n) := by
  rw [← split_noise b] at hf ⊢
  exact ⟨(integrable_map_measure hf.aestronglyMeasurable
    (blockProj (Fin n) b).measurable.aemeasurable).mp hf,
    (integral_map (blockProj (Fin n) b).measurable.aemeasurable hf.aestronglyMeasurable).symm⟩

theorem information_split (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ j, q j = 1) :
    information (weights p q) (stacked x y) = information p x + information q y := by
  have he (i : ι) (j : κ) :
      (∫ z, infoDensity (weights p q) (stacked x y) (i,j) z ∂stdGaussian (Both n)) =
      (∫ z, infoDensity p x i z ∂stdGaussian (Vec n)) +
      (∫ z, infoDensity q y j z ∂stdGaussian (Vec n)) := by
    obtain ⟨h0, he0⟩ := projected_integral 0 (density_integrable hp hp1 x i)
    obtain ⟨h1, he1⟩ := projected_integral 1 (density_integrable hq hq1 y j)
    simp only [density_split x y hp hq, fst, snd, integral_add h0 h1, he0, he1]
  unfold information
  rw [Fintype.sum_prod_type]
  simp only [he, weights]
  have hmul (a b c d : ℝ) : a*b*(c+d) = b*(a*c)+a*(b*d) := by ring
  simp only [hmul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    hp1, hq1, one_mul]

section Two

open Set
variable {A B a c : ℝ}

theorem power_pd (hA : 0 < A) (hB : 0 < B) :
    (show Mat2 from !![A,0;0,B]).PosDef := by
  apply MatrixContinuity.matrix_pd
  intro u v h
  obtain hu | hv := h
  · simpa using add_pos_of_pos_of_nonneg (mul_pos hA (sq_pos_of_ne_zero hu))
      (mul_nonneg hB.le (sq_nonneg v))
  · simpa using add_pos_of_nonneg_of_pos (mul_nonneg hA.le (sq_nonneg u))
      (mul_pos hB (sq_pos_of_ne_zero hv))

theorem power_inv (hA : 0 < A) (hB : 0 < B) :
    (show Mat2 from !![A,0;0,B])⁻¹ = !![1/A,0;0,1/B] := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hA.ne', hB.ne']

private theorem gap (hA : 0 < A) (ha : a ∈ Ico 0 (1/A)) : 0 < 1-A*a := by
  rw [sub_pos, mul_comm, ← lt_div_iff₀ hA]
  exact ha.2

theorem gram_diag (hA : 0 < A) (hB : 0 < B) (ha : a ∈ Ico 0 (1/A))
    (hc : c ∈ Ico 0 (1/B)) :
    Gram.gram !![A,0;0,B] !![a,0;0,c] = !![a/(1-A*a),0;0,c/(1-B*c)] := by
  have he : (1 : Mat2) - !![a,0;0,c] * !![A,0;0,B] = !![1-A*a,0;0,1-B*c] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mul_comm]
  rw [Gram.gram, he, power_inv (gap hA ha) (gap hB hc)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, div_eq_mul_inv, mul_comm]

theorem sqrt_diag (ha : 0 ≤ a) (hc : 0 ≤ c) :
    CFC.sqrt (show Mat2 from !![a,0;0,c]) = !![Real.sqrt a,0;0,Real.sqrt c] := by
  have hn {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) : 0 ≤ (show Mat2 from !![r,0;0,t]) :=
    MatrixContinuity.matrix_psd fun u v => by
      simpa using add_nonneg (mul_nonneg hr (sq_nonneg u)) (mul_nonneg ht (sq_nonneg v))
  apply (CFC.sqrt_eq_iff _ _ (hn ha hc) (hn (Real.sqrt_nonneg a) (Real.sqrt_nonneg c))).mpr
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Real.mul_self_sqrt ha, Real.mul_self_sqrt hc]

end Two

open Set ScalarNormalize MatrixCurve

omit [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ] in
theorem means_diag (a c : ℝ) :
    means (block (Fin n) !![a,0;0,c]) (points x y) =
      stacked (fun i => a • x i) (fun j => c • y j) := by
  funext u
  ext t
  rcases t with ⟨b,t⟩
  change toEuclideanCLM (𝕜 := ℝ) (block (Fin n) !![a,0;0,c])
    (stacked x y u) (b,t) = _
  rw [block_apply, Fin.sum_univ_two]
  fin_cases b <;> simp [stacked, points]

omit [Nonempty ι] [Nonempty κ] in
theorem cross_diag (p : ι → ℝ) (q : κ → ℝ) (a c : ℝ) (t : Fin n) :
    errorMatrix (weights p q) (block (Fin n) !![a,0;0,c]) (points x y) (0,t) (1,t) = 0 := by
  simp only [errorMatrix, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    Matrix.vecMulVec_apply, Pi.sub_apply, means_diag, Fintype.sum_prod_type]
  simp only [points, ite_true, ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)]
  rw [cross_zero (fun i => a • x i) (fun j => c • y j) p q (fun i => x i t) (fun j => y j t),
    mul_zero]

variable {A B a c : ℝ}

omit [Nonempty ι] [Nonempty κ] in
theorem error_diag (p : ι → ℝ) (q : κ → ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    error (weights p q) (points x y) !![a,0;0,c] 0 1 = 0 := by
  rw [error, sqrt_diag ha hc, blockTrace, Matrix.of_apply]
  exact Finset.sum_eq_zero fun t _ => cross_diag x y p q (Real.sqrt a) (Real.sqrt c) t

private theorem reference_diag (hA : 0 < A) (hB : 0 < B) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    reference !![A,0;0,B] !![a,0;0,c] = Real.log (1+A*a) + Real.log (1+B*c) := by
  have hd : ((1 : Mat2) + !![A,0;0,B] * !![a,0;0,c]).det = (1+A*a)*(1+B*c) := by
    simp [Matrix.det_fin_two]
  rw [reference, hd, Real.log_mul (by positivity) (by positivity)]

/-- The joint deficit on the entire diagonal is the sum of the two
single-user deficits, including the axes. -/
theorem diag (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    (hq : ∀ j, 0 < q j) (h2 : ∑ j, q j = 1) (x : ι → Vec n) (y : κ → Vec n)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    {a c : ℝ} (ha : a ∈ Ico 0 (1/A)) (hc : c ∈ Ico 0 (1/B)) :
    MatrixContinuity.joint !![A,0;0,B] (weights p q) (points x y) a 0 c =
      raw A p x a + raw B q y c := by
  have h₁ := div_nonneg ha.1 (gap hA ha).le
  have h₂ := div_nonneg hc.1 (gap hB hc).le
  rw [MatrixContinuity.joint, Gram.deficit, gram_diag hA hB ha hc,
    reference_diag hA hB h₁ h₂, sqrt_diag h₁ h₂, matrixInfo, means_diag,
    information_split _ _ hp hq h1 h2, raw, raw]
  ring

omit [Nonempty ι] [Nonempty κ] in
private theorem twice_zero (p : ι → ℝ) (q : κ → ℝ) (hA : 0 < A) (hB : 0 < B)
    (ha : a ∈ Ico 0 (1/A)) (hc : c ∈ Ico 0 (1/B)) :
    twice !![A,0;0,B] (weights p q) (points x y) !![a,0;0,c] 0 1 = 0 := by
  have h₁ := div_nonneg ha.1 (gap hA ha).le
  have h₂ := div_nonneg hc.1 (gap hB hc).le
  have he := error_diag x y p q h₁ h₂
  unfold twice
  rw [gram_diag hA hB ha hc, power_inv hA hB]
  simp [Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, he]

omit [Nonempty ι] [Nonempty κ] in
/-- At interior diagonal points the derivative in the off-diagonal direction
is zero. The proof uses the product prior and not any sign symmetry. -/
theorem offdiag (p : ι → ℝ) (q : κ → ℝ) (x : ι → Vec n) (y : κ → Vec n)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    {a c : ℝ} (ha : a ∈ Ioo 0 (1/A)) (hc : c ∈ Ioo 0 (1/B)) :
    (gradient !![A,0;0,B] (weights p q) (points x y) a 0 c).b = 0 := by
  change twice _ _ _ _ 0 1 / 2 = 0
  rw [twice_zero x y p q hA hB (Ioo_subset_Ico_self ha) (Ioo_subset_Ico_self hc), zero_div]

end
end TIN.MatrixDiagonal
