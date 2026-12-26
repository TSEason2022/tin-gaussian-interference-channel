import TIN.Coercive
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Strict directional curvature of the integrated Gaussian dual

For every nonzero parameter direction the second derivative of the
actual dual along the line is strictly positive at every point.
We derive the required null-set and domination bounds for white Gaussian
measure, then differentiate twice under the integral.
-/

namespace TIN.Hessian

noncomputable section

open MeasureTheory ProbabilityTheory Filter TIN.Coercive TIN.KernelDPI
open scoped RealInnerProductSpace Topology ENNReal

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {v ω : ℝ} {α : ι → ℝ}

section Gaussian

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A positive-variance Gaussian gives zero mass to every proper affine
hyperplane, by projecting onto its normal. -/
theorem hyperplane_null (hv : 0 < v) {h : E} (hh : h ≠ 0) (c : ℝ) :
    ∀ᵐ y ∂white E v, ⟪h, y⟫ ≠ c := by
  have hv' := Real.toNNReal_pos.mpr (mul_pos hv (pow_pos (norm_pos_iff.mpr hh) 2))
  have hl := projection_law hv.le h
  refine ae_of_ae_map (p := fun z => z ≠ c) hl.aemeasurable ?_
  rw [hl.map_eq, ae_iff]
  apply gaussianReal_absolutelyContinuous _ hv'.ne'
  simpa only [not_not, Set.ofPred_eq_eq_singleton] using
    (measure_singleton (μ := volume) c)

/-- Nontriviality of the parameter direction implies pointwise nontriviality
off a Gaussian null set. A pure intercept direction needs no such exception. -/
theorem nonzero_ae (hv : 0 < v) (x : ι → E) {d : Params ι E} (hd : d ≠ 0) :
    ∀ᵐ y ∂white E v, ∃ i, affine x d y i ≠ 0 := by
  by_cases h : ∃ i, d.2 i ≠ 0
  · obtain ⟨i, hi⟩ := h
    filter_upwards [hyperplane_null hv hi (⟪d.2 i, x i⟫ - d.1 i)] with y hy
    refine ⟨i, ?_⟩
    rw [affine, inner_sub_right]
    exact fun he => hy (by linarith only [he])
  · push Not at h
    have hb : ∃ i, d.1 i ≠ 0 := by
      by_contra! hb
      exact hd (Prod.ext (funext hb) (funext h))
    obtain ⟨i, hi⟩ := hb
    exact ae_of_all _ fun y => ⟨i, by simpa [affine, h] using hi⟩

omit [Fintype ι] in
private theorem affine_four (hv : 0 < v) (x : ι → E) (d : Params ι E) (i : ι) :
    MemLp (fun y => affine x d y i) 4 (white E v) := by
  have hl := projection_law hv.le (d.2 i)
  have hp : MemLp (fun y : E => ⟪d.2 i, y⟫) 4 (white E v) := by
    apply (memLp_map_measure_iff (g := id)
      measurable_id.aestronglyMeasurable hl.aemeasurable).mp
    rw [hl.map_eq]
    exact memLp_id_gaussianReal' _ ENNReal.ofNat_ne_top
  simp only [affine, inner_sub_right]
  exact (memLp_const (d.1 i)).add (hp.sub (memLp_const ⟪d.2 i, x i⟫))

end Gaussian

/-- A single quantity bounding each directional value and its square. -/
def size (b : ι → ℝ) : ℝ := ∑ i, (1 + b i ^ 2)

theorem size_component (b : ι → ℝ) (i : ι) : |b i| ≤ size b ∧ b i ^ 2 ≤ size b := by
  have hi : 1 + b i ^ 2 ≤ size b :=
    Finset.single_le_sum (f := fun j => 1 + b j ^ 2) (fun _ _ => by positivity)
      (Finset.mem_univ i)
  exact ⟨abs_le.mpr ⟨by nlinarith [sq_nonneg (b i + 1)], by nlinarith [sq_nonneg (b i - 1)]⟩,
    by linarith only [hi]⟩

theorem size_two [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hv : 0 < v) (x : ι → E) (d : Params ι E) :
    MemLp (fun y => size (affine x d y)) 2 (white E v) := by
  unfold size
  apply memLp_finsetSum (f := fun i y => 1 + affine x d y i ^ 2)
  intro i _
  have hf := affine_four hv x d i
  have hs : MemLp (fun y => affine x d y i ^ 2) 2 (white E v) := by
    refine (memLp_two_iff_integrable_sq (by unfold affine; fun_prop)).mpr ?_
    have hh : MemLp (fun y => affine x d y i) (↑(4 : ℕ) : ℝ≥0∞) (white E v) := by
      simpa using hf
    have hi := hh.integrable_norm_pow'
    simpa only [Real.norm_eq_abs, ← pow_mul, show 2 * 2 = (4 : ℕ) by rfl,
      Even.pow_abs (by decide : Even (4 : ℕ))] using hi
  exact (memLp_const (1 : ℝ)).add hs


variable [Nonempty ι]

/-- One pointwise bound for the first and second derivatives. -/
theorem derivative_bounds (hα : ∀ i, 0 < α i) (hω : 0 < ω) (hω₁ : ω ≤ 1)
    (ℓ b : ι → ℝ) (u : ℝ) :
    ‖deriv (Dual.power α ℓ b ω) u‖ ≤ Dual.power α ℓ b ω u * size b ∧
    ‖deriv (deriv (Dual.power α ℓ b ω)) u‖ ≤ Dual.power α ℓ b ω u * size b := by
  let w := fun i => α i * Real.exp (Dual.line ℓ b u i)
  let S := Dual.S α ℓ b u
  let D := Dual.D α ℓ b u
  let DD := Dual.DD α ℓ b u
  have hw (i : ι) : 0 < w i := mul_pos (hα i) (Real.exp_pos _)
  have hS : 0 < S := Dual.sumExp_pos hα _
  have hd : ‖D‖ ≤ S * size b := by
    change ‖∑ i, w i * b i‖ ≤ (∑ i, w i) * size b
    rw [Finset.sum_mul]
    apply norm_sum_le_of_le
    intro i _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw i)]
    exact mul_le_mul_of_nonneg_left (size_component b i).1 (hw i).le
  have hdd : DD ≤ S * size b := by
    change ∑ i, w i * b i ^ 2 ≤ (∑ i, w i) * size b
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (size_component b i).2 (hw i).le
  have hdd0 : 0 ≤ DD := Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (sq_nonneg _)
  have hr := Real.rpow_pos_of_pos hS (ω - 1)
  have he {a : ℝ} (ha : 0 ≤ a) (hab : a ≤ S * size b) :
      a * ω * S ^ (ω - 1) ≤ S ^ ω * size b := by
    calc
      _ ≤ S * size b * S ^ (ω - 1) := mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_right ha hω₁).trans hab) hr.le
      _ = _ := by rw [Real.rpow_sub_one hS.ne']; field_simp
  constructor
  · rw [(Dual.power_deriv hα ℓ b ω u).deriv, norm_mul, norm_mul,
      Real.norm_eq_abs ω, abs_of_pos hω, Real.norm_eq_abs (Dual.S α ℓ b u ^ (ω - 1)),
      abs_of_pos hr]
    exact he (norm_nonneg _) hd
  · have hnon := (mul_nonneg (mul_nonneg (sq_nonneg ω) hr.le) hdd0).trans
      (Dual.hessian_lower hα ℓ b hω hω₁ u)
    rw [Real.norm_eq_abs, abs_of_nonneg hnon, (Dual.power_second_deriv hα ℓ b ω u).deriv]
    refine (add_le_of_nonpos_right ?_).trans (he hdd0 hdd)
    have hneg := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg (sq_nonneg D) hω.le)
        (Real.rpow_pos_of_pos hS (ω - 1 - 1)).le) (sub_nonpos.mpr hω₁)
    change D * ω * (D * (ω - 1) * S ^ (ω - 1 - 1)) ≤ 0
    linarith only [hneg]

/-- Along the parameter line p + u d at fixed y. -/
def value (α : ι → ℝ) (x : ι → E) (ω : ℝ) (p d : Params ι E) (u : ℝ) (y : E) :=
  Dual.power α (affine x p y) (affine x d y) ω u

def grad (α : ι → ℝ) (x : ι → E) (ω : ℝ) (p d : Params ι E) (u : ℝ) (y : E) :=
  deriv (Dual.power α (affine x p y) (affine x d y) ω) u

def curv (α : ι → ℝ) (x : ι → E) (ω : ℝ) (p d : Params ι E) (u : ℝ) (y : E) :=
  deriv (deriv (Dual.power α (affine x p y) (affine x d y) ω)) u

omit [Nonempty ι] in
theorem value_eq (α : ι → ℝ) (x : ι → E) (ω : ℝ) (p d : Params ι E) (u : ℝ) :
    value α x ω p d u = integrand α x ω (p + u • d) := by
  funext y
  have he : affine x (p + u • d) y = Dual.line (affine x p y) (affine x d y) u := by
    funext i
    simp [affine, Dual.line, inner_add_left, real_inner_smul_left]
    ring
  rw [integrand, he]
  rfl


private theorem continuous_aux (hα : ∀ i, 0 < α i) (x : ι → E)
    (p d : Params ι E) (u : ℝ) :
    Continuous (grad α x ω p d u) ∧ Continuous (curv α x ω p d u) := by
  have hs : Continuous (fun y => Dual.S α (affine x p y) (affine x d y) u) := by
    unfold Dual.S Dual.sumExp Dual.line affine
    apply continuous_finsetSum
    intros
    fun_prop
  have hr (r : ℝ) := hs.rpow_const (p := r) (fun _ => Or.inl (Dual.sumExp_pos hα _).ne')
  have hd : Continuous (fun y => Dual.D α (affine x p y) (affine x d y) u) := by
    unfold Dual.D Dual.line affine
    apply continuous_finsetSum
    intros
    fun_prop
  have hdd : Continuous (fun y => Dual.DD α (affine x p y) (affine x d y) u) := by
    unfold Dual.DD Dual.line affine
    apply continuous_finsetSum
    intros
    fun_prop
  constructor
  · unfold grad
    simp_rw [(Dual.power_deriv hα _ _ _ _).deriv]
    exact (hd.mul continuous_const).mul (hr _)
  · unfold curv
    simp_rw [(Dual.power_second_deriv hα _ _ _ _).deriv]
    exact ((hdd.mul continuous_const).mul (hr _)).add
      ((hd.mul continuous_const).mul ((hd.mul continuous_const).mul (hr _)))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A local integrable bound in the line parameter. Use the envelope at
exponent 2ω and the fourth moments of the directional affine functions. -/
theorem local_bound (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1) (hv : 0 < v)
    (hω : 0 < ω) (hω₁ : ω ≤ 1) (x : ι → E) (p d : Params ι E) (u : ℝ) :
    ∃ g : E → ℝ, Integrable g (white E v) ∧
      ∃ U ∈ 𝓝 u, ∀ y t, t ∈ U →
        ‖grad α x ω p d t y‖ ≤ g y ∧ ‖curv α x ω p d t y‖ ≤ g y := by
  let R := ‖p + u • d‖ + 1
  have hc : Continuous (fun t : ℝ => ‖p + t • d‖) := by fun_prop
  have hU : {t : ℝ | ‖p + t • d‖ < R} ∈ 𝓝 u :=
    hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds (lt_add_of_pos_right _ zero_lt_one))
  obtain ⟨g, hg, hb⟩ := local_majorant hα hs (add_pos hω hω).le x v R
  refine ⟨_, hg.add (size_two hv x d).integrable_sq, _, hU, ?_⟩
  intro y t ht
  let a := value α x ω p d t y
  let b := size (affine x d y)
  have ha : a ^ 2 ≤ g y := by
    have he : a ^ 2 = integrand α x (ω + ω) (p + t • d) y := by
      unfold a
      rw [value_eq, integrand, integrand, Real.rpow_add (Dual.sumExp_pos hα _), sq]
    rw [he]
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
      (hb _ (le_of_lt (show ‖p + t • d‖ < R from ht)) y))
  have hle : a * b ≤ g y + b ^ 2 := by
    nlinarith only [ha, sq_nonneg (a - b), sq_nonneg b, sq_nonneg a]
  have h := derivative_bounds hα hω hω₁ (affine x p y) (affine x d y) t
  exact ⟨h.1.trans hle, h.2.trans hle⟩


/-- Both differentiations under the Gaussian integral, with finite derivatives. -/
theorem derivatives (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1) (hv : 0 < v)
    (hω : 0 < ω) (hω₁ : ω ≤ 1) (x : ι → E) (p d : Params ι E) (u : ℝ) :
    (Integrable (grad α x ω p d u) (white E v) ∧
      HasDerivAt (fun t => ∫ y, value α x ω p d t y ∂white E v)
        (∫ y, grad α x ω p d u y ∂white E v) u) ∧
    (Integrable (curv α x ω p d u) (white E v) ∧
      HasDerivAt (fun t => ∫ y, grad α x ω p d t y ∂white E v)
        (∫ y, curv α x ω p d u y ∂white E v) u) := by
  obtain ⟨g, hg, U, hU, hb⟩ := local_bound hα hs hv hω hω₁ x p d u
  have hi (t : ℝ) : Integrable (value α x ω p d t) (white E v) := by
    rw [value_eq]
    exact integrable_integrand hα hs hω.le x v _
  have hc := continuous_aux (ω := ω) hα x p d
  have hi₁ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := value α x ω p d) (F' := grad α x ω p d) hU
    (Eventually.of_forall fun t => (hi t).aestronglyMeasurable) (hi u)
    (hc u).1.aestronglyMeasurable (ae_of_all _ fun y t ht => (hb y t ht).1) hg
    (ae_of_all _ fun y t _ =>
      (Dual.power_deriv hα (affine x p y) (affine x d y) ω t).differentiableAt.hasDerivAt)
  refine ⟨hi₁, ?_⟩
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := grad α x ω p d) (F' := curv α x ω p d) hU
    (Eventually.of_forall fun t => (hc t).1.aestronglyMeasurable) hi₁.1
    (hc u).2.aestronglyMeasurable (ae_of_all _ fun y t ht => (hb y t ht).2) hg
    (ae_of_all _ fun y t _ =>
      (Dual.power_second_deriv hα (affine x p y) (affine x d y) ω t).differentiableAt.hasDerivAt)

/-- Strict positivity of the integrated curvature off the zero direction. -/
theorem integral_curv_pos (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1) (hv : 0 < v)
    (hω : 0 < ω) (hω₁ : ω ≤ 1) (x : ι → E) (p d : Params ι E) (hd : d ≠ 0) (u : ℝ) :
    0 < ∫ y, curv α x ω p d u y ∂white E v := by
  have hpos : ∀ᵐ y ∂white E v, 0 < curv α x ω p d u y :=
    (nonzero_ae hv x hd).mono fun y hy =>
      Dual.hessian_pos hα (affine x p y) (affine x d y) hy hω hω₁ u
  have hnonneg : 0 ≤ᵐ[white E v] curv α x ω p d u := hpos.mono fun _ hy => hy.le
  refine (integral_nonneg_of_ae hnonneg).lt_of_ne ?_
  intro he
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hnonneg
    (derivatives hα hs hv hω hω₁ x p d u).2.1).mp he.symm
  obtain ⟨y, hy, hy'⟩ := (hpos.and hzero).exists
  exact hy.ne' hy'


/-- Derivative of the actual dual along the full parameter direction d. -/
theorem objective_deriv (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1) (hv : 0 < v)
    (hω : 0 < ω) (hω₁ : ω ≤ 1) (x : ι → E) (p d : Params ι E) (u : ℝ) :
    HasDerivAt (fun t => objective α x v ω (p + t • d))
      ((∫ y, grad α x ω p d u y ∂white E v) / ω - ∑ i, α i * d.1 i) u := by
  have hlin : HasDerivAt (fun t : ℝ => ∑ i, α i * (p + t • d).1 i) (∑ i, α i * d.1 i) u := by
    refine HasDerivAt.fun_sum (A := fun i (t : ℝ) => α i * (p + t • d).1 i) ?_
    intro i _
    simpa using! ((((hasDerivAt_id' u).mul_const (d.1 i)).const_add (p.1 i)).const_mul (α i))
  have h := (derivatives hα hs hv hω hω₁ x p d u).1.2
  simp_rw [value_eq] at h
  exact (h.div_const ω).sub hlin

/-- The second derivative along any line is the integral of the pointwise
second derivative divided by ω. -/
theorem objective_second_deriv (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1) (hv : 0 < v)
    (hω : 0 < ω) (hω₁ : ω ≤ 1) (x : ι → E) (p d : Params ι E) (u : ℝ) :
    HasDerivAt (deriv (fun t => objective α x v ω (p + t • d)))
      ((∫ y, curv α x ω p d u y ∂white E v) / ω) u := by
  have he : deriv (fun t => objective α x v ω (p + t • d)) =
      fun r => (∫ y, grad α x ω p d r y ∂white E v) / ω - ∑ i, α i * d.1 i :=
    funext fun r => (objective_deriv hα hs hv hω hω₁ x p d r).deriv
  rw [he]
  exact ((derivatives hα hs hv hω hω₁ x p d u).2.2.div_const ω).sub_const _

/-- The Gaussian dual has positive second derivative along every nonconstant
parameter line. No interchange or nondegeneracy premise beyond v > 0 is needed. -/
theorem hessian_pos (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1) (hv : 0 < v)
    (hω : 0 < ω) (hω₁ : ω ≤ 1) (x : ι → E) (p d : Params ι E) (hd : d ≠ 0) (u : ℝ) :
    0 < deriv (deriv (fun t => objective α x v ω (p + t • d))) u := by
  rw [(objective_second_deriv hα hs hv hω hω₁ x p d u).deriv]
  exact div_pos (integral_curv_pos hα hs hv hω hω₁ x p d hd u) hω

/-- Uniqueness for the integrated dual. Two different minimizers would
give a strictly increasing line derivative that vanishes at both endpoints. -/
theorem minimizer_unique (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1) (hv : 0 < v)
    (hω : 0 < ω) (hω₁ : ω ≤ 1) {x : ι → E} {p r : Params ι E}
    (hp : ∀ z, objective α x v ω p ≤ objective α x v ω z)
    (hr : ∀ z, objective α x v ω r ≤ objective α x v ω z) : p = r := by
  by_contra hne
  let d := r - p
  have hd : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  let f := fun t : ℝ => objective α x v ω (p + t • d)
  have h₀ : IsLocalMin f 0 :=
    Eventually.of_forall fun t => by simpa [f] using hp (p + t • d)
  have h₁ : IsLocalMin f 1 :=
    Eventually.of_forall fun t => by simpa [f, d] using hr (p + t • (r - p))
  have hmono : StrictMono (deriv f) :=
    strictMono_of_deriv_pos (hessian_pos hα hs hv hω hω₁ x p d hd)
  have hlt := hmono zero_lt_one
  rw [h₀.deriv_eq_zero, h₁.deriv_eq_zero] at hlt
  exact lt_irrefl _ hlt

end

end TIN.Hessian
