import TIN.MatrixMI
import TIN.EntropyKL
import TIN.Smoothing
import TIN.Profiles
import Mathlib.Tactic.Module

/-!
# Scalar signal strength and Gaussian mean-square estimation

The signal belongs to a finite-dimensional real inner product space. The
observation gain is a scalar, and the noise law is the standard Gaussian.
The argument for a stronger observation uses a concrete linear correction
of an estimator at the weaker observation.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace

namespace TIN.ScalarMMSE

noncomputable section

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Noise

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


/-- Orthogonal mixing of the observed noise and the auxiliary random seed. -/
def rotate (c d : ℝ) (w : E × E) : E × E :=
  (c • w.1 + d • w.2, d • w.1 - c • w.2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem rotate_power {c d : ℝ} (hcd : c^2 + d^2 = 1) (x y : E) :
    ‖c • x + d • y‖^2 + ‖d • x - c • y‖^2 = ‖x‖^2 + ‖y‖^2 := by
  simp only [norm_add_sq_real, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  linarith only [congrArg (fun t => t * (‖x‖^2 + ‖y‖^2)) hcd]

theorem rotate_measurable (c d : ℝ) : Measurable (rotate (E := E) c d) := by
  unfold rotate
  fun_prop

/-- The two rotated noises are again independent standard Gaussians. -/
theorem rotate_gaussian {c d : ℝ} (hcd : c^2 + d^2 = 1) :
    ((stdGaussian E).prod (stdGaussian E)).map (rotate c d) =
      (stdGaussian E).prod (stdGaussian E) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let μ := (stdGaussian E).prod (stdGaussian E)
  apply charFun_eq_prod_iff.mp
  intro t
  have he : charFun ((μ.map (rotate c d)).map (WithLp.toLp 2)) t =
      charFun (μ.map (WithLp.toLp 2)) (WithLp.toLp 2 (rotate c d t.ofLp)) := by
    have hm : Measurable (WithLp.toLp 2 : E × E → _) :=
      (MeasurableEquiv.toLp 2 (E × E)).measurable
    rw [Measure.map_map hm (rotate_measurable c d), charFun_apply, charFun_apply,
      integral_map (hm.comp (rotate_measurable c d)).aemeasurable (by fun_prop),
      integral_map hm.aemeasurable (by fun_prop)]
    apply integral_congr_ae
    filter_upwards with w
    simp only [Function.comp_apply, WithLp.prod_inner_apply, rotate,
      inner_add_left, inner_sub_left, inner_add_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right]
    congr 3
    ring
  dsimp only [μ] at he
  rw [he, charFun_prod, charFun_stdGaussian, charFun_stdGaussian, charFun_stdGaussian,
    charFun_stdGaussian, ← Complex.exp_add, ← Complex.exp_add]
  simp only [rotate]
  have hnorm := congrArg (fun x : ℝ => (x:ℂ)) (rotate_power hcd t.ofLp.1 t.ofLp.2)
  push_cast at hnorm
  congr 1
  linear_combination -hnorm / 2


/-- Risk of an additive independent Gaussian perturbation of any square
integrable residual. No centering of the residual is required. -/
theorem perturbation {f : E → E} (hfm : Continuous f)
    (hfi : Integrable (fun z => ‖f z‖^2) (stdGaussian E)) (r k : ℝ) :
    let loss := fun z : E × E => ‖r • f z.1 - k • z.2‖^2
    Integrable loss ((stdGaussian E).prod (stdGaussian E)) ∧
    (∫ z, loss z ∂(stdGaussian E).prod (stdGaussian E)) =
      r^2 * (∫ z, ‖f z‖^2 ∂stdGaussian E) + k^2 * (Module.finrank ℝ E : ℝ) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hf : Integrable f (stdGaussian E) :=
    ((memLp_two_iff_integrable_sq_norm hfm.aestronglyMeasurable).mpr hfi).integrable (by norm_num)
  have hz := EntropyKL.stdGaussian_centered (E := E)
  have hc : Integrable (fun z : E × E => ⟪f z.1, z.2⟫) ((stdGaussian E).prod (stdGaussian E)) :=
    (hf.norm.mul_prod hz.first.norm).mono' (by fun_prop) (ae_of_all _ fun _ => norm_inner_le_norm _ _)
  have hc0 : (∫ z : E × E, ⟪f z.1, z.2⟫ ∂(stdGaussian E).prod (stdGaussian E)) = 0 := by
    rw [integral_prod _ hc]
    simp only [integral_inner hz.first, hz.mean, inner_zero_right, integral_zero]
  have h₁ := (hfi.comp_fst (stdGaussian E)).const_mul (r^2)
  have h₂ := ((hc.const_mul r).const_mul k).const_mul 2
  have h₃ := (hz.second.comp_snd (stdGaussian E)).const_mul (k^2)
  simp only [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left, real_inner_smul_right]
  refine ⟨(h₁.sub h₂).add h₃, ?_⟩
  have h₁₂ : Integrable (fun z : E × E => r^2 * ‖f z.1‖^2 - 2 * (k * (r * ⟪f z.1,z.2⟫)))
      ((stdGaussian E).prod (stdGaussian E)) := h₁.sub h₂
  rw [integral_add h₁₂ h₃, integral_sub h₁ h₂, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, hc0, integral_fun_fst
      (fun z => ‖f z‖^2), integral_fun_snd (fun z : E => ‖z‖^2), EntropyKL.stdGaussian_power.2]
  simp

end Noise

open MatrixMI

/-- The conditional mean of the target x, when atom i has Gaussian mean a i. -/
def mean (p : ι → ℝ) (a x : ι → E) (y : E) : E := ∑ i, posterior p a y i • x i

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Total expected squared error before division by the dimension. -/
def risk (p : ι → ℝ) (a x : ι → E) (f : E → E) : ℝ :=
  ∑ i, p i * ∫ z, ‖x i - f (z + a i)‖^2 ∂stdGaussian E

def mmse (p : ι → ℝ) (a x : ι → E) : ℝ := risk p a x (mean p a x)

variable [Nonempty ι] {p : ι → ℝ} {a x : ι → E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem mean_continuous (hp : ∀ i, 0 < p i) (a x : ι → E) : Continuous (mean p a x) := by
  unfold mean
  exact continuous_finsetSum _ (fun i _ => (posterior_continuous hp a i).smul continuous_const)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem mean_bound (hp : ∀ i, 0 < p i) (a x : ι → E) (y : E) :
    ‖mean p a x y‖ ≤ ∑ i, ‖x i‖ := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (posterior_nonneg hp _ _ _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (posterior_le_one hp _ _ _)

theorem mean_loss_integrable (hp : ∀ i, 0 < p i) (a x : ι → E) (i j : ι) :
    Integrable (fun z => ‖x i - mean p a x (z + a j)‖^2) (stdGaussian E) := by
  have hf := mean_continuous hp a x
  apply (integrable_const ((‖x i‖ + ∑ k, ‖x k‖)^2)).mono' (by fun_prop)
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
    (add_le_add_right (mean_bound hp a x _) _)) 2


omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Conditional Pythagoras for the posterior on a fixed observation. -/
theorem variance_split (hp : ∀ i, 0 < p i) (a x : ι → E) (y t : E) :
    (∑ i, posterior p a y i * ‖x i - t‖^2) =
    (∑ i, posterior p a y i * ‖x i - mean p a x y‖^2) + ‖mean p a x y - t‖^2 := by
  let m := mean p a x y
  have hzero : ∑ i, posterior p a y i • (x i - m) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, posterior_sum hp, one_smul]
    exact sub_self _
  have h := congrArg (fun z => ⟪z, m - t⟫) hzero
  simp only [sum_inner, real_inner_smul_left, inner_zero_left] at h
  calc
    _ = ∑ i, (posterior p a y i * ‖x i - m‖^2 +
        2 * (posterior p a y i * ⟪x i - m, m - t⟫) + posterior p a y i * ‖m - t‖^2) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show x i - t = (x i - m) + (m - t) by abel, norm_add_sq_real]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h,
        ← Finset.sum_mul, posterior_sum hp, one_mul, mul_zero, add_zero]

private theorem posterior_weight_integrable (hp : ∀ i, 0 < p i) (a : ι → E) (i j : ι)
    {f : E → ℝ} (hf : Integrable f (stdGaussian E)) :
    Integrable (fun z => posterior p a (z + a i) j * f z) (stdGaussian E) := by
  have hm := posterior_continuous hp a j
  apply hf.bdd_mul (c := 1) ((hm.comp (continuous_id'.add continuous_const)).aestronglyMeasurable)
  exact ae_of_all _ fun z => by
    change ‖posterior p a (z + a i) j‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (posterior_nonneg hp _ _ _)]
    exact posterior_le_one hp _ _ _

/-- Average an arbitrary square loss by resampling the index from the
posterior at the same output. -/
theorem risk_resample (hp : ∀ i, 0 < p i) (a x : ι → E) {f : E → E}
    (hf : ∀ i j, Integrable (fun z => ‖x i - f (z + a j)‖^2) (stdGaussian E)) :
    risk p a x f = ∑ i, p i * ∫ z,
      ∑ j, posterior p a (z + a i) j * ‖x j - f (z + a i)‖^2 ∂stdGaussian E := by
  symm
  calc
    _ = ∑ i, ∑ j, p j * ∫ z,
        posterior p a (z + a j) i * ‖x j - f (z + a j)‖^2 ∂stdGaussian E := by
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum _ (fun j _ => posterior_weight_integrable hp a i j (hf j i)),
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => exchange p a i j (fun y => ‖x j - f y‖^2)
    _ = risk p a x f := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.mul_sum, ← integral_finsetSum _
        (fun i _ => posterior_weight_integrable hp a j i (hf j j))]
      simp only [← Finset.sum_mul, posterior_sum hp, one_mul]

/-- The posterior mean minimizes the actual finite-mixture risk. -/
theorem mmse_le_risk (hp : ∀ i, 0 < p i) (a x : ι → E) {f : E → E}
    (hf : ∀ i j, Integrable (fun z => ‖x i - f (z + a j)‖^2) (stdGaussian E)) :
    mmse p a x ≤ risk p a x f := by
  have hm := mean_loss_integrable hp a x
  rw [mmse, risk_resample hp a x hm, risk_resample hp a x hf]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hp i).le
  apply integral_mono
    (integrable_finsetSum _ fun j _ => posterior_weight_integrable hp a i j (hm j i))
    (integrable_finsetSum _ fun j _ => posterior_weight_integrable hp a i j (hf j i))
  intro z
  simp only
  rw [variance_split hp a x _ (f _)]
  exact le_add_of_nonneg_right (sq_nonneg _)


/-- The half-pair expression in the mutual-information derivative is the
total MMSE for the vectors x, with no missing factor of two. -/
theorem half_pair_mmse (hp : ∀ i, 0 < p i) (a x : ι → E) :
    (∑ i, ∑ j, pairMass p a i j * ‖x i - x j‖^2) / 2 = mmse p a x := by
  let f := mean p a x
  have hm := mean_loss_integrable hp a x
  have he : ∀ i, (∑ j, pairMass p a i j * ‖x i - x j‖^2) =
      p i * (∫ z, ‖x i - f (z + a i)‖^2 ∂stdGaussian E) +
      p i * (∫ z, ∑ j, posterior p a (z + a i) j * ‖x j - f (z + a i)‖^2 ∂stdGaussian E) := by
    intro i
    have hi := integrable_finsetSum Finset.univ
      (fun j _ => posterior_weight_integrable hp a i j (hm j i))
    rw [← mul_add, ← integral_add (hm i i) hi]
    have heq (y : E) : ‖x i - f y‖^2 + (∑ j, posterior p a y j * ‖x j - f y‖^2) =
        ∑ j, posterior p a y j * ‖x i - x j‖^2 := by
      conv_rhs => arg 2; ext j; rw [norm_sub_rev]
      rw [variance_split hp a x y (x i), add_comm, norm_sub_rev (x i)]
    unfold f at heq
    simp_rw [heq]
    rw [integral_finsetSum _ (fun j _ => posterior_weight_integrable hp a i j
      (integrable_const (‖x i - x j‖^2))), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [pairMass, integral_mul_const, mul_assoc]
  simp_rw [he]
  rw [Finset.sum_add_distrib, ← risk_resample hp a x hm]
  change (mmse p a x + mmse p a x) / 2 = mmse p a x
  ring

omit [BorelSpace E] [Nonempty ι] in
/-- Nonnegativity is independent of the normalization of the positive weights. -/
theorem mmse_nonneg (hp : ∀ i, 0 < p i) (a x : ι → E) : 0 ≤ mmse p a x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hp i).le
    (integral_nonneg fun _ => sq_nonneg _)

theorem mmse_le_power (hp : ∀ i, 0 < p i) (a x : ι → E) :
    mmse p a x ≤ ∑ i, p i * ‖x i‖^2 := by
  have h := mmse_le_risk hp a x (f := fun _ => 0)
    (fun i j => integrable_const (‖x i - (0:E)‖^2))
  simpa [risk] using h


/-- Means of the finite Gaussian mixture at scalar amplitude r. -/
def signal (x : ι → E) (r : ℝ) (i : ι) : E := r • x i

theorem amplitude_deriv (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (x : ι → E) (r : ℝ) :
    HasDerivAt (fun t => information p (signal x t)) (r * mmse p (signal x r) x) r := by
  have he : ∀ i j, ⟪signal x r i - signal x r j, x i - x j⟫ = r * ‖x i - x j‖^2 := by
    intro i j
    rw [signal, signal, ← smul_sub, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hd := information_deriv hp h1 (signal x r) x
  simp_rw [he, mul_left_comm (pairMass _ _ _ _) r, ← Finset.mul_sum, mul_div_assoc,
    half_pair_mmse hp] at hd
  have hl : HasDerivAt (fun t => t - r) 1 r := (hasDerivAt_id' r).sub_const r
  have hc := hd.comp_of_eq r hl (sub_self _).symm
  rw [mul_one] at hc
  have hline (u : ℝ) : line (signal x r) x (u-r) = signal x u := by
    funext i
    simp only [line, signal, ← add_smul, add_sub_cancel]
  simpa only [Function.comp_def, hline] using hc

/-- The estimate from a lower-gain observation, corrected by an additional
independent observation extracted with the random seed w. -/
def trial (f : E → E) (c d r k : ℝ) (w y : E) : E :=
  r • f (c • y + d • w) + k • (d • y - c • w)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem trial_error (f : E → E) {c d a b g k : ℝ} (ha : c * g = a)
    (hb : d * g = b) (x : E) (w : E × E) :
    x - trial f c d (1-k*b) k w.2 (w.1 + g • x) =
      (1-k*b) • (x - f ((rotate c d w).1 + a • x)) - k • (rotate c d w).2 := by
  unfold trial rotate
  have h : c • (w.1 + g • x) + d • w.2 = c • w.1 + d • w.2 + a • x := by
    rw [smul_add, smul_smul, ha]
    abel
  rw [h, smul_add d, smul_smul, hb]
  module

private theorem trial_moment {f : E → E} (hf : Continuous f) {c d a b g : ℝ} (ha : c * g = a)
    (hb : d * g = b) (hcd : c^2 + d^2 = 1) (k : ℝ) (x : E)
    (hfi : Integrable (fun z => ‖x - f (z + a • x)‖^2) (stdGaussian E)) :
    let loss := fun w : E × E => ‖x - trial f c d (1-k*b) k w.2 (w.1 + g • x)‖^2
    Integrable loss ((stdGaussian E).prod (stdGaussian E)) ∧
    (∫ w, loss w ∂(stdGaussian E).prod (stdGaussian E)) =
      (1-k*b)^2 * (∫ z, ‖x - f (z + a • x)‖^2 ∂stdGaussian E) +
      k^2 * (Module.finrank ℝ E : ℝ) := by
  let u := fun z => x - f (z + a • x)
  let μ := (stdGaussian E).prod (stdGaussian E)
  let L := fun w : E × E => ‖(1-k*b) • u w.1 - k • w.2‖^2
  have hu : Continuous u := by unfold u; fun_prop
  have hL : Continuous L := by unfold L; fun_prop
  have hm := (rotate_measurable (E := E) c d).aemeasurable (μ := μ)
  obtain ⟨hi, he⟩ := perturbation hu hfi (1-k*b) k
  have hi' : Integrable L (μ.map (rotate c d)) := by
    rw [show μ.map (rotate c d) = μ from rotate_gaussian hcd]
    exact hi
  simp only [trial_error f ha hb]
  refine ⟨(integrable_map_measure hL.aestronglyMeasurable hm).mp hi', ?_⟩
  change (∫ w, L (rotate c d w) ∂μ) = _
  rw [← integral_map hm hL.aestronglyMeasurable, show μ.map (rotate c d) = μ from rotate_gaussian hcd]
  exact he


/-- Averaging the randomized correction yields an admissible upper bound on
the stronger experiment's MMSE. Conditioning on the seed only uses Fubini. -/
theorem trial_bound (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (x : ι → E)
    {c d a b g : ℝ} (ha : c * g = a) (hb : d * g = b) (hcd : c^2 + d^2 = 1) (k : ℝ) :
    mmse p (signal x g) x ≤
      (1-k*b)^2 * mmse p (signal x a) x + k^2 * (Module.finrank ℝ E : ℝ) := by
  let f := mean p (signal x a) x
  let G := trial f c d (1-k*b) k
  let L := fun (i : ι) (w : E × E) => ‖x i - G w.2 (w.1 + g • x i)‖^2
  let μ := stdGaussian E
  have hf : Continuous f := mean_continuous hp _ _
  have hi (i : ι) : Integrable (L i) (μ.prod μ) :=
    (trial_moment hf ha hb hcd k (x i) (mean_loss_integrable hp _ _ i i)).1
  have hInt : ∀ᵐ w ∂μ, ∀ i, Integrable (fun z => L i (z,w)) μ :=
    ae_all_iff.mpr fun i => (hi i).prod_left_ae
  let R := fun w : E => ∑ i, p i * ∫ z, L i (z,w) ∂μ
  have hR : Integrable R μ :=
    integrable_finsetSum _ fun i _ => (hi i).integral_prod_right.const_mul (p i)
  have hle : ∀ᵐ w ∂μ, mmse p (signal x g) x ≤ R w := by
    filter_upwards [hInt] with w hw
    apply mmse_le_risk hp (signal x g) x (f := G w)
    intro i j
    have hG : Continuous (G w) := by unfold G trial; fun_prop
    have hj : MemLp (fun z => x j - G w (z + signal x g j)) 2 μ :=
      (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr (hw j)
    apply (memLp_two_iff_integrable_sq_norm (by fun_prop)).mp
    refine ((memLp_const (x i - x j)).add hj).ae_eq (ae_of_all _ fun z => ?_)
    simp only [Pi.add_apply]
    abel
  have hbound := integral_mono_ae (integrable_const _) hR hle
  rw [integral_const, probReal_univ, one_smul] at hbound
  apply hbound.trans
  unfold R
  rw [integral_finsetSum _ (fun i _ => (hi i).integral_prod_right.const_mul (p i))]
  have hlin (i : ι) : (∫ w, p i * (∫ z, L i (z,w) ∂μ) ∂μ) =
      (1-k*b)^2 * (p i * ∫ z, ‖x i - f (z + a • x i)‖^2 ∂μ) +
        p i * (k^2 * (Module.finrank ℝ E : ℝ)) := by
    rw [integral_const_mul, ← integral_prod_symm (L i) (hi i)]
    have he : (∫ w, L i w ∂μ.prod μ) =
        (1-k*b)^2 * (∫ z, ‖x i - f (z + a • x i)‖^2 ∂μ) + k^2 * (Module.finrank ℝ E : ℝ) :=
      (trial_moment hf ha hb hcd k (x i) (mean_loss_integrable hp _ _ i i)).2
    rw [he]
    ring
  simp_rw [hlin]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, h1, one_mul]
  exact le_rfl


/-- Per-coordinate error at signal-to-noise ratio s. -/
def error (p : ι → ℝ) (x : ι → E) (s : ℝ) : ℝ :=
  mmse p (signal x (Real.sqrt s)) x / (Module.finrank ℝ E : ℝ)

omit [BorelSpace E] [Nonempty ι] in
theorem error_nonneg (hp : ∀ i, 0 < p i) (x : ι → E) (s : ℝ) : 0 ≤ error p x s :=
  div_nonneg (mmse_nonneg hp _ _) (Nat.cast_nonneg _)

/-- Update after a nonnegative SNR increment. Neither posterior sufficiency
nor an MMSE derivative formula is an assumption. -/
theorem error_update (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    (hn : 0 < (Module.finrank ℝ E : ℝ)) (x : ι → E)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    error p x t ≤ error p x s / (1 + (t-s) * error p x s) := by
  rcases hst.eq_or_lt with h | h
  · subst t
    simp
  let a := Real.sqrt s
  let b := Real.sqrt (t-s)
  let g := Real.sqrt t
  let u := error p x s
  have hg : 0 < g := Real.sqrt_pos.mpr (hs.trans_lt h)
  have ha : a^2 = s := Real.sq_sqrt hs
  have hb : b^2 = t-s := Real.sq_sqrt (sub_nonneg.mpr hst)
  have hg2 : g^2 = t := Real.sq_sqrt (hs.trans hst)
  have hu : 0 ≤ u := error_nonneg hp _ _
  have hcd : (a/g)^2 + (b/g)^2 = 1 := by
    rw [div_pow, div_pow, ← add_div, ha, hb, hg2, add_sub_cancel, div_self (hs.trans_lt h).ne']
  let k := b*u/(1+b^2*u)
  have hh := trial_bound hp h1 x (div_mul_cancel₀ a hg.ne') (div_mul_cancel₀ b hg.ne') hcd k
  have hden : 0 < 1 + b^2*u := by positivity
  have he : (1-k*b)^2 * u + k^2 = u / (1 + (t-s)*u) := by
    rw [← hb]
    unfold k
    field_simp
    ring
  apply (div_le_div_of_nonneg_right hh hn.le).trans
  rw [add_div, mul_div_assoc, mul_div_cancel_right₀ _ hn.ne']
  exact he.le

/-- Monotonicity of the actual per-coordinate MMSE in the SNR. -/
theorem error_antitone (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    (hn : 0 < (Module.finrank ℝ E : ℝ)) (x : ι → E) :
    AntitoneOn (error p x) (Ici 0) := by
  intro s hs t _ hst
  have h := mul_nonneg (sub_nonneg.mpr hst) (error_nonneg hp x s)
  exact (error_update hp h1 hn x hs hst).trans
    (div_le_self (error_nonneg hp x s) (le_add_of_nonneg_right h))


/-- Signal-to-noise ratio at observation strength η. -/
def snr (η : ℝ) : ℝ := η / (1-η)

theorem snr_mono : MonotoneOn snr (Ico 0 1) := by
  intro u hu v hv huv
  rw [snr, snr, div_le_div_iff₀ (sub_pos.mpr hu.2) (sub_pos.mpr hv.2)]
  linarith

/-- The expected-log-likelihood formulation of the scalar deficit, in nats. -/
def deficit (p : ι → ℝ) (x : ι → E) (η : ℝ) : ℝ :=
  -((Module.finrank ℝ E : ℝ) / 2) * Real.log (1-η) -
    information p (signal x (Real.sqrt (snr η)))

theorem deficit_deriv (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    (hn : 0 < (Module.finrank ℝ E : ℝ)) (x : ι → E) {η : ℝ} (hη : η ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (deficit p x)
      (Smoothing.mmseSlope (Module.finrank ℝ E) (error p x ∘ snr) η) η := by
  have ha := sub_pos.mpr hη.2
  have hr : 0 < snr η := div_pos hη.1 ha
  have hg := Real.sqrt_pos.mpr hr
  have hl := (hasDerivAt_id' η).const_sub 1
  have hs : HasDerivAt snr (1/(1-η)^2) η := by
    apply ((hasDerivAt_id' η).div hl ha.ne').congr_deriv
    ring
  have hlog := (hl.log ha.ne').const_mul (-((Module.finrank ℝ E : ℝ) / 2))
  have hi := (amplitude_deriv hp h1 x _).comp η (hs.sqrt hr.ne')
  apply (hlog.sub hi).congr_deriv
  simp only [Smoothing.mmseSlope, Function.comp_apply, error]
  field_simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nonempty ι] in
/-- Conversion of the SNR update to a monotone slope. The difference of
the two limiting slopes is a nonnegative multiple of (A-u)². -/
private theorem update_slope {A B u v : ℝ} (hB : 0 < B) (hle : B ≤ A) (hu : 0 ≤ u)
    (hv : v ≤ u / (1 + (A-B)/(A*B)*u)) :
    (A-u)/A^2 ≤ (B-v)/B^2 := by
  have hA := hB.trans_le hle
  have hd := sub_nonneg.mpr hle
  have hden : 0 < A*B + (A-B)*u := by positivity
  have hx : 0 < 1 + (A-B)/(A*B)*u := by positivity
  have he : (B-u/(1+(A-B)/(A*B)*u))/B^2 - (A-u)/A^2 =
      (A-B)*(A-u)^2/(A^2*(A*B+(A-B)*u)) := by
    field_simp
    ring
  apply le_trans _ (div_le_div_of_nonneg_right (sub_le_sub_left hv B) (sq_nonneg B))
  rw [← sub_nonneg, he]
  positivity

theorem slope_mono (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    (hn : 0 < (Module.finrank ℝ E : ℝ)) (x : ι → E) :
    MonotoneOn (Smoothing.mmseSlope (Module.finrank ℝ E) (error p x ∘ snr)) (Ico 0 1) := by
  intro u hu v hv huv
  have hA := sub_pos.mpr hu.2
  have hB := sub_pos.mpr hv.2
  have hdiff : snr v - snr u = ((1-u)-(1-v))/((1-u)*(1-v)) := by
    unfold snr
    field_simp
    ring
  have hs : 0 ≤ snr u := div_nonneg hu.1 hA.le
  have h := error_update hp h1 hn x hs (snr_mono hu hv huv)
  rw [hdiff] at h
  exact mul_le_mul_of_nonneg_left
    (update_slope hB (sub_le_sub_left huv _) (error_nonneg hp _ _) h) (by positivity)

/-- Convexity up to zero directly for the finite-mixture deficit. This
proof uses no entropy-power or conditional covariance derivative hypothesis. -/
theorem deficit_convex (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    (hn : 0 < (Module.finrank ℝ E : ℝ)) (x : ι → E) :
    ConvexOn ℝ (Ico 0 1) (deficit p x) := by
  have hI : Continuous (fun r => information p (signal x r)) :=
    continuous_iff_continuousAt.mpr fun r => (amplitude_deriv hp h1 x r).continuousAt
  have hlin : ContinuousOn (fun y : ℝ => 1-y) (Ico 0 1) :=
    continuousOn_const.sub continuousOn_id
  have hsnr : ContinuousOn snr (Ico 0 1) :=
    continuousOn_id.div hlin fun _ h => (sub_pos.mpr h.2).ne'
  have hc : ContinuousOn (deficit p x) (Ico 0 1) :=
    (continuousOn_const.mul (hlin.log (fun _ h => (sub_pos.mpr h.2).ne'))).sub
      (hI.comp_continuousOn hsnr.sqrt)
  apply MonotoneOn.convexOn_of_deriv (convex_Ico _ _) hc
  · rw [interior_Ico]
    exact fun _ h => (deficit_deriv hp h1 hn x h).differentiableAt.differentiableWithinAt
  rw [interior_Ico]
  intro u hu v hv huv
  rw [(deficit_deriv hp h1 hn x hu).deriv, (deficit_deriv hp h1 hn x hv).deriv]
  exact slope_mono hp h1 hn x (Ioo_subset_Ico_self hu) (Ioo_subset_Ico_self hv) huv


/-- Continuity of the exact finite-mixture MMSE, including zero SNR. The
posterior probabilities are bounded by one uniformly in the gain. -/
theorem error_continuous (hp : ∀ i, 0 < p i) (x : ι → E) :
    Continuous (error p x) := by
  have hs : Continuous (fun s : ℝ => signal x (Real.sqrt s)) :=
    continuous_pi fun i => Real.continuous_sqrt.smul continuous_const
  have hc (i j : ι) : Continuous fun s => pairMass p (signal x (Real.sqrt s)) i j :=
    (pairMass_continuous hp i j).comp hs
  unfold error
  simp_rw [← half_pair_mmse hp]
  exact ((continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => (hc i j).mul continuous_const).div_const _).div_const _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nonempty ι] in
private theorem mix_zero (h1 : ∑ i, p i = 1) (x : ι → E) (y : E) :
    mix p (signal x 0) y = likelihood y := by
  simp only [mix, signal, zero_smul, sub_zero, ← Finset.sum_mul, h1, one_mul]

omit [Nonempty ι] [BorelSpace E] in
theorem deficit_zero (h1 : ∑ i, p i = 1) (x : ι → E) : deficit p x 0 = 0 := by
  have hzero (i : ι) (z : E) : infoDensity p (signal x 0) i z = 0 := by
    rw [infoDensity, mix_zero h1]
    simp [signal, likelihood]
  simp [deficit, snr, information, hzero]

omit [Nonempty ι] [BorelSpace E] in
/-- Under zero mean and unit average power, the MMSE at zero is one per
coordinate. Full power here fixes only the trace, not the covariance. -/
theorem error_zero (h1 : ∑ i, p i = 1) (hn : 0 < (Module.finrank ℝ E : ℝ))
    (hmean : ∑ i, p i • x i = 0) (hpower : ∑ i, p i * ‖x i‖^2 = (Module.finrank ℝ E : ℝ)) :
    error p x 0 = 1 := by
  have hpst (y : E) (i : ι) : posterior p (signal x 0) y i = p i := by
    rw [posterior, mix_zero h1, signal, zero_smul, sub_zero, mul_div_cancel_right₀ _ (likelihood_pos _).ne']
  have hmean' (y : E) : mean p (signal x 0) x y = 0 := by simp only [mean, hpst, hmean]
  simp [error, mmse, risk, hmean', hpower, hn.ne']

/-- The derivative profile, extended continuously at zero. -/
def slope (p : ι → ℝ) (x : ι → E) :=
  Smoothing.mmseSlope (Module.finrank ℝ E) (error p x ∘ snr)

theorem slope_continuous (hp : ∀ i, 0 < p i) (x : ι → E) :
    ContinuousOn (slope p x) (Ico 0 1) := by
  have hlin : ContinuousOn (fun y : ℝ => 1-y) (Ico 0 1) :=
    continuousOn_const.sub continuousOn_id
  have hs : ContinuousOn snr (Ico 0 1) :=
    continuousOn_id.div hlin fun _ h => (sub_pos.mpr h.2).ne'
  exact continuousOn_const.mul
    ((hlin.sub ((error_continuous hp x).comp_continuousOn hs)).div (hlin.pow 2)
      (fun _ h => pow_ne_zero 2 (sub_pos.mpr h.2).ne'))

omit [Nonempty ι] [BorelSpace E] in
theorem slope_zero (h1 : ∑ i, p i = 1) (hn : 0 < (Module.finrank ℝ E : ℝ))
    (hmean : ∑ i, p i • x i = 0) (hpower : ∑ i, p i * ‖x i‖^2 = (Module.finrank ℝ E : ℝ)) :
    slope p x 0 = 0 := by
  simp [slope, Smoothing.mmseSlope, snr, error_zero h1 hn hmean hpower]

/-- A concrete profile for the kernel and path arguments. Its input is an
arbitrary centered, full-power finite prior in positive dimension. -/
def curve (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (hn : 0 < (Module.finrank ℝ E : ℝ))
    (hmean : ∑ i, p i • x i = 0) (hpower : ∑ i, p i * ‖x i‖^2 = (Module.finrank ℝ E : ℝ)) :
    Profiles.Curve where
  D := deficit p x
  slope := slope p x
  D_zero := deficit_zero h1 x
  slope_zero := slope_zero h1 hn hmean hpower
  cont := by
    have hI : Continuous (fun r => information p (signal x r)) :=
      continuous_iff_continuousAt.mpr fun r => (amplitude_deriv hp h1 x r).continuousAt
    have hlin : ContinuousOn (fun y : ℝ => 1-y) (Ico 0 1) :=
      continuousOn_const.sub continuousOn_id
    have hs : ContinuousOn snr (Ico 0 1) :=
      continuousOn_id.div hlin fun _ h => (sub_pos.mpr h.2).ne'
    exact (continuousOn_const.mul (hlin.log (fun _ h => (sub_pos.mpr h.2).ne'))).sub
      (hI.comp_continuousOn hs.sqrt)
  slope_cont := slope_continuous hp x
  mono := slope_mono hp h1 hn x
  deriv := fun _ h => deficit_deriv hp h1 hn x h


/-- The linear-estimator upper bound on MMSE for a centered full-power prior. -/
theorem error_le_reference (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    (hn : 0 < (Module.finrank ℝ E : ℝ)) (hmean : ∑ i, p i • x i = 0)
    (hpower : ∑ i, p i * ‖x i‖^2 = (Module.finrank ℝ E : ℝ))
    {s : ℝ} (hs : 0 ≤ s) : error p x s ≤ 1 / (1+s) := by
  simpa only [error_zero h1 hn hmean hpower, sub_zero, mul_one] using
    error_update hp h1 hn x le_rfl hs

/-- I–MMSE in the SNR variable, for positive SNR. -/
theorem information_snr_deriv (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    (hn : 0 < (Module.finrank ℝ E : ℝ)) (x : ι → E) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t => information p (signal x (Real.sqrt t)))
      ((Module.finrank ℝ E : ℝ) / 2 * error p x s) s := by
  have h := (amplitude_deriv hp h1 x _).comp s ((hasDerivAt_id' s).sqrt hs.ne')
  have hsq := Real.sqrt_pos.mpr hs
  apply h.congr_deriv
  unfold error
  field_simp

/-- I–MMSE at zero SNR follows by continuity of the posterior risk. -/
theorem information_snr_zero (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    (hn : 0 < (Module.finrank ℝ E : ℝ)) (hmean : ∑ i, p i • x i = 0)
    (hpower : ∑ i, p i * ‖x i‖^2 = (Module.finrank ℝ E : ℝ)) :
    HasDerivWithinAt (fun t => information p (signal x (Real.sqrt t)))
      ((Module.finrank ℝ E : ℝ) / 2) (Ici 0) 0 := by
  have hI : Continuous (fun r => information p (signal x r)) :=
    continuous_iff_continuousAt.mpr fun r => (amplitude_deriv hp h1 x r).continuousAt
  have hd : DifferentiableOn ℝ (fun t => information p (signal x (Real.sqrt t))) (Ioi 0) :=
    fun _ h => (information_snr_deriv hp h1 hn x h).differentiableAt.differentiableWithinAt
  apply hasDerivWithinAt_Ici_of_tendsto_deriv hd
    ((hI.comp Real.continuous_sqrt).continuousWithinAt) self_mem_nhdsWithin
  have hc := ((error_continuous hp x).continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have hlim := hc.const_mul ((Module.finrank ℝ E : ℝ) / 2)
  rw [error_zero h1 hn hmean hpower, mul_one] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (information_snr_deriv hp h1 hn x ht).deriv.symm

/-- A Gaussian-smoothed profile is evaluated at a strictly subunit signal
fraction η. Further smoothing retains the factor R/Rs in (48). -/
theorem smoothing (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    (hn : 0 < (Module.finrank ℝ E : ℝ)) (x : ι → E)
    {R Rs η : ℝ} (hR : 0 < R) (hs : R ≤ Rs) (hη : η ∈ Ico (0 : ℝ) 1) :
    Rs / R * deficit p x (R / Rs * η) ≤ deficit p x η := by
  have hRs := hR.trans_le hs
  have ha := div_pos hR hRs
  have hb := sub_nonneg.mpr ((div_le_one hRs).mpr hs)
  have h := (deficit_convex hp h1 hn x).2 hη (left_mem_Ico.mpr zero_lt_one)
    ha.le hb (add_sub_cancel _ _)
  simp only [smul_eq_mul, mul_zero, add_zero, deficit_zero h1] at h
  apply (mul_le_mul_of_nonneg_left h (div_pos hRs hR).le).trans
  rw [← mul_assoc, div_mul_div_cancel₀ hR.ne', div_self hRs.ne', one_mul]


end

end TIN.ScalarMMSE
