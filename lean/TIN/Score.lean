import TIN.Stationary
import TIN.Contraction
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Conditional curvature and the Poincaré step for the score estimates

The potential below is minus the logarithm of the conditional Lebesgue
density up to an additive constant. The white Gaussian quadratic must be
included because Stationary.density is relative to the white Gaussian.
-/

namespace TIN.Score

noncomputable section

open TIN.Coercive MeasureTheory Finset
open scoped RealInnerProductSpace

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α : ι → ℝ} {w v : ℝ}

def potential (α : ι → ℝ) (x : ι → E) (p : Params ι E) (w v : ℝ) (i : ι) (y : E) : ℝ :=
  ‖y‖ ^ 2 / (2 * v) - Real.log (Stationary.density α x w p i y)

/-- The directional second derivative of the logarithm of the sum of
exponentials is a tilted variance. -/
theorem log_sum_curvature [Nonempty ι] (hα : ∀ i, 0 < α i) (ℓ b : ι → ℝ) (u : ℝ) :
    0 ≤ deriv (deriv (fun z => Real.log (Dual.S α ℓ b z))) u := by
  have hs (t) : 0 < Dual.S α ℓ b t := Dual.sumExp_pos hα _
  have hf : deriv (fun z => Real.log (Dual.S α ℓ b z)) =
      fun z => Dual.D α ℓ b z / Dual.S α ℓ b z :=
    funext fun z => ((Dual.S_deriv α ℓ b z).log (hs z).ne').deriv
  rw [hf, ((Dual.D_deriv α ℓ b u).fun_div (Dual.S_deriv α ℓ b u) (hs u).ne').deriv]
  apply div_nonneg _ (sq_nonneg _)
  rw [mul_comm (Dual.DD α ℓ b u), ← sq]
  exact sub_nonneg.mpr (Dual.cauchy hα ℓ b u)

omit [Fintype ι] in
private theorem affine_line (x : ι → E) (p : Params ι E) (y z : E) (t : ℝ) :
    affine x p (y + t • z) = Dual.line (affine x p y) (fun j => ⟪p.2 j, z⟫) t := by
  ext j
  simp only [affine, Dual.line, inner_sub_right, inner_add_right, real_inner_smul_right]
  ring

theorem potential_eq (hα : ∀ i, 0 < α i) (x : ι → E) (p : Params ι E) (i : ι) (y : E) :
    potential α x p w v i y = ‖y‖ ^ 2 / (2 * v) - affine x p y i +
      (1 - w) * Real.log (Dual.sumExp α (affine x p y)) := by
  have : Nonempty ι := ⟨i⟩
  have hs := Dual.sumExp_pos hα (affine x p y)
  rw [potential, Stationary.density, Dual.component, one_mul,
    Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hs _).ne',
    Real.log_exp, Real.log_rpow hs]
  ring

/-- The directional second derivative at every point of every line.
Translation of y by the input therefore has the same curvature bound. -/
theorem curvature (hα : ∀ i, 0 < α i) (hw : w ≤ 1)
    (x : ι → E) (p : Params ι E) (i : ι) (y z : E) (u : ℝ) :
    ‖z‖ ^ 2 / v ≤ deriv (deriv (fun t => potential α x p w v i (y + t • z))) u := by
  have : Nonempty ι := ⟨i⟩
  let ℓ := affine x p y
  let b := fun j => ⟪p.2 j, z⟫
  let f := fun t => Real.log (Dual.S α ℓ b t)
  have hs (t) : 0 < Dual.S α ℓ b t := Dual.sumExp_pos hα _
  have hd (t) : DifferentiableAt ℝ f t :=
    ((Dual.S_deriv α ℓ b t).log (hs t).ne').differentiableAt
  have hdf : deriv f = fun t => Dual.D α ℓ b t / Dual.S α ℓ b t :=
    funext fun t => ((Dual.S_deriv α ℓ b t).log (hs t).ne').deriv
  have hdd : DifferentiableAt ℝ (deriv f) u := by
    rw [hdf]
    exact ((Dual.D_deriv α ℓ b u).div (Dual.S_deriv α ℓ b u) (hs u).ne').differentiableAt
  have he : (fun t => potential α x p w v i (y + t • z)) =
      fun t => (‖y‖ ^ 2 + 2 * ⟪y, z⟫ * t + t ^ 2 * ‖z‖ ^ 2) / (2 * v)
        - (ℓ i + t * b i) + (1 - w) * f t := by
    ext t
    rw [potential_eq hα, affine_line, norm_add_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    dsimp only [ℓ, b, f, Dual.S, Dual.line]
    ring
  rw [he]
  have hd₁ : deriv (fun t => (‖y‖ ^ 2 + 2 * ⟪y, z⟫ * t + t ^ 2 * ‖z‖ ^ 2) / (2 * v)
        - (ℓ i + t * b i) + (1 - w) * f t) =
      fun t => (2 * ⟪y, z⟫ + 2 * t * ‖z‖ ^ 2) / (2 * v) - b i + (1 - w) * deriv f t := by
    ext t
    have ht := hasDerivAt_id' t
    have hq := (((ht.const_mul (2 * ⟪y, z⟫)).const_add (‖y‖ ^ 2)).add
      ((ht.pow 2).mul_const (‖z‖ ^ 2))).div_const (2 * v)
    have h := (hq.fun_sub ((ht.mul_const (b i)).const_add (ℓ i))).fun_add
      ((hd t).hasDerivAt.const_mul (1 - w))
    simpa using h.deriv
  have hu := ((((hasDerivAt_id' u).const_mul 2).mul_const (‖z‖ ^ 2)).const_add
    (2 * ⟪y, z⟫)).div_const (2 * v)
  rw [hd₁, ((hu.sub_const (b i)).fun_add (hdd.hasDerivAt.const_mul (1 - w))).deriv]
  have hc : 0 ≤ (1 - w) * deriv (deriv f) u :=
    mul_nonneg (sub_nonneg.mpr hw) (log_sum_curvature hα ℓ b u)
  rw [show 2 * 1 * ‖z‖ ^ 2 / (2 * v) = ‖z‖ ^ 2 / v by ring]
  exact le_add_of_nonneg_right hc


open scoped ContDiff

theorem smooth_potential (hα : ∀ i, 0 < α i)
    (x : ι → E) (p : Params ι E) (i : ι) :
    ContDiff ℝ ∞ (potential α x p w v i) := by
  have : Nonempty ι := ⟨i⟩
  have ha (j : ι) : ContDiff ℝ ∞ (fun y => affine x p y j) :=
    contDiff_const.add (contDiff_const.inner ℝ (contDiff_id.sub contDiff_const))
  have he : ContDiff ℝ ∞ (fun y => Dual.sumExp α (affine x p y)) :=
    ContDiff.sum (fun j _ => contDiff_const.mul (ha j).exp)
  simp_rw [show potential α x p w v i =
      fun y => ‖y‖ ^ 2 / (2 * v) - affine x p y i +
        (1 - w) * Real.log (Dual.sumExp α (affine x p y)) from funext (potential_eq hα x p i)]
  exact (((contDiff_id.norm_sq ℝ).div_const _).sub (ha i)).add
    (contDiff_const.mul (he.log (fun _ => (Dual.sumExp_pos hα _).ne')))

/-- Partial derivative in direction e. -/
def pd (e : E) (f : E → ℝ) (x : E) := fderiv ℝ f x e

/-- Formal adjoint with respect to the weight exp(-V). -/
def adj (V : E → ℝ) (e : E) (f : E → ℝ) (x : E) :=
  pd e V x * f x - pd e f x

variable {V f g : E → ℝ}

theorem smooth_pd (hf : ContDiff ℝ ∞ f) (e : E) : ContDiff ℝ ∞ (pd e f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem smooth_adj (hV : ContDiff ℝ ∞ V) (hf : ContDiff ℝ ∞ f) (e : E) :
    ContDiff ℝ ∞ (adj V e f) :=
  ((smooth_pd hV e).mul hf).sub (smooth_pd hf e)

theorem compact_adj (hf : HasCompactSupport f) (V : E → ℝ) (e : E) :
    HasCompactSupport (adj V e f) :=
  (hf.mul_left (f := pd e V)).sub (hf.fderiv_apply ℝ e)

private theorem pd_pd (hf : ContDiff ℝ ∞ f) (x a b : E) :
    pd a (pd b f) x = fderiv ℝ (fderiv ℝ f) x a b := by
  have hd := ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  unfold pd
  rw [(hd.clm_apply (hasFDerivAt_const b x)).fderiv]
  simp

private theorem pd_comm (hf : ContDiff ℝ ∞ f) (x a b : E) :
    pd a (pd b f) x = pd b (pd a f) x := by
  rw [pd_pd hf, pd_pd hf]
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp) a b

theorem hessian_lower (hα : ∀ i, 0 < α i) (hw : w ≤ 1)
    (x : ι → E) (p : Params ι E) (i : ι) (y z : E) :
    ‖z‖ ^ 2 / v ≤ fderiv ℝ (fderiv ℝ (potential α x p w v i)) y z z := by
  let V := potential α x p w v i
  have hV : ContDiff ℝ ∞ V := smooth_potential hα x p i
  have hl (t : ℝ) : HasDerivAt (fun a : ℝ => y + a • z) z t := by
    simpa using ((hasDerivAt_id' t).smul_const z).const_add y
  have hd (F : E → ℝ) (hF : ContDiff ℝ ∞ F) :
      deriv (fun t : ℝ => F (y + t • z)) = fun t : ℝ => pd z F (y + t • z) :=
    funext fun t => ((hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
      t (hl t)).deriv
  have h := curvature (v := v) hα hw x p i y z 0
  change ‖z‖ ^ 2 / v ≤ deriv (deriv (fun t : ℝ => V (y + t • z))) 0 at h
  rw [hd V hV, hd (pd z V) (smooth_pd hV z)] at h
  simpa only [zero_smul, add_zero, pd_pd hV] using h

theorem commutator (hV : ContDiff ℝ ∞ V) (hf : ContDiff ℝ ∞ f) (a b x : E) :
    pd b (adj V a f) x = adj V a (pd b f) x + pd b (pd a V) x * f x := by
  have hv := ((smooth_pd hV a).differentiable (by simp) x).hasFDerivAt
  have hd := (hf.differentiable (by simp) x).hasFDerivAt
  have hd' := ((smooth_pd hf a).differentiable (by simp) x).hasFDerivAt
  have he : pd b (adj V a f) x =
      pd b (pd a V) x * f x + pd a V x * pd b f x - pd b (pd a f) x := by
    change fderiv ℝ (fun i => pd a V i * f i - pd a f i) x b = _
    rw [((hv.fun_mul hd).fun_sub hd').fderiv]
    simp [pd]
    ring
  rw [he, pd_comm hf]
  unfold adj
  ring

variable [MeasurableSpace E] {μ : Measure E}

/-- Weighted inner product prior to normalization of the density. -/
def pair (μ : Measure E) (V f g : E → ℝ) : ℝ :=
  ∫ x, f x * g x * Real.exp (-V x) ∂μ

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem pair_comm (μ : Measure E) (V f g : E → ℝ) :
    pair μ V f g = pair μ V g f := by
  simp only [pair, mul_comm (f _) (g _)]

variable [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] in
theorem int_pair (hV : ContDiff ℝ ∞ V) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (cg : HasCompactSupport g) :
    Integrable (fun x => f x * g x * Real.exp (-V x)) μ :=
  ((hf.continuous.mul hg.continuous).mul hV.neg.exp.continuous).integrable_of_hasCompactSupport
    ((cg.mul_left (f := f)).mul_right (f' := fun y => Real.exp (-V y)))

/-- The weighted adjoint identity follows from ordinary integration by
parts with the second function multiplied by the density. -/
theorem green (hV : ContDiff ℝ ∞ V) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (cg : HasCompactSupport g) (e : E) :
    pair μ V f (adj V e g) = pair μ V (pd e f) g := by
  let z (x : E) := g x * Real.exp (-V x)
  have hz : ContDiff ℝ ∞ z := hg.mul hV.neg.exp
  have cz : HasCompactSupport z := cg.mul_right
  have hd (x : E) : fderiv ℝ z x e = -(adj V e g x * Real.exp (-V x)) := by
    have hv := (hV.differentiable (by simp) x).hasFDerivAt
    have h := (hg.differentiable (by simp) x).hasFDerivAt.fun_mul hv.fun_neg.exp
    unfold z
    rw [h.fderiv]
    simp [adj, pd]
    ring
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := f) (g := z) (μ := μ) (v := e)
    (((smooth_pd hf e).continuous.mul hz.continuous).integrable_of_hasCompactSupport
      (cz.mul_left (f := pd e f)))
    ((hf.continuous.mul (smooth_pd hz e).continuous).integrable_of_hasCompactSupport
      ((cz.fderiv_apply ℝ e).mul_left (f := f)))
    ((hf.continuous.mul hz.continuous).integrable_of_hasCompactSupport
      (cz.mul_left (f := f)))
    (fun y _ => hf.differentiable (by simp) y) (fun y _ => hz.differentiable (by simp) y)
  simp only [hd, mul_neg, integral_neg, neg_inj] at h
  simpa only [pair, pd, z, mul_assoc] using h

/-- The integrated commutator identity for a pair of directions. -/
theorem bochner_entry (hV : ContDiff ℝ ∞ V) (hf : ContDiff ℝ ∞ f)
    (cf : HasCompactSupport f) (a b : E) :
    pair μ V (adj V a (pd a f)) (adj V b (pd b f)) =
      pair μ V (pd a (pd b f)) (pd a (pd b f)) +
      pair μ V (fun x => pd b (pd a V) x * pd a f x) (pd b f) := by
  have ha := smooth_pd hf a
  have hb := smooth_pd hf b
  have ca : HasCompactSupport (pd a f) := cf.fderiv_apply ℝ a
  have cb : HasCompactSupport (pd b f) := cf.fderiv_apply ℝ b
  rw [green hV (smooth_adj hV ha a) hb cb b]
  have hc : pair μ V (adj V a (pd b (pd a f))) (pd b f) =
      pair μ V (pd a (pd b f)) (pd a (pd b f)) := by
    rw [pair_comm, green hV hb (smooth_pd ha b) (ca.fderiv_apply ℝ b) a,
      show pd b (pd a f) = pd a (pd b f) from funext fun x => pd_comm hf x b a]
  rw [← hc]
  unfold pair
  simp only [commutator hV ha, add_mul]
  exact integral_add
    (int_pair hV (smooth_adj hV (smooth_pd ha b) a) hb cb)
    (int_pair hV ((smooth_pd (smooth_pd hV a) b).mul ha) hb cb)

variable {J : Type*} [Fintype J]

/-- Nonnegative weighted Laplacian on test functions. -/
def generator (V : E → ℝ) (e : J → E) (f : E → ℝ) (x : E) :=
  ∑ i, adj V (e i) (pd (e i) f) x

omit [FiniteDimensional ℝ E] in
theorem gen_sum (hV : ContDiff ℝ ∞ V) (hg : ContDiff ℝ ∞ g)
    (hf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f) (e : J → E) :
    pair μ V g (generator V e f) = ∑ i, pair μ V g (adj V (e i) (pd (e i) f)) := by
  simp only [pair, generator, mul_sum, sum_mul]
  exact integral_finsetSum _ fun i _ =>
    int_pair hV hg (smooth_adj hV (smooth_pd hf _) _) (compact_adj (cf.fderiv_apply ℝ _) _ _)

omit [FiniteDimensional ℝ E] in
private theorem curv_sum (hV : ContDiff ℝ ∞ V) (hf : ContDiff ℝ ∞ f)
    (cf : HasCompactSupport f) {e : J → E} (he : Orthonormal ℝ e) (hv : 0 < v)
    (hc : ∀ x z, ‖z‖ ^ 2 / v ≤ fderiv ℝ (fderiv ℝ V) x z z) :
    (∑ i, pair μ V (pd (e i) f) (pd (e i) f)) ≤
      v * ∑ i, ∑ j, pair μ V
        (fun x => pd (e i) (pd (e j) V) x * pd (e j) f x) (pd (e i) f) := by
  let P := fun i x => pd (e i) f x * pd (e i) f x * Real.exp (-V x)
  let C := fun i j x =>
    pd (e i) (pd (e j) V) x * pd (e j) f x * pd (e i) f x * Real.exp (-V x)
  have hp (i : J) : Integrable (P i) μ := int_pair hV (smooth_pd hf _)
    (smooth_pd hf _) (cf.fderiv_apply ℝ _)
  have hC (i j : J) : Integrable (C i j) μ :=
    int_pair hV ((smooth_pd (smooth_pd hV _) _).mul (smooth_pd hf _))
      (smooth_pd hf _) (cf.fderiv_apply ℝ _)
  have hi (i : J) : Integrable (fun x => ∑ j, C i j x) μ :=
    integrable_finsetSum _ fun j _ => hC i j
  change (∑ i, ∫ x, P i x ∂μ) ≤ v * ∑ i, ∑ j, ∫ x, C i j x ∂μ
  simp_rw [← integral_finsetSum _ (fun i _ => hp i),
    ← integral_finsetSum _ (fun j _ => hC _ j)]
  rw [← integral_finsetSum _ (fun i _ => hi i), ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ (fun i _ => hp i))
    ((integrable_finsetSum _ (fun i _ => hi i)).const_mul _) ?_
  intro x
  let d := fun i => pd (e i) f x
  let z := ∑ i, d i • e i
  have hz : ‖z‖ ^ 2 = ∑ i, d i * d i := by
    rw [← real_inner_self_eq_norm_sq]
    simpa only [conj_trivial] using he.inner_sum d d univ
  have h := (div_le_iff₀' hv).mp (hc x z)
  rw [hz] at h
  have heq : fderiv ℝ (fderiv ℝ V) x z z =
      ∑ i, ∑ j, pd (e i) (pd (e j) V) x * d j * d i := by
    dsimp only [z]
    simp only [pd_pd hV, map_sum, map_smul, _root_.sum_apply,
      smul_apply, smul_eq_mul, mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hV.contDiffAt.isSymmSndFDerivAt (by simp) (e j) (e i)]
    ring
  rw [heq] at h
  simpa only [P, C, d, sum_mul, mul_assoc] using
    mul_le_mul_of_nonneg_right h (Real.exp_pos (-V x)).le

/-- Integrated Bochner estimate, obtained by two weighted integrations
by parts. The discarded sum consists of squares of second derivatives. -/
theorem bochner (hV : ContDiff ℝ ∞ V) (hf : ContDiff ℝ ∞ f)
    (cf : HasCompactSupport f) {e : J → E} (he : Orthonormal ℝ e) (hv : 0 < v)
    (hc : ∀ x z, ‖z‖ ^ 2 / v ≤ fderiv ℝ (fderiv ℝ V) x z z) :
    (∑ i, pair μ V (pd (e i) f) (pd (e i) f)) ≤
      v * pair μ V (generator V e f) (generator V e f) := by
  have hg : ContDiff ℝ ∞ (generator V e f) :=
    ContDiff.sum fun i _ => smooth_adj hV (smooth_pd hf _) _
  refine (curv_sum hV hf cf he hv hc).trans (mul_le_mul_of_nonneg_left ?_ hv.le)
  rw [gen_sum hV hg hf cf]
  refine sum_le_sum fun i _ => ?_
  rw [pair_comm μ V (generator V e f), gen_sum hV (smooth_adj hV (smooth_pd hf _) _) hf cf]
  refine sum_le_sum fun j _ => ?_
  rw [pair_comm μ V (adj V (e i) _), bochner_entry hV hf cf]
  exact le_add_of_nonneg_left (integral_nonneg (fun x =>
    mul_nonneg (mul_self_nonneg _) (Real.exp_pos _).le))


omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E]
    [μ.IsAddHaarMeasure] in
private theorem weighted_young (v : ℝ)
    (hf : Integrable (fun x => f x * f x * Real.exp (-V x)) μ)
    (hg : Integrable (fun x => g x * g x * Real.exp (-V x)) μ)
    (hfg : Integrable (fun x => f x * g x * Real.exp (-V x)) μ) :
    2 * v * pair μ V f g ≤ v ^ 2 * pair μ V f f + pair μ V g g := by
  unfold pair
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hf.const_mul _) hg]
  refine integral_mono (hfg.const_mul _) ((hf.const_mul _).add hg) ?_
  intro x
  linarith only [mul_nonneg (sq_nonneg (v * f x - g x)) (Real.exp_pos (-V x)).le]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E]
    [μ.IsAddHaarMeasure] in
private theorem pair_residual
    (hf : Integrable (fun x => f x * f x * Real.exp (-V x)) μ)
    (hg : Integrable (fun x => g x * g x * Real.exp (-V x)) μ)
    (hfg : Integrable (fun x => f x * g x * Real.exp (-V x)) μ) :
    pair μ V (f - g) (f - g) = pair μ V f f - 2 * pair μ V f g + pair μ V g g := by
  unfold pair
  rw [← integral_const_mul, ← integral_sub hf (hfg.const_mul _),
    ← integral_add (show Integrable (fun x => f x * f x * Real.exp (-V x) -
      2 * (f x * g x * Real.exp (-V x))) μ from hf.sub (hfg.const_mul 2)) hg]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Pi.sub_apply]
  ring

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem compact_generator (cf : HasCompactSupport f) (e : J → E) :
    HasCompactSupport (generator V e f) := by
  classical
  have h (s : Finset J) : HasCompactSupport (∑ i ∈ s, adj V (e i) (pd (e i) f)) := by
    induction s using Finset.induction_on with
    | empty => simpa using (HasCompactSupport.zero : HasCompactSupport (0 : E → ℝ))
    | @insert i s hi ih =>
      rw [sum_insert hi]
      exact (compact_adj (cf.fderiv_apply ℝ _) _ _).add ih
  convert h univ using 1
  ext x
  simp [generator]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem smooth_generator (hV : ContDiff ℝ ∞ V) (hf : ContDiff ℝ ∞ f) (e : J → E) :
    ContDiff ℝ ∞ (generator V e f) :=
  ContDiff.sum fun _ _ => smooth_adj hV (smooth_pd hf _) _

/-- Approximation of the centered function by the range of the weighted
generator on smooth compactly supported functions. This is the remaining
analytic density condition for the Poincaré step. -/
def InRangeClosure (μ : Measure E) (V : E → ℝ) (e : J → E) (f : E → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ g, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
    pair μ V (f - generator V e g) (f - generator V e g) ≤ ε

/-- Weighted Poincaré from curvature and range approximation. The proof
tests against Lg, completes a square and uses the Bochner estimate. -/
theorem poincare (hV : ContDiff ℝ ∞ V) (hf : ContDiff ℝ ∞ f)
    {e : J → E} (he : Orthonormal ℝ e) (hv : 0 < v)
    (hc : ∀ x z, ‖z‖ ^ 2 / v ≤ fderiv ℝ (fderiv ℝ V) x z z)
    (hφ : Integrable (fun x => f x * f x * Real.exp (-V x)) μ)
    (hd : ∀ i, Integrable (fun x =>
      pd (e i) f x * pd (e i) f x * Real.exp (-V x)) μ)
    (ha : InRangeClosure μ V e f) :
    pair μ V f f ≤ v * ∑ i, pair μ V (pd (e i) f) (pd (e i) f) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨g, hg, cg, herr⟩ := ha ε hε
  have hL : ContDiff ℝ ∞ (generator V e g) :=
    ContDiff.sum fun i _ => smooth_adj hV (smooth_pd hg _) _
  have cL : HasCompactSupport (generator V e g) := compact_generator cg e
  rw [pair_residual hφ (int_pair hV hL hL cL) (int_pair hV hf hL cL)] at herr
  have hpair : 2 * v * pair μ V f (generator V e g) ≤
      v ^ 2 * (∑ i, pair μ V (pd (e i) f) (pd (e i) f)) +
        ∑ i, pair μ V (pd (e i) g) (pd (e i) g) := by
    rw [gen_sum hV hf hg cg, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [green hV hf (smooth_pd hg _) (cg.fderiv_apply ℝ _) _]
    exact weighted_young v (hd i)
      (int_pair hV (smooth_pd hg _) (smooth_pd hg _) (cg.fderiv_apply ℝ _))
      (int_pair hV (smooth_pd hf _) (smooth_pd hg _) (cg.fderiv_apply ℝ _))
  apply (mul_le_mul_iff_right₀ hv).mp
  linarith only [mul_le_mul_of_nonneg_left herr hv.le, hpair,
    bochner (μ := μ) hV hg cg he hv hc]

/-- Poincaré for one component of the exponential family, including
arbitrary translations and arbitrary finite choices of the slopes. -/
theorem conditional_poincare (hα : ∀ i, 0 < α i) (hw : w ≤ 1) (hv : 0 < v)
    (x : ι → E) (p : Params ι E) (r : ι) {e : J → E} (he : Orthonormal ℝ e)
    (hf : ContDiff ℝ ∞ f)
    (hφ : Integrable (fun y => f y * f y * Real.exp (-potential α x p w v r y)) μ)
    (hd : ∀ i, Integrable (fun y =>
      pd (e i) f y * pd (e i) f y * Real.exp (-potential α x p w v r y)) μ)
    (ha : InRangeClosure μ (potential α x p w v r) e f) :
    pair μ (potential α x p w v r) f f ≤
      v * ∑ i, pair μ (potential α x p w v r) (pd (e i) f) (pd (e i) f) :=
  poincare (smooth_potential hα x p r) hf he hv (hessian_lower hα hw x p r) hφ hd ha

section Smoothing

variable {H D : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    {K S : Submodule ℝ H} [K.HasOrthogonalProjection]
    {U : J → D →ₗᵢ[ℝ] H} {s : ℝ} {e : J → E} {x : ι → E} {p : Params ι E}

/-- The smoothed, conditionally centered test F is represented in each
component by value F r. The two norm identities specify the disintegration
of the L² norms over the finite input. The factor c is the white Gaussian
normalizing constant in the chosen Haar measure. No variance estimate is
included. -/
structure ConditionalTests (μ : Measure E) (α : ι → ℝ) (x : ι → E) (p : Params ι E)
    (w v s : ℝ) (e : J → E) (K S : Submodule ℝ H) [K.HasOrthogonalProjection]
    (U : J → D →ₗᵢ[ℝ] H) where
  coordinates : Contraction.Coordinates K U
  tests : Set H
  dense : (S : Set H) ⊆ closure tests
  grad : H → J → D
  ibp : ∀ F ∈ tests, ∀ i h, ⟪F, U i h⟫ = Real.sqrt s * ⟪grad F i, h⟫
  c : ℝ
  c_pos : 0 < c
  value : H → ι → E → ℝ
  smooth : ∀ F ∈ tests, ∀ r, ContDiff ℝ ∞ (value F r)
  square : ∀ F ∈ tests, ∀ r, Integrable (fun y =>
    value F r y * value F r y * Real.exp (-potential α x p w v r y)) μ
  square_pd : ∀ F ∈ tests, ∀ r i, Integrable (fun y =>
    pd (e i) (value F r) y * pd (e i) (value F r) y * Real.exp (-potential α x p w v r y)) μ
  approx : ∀ F ∈ tests, ∀ r, InRangeClosure μ (potential α x p w v r) e (value F r)
  norm_value : ∀ F ∈ tests, ‖K.starProjection F‖ ^ 2 =
    ∑ r, α r * c * pair μ (potential α x p w v r) (value F r) (value F r)
  norm_grad : ∀ F ∈ tests, ∀ i, ‖grad F i‖ ^ 2 =
    ∑ r, α r * c * pair μ (potential α x p w v r)
      (pd (e i) (value F r)) (pd (e i) (value F r))

/-- Applying the component estimate and summing over the input removes the
Poincaré hypothesis of the Hilbert space argument. -/
def ConditionalTests.toSmoothTests (h : ConditionalTests μ α x p w v s e K S U)
    (hα : ∀ i, 0 < α i) (hw : w ≤ 1) (hv : 0 < v) (he : Orthonormal ℝ e) :
    Contraction.SmoothTests K S U v s where
  coordinates := h.coordinates
  tests := h.tests
  dense := h.dense
  grad := h.grad
  ibp := h.ibp
  poincare := by
    intro F hF
    rw [h.norm_value F hF]
    simp_rw [h.norm_grad F hF]
    rw [sum_comm (s := univ) (t := univ), mul_sum]
    refine sum_le_sum fun r _ => ?_
    rw [← mul_sum, mul_left_comm v]
    exact mul_le_mul_of_nonneg_left
      (conditional_poincare hα hw hv x p r he (h.smooth F hF r) (h.square F hF r)
        (h.square_pd F hF r) (h.approx F hF r)) (mul_pos (hα r) h.c_pos).le

/-- The two score estimates from conditional curvature. The hypotheses
on B encode centering given X, and Q is the unrevealed observation space. -/
theorem ConditionalTests.scores [S.HasOrthogonalProjection] {B Q : Submodule ℝ H}
    [Q.HasOrthogonalProjection] (h : ConditionalTests μ α x p w v s e K S U)
    (hα : ∀ i, 0 < α i) (hw : w ≤ 1) (hv : 0 < v) (hs : 0 < s)
    (he : Orthonormal ℝ e) (hBK : B ≤ Kᗮ) (hBS : B ≤ Sᗮ) (hQ : Q ≤ B ⊔ S)
    {b u : H} (hb : b ∈ B) (hu : u ∈ K) (k : ℝ) :
    ‖S.starProjection u‖ ^ 2 ≤ v / (v + s) * ‖u‖ ^ 2 ∧
    ‖Q.starProjection (b - k • u)‖ ^ 2 ≤ ‖b‖ ^ 2 + k ^ 2 * (v / (v + s)) * ‖u‖ ^ 2 := by
  let t := h.toSmoothTests hα hw hv he
  exact ⟨t.score hv.le hs hu, t.prediction hv.le hs hBK hBS hQ hb hu k⟩

end Smoothing
end
end TIN.Score


namespace TIN.GroundState

/-! ## Ground state conjugation for the weighted generator -/

noncomputable section

open TIN.Score Finset MeasureTheory
open scoped ContDiff

variable {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype J]
    {V g χ : E → ℝ}

def grad (V : E → ℝ) (b : E) (g : E → ℝ) (x : E) :=
  pd b g x + pd b V x / 2 * g x

def W (V : E → ℝ) (e : J → E) (x : E) :=
  ∑ i, (pd (e i) V x ^ 2 / 4 - pd (e i) (pd (e i) V) x / 2)

theorem smooth_grad (hV : ContDiff ℝ ∞ V) (hg : ContDiff ℝ ∞ g) (b : E) :
    ContDiff ℝ ∞ (grad V b g) :=
  (smooth_pd hg b).add (((smooth_pd hV b).div_const _).mul hg)

theorem continuous_W (hV : ContDiff ℝ ∞ V) (e : J → E) : Continuous (W V e) :=
  (ContDiff.sum (fun i _ => (((smooth_pd hV (e i)).pow 2).div_const 4).sub
    ((smooth_pd (smooth_pd hV (e i)) (e i)).div_const 2))).continuous

theorem pd_tilt (hV : ContDiff ℝ ∞ V) (hg : ContDiff ℝ ∞ g) (b x : E) :
    pd b (fun y => g y * Real.exp (V y / 2)) x =
      grad V b g x * Real.exp (V x / 2) := by
  simp only [div_eq_mul_inv]
  have hd := ((hV.differentiable (by simp) x).hasFDerivAt.fun_mul (hasFDerivAt_const (2 : ℝ)⁻¹ x)).exp
  have hm := (hg.differentiable (by simp) x).hasFDerivAt.fun_mul hd
  unfold grad pd
  rw [hm.fderiv]
  simp
  ring

theorem pd_grad (hV : ContDiff ℝ ∞ V) (hg : ContDiff ℝ ∞ g) (b x : E) :
    pd b (grad V b g) x = pd b (pd b g) x + pd b (pd b V) x / 2 * g x +
      pd b V x / 2 * pd b g x := by
  have hd := ((smooth_pd hV b).differentiable (by simp) x).hasFDerivAt.fun_mul
    (hasFDerivAt_const (2 : ℝ)⁻¹ x)
  have hm := ((smooth_pd hg b).differentiable (by simp) x).hasFDerivAt.fun_add
    (hd.fun_mul (hg.differentiable (by simp) x).hasFDerivAt)
  change fderiv ℝ (fun y => pd b g y + pd b V y / 2 * g y) x b = _
  simp only [div_eq_mul_inv]
  rw [hm.fderiv]
  simp [pd]
  ring

theorem schrodinger (hV : ContDiff ℝ ∞ V) (hg : ContDiff ℝ ∞ g) (e : J → E) (x : E) :
    (∑ i, (pd (e i) V x / 2 * grad V (e i) g x - pd (e i) (grad V (e i) g) x)) =
      W V e x * g x - ∑ i, pd (e i) (pd (e i) g) x := by
  rw [W, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [pd_grad hV hg, grad]
  ring

theorem conjugation (hV : ContDiff ℝ ∞ V) (hg : ContDiff ℝ ∞ g) (e : J → E) (x : E) :
    generator V e (fun y => g y * Real.exp (V y / 2)) x * Real.exp (-V x / 2) =
      W V e x * g x - ∑ i, pd (e i) (pd (e i) g) x := by
  rw [← schrodinger hV hg, generator, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  have hd := funext (pd_tilt hV hg (e i))
  rw [adj, hd, pd_tilt hV (smooth_grad hV hg _), neg_div, Real.exp_neg]
  unfold grad
  field_simp
  ring

private theorem product_pd (hχ : ContDiff ℝ ∞ χ) (hg : ContDiff ℝ ∞ g) (b x : E) :
    pd b (χ * g) x = pd b χ x * g x + χ x * pd b g x := by
  have hd := (hχ.differentiable (by simp) x).hasFDerivAt.mul
    (hg.differentiable (by simp) x).hasFDerivAt
  unfold pd
  rw [hd.fderiv]
  simp
  ring

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] in
private theorem main_int (hV : ContDiff ℝ ∞ V) (hg : ContDiff ℝ ∞ g)
    (hχ : ContDiff ℝ ∞ χ) (cχ : HasCompactSupport χ) (b : E) :
    Integrable (fun x => χ x ^ 2 * g x *
      (pd b V x / 2 * grad V b g x - pd b (grad V b g) x)) μ := by
  have hd := smooth_grad hV hg b
  refine (((hχ.pow 2).mul hg).mul
    ((((smooth_pd hV b).div_const 2).mul hd).sub (smooth_pd hd b))).continuous.integrable_of_hasCompactSupport ?_
  have c : HasCompactSupport (fun x => χ x ^ 2) := by
    simp only [sq]
    exact cχ.mul_right
  exact (c.mul_right (f' := g)).mul_right

theorem caccioppoli_entry (hV : ContDiff ℝ ∞ V) (hg : ContDiff ℝ ∞ g)
    (hχ : ContDiff ℝ ∞ χ) (cχ : HasCompactSupport χ) (b : E) :
    (∫ x, grad V b (χ * g) x ^ 2 ∂μ) =
      (∫ x, χ x ^ 2 * g x * (pd b V x / 2 * grad V b g x - pd b (grad V b g) x) ∂μ)
      + (∫ x, pd b χ x ^ 2 * g x ^ 2 ∂μ) := by
  let h := χ * χ * g
  let d := grad V b g
  have hh : ContDiff ℝ ∞ h := (hχ.mul hχ).mul hg
  have ch : HasCompactSupport h := (cχ.mul_right (f' := χ)).mul_right
  have hd : ContDiff ℝ ∞ d := smooth_grad hV hg b
  have hi₁ : Integrable (fun x => pd b h x * d x) μ :=
    ((smooth_pd hh b).continuous.mul hd.continuous).integrable_of_hasCompactSupport
      ((ch.fderiv_apply ℝ b).mul_right (f' := d))
  have hi₂ : Integrable (fun x => h x * pd b d x) μ :=
    (hh.continuous.mul (smooth_pd hd b).continuous).integrable_of_hasCompactSupport
      (ch.mul_right (f' := pd b d))
  have hi₃ : Integrable (fun x => pd b χ x ^ 2 * g x ^ 2) μ := by
    refine (((smooth_pd hχ b).pow 2).mul (hg.pow 2)).continuous.integrable_of_hasCompactSupport ?_
    simp only [sq]
    exact ((cχ.fderiv_apply ℝ b).mul_right (f' := pd b χ)).mul_right
  have he : (∫ x, h x * pd b d x ∂μ) = -(∫ x, pd b h x * d x ∂μ) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := b) (f := h) (g := d)
      hi₁ hi₂ ((hh.continuous.mul hd.continuous).integrable_of_hasCompactSupport
        (ch.mul_right (f' := d)))
      (fun y _ => hh.differentiable (by simp) y) (fun y _ => hd.differentiable (by simp) y)
  have hz : (∫ x, pd b h x * d x + h x * pd b d x ∂μ) = 0 := by
    rw [integral_add hi₁ hi₂, he, add_neg_cancel]
  have hi₄ := main_int (μ := μ) hV hg hχ cχ b
  have hu : Integrable (fun x => pd b h x * d x + h x * pd b d x) μ := hi₁.add hi₂
  have ht := hi₄.add hi₃
  rw [← integral_add hi₄ hi₃, ← add_zero (∫ x, χ x ^ 2 * g x *
    (pd b V x / 2 * grad V b g x - pd b (grad V b g) x) + pd b χ x ^ 2 * g x ^ 2 ∂μ),
    ← hz]
  refine Eq.trans ?_ (integral_add ht hu)
  apply integral_congr_ae
  filter_upwards with x
  have hcc : ContDiff ℝ ∞ (χ * χ) := hχ.mul hχ
  have dh : pd b h x = pd b (χ * χ) x * g x + (χ * χ) x * pd b g x :=
    product_pd hcc hg b x
  rw [dh, product_pd hχ hχ]
  simp only [h, d, grad, product_pd hχ hg, Pi.mul_apply]
  ring

/-- Exact Caccioppoli identity in ground state coordinates. -/
theorem caccioppoli (hV : ContDiff ℝ ∞ V) (hg : ContDiff ℝ ∞ g)
    (hχ : ContDiff ℝ ∞ χ) (cχ : HasCompactSupport χ) (e : J → E) :
    (∑ i, ∫ x, grad V (e i) (χ * g) x ^ 2 ∂μ) =
      (∫ x, χ x ^ 2 * g x * (W V e x * g x - ∑ i, pd (e i) (pd (e i) g) x) ∂μ) +
      ∑ i, ∫ x, pd (e i) χ x ^ 2 * g x ^ 2 ∂μ := by
  simp_rw [caccioppoli_entry hV hg hχ cχ, ← schrodinger hV hg, mul_sum]
  rw [sum_add_distrib, integral_finsetSum _ (fun i _ => main_int hV hg hχ cχ (e i))]

end
end TIN.GroundState
