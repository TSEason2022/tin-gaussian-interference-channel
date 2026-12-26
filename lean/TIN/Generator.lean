import TIN.Score
import TIN.WeakLaplacian
import TIN.WeakConstant
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Density of the range of the reversible generator

The map from the weighted space to ordinary L² is multiplication by the
square root of the weight. This lets us use the orthogonal complement of
the image of the generator on smooth compactly supported functions.
-/

namespace TIN.Generator
open MeasureTheory TIN.Score
open scoped ContDiff RealInnerProductSpace
noncomputable section

variable {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] [Fintype J]
    {V f g : E → ℝ} {e : J → E}

def root (V : E → ℝ) (x : E) := Real.exp (-V x / 2)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] in
theorem root_sq (V : E → ℝ) (x : E) : root V x * root V x = Real.exp (-V x) := by
  rw [root, ← Real.exp_add, add_halves]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem smooth_root (hV : ContDiff ℝ ∞ V) : ContDiff ℝ ∞ (root V) :=
  (hV.neg.div_const _).exp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem smooth_gen (hV : ContDiff ℝ ∞ V) (hg : ContDiff ℝ ∞ g) (e : J → E) :
    ContDiff ℝ ∞ (generator V e g) :=
  ContDiff.sum fun _ _ => smooth_adj hV (smooth_pd hg _) _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem support_gen (cg : HasCompactSupport g) (e : J → E) (V : E → ℝ) :
    HasCompactSupport (generator V e g) := by
  classical
  have h (s : Finset J) : HasCompactSupport (∑ i ∈ s, adj V (e i) (pd (e i) g)) := by
    induction s using Finset.induction_on with
    | empty => simpa using (HasCompactSupport.zero : HasCompactSupport (0 : E → ℝ))
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (compact_adj (cg.fderiv_apply ℝ _) _ _).add ih
  convert h Finset.univ using 1
  ext x
  simp [generator]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem gen_add (V : E → ℝ) (e : J → E) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (x : E) :
    generator V e (f + g) x = generator V e f x + generator V e g x := by
  have h (a : E) : pd a (f + g) = pd a f + pd a g := by
    ext y
    simp [pd, fderiv_add (hf.differentiable (by simp) y) (hg.differentiable (by simp) y)]
  rw [generator, generator, generator, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h, adj, adj, adj]
  simp only [pd, Pi.add_apply]
  rw [fderiv_add ((smooth_pd hf (e i)).differentiable (by simp) x)
    ((smooth_pd hg (e i)).differentiable (by simp) x)]
  simp only [add_apply]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem gen_smul (V : E → ℝ) (e : J → E) (hf : ContDiff ℝ ∞ f) (r : ℝ) (x : E) :
    generator V e (r • f) x = r * generator V e f x := by
  have h (a : E) : pd a (r • f) = r • pd a f := by
    ext y
    rw [pd, fderiv_const_smul (hf.differentiable (by simp) y)]
    rfl
  rw [generator, generator, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h, adj, adj]
  have hpd : pd (e i) (r • pd (e i) f) x = r * pd (e i) (pd (e i) f) x := by
    change fderiv ℝ (r • pd (e i) f) x _ = _
    rw [fderiv_const_smul ((smooth_pd hf (e i)).differentiable (by simp) x)]
    rfl
  rw [hpd]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

def image (μ : Measure E) (V : E → ℝ) (e : J → E) : Submodule ℝ (Lp ℝ 2 μ) where
  carrier := {u | ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      ∀ᵐ x ∂μ, u x = generator V e g x * root V x}
  zero_mem' := by
    refine ⟨0, contDiff_const, HasCompactSupport.zero, ?_⟩
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
    rw [hx]
    have hz (a : E) : pd a (0 : E → ℝ) = 0 := by ext; simp [pd]
    simp [generator, adj, hz]
  add_mem' := by
    rintro u v ⟨f,hf,cf,huf⟩ ⟨g,hg,cg,hvg⟩
    refine ⟨f + g, hf.add hg, cf.add cg, ?_⟩
    filter_upwards [Lp.coeFn_add u v, huf, hvg] with x hx hy hz
    rw [hx, Pi.add_apply, hy, hz, gen_add V e hf hg, add_mul]
  smul_mem' := by
    rintro r u ⟨f,hf,cf,huf⟩
    refine ⟨r • f, contDiff_const.smul hf, cf.smul_left, ?_⟩
    filter_upwards [Lp.coeFn_smul r u, huf] with x hx hy
    rw [hx, Pi.smul_apply, smul_eq_mul, hy, gen_smul V e hf, mul_assoc]

def Nullspace (μ : Measure E) (V : E → ℝ) (e : J → E) : Prop :=
  ∀ u : E → ℝ, MemLp u 2 μ →
    (∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∫ x, u x * (generator V e g x * root V x) ∂μ) = 0) →
    ∃ c : ℝ, ∀ᵐ x ∂μ, u x = c * root V x

omit [FiniteDimensional ℝ E] in
theorem dense_of_nullspace (hV : ContDiff ℝ ∞ V) (hf : ContDiff ℝ ∞ f)
    (hφ : Integrable (fun x => f x * f x * Real.exp (-V x)) μ)
    (hmean : (∫ x, f x * Real.exp (-V x) ∂μ) = 0)
    (hn : Nullspace μ V e) : InRangeClosure μ V e f := by
  let F := fun x => f x * root V x
  have hF : MemLp F 2 μ := by
    apply (memLp_two_iff_integrable_sq (hf.continuous.mul
      (smooth_root hV).continuous).aestronglyMeasurable).2
    simp only [Pi.mul_apply, mul_pow]
    simpa only [sq, root_sq] using hφ
  let w := hF.toLp F
  have hw : w ∈ (image μ V e).topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal']
    intro u hu
    obtain ⟨c, huc⟩ := hn u (Lp.memLp u) (by
      intro g hg cg
      let G := fun x => generator V e g x * root V x
      have hG : MemLp G 2 μ := ((smooth_gen hV hg e).continuous.mul
        (smooth_root hV).continuous).memLp_of_hasCompactSupport (support_gen cg e V).mul_right
      have hx : hG.toLp G ∈ image μ V e := ⟨g, hg, cg, hG.coeFn_toLp⟩
      have hh := ((image μ V e).mem_orthogonal' u).mp hu _ hx
      rw [MeasureTheory.L2.inner_def] at hh
      refine Eq.trans (integral_congr_ae ?_) hh
      filter_upwards [hG.coeFn_toLp] with x hx
      rw [hx]; simp only [G, RCLike.inner_apply, conj_trivial, mul_comm])
    rw [MeasureTheory.L2.inner_def]
    refine Eq.trans (integral_congr_ae ?_) (show (∫ x, c * (f x * Real.exp (-V x)) ∂μ) = 0 by
      rw [integral_const_mul, hmean, mul_zero])
    filter_upwards [hF.coeFn_toLp, huc] with x hx hy
    simp only [w, F, hx, hy, RCLike.inner_apply, conj_trivial, ← root_sq]
    ring
  intro ε hε
  obtain ⟨u, hu, hwu⟩ := Metric.mem_closure_iff.mp hw _ (Real.sqrt_pos.mpr hε)
  obtain ⟨g,hg,cg,hug⟩ := hu
  refine ⟨g, hg, cg, ?_⟩
  rw [dist_eq_norm] at hwu
  have hs := (Real.lt_sqrt (norm_nonneg _)).mp hwu
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def] at hs
  refine le_of_eq_of_le (integral_congr_ae ?_) hs.le
  filter_upwards [Lp.coeFn_sub w u, hF.coeFn_toLp, hug] with x hx hy hz
  rw [hx]
  simp only [w, hy, F, Pi.sub_apply, hz, RCLike.inner_apply, conj_trivial, ← root_sq]
  ring

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E]
    [μ.IsAddHaarMeasure] in
private theorem integral_cs (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have norm_eq {z : E → ℝ} (hz : MemLp z 2 μ) :
      ‖hz.toLp z‖ = Real.sqrt (∫ x, z x ^ 2 ∂μ) := by
    conv => lhs; rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      MeasureTheory.L2.inner_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hz.coeFn_toLp] with x hx
    simp only [hx, RCLike.inner_apply, conj_trivial, sq]
  rw [← norm_eq hf, ← norm_eq hg, ← Real.norm_eq_abs]
  refine le_of_eq_of_le (congrArg norm ?_) (norm_inner_le_norm (𝕜 := ℝ) (hf.toLp f) (hg.toLp g))
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx,hy]
  simp [mul_comm]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem mem_compact {K : Set E} (hK : IsCompact K) (hf : Continuous f) :
    MemLp f 2 (μ.restrict K) :=
  (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
    ((hf.pow 2).continuousOn.integrableOn_compact hK)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem local_bound {K : Set E} (hK : IsCompact K)
    (hf : MemLp f 2 μ) (hg : Continuous g)
    (he : (∫ x in K, (f x - g x)^2 ∂μ) ≤ 1) :
    (∫ x in K, (g x)^2 ∂μ) ≤ 2 * ((∫ x, (f x)^2 ∂μ) + 1) := by
  have hi := (hf.restrict K).integrable_sq
  have hi' : Integrable (fun x => (f x - g x)^2) (μ.restrict K) := ((hf.restrict K).sub (mem_compact hK hg)).integrable_sq
  have hf' : (∫ x in K, f x ^ 2 ∂μ) ≤ ∫ x, f x ^ 2 ∂μ :=
    setIntegral_le_integral hf.integrable_sq (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add hf' he) (by norm_num : (0:ℝ) ≤ 2))
  rw [← integral_add hi hi', ← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    ((hi.add hi').const_mul _) (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  linarith only [sq_nonneg (2*f x - g x)]

variable {χ : E → ℝ}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem error_term {K : Set E} (hK : IsCompact K)
    (hg : Continuous g) (hχ : Continuous χ) (hb : ∀ x, |χ x| ≤ 1)
    (hc : tsupport χ ⊆ K) {R : E → ℝ} (hR : Continuous R) :
    (∫ x, χ x ^ 2 * g x * R x ∂μ) ≤
      Real.sqrt (∫ x in K, (g x)^2 ∂μ) * Real.sqrt (∫ x in K, (R x)^2 ∂μ) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)
    (f := fun x => χ x ^ 2 * g x * R x) (by
      intro x hx
      have hz := image_eq_zero_of_notMem_tsupport (mt (@hc x) hx)
      simp [hz])]
  have hi : MemLp (fun x => χ x ^ 2 * g x) 2 (μ.restrict K) :=
    mem_compact hK ((hχ.pow 2).mul hg)
  refine (le_abs_self _).trans ((integral_cs hi (mem_compact hK hR)).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)))
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (mem_compact hK hg).integrable_sq (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [mul_pow]
  apply mul_le_of_le_one_left (sq_nonneg _)
  apply pow_le_one₀ (sq_nonneg _)
  simpa using pow_le_pow_left₀ (abs_nonneg _) (hb x) 2

omit [FiniteDimensional ℝ E] in
private theorem boundary_term {K : Set E} (hK : IsCompact K)
    (hg : Continuous g) {a : ℝ} (hd : ∀ i x, |pd (e i) χ x| ≤ a)
    (hc : tsupport χ ⊆ K) :
    (∑ i, ∫ x, (pd (e i) χ x)^2 * (g x)^2 ∂μ) ≤
      Fintype.card J * (a ^ 2 * (∫ x in K, (g x)^2 ∂μ)) := by
  have hone (i : J) : (∫ x, (pd (e i) χ x)^2 * (g x)^2 ∂μ) ≤
      a ^ 2 * (∫ x in K, (g x)^2 ∂μ) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)
      (f := fun x => (pd (e i) χ x)^2 * (g x)^2) (by
        intro x hx
        simp [pd, fderiv_of_notMem_tsupport ℝ (mt (@hc x) hx)]), ← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ =>
      mul_nonneg (sq_nonneg _) (sq_nonneg _))
      ((mem_compact hK hg).integrable_sq.const_mul _) (Filter.Eventually.of_forall fun x => ?_)
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    simpa using pow_le_pow_left₀ (abs_nonneg _) (hd i x) 2
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) fun i _ => hone i


open GroundState

def lift (V f : E → ℝ) (x : E) := f x * Real.exp (V x / 2)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem smooth_lift (hV : ContDiff ℝ ∞ V) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (lift V f) := hf.mul (hV.div_const _).exp

variable {b : E} {ψ : E → ℝ}

private theorem parts (hV : ContDiff ℝ ∞ V) (hg : ContDiff ℝ ∞ g)
    (hψ : ContDiff ℝ ∞ ψ) (cψ : HasCompactSupport ψ) (b : E) :
    (∫ x, g x * lift V (pd b ψ) x ∂μ) =
      -(∫ x, grad V b g x * lift V ψ x ∂μ) := by
  have hl := smooth_lift hV hg
  have hc : HasCompactSupport (pd b ψ) := cψ.fderiv_apply ℝ b
  have eq := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := lift V g) (g := ψ) (μ := μ) (v := b)
    (((smooth_pd hl b).continuous.mul hψ.continuous).integrable_of_hasCompactSupport
      (cψ.mul_left (f := pd b (lift V g))))
    ((hl.continuous.mul (smooth_pd hψ b).continuous).integrable_of_hasCompactSupport
      (hc.mul_left (f := lift V g)))
    ((hl.continuous.mul hψ.continuous).integrable_of_hasCompactSupport
      (cψ.mul_left (f := lift V g)))
    (fun y _ => hl.differentiable (by simp) y) (fun y _ => hψ.differentiable (by simp) y)
  change (∫ x, lift V g x * pd b ψ x ∂μ) =
      -(∫ x, pd b (lift V g) x * ψ x ∂μ) at eq
  have hh (x : E) : pd b (lift V g) x = grad V b g x * Real.exp (V x / 2) := pd_tilt hV hg b x
  simp_rw [hh] at eq
  simpa only [lift, mul_assoc, mul_comm, mul_left_comm] using eq

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem test_difference {K : Set E} (hK : IsCompact K) (hc : tsupport ψ ⊆ K)
    (hf : MemLp f 2 μ) (hg : Continuous g) (hψ : Continuous ψ) (cψ : HasCompactSupport ψ) :
    |(∫ x, f x * ψ x ∂μ) - (∫ x, g x * ψ x ∂μ)| ≤
      Real.sqrt (∫ x in K, (f x - g x)^2 ∂μ) * Real.sqrt (∫ x, ψ x ^ 2 ∂μ) := by
  have h₁ (F : E → ℝ) : (∫ x in K, F x * ψ x ∂μ) = ∫ x, F x * ψ x ∂μ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (mt (@hc x) hx), mul_zero]
  have hi : Integrable (fun x => f x * ψ x) (μ.restrict K) :=
    (hf.restrict K).integrable_mul (mem_compact hK hψ)
  have hi' : Integrable (fun x => g x * ψ x) (μ.restrict K) :=
    (mem_compact hK hg).integrable_mul (mem_compact hK hψ)
  rw [← h₁ f, ← h₁ g, ← integral_sub hi hi']
  simp_rw [← sub_mul]
  apply le_trans (integral_cs ((hf.restrict K).sub (mem_compact hK hg)) (mem_compact hK hψ))
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (setIntegral_le_integral (hψ.memLp_of_hasCompactSupport cψ).integrable_sq
      (Filter.Eventually.of_forall fun _ => sq_nonneg _))) (Real.sqrt_nonneg _)

private theorem weak_bound {K : Set E} (hK : IsCompact K) (hc : tsupport ψ ⊆ K)
    (hf : MemLp f 2 μ) (hg : ContDiff ℝ ∞ g) (hV : ContDiff ℝ ∞ V)
    (hψ : ContDiff ℝ ∞ ψ) (cψ : HasCompactSupport ψ)
    (hχ : ContDiff ℝ ∞ χ) (cχ : HasCompactSupport χ)
    (hχψ : ∀ x ∈ tsupport ψ, χ x = 1) (b : E) :
    |∫ x, lift V f x * pd b ψ x ∂μ| ≤
      Real.sqrt (∫ x in K, (f x - g x)^2 ∂μ) * Real.sqrt (∫ x, (lift V (pd b ψ) x)^2 ∂μ)
      + Real.sqrt (∫ x, (grad V b (χ * g) x)^2 ∂μ) * Real.sqrt (∫ x, (lift V ψ x)^2 ∂μ) := by
  have hx (x : E) : lift V f x * pd b ψ x = f x * lift V (pd b ψ) x := by
    simp only [lift]; ring
  have hc' : tsupport (lift V (pd b ψ)) ⊆ tsupport ψ := by
    refine closure_minimal ?_ (isClosed_tsupport _)
    intro x hx
    by_contra hn
    exact hx (by simp [lift, pd, fderiv_of_notMem_tsupport ℝ hn])
  have hy (x : E) : g x * lift V (pd b ψ) x = (χ * g) x * lift V (pd b ψ) x := by
    by_cases h : x ∈ tsupport ψ
    · simp [hχψ x h]
    · rw [image_eq_zero_of_notMem_tsupport (mt (@hc' x) h), mul_zero, mul_zero]
  have h₁ := test_difference hK (hc'.trans hc) hf hg.continuous
    (smooth_lift hV (smooth_pd hψ b)).continuous
    (show HasCompactSupport (lift V (pd b ψ)) from
      ((cψ.fderiv_apply ℝ b).mul_right (f' := fun x => Real.exp (V x / 2))))
  have hg' : ContDiff ℝ ∞ (χ * g) := hχ.mul hg
  have cg' : HasCompactSupport (χ * g) := cχ.mul_right
  have cgr : HasCompactSupport (grad V b (χ * g)) :=
    (cg'.fderiv_apply ℝ b).add (cg'.mul_left (f := fun x => pd b V x / 2))
  have cl : HasCompactSupport (lift V ψ) := cψ.mul_right
  have hi : MemLp (grad V b (χ * g)) 2 μ :=
    (smooth_grad hV hg' _).continuous.memLp_of_hasCompactSupport cgr
  have hj : MemLp (lift V ψ) 2 μ :=
    (smooth_lift hV hψ).continuous.memLp_of_hasCompactSupport cl
  simp_rw [hx]
  have h₁ := (abs_sub_abs_le_abs_sub _ _).trans h₁
  have h₂ := integral_cs hi hj
  simp_rw [hy, parts hV hg' hψ cψ b, abs_neg] at h₁
  linarith only [h₁,h₂]


open Filter Topology

private theorem weak_vanish (hV : ContDiff ℝ ∞ V) (hf : MemLp f 2 μ)
    (h : ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∫ x, f x * (generator V e g x * root V x) ∂μ) = 0)
    (i : J) (hψ : ContDiff ℝ ∞ ψ) (cψ : HasCompactSupport ψ) :
    (∫ x, lift V f x * pd (e i) ψ x ∂μ) = 0 := by
  let B := 2 * ((∫ x, f x ^ 2 ∂μ) + 1)
  let A := Real.sqrt (∫ x, (lift V (pd (e i) ψ) x)^2 ∂μ)
  let D := Real.sqrt (∫ x, (lift V ψ x)^2 ∂μ)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  let bound (δ : ℝ) := Real.sqrt δ * A +
    Real.sqrt (Real.sqrt B * Real.sqrt δ + (Fintype.card J : ℝ) * (δ^2 * B)) * D
  have hb : Tendsto bound (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous bound := by unfold bound; fun_prop
    have hclim : Tendsto bound (𝓝[>] 0) (𝓝 (bound 0)) := hc.continuousWithinAt
    simpa [bound] using hclim
  apply abs_nonpos_iff.mp
  refine ge_of_tendsto hb ?_
  filter_upwards [eventually_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with δ hδ hδ'
  change 0 < δ at hδ
  obtain ⟨χ, hχ, cχ, hχb, hχψ, hχd⟩ := WeakConstant.cutoff e cψ hδ
  let K := tsupport χ ∪ tsupport ψ
  have hK : IsCompact K := IsCompact.union cχ cψ
  have hh (g : E → ℝ) (hg : ContDiff ℝ ∞ g) (cg : HasCompactSupport g) :
      (∫ x, f x * (W V e x * g x - ∑ j, pd (e j) (pd (e j) g) x) ∂μ) = 0 := by
    simp_rw [← conjugation hV hg]
    exact h (lift V g) (smooth_lift hV hg) cg.mul_right
  obtain ⟨g, hg, he, hr⟩ := WeakLaplace.approximate hf (continuous_W hV e) hh K hK δ hδ
  have hl : (∫ x in K, (g x)^2 ∂μ) ≤ B :=
    local_bound hK hf hg.continuous (he.trans hδ'.le)
  have hs : tsupport χ ⊆ K := Set.subset_union_left
  have hr' : Continuous (fun x => W V e x * g x - ∑ j, pd (e j) (pd (e j) g) x) :=
    ((continuous_W hV e).mul hg.continuous).sub
      (continuous_finsetSum _ fun j _ => (smooth_pd (smooth_pd hg (e j)) _).continuous)
  have hgrad : (∫ x, grad V (e i) (χ * g) x ^ 2 ∂μ) ≤
      Real.sqrt B * Real.sqrt δ + (Fintype.card J : ℝ) * (δ^2 * B) := by
    refine le_trans (Finset.single_le_sum
      (f := fun j => ∫ x, grad V (e j) (χ * g) x ^ 2 ∂μ)
      (fun j _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ i)) ?_
    rw [caccioppoli hV hg hχ cχ e]
    refine add_le_add ((error_term hK hg.continuous hχ.continuous hχb hs hr').trans ?_)
      ((boundary_term hK hg.continuous hχd hs).trans ?_)
    · exact mul_le_mul (Real.sqrt_le_sqrt hl) (Real.sqrt_le_sqrt hr)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl (sq_nonneg _))
        (Nat.cast_nonneg _)
  exact (weak_bound hK Set.subset_union_right hf hg hV hψ cψ hχ cχ hχψ (e i)).trans
    (add_le_add (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt he) hA)
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hgrad) hD))

/-- Every weak generator-null function in the conjugated L² space is a
multiple of the square root of the density. No growth bounds on V are needed. -/
theorem nullspace (hV : ContDiff ℝ ∞ V) (e : OrthonormalBasis J ℝ E) :
    Nullspace μ V e := by
  intro u hu h
  have hi : LocallyIntegrable (lift V u) μ :=
    (hu.locallyIntegrable (by norm_num)).mul_continuous ((hV.div_const 2).exp.continuous)
  obtain ⟨c,hc⟩ := WeakConstant.ae_const_of_basis e hi
    (fun i _ hg cg => weak_vanish hV hu h i hg cg)
  refine ⟨c, ?_⟩
  filter_upwards [hc] with x hx
  rw [← hx, lift, root, mul_assoc, ← Real.exp_add]
  rw [neg_div, add_neg_cancel, Real.exp_zero, mul_one]

/-- The required approximation in weighted mean square, for every smooth
density potential and every square-integrable centered smooth target. -/
theorem dense (hV : ContDiff ℝ ∞ V) (hf : ContDiff ℝ ∞ f) (e : OrthonormalBasis J ℝ E)
    (hφ : Integrable (fun x => f x * f x * Real.exp (-V x)) μ)
    (hmean : (∫ x, f x * Real.exp (-V x) ∂μ) = 0) : InRangeClosure μ V e f :=
  dense_of_nullspace hV hf hφ hmean (nullspace hV e)

/-- The weighted Poincaré inequality with the sharp uniform curvature
constant. In particular there is no hypothesis on the generator's range. -/
theorem poincare (hV : ContDiff ℝ ∞ V) (hf : ContDiff ℝ ∞ f) (e : OrthonormalBasis J ℝ E)
    {v : ℝ} (hv : 0 < v)
    (hc : ∀ x z, ‖z‖ ^ 2 / v ≤ fderiv ℝ (fderiv ℝ V) x z z)
    (hφ : Integrable (fun x => f x * f x * Real.exp (-V x)) μ)
    (hd : ∀ i, Integrable (fun x =>
      pd (e i) f x * pd (e i) f x * Real.exp (-V x)) μ)
    (hmean : (∫ x, f x * Real.exp (-V x) ∂μ) = 0) :
    pair μ V f f ≤ v * ∑ i, pair μ V (pd (e i) f) (pd (e i) f) :=
  Score.poincare hV hf e.orthonormal hv hc hφ hd (dense hV hf e hφ hmean)

end
end TIN.Generator
