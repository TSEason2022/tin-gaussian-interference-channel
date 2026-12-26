import TIN.HeatBoundary
import TIN.HeatBounds

/-!
# Local bounds for the time derivative of relative entropy

A single wider convolution controls the density and its first two
coordinate derivatives at all times near s > 0. Multiplication by
1 + ‖x‖² suffices to absorb both the logarithmic factor and the ratio
of the second derivative of the reference density to that density.
The resulting envelope requires only a finite second moment.
-/

namespace TIN.HeatEstimates

open MeasureTheory Filter Topology Set HeatFlow
open scoped RealInnerProductSpace

noncomputable section

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (B : OrthonormalBasis ι ℝ E) {f : E → ℝ} {s v : ℝ}

theorem p_measurable (hm : Measurable f) (_hs : 0 < s) :
    Measurable ((smooth B f).p s) :=
  HeatBoundary.smooth_meas B hm s

theorem dx_measurable (hm : Measurable f) (_hs : 0 < s) (i : ι) :
    Measurable ((smooth B f).dx s i) := by
  have h : StronglyMeasurable (Function.uncurry fun x y : E =>
      f y * (normal B 0 y).dx s i x) := by
    dsimp [Function.uncurry, normal, gaussian]
    exact Measurable.stronglyMeasurable (by fun_prop)
  exact h.integral_prod_right.measurable

theorem dxx_measurable (hm : Measurable f) (_hs : 0 < s) (i : ι) :
    Measurable ((smooth B f).dxx s i) := by
  have h : StronglyMeasurable (Function.uncurry fun x y : E =>
      f y * (normal B 0 y).dxx s i x) := by
    dsimp [Function.uncurry, normal, gaussian]
    exact Measurable.stronglyMeasurable (by fun_prop)
  exact h.integral_prod_right.measurable

theorem change_measurable (hm : Measurable f) (v : ℝ) (c : E) (hs : 0 < s) (i : ι) :
    Measurable (change (smooth B f) (normal B v c) s i) := by
  have hp := p_measurable B hm hs
  have hd := dxx_measurable B hm hs i
  have hq : Measurable ((normal B v c).p s) := by dsimp [normal, gaussian]; fun_prop
  have hq' : Measurable ((normal B v c).dxx s i) := by dsimp [normal, gaussian]; fun_prop
  exact ((hp.div hq).mul hq').sub ((measurable_const.add (hp.div hq).log).mul hd)

/-- Measurability of the expression before differentiating under the integral. -/
theorem measurable (hm : Measurable f) (v : ℝ) (c : E) :
    ∀ t : ℝ, 0 < t → AEStronglyMeasurable (rate (smooth B f) (normal B v c) t) volume := by
  intro t ht
  exact (Finset.measurable_fun_sum Finset.univ
    (fun i _ => change_measurable B hm v c ht i)).aestronglyMeasurable

/-- A bound on the shifted kernel lifts directly to a bound on its
convolution against a positive density. -/
private theorem convolution_bound (hf : Integrable f) (hp : ∀ y, 0 < f y) (hs : 0 < s)
    (x : E) (k : E → ℝ) (K : ℝ)
    (hk : ∀ y, ‖k y‖ ≤ K * gaussian s (x-y)) :
    ‖∫ y, f y * k y‖ ≤ K * (smooth B f).p s x := by
  have hi : Integrable (fun y => f y * gaussian s (x-y)) := by
    refine (hf.norm.mul_const (gaussian s (0:E))).mono'
      (hf.aestronglyMeasurable.mul (by unfold gaussian; fun_prop)) (ae_of_all _ ?_)
    intro y
    rw [norm_mul, Real.norm_of_nonneg (gaussian_pos _ _).le]
    exact mul_le_mul_of_nonneg_left (gaussian_le hs _) (norm_nonneg _)
  simp only [smooth, ite_eq_right hs.ne', normal, zero_add, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul K) (ae_of_all _ ?_)
  intro y
  rw [norm_mul, Real.norm_of_nonneg (hp y).le, mul_left_comm K]
  exact mul_le_mul_of_nonneg_left (hk y) (hp y).le

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A uniform quadratic bound for the second derivative of the
Gaussian reference after cancellation of its density. -/
theorem reference_bound (hv : 0 < v) (c : E) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 0 < t → ∀ i x,
      ‖(normal B v c).dxx t i x / (normal B v c).p t x‖ ≤ K * (1+‖x‖^2) := by
  refine ⟨2*(1 + ‖c‖^2)/v^2 + 1/v, by positivity, ?_⟩
  intro t ht i x
  have hpos : 0 < v+t := by positivity
  have hle : v ≤ v+t := le_add_of_nonneg_right ht.le
  have hi : |⟪x-c, B i⟫| ≤ ‖x‖ + ‖c‖ := by
    exact (show |⟪x-c,B i⟫| ≤ ‖x-c‖ by
      simpa [B.orthonormal.norm_eq_one i] using abs_real_inner_le_norm (x-c) (B i)).trans
      (norm_sub_le _ _)
  have hi' : ⟪x-c,B i⟫ ^ 2 ≤ (‖x‖ + ‖c‖)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hi 2
  have hj : ⟪x-c,B i⟫ ^ 2 ≤ 2*(1+‖c‖^2)*(1+‖x‖^2) := by
    linarith only [hi', sq_nonneg (‖x‖-‖c‖), mul_nonneg (sq_nonneg ‖x‖) (sq_nonneg ‖c‖)]
  dsimp only [normal]
  rw [mul_div_cancel_right₀ _ (gaussian_pos _ _).ne', Real.norm_eq_abs, add_mul]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ ⟪x-c,B i⟫^2/(v+t)^2),
    abs_of_nonneg (by positivity : 0 ≤ 1/(v+t)), div_mul_eq_mul_div]
  refine add_le_add (div_le_div₀ (by positivity) hj (by positivity)
    (pow_le_pow_left₀ hv.le hle 2)) ?_
  exact (one_div_le_one_div_of_le hv hle).trans
    (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (sq_nonneg _)))

/-- One envelope works for all first and unmixed second derivatives.
In particular the dominating function is independent of the time t. -/
theorem uniform_convolution (hf : Integrable f) (hp : ∀ y, 0 < f y) (hs : 0 < s) :
    ∃ K : ℝ, 0 < K ∧ ∀ t ∈ Ioo (s/2) (2*s), ∀ x,
      ‖(smooth B f).p t x‖ ≤ K * (smooth B f).p (4*s) x ∧
      ∀ i, ‖(smooth B f).dx t i x‖ ≤ K * (smooth B f).p (4*s) x ∧
        ‖(smooth B f).dxx t i x‖ ≤ K * (smooth B f).p (4*s) x := by
  obtain ⟨K, hK, hb⟩ := HeatBounds.uniform_kernel B hs
  have hs4 : 0 < 4*s := by positivity
  refine ⟨K,hK,?_⟩
  intro t ht x
  have ht' : 0 < t := (half_pos hs).trans ht.1
  constructor
  · simp only [smooth, ite_eq_right ht'.ne']
    apply convolution_bound B hf hp hs4 x (fun y => (normal B 0 y).p t x) K
    intro y
    rw [Real.norm_of_nonneg (show 0 ≤ (normal B 0 y).p t x from (gaussian_pos _ _).le)]
    exact (hb t ht x y).1
  · intro i
    exact ⟨convolution_bound B hf hp hs4 x (fun y => (normal B 0 y).dx t i x)
      K (fun y => ((hb t ht x y).2 i).1),
      convolution_bound B hf hp hs4 x (fun y => (normal B 0 y).dxx t i x)
      K (fun y => ((hb t ht x y).2 i).2)⟩

/-- Weighted absolute integrability under Lebesgue measure at each
positive time, used for the boundary terms in integration by parts. -/
theorem weighted_integrable (hf : Integrable f) (hm : Measurable f) (hp : ∀ y, 0 < f y)
    (hprob : IsProbabilityMeasure (HeatBoundary.law f)) (h₂ : Integrable (fun y => f y * ‖y‖^2))
    {s : ℝ} (hs : 0 < s) :
    Integrable (fun x => (1+‖x‖^2)*‖(smooth B f).p s x‖) ∧
      ∀ i, Integrable (fun x => (1+‖x‖^2)*‖(smooth B f).dx s i x‖) ∧
        Integrable (fun x => (1+‖x‖^2)*‖(smooth B f).dxx s i x‖) := by
  obtain ⟨K, _, hb⟩ := uniform_convolution B hf hp hs
  have h0 : s ∈ Ioo (s/2) (2*s) := ⟨by linarith, by linarith⟩
  have h4 := HeatBoundary.weighted_integrable B hf hm hp hprob h₂
    (show 0 < 4*s by positivity)
  have aux (a : E → ℝ) (ha : Measurable a)
      (ha' : ∀ x, ‖a x‖ ≤ K * (smooth B f).p (4*s) x) :
      Integrable (fun x => (1+‖x‖^2)*‖a x‖) := by
    refine (h4.const_mul K).mono' (by fun_prop) (ae_of_all _ ?_)
    intro x
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ (1+‖x‖^2)*‖a x‖), ← mul_assoc,
      mul_comm _ (1+‖x‖^2)]
    exact mul_le_mul_of_nonneg_left (ha' x) (by positivity)
  exact ⟨aux _ (p_measurable B hm hs) (fun x => (hb s h0 x).1),
    fun i => ⟨aux _ (dx_measurable B hm hs i) (fun x => ((hb s h0 x).2 i).1),
      aux _ (dxx_measurable B hm hs i) (fun x => ((hb s h0 x).2 i).2)⟩⟩

/-- For the reference term in the time derivative, the Gaussian
denominator cancels before any norms are taken. -/
private theorem scalar_bound {a b w D K R L W : ℝ}
    (ha : ‖a‖ ≤ D) (hw : ‖w/b‖ ≤ R*W) (hL : ‖L‖ ≤ K*W)
    {a' : ℝ} (ha' : ‖a'‖ ≤ D) :
    ‖a/b*w - L*a'‖ ≤ (R+K)*(D*W) := by
  rw [div_mul_eq_mul_div, mul_div_assoc]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have h1 := mul_le_mul ha hw (norm_nonneg _) ((norm_nonneg _).trans ha)
  have h2 := mul_le_mul hL ha' (norm_nonneg _) ((norm_nonneg _).trans hL)
  exact (add_le_add h1 h2).trans (le_of_eq (by ring))

/-- A local envelope for each coordinate of the entropy derivative.
The same envelope controls all the coordinate terms. -/
theorem coordinate_envelope (hf : Integrable f) (hm : Measurable f) (hp : ∀ y, 0 < f y)
    (hprob : IsProbabilityMeasure (HeatBoundary.law f)) (h₂ : Integrable (fun y => f y * ‖y‖^2))
    (hv : 0 < v) (c : E) (hs : 0 < s) :
    ∃ g : E → ℝ, Integrable g ∧ ∀ t ∈ Ioo (s/2) (2*s), ∀ i x,
      ‖change (smooth B f) (normal B v c) t i x‖ ≤ g x := by
  obtain ⟨K, _, hk⟩ := HeatBounds.uniform_log B hf hm hp hprob h₂ hv c hs
  obtain ⟨A, _, ha⟩ := uniform_convolution B hf hp hs
  obtain ⟨R, _, hr⟩ := reference_bound B hv c
  have hi := HeatBoundary.weighted_integrable B hf hm hp hprob h₂
    (show 0 < 4*s by positivity)
  refine ⟨fun x => (R+K) * (A * ((smooth B f).p (4*s) x * (1+‖x‖^2))),
    (hi.const_mul A).const_mul (R+K), ?_⟩
  intro t ht i x
  have ht' := (half_pos hs).trans ht.1
  dsimp only [change]
  rw [← mul_assoc A]
  exact scalar_bound (ha t ht x).1
    (hr t ht' i x) (hk t ht x) (((ha t ht x).2 i).2)

/-- Uniform domination near each positive time, directly in the form
needed by the time-differentiation theorem. -/
theorem domination (hf : Integrable f) (hm : Measurable f) (hp : ∀ y, 0 < f y)
    (hprob : IsProbabilityMeasure (HeatBoundary.law f)) (h₂ : Integrable (fun y => f y * ‖y‖^2))
    (hv : 0 < v) (c : E) :
    ∀ s : ℝ, 0 < s → ∃ U ∈ 𝓝 s, ∃ g : E → ℝ, Integrable g ∧
      ∀ᵐ x ∂volume, ∀ t ∈ U, ‖rate (smooth B f) (normal B v c) t x‖ ≤ g x := by
  intro s hs
  obtain ⟨g, hi, hb⟩ := coordinate_envelope B hf hm hp hprob h₂ hv c hs
  refine ⟨Ioo (s/2) (2*s), Ioo_mem_nhds (by linarith) (by linarith),
    (fun x => (Fintype.card ι : ℝ) * g x), hi.const_mul _, ae_of_all _ ?_⟩
  intro x t ht
  unfold rate
  refine (norm_sum_le _ _).trans ?_
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) fun i _ => hb t ht i x)

end
end TIN.HeatEstimates
