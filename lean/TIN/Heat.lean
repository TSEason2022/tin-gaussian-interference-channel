import TIN.Smooth
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Heat-flow integration and monotonicity of the minimized cost

The probabilistic assumptions are specified in Flow, Scores and
LocalData below. In particular the heat equation identity is an
assumption on the derivative at positive smoothing times. Its integral,
the two entropy estimates and the monotonicity conclusion are theorems.
-/

namespace TIN.Heat

open TIN.Sharp MeasureTheory Filter Topology Set

noncomputable section

def kernel (v s : ℝ) := (v / (v + s)) ^ 2

def decay (u s : ℝ) := u / (u + s)

def kappa (v u : ℝ) : ℝ := ∫ s in Ioi (0 : ℝ), kernel v s * decay u s

/-- The squared norm S of the predicted initial score. The real path
E is minus twice the smoothed relative entropy. Only the derivative at
strictly positive smoothing times and the endpoint data are supplied. -/
def Flow (v D : ℝ) (S : ℝ → ℝ) : Prop :=
  (∀ s : ℝ, 0 < s → 0 ≤ S s) ∧
  ∃ E : ℝ → ℝ, E 0 = -(2 * D) ∧ ContinuousWithinAt E (Ici 0) 0 ∧
    (∀ s : ℝ, 0 < s → HasDerivAt E (kernel v s * S s) s) ∧ Tendsto E atTop (𝓝 0)

variable {v u D m t k a τ : ℝ} {S : ℝ → ℝ}

/-- The heat identity, including actual integrability on the open half-line. -/
theorem heat (h : Flow v D S) :
    IntegrableOn (fun s => kernel v s * S s) (Ioi 0) ∧
    (∫ s in Ioi (0 : ℝ), kernel v s * S s) = 2 * D := by
  obtain ⟨hn, E, he, hc, hd, hl⟩ := h
  have hp : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ kernel v s * S s :=
    fun s hs => mul_nonneg (sq_nonneg _) (hn s hs)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hc hd hp hl, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hc hd hp hl, he, zero_sub, neg_neg]

theorem kernel_mass (hv : 0 < v) :
    IntegrableOn (kernel v) (Ioi 0) ∧ (∫ s in Ioi (0 : ℝ), kernel v s) = v := by
  let f := fun s : ℝ => -(v ^ 2) / (v + s)
  have hd : ∀ s ∈ Ici (0 : ℝ), HasDerivAt f (kernel v s) s := by
    intro s hs
    have h : 0 ≤ s := hs
    have hden : v + s ≠ 0 := by positivity
    have d := (hasDerivAt_const s (-(v ^ 2))).div ((hasDerivAt_id' s).const_add v) hden
    unfold kernel
    rw [div_pow, show v ^ 2 = 0 * (v + s) - -(v ^ 2) * 1 by ring]
    exact d
  have hp : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ kernel v s := fun _ _ => sq_nonneg _
  have hl : Tendsto f atTop (𝓝 0) :=
    (tendsto_atTop_add_const_left atTop v tendsto_id).const_div_atTop _
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp hl, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hl]
  unfold f
  field_simp
  ring

theorem kappa_integrable (hv : 0 < v) (hu : 0 < u) :
    IntegrableOn (fun s => kernel v s * decay u s) (Ioi 0) := by
  have hc : ContinuousOn (fun s => kernel v s * decay u s) (Ioi 0) := by
    have hh (b : ℝ) (hb : 0 < b) : ContinuousOn (decay b) (Ioi 0) := by
      apply ContinuousOn.div continuousOn_const (continuousOn_const.add continuousOn_id)
      intro s hs
      have : 0 < s := hs
      exact (add_pos hb this).ne'
    exact ((hh v hv).pow 2).mul (hh u hu)
  refine (kernel_mass hv).1.mono_nonneg (hc.aestronglyMeasurable measurableSet_Ioi) ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have : 0 < s := hs
    exact mul_nonneg (sq_nonneg _) (div_nonneg hu.le (add_pos hu this).le)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have : 0 < s := hs
    exact mul_le_of_le_one_right (sq_nonneg _) ((div_le_one (add_pos hu this)).mpr
      (le_add_of_nonneg_right this.le))

/-- Integration of a score bound with constant and contracting components. -/
theorem entropy_bound (hv : 0 < v) (hu : 0 < u) (h : Flow v D S)
    {B C : ℝ} (hS : ∀ s : ℝ, 0 < s → S s ≤ B + C * decay u s) :
    2 * D ≤ v * B + C * kappa v u := by
  have hB := (kernel_mass hv).1.mul_const B
  have hC := (kappa_integrable hv hu).const_mul C
  have hmass : v * B = ∫ s in Ioi (0 : ℝ), kernel v s * B := by
    rw [integral_mul_const, (kernel_mass hv).2]
  rw [← (heat h).2, hmass]
  unfold kappa
  rw [← integral_const_mul, ← integral_add hB hC]
  apply integral_mono_ae (heat h).1 (hB.add hC)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hp : 0 ≤ kernel v s := sq_nonneg _
  have hh := mul_le_mul_of_nonneg_left (hS s hs) hp
  dsimp
  linarith only [hh]



/-- The noise score bound follows from the three second-moment inequalities.
P is the averaged squared gradient and W the averaged variance after
applying the Gaussian smoothing operator. -/
theorem contraction {s G Q P W : ℝ} (hu : 0 < u) (hs : 0 < s)
    (hg : 0 ≤ G) (hq : 0 ≤ Q) (hbessel : s * P ≤ Q - W)
    (hpoincare : W ≤ u * P) (hcs : Q ^ 2 ≤ G * W) : Q ≤ G * decay u s := by
  have hW : W ≤ Q * decay u s := by
    unfold decay
    rw [← mul_div_assoc, le_div_iff₀ (add_pos hu hs)]
    linarith only [mul_le_mul_of_nonneg_left hbessel hu.le,
      mul_le_mul_of_nonneg_left hpoincare hs.le]
  rcases hq.eq_or_lt with he | hpos
  · rw [← he]
    exact mul_nonneg hg (div_nonneg hu.le (add_pos hu hs).le)
  · apply (mul_le_mul_iff_right₀ hpos).mp
    linarith only [hcs, mul_le_mul_of_nonneg_left hW hg]

/-- A fixed-time record of the heat identities and score estimates.
B,G are the squared norms of the conditional mean output score and
of the conditional noise score. -/
def Scores (m t k B G Dout Dc : ℝ) : Prop :=
  0 ≤ B ∧ 0 ≤ G ∧ ∃ F Q : ℝ → ℝ,
    Flow (m + t) Dout F ∧ Flow t Dc Q ∧
    (∀ s : ℝ, 0 < s → F s ≤ B + k ^ 2 * Q s) ∧
    ∀ s : ℝ, 0 < s → ∃ P W : ℝ, s * P ≤ Q s - W ∧ W ≤ v0 m t k * P ∧ Q s ^ 2 ≤ G * W

theorem entropy (hm : 0 < m) (ht : 0 < t) (hk : 0 < k)
    {B G Dout Dc : ℝ} (h : Scores m t k B G Dout Dc) :
    2 * Dout ≤ (m + t) * B + k ^ 2 * kappa (m + t) (v0 m t k) * G ∧
    2 * Dc ≤ kappa t (v0 m t k) * G := by
  obtain ⟨_, hg, F, Q, ho, hc, hout, hnoise⟩ := h
  have hu := ht.trans (v0_between hm ht hk).1
  have hq : ∀ s : ℝ, 0 < s → Q s ≤ G * decay (v0 m t k) s := by
    intro s hs
    obtain ⟨P, W, h₁, h₂, h₃⟩ := hnoise s hs
    exact contraction hu hs hg (hc.1 s hs) h₁ h₂ h₃
  constructor
  · have hp : ∀ s : ℝ, 0 < s → F s ≤ B + (k ^ 2 * G) * decay (v0 m t k) s := by
      intro s hs
      rw [mul_assoc]
      exact (hout s hs).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (hq s hs) (sq_nonneg _)))
    linarith only [entropy_bound (add_pos hm ht) hu ho hp]
  · have hp : ∀ s : ℝ, 0 < s → Q s ≤ 0 + G * decay (v0 m t k) s :=
      fun s hs => by simpa using hq s hs
    linarith only [entropy_bound ht hu hc hp]

/-! ## Exact calibration on the zero-input Gaussian -/

/-- Single-coordinate squared relative score. -/
def gaussScore (u v : ℝ) := u * (1 / u - 1 / v) ^ 2

theorem gauss_heat (hu : 0 < u) (hv : 0 < v) :
    psi (u / v) = kappa v u * gaussScore u v := by
  let f := fun s : ℝ => -psi ((u + s) / (v + s))
  have hd : ∀ s ∈ Ici (0 : ℝ),
      HasDerivAt f (kernel v s * decay u s * gaussScore u v) s := by
    intro s hs
    have h : 0 ≤ s := hs
    have hp : 0 < u + s := by positivity
    have hq : 0 < v + s := by positivity
    have hr := ((hasDerivAt_id' s).const_add u).div
      ((hasDerivAt_id' s).const_add v) hq.ne'
    have d := ((hr.sub_const 1).sub (hr.log (div_pos hp hq).ne')).neg
    have he : kernel v s * decay u s * gaussScore u v =
        -(((1 * (v + s) - (u + s) * 1) / (v + s) ^ 2) -
          ((1 * (v + s) - (u + s) * 1) / (v + s) ^ 2) / ((u + s) / (v + s))) := by
      unfold kernel decay gaussScore
      field_simp
      ring
    rw [he]
    exact d
  have hr : Tendsto (fun s => (u + s) / (v + s)) atTop (𝓝 1) := by
    have hlim := (tendsto_atTop_add_const_left atTop v tendsto_id).const_div_atTop (u - v)
    have ht := (tendsto_const_nhds (x := (1 : ℝ))).add hlim
    rw [add_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    dsimp
    field_simp
    ring
  have hl : Tendsto f atTop (𝓝 0) := by
    have h := ((hr.sub (tendsto_const_nhds (x := (1 : ℝ)))).sub (hr.log one_ne_zero)).neg
    simpa [f, psi] using h
  have hpos : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ kernel v s * decay u s * gaussScore u v := by
    intro s hs
    have : 0 < s := hs
    unfold kernel decay gaussScore
    positivity
  have hh := integral_Ioi_of_hasDerivAt_of_nonneg' hd hpos hl
  rw [integral_mul_const] at hh
  simpa [f, kappa] using hh.symm

theorem psi_deriv (hu : 0 < u) (hv : 0 < v) :
    HasDerivAt (fun x => psi (u / x)) (1 / u - 1 / v - gaussScore u v) v := by
  have h := (hasDerivAt_const v u).div (hasDerivAt_id' v) hv.ne'
  have d := (h.sub_const 1).sub (h.log (div_pos hu hv).ne')
  have he : 1 / u - 1 / v - gaussScore u v =
      (0 * v - u * 1) / v ^ 2 - ((0 * v - u * 1) / v ^ 2) / (u / v) := by
    unfold gaussScore
    field_simp
    ring
  rw [he]
  exact d

theorem score_balance (hm : 0 < m) (ht : 0 < t) (hk : 0 < k) :
    1 / v0 m t k - 1 / (m + t) = -k * (1 / v0 m t k - 1 / t) := by
  unfold v0
  field_simp
  ring

theorem weight_deriv (τ a t : ℝ) :
    HasDerivAt (weight τ a) (weightSlope τ a) t := by
  have h := ((((hasDerivAt_id' t).sub_const τ).div_const (1 - τ)).mul_const (a - 1)).const_add 1
  have he : weightSlope τ a = 1 / (1 - τ) * (a - 1) := by
    unfold weightSlope
    ring
  rw [he]
  exact h

def mu (τ a : ℝ) (K : ℝ → ℝ) (t : ℝ) := weight τ a t * K t


/-- The zero input forces the coefficient of G to vanish. At a fixed
interior time, freeze its optimal Gaussian variance, differentiate the
resulting upper bound at its local minimum, then use the exact Gaussian
heat integral. No equality at the zero input is assumed. -/
theorem calibration (hm : 0 < m) (hτ : 0 < τ) (ha : 1 ≤ a)
    {K : ℝ → ℝ}
    (he : ∀ x ∈ Ico τ 1, 0 < K x ∧ weight τ a x * H m x (K x) = a * h0 m)
    (ht : t ∈ Ioo τ 1) :
    zeta (weightSlope τ a) (deriv (mu τ a K) t) (weight τ a t) (mu τ a K t)
      (K t) (kappa (m + t) (v0 m t (K t))) (kappa t (v0 m t (K t))) = 0 := by
  have ht0 := hτ.trans ht.1
  have hr := add_pos hm ht0
  have ht' : t ∈ Ico τ 1 := ⟨ht.1.le, ht.2⟩
  obtain ⟨hk, hkt⟩ := he t ht'
  let u := v0 m t (K t)
  have hut : t < u := (v0_between hm ht0 hk).1
  have hu := ht0.trans hut
  let g := fun x => weight τ a x * psi (u / (m + x)) + mu τ a K x * psi (u / x)
  have hg (x : ℝ) : g x = weight τ a x *
      (psi (u / (m + x)) + K x * psi (u / x)) := by unfold g mu; ring
  have hmin : IsLocalMin g t := by
    have hgt : g t = a * h0 m := by
      rw [hg, gaussian_minimum hm ht0 hk, hkt]
    filter_upwards [Ico_mem_nhds ht.1 ht.2] with x hx
    have hx0 := hτ.trans_le hx.1
    obtain ⟨hkx, hxe⟩ := he x hx
    have hux := hx0.trans (v0_between hm hx0 hkx).1
    change g t ≤ g x
    rw [hgt, hg, gaussian_split hm hx0 hkx hu, ← hxe]
    apply mul_le_mul_of_nonneg_left _ (weight_pos (hx.1.trans_lt hx.2) hx.1 ha).le
    exact le_add_of_nonneg_left (mul_nonneg (by positivity) (psi_nonneg (div_pos hu hux)))
  have hKd := ((interpolation_smooth hm hτ ha he).differentiableOn
    (by simp)).differentiableAt (Ico_mem_nhds ht.1 ht.2)
  have hμ : DifferentiableAt ℝ (mu τ a K) t :=
    (weight_deriv τ a t).differentiableAt.mul hKd
  have hd₁ := (psi_deriv hu hr).comp t ((hasDerivAt_id' t).const_add m)
  have hd₂ := psi_deriv hu ht0
  have hd := ((weight_deriv τ a t).mul hd₁).add (hμ.hasDerivAt.mul hd₂)
  have hz := hmin.hasDerivAt_eq_zero hd
  change weightSlope τ a * psi (u / (m + t)) + weight τ a t *
      ((1 / u - 1 / (m + t) - gaussScore u (m + t)) * 1) +
      (deriv (mu τ a K) t * psi (u / t) + mu τ a K t *
      (1 / u - 1 / t - gaussScore u t)) = 0 at hz
  have hbal : 1 / u - 1 / (m + t) = -(K t) * (1 / u - 1 / t) :=
    score_balance hm ht0 hk
  have hG : gaussScore u (m + t) = K t ^ 2 * gaussScore u t := by
    unfold gaussScore
    rw [hbal]
    ring
  have hp : 0 < gaussScore u t :=
    mul_pos hu (sq_pos_of_ne_zero (sub_ne_zero.mpr (one_div_lt_one_div_of_lt ht0 hut).ne))
  rw [gauss_heat hu hr, gauss_heat hu ht0, hG, hbal] at hz
  apply mul_right_cancel₀ hp.ne'
  change zeta _ _ _ _ _ (kappa (m + t) u) (kappa t u) * gaussScore u t = _
  unfold zeta mu at *
  linarith only [hz]


/-! ## The minimized cost -/

/-- Fixed-time inputs to the scalar proof. The two cost functions use
the frozen minimizing law and varying Gaussian reference variances.
Lout and Lc are the expectations of the two score divergences.
The hypotheses record the touching bound, integration by parts, the
stationary score identities and the smoothing data. -/
def LocalData (m τ a : ℝ) (K V : ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ (Dout Dc : ℝ → ℝ) (do' dc' Lout Lc B G F : ℝ),
    HasDerivAt Dout do' t ∧ HasDerivAt Dc dc' t ∧
    (∀ᶠ x in 𝓝 t, V x ≤ weight τ a x * Dout x + mu τ a K x * Dc x) ∧
    V t = weight τ a t * Dout t + mu τ a K t * Dc t ∧
    2 * do' = -F - Lout ∧ 2 * dc' = -G - Lc ∧
    Lout + K t * Lc = 0 ∧ F = B + K t ^ 2 * G ∧
    Scores m t (K t) B G (Dout t) (Dc t)

/-- The sign of the derivative is obtained from the frozen optimizer.
The calibration is one-dimensional, so n=1 suffices in the final
scalar sign lemma even for a general block length in the score data. -/
theorem value_deriv_nonpos (hm : 0 < m) (hτ : 0 < τ) (ha : 1 ≤ a)
    (hu : a ≤ (1 + m) / (m + τ)) {K V : ℝ → ℝ}
    (he : ∀ x ∈ Ico τ 1, 0 < K x ∧ weight τ a x * H m x (K x) = a * h0 m)
    (ht : t ∈ Ioo τ 1) (hV : DifferentiableAt ℝ V t)
    (hdata : LocalData m τ a K V t) : deriv V t ≤ 0 := by
  have ht0 := hτ.trans ht.1
  have hτ1 := ht.1.trans ht.2
  have hk := (he t ⟨ht.1.le, ht.2⟩).1
  have hKd := ((interpolation_smooth hm hτ ha he).differentiableOn
    (by simp)).differentiableAt (Ico_mem_nhds ht.1 ht.2)
  have hμ : DifferentiableAt ℝ (mu τ a K) t :=
    (weight_deriv τ a t).differentiableAt.mul hKd
  have hμmono : MonotoneOn (mu τ a K) (Ico τ 1) :=
    (interpolation_strictMonoOn hm hτ ha hu he).2.monotoneOn
  have hμ' : 0 ≤ deriv (mu τ a K) t := by
    rw [← derivWithin_of_mem_nhds (Ico_mem_nhds ht.1 ht.2)]
    exact hμmono.derivWithin_nonneg
  have ha' : 0 ≤ weightSlope τ a := div_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hτ1.le)
  obtain ⟨Do, Dc, do', dc', Lo, Lc, B, G, F, hdo, hdc, hle, heq,
    ho, hc, hl, hstation, hs⟩ := hdata
  have hmin : IsLocalMin (fun x => weight τ a x * Do x + mu τ a K x * Dc x - V x) t := by
    filter_upwards [hle] with x hx
    linarith only [hx, heq]
  have hd := hmin.hasDerivAt_eq_zero
    ((((weight_deriv τ a t).mul hdo).add (hμ.hasDerivAt.mul hdc)).sub hV.hasDerivAt)
  have hdiff : 2 * deriv V t = 2 * weightSlope τ a * Do t +
      2 * deriv (mu τ a K) t * Dc t - weight τ a t * F - mu τ a K t * G := by
    have hbal : weight τ a t * Lo + mu τ a K t * Lc = 0 := by
      unfold mu
      rw [mul_assoc, ← mul_add, hl, mul_zero]
    linarith only [hd, hbal, congrArg (weight τ a t * ·) ho, congrArg (mu τ a K t * ·) hc]
  obtain ⟨hout, hnoise⟩ := entropy hm ht0 hk hs
  refine derivative_nonpos hm ht0 hk (n := 1) Nat.one_pos ha' hμ' hs.1
    (weight_slope_sign hτ hτ1 hm hu t) hdiff hstation hout hnoise ?_
  rw [calibration hm hτ ha he ht, zero_mul]

/-- Integrating the heat identities, calibrating at zero and applying the
mean value theorem give antitonicity on the entire half-open interval. -/
theorem value_antitoneOn (hm : 0 < m) (hτ : 0 < τ) (ha : 1 ≤ a)
    (hu : a ≤ (1 + m) / (m + τ)) {K V : ℝ → ℝ}
    (he : ∀ x ∈ Ico τ 1, 0 < K x ∧ weight τ a x * H m x (K x) = a * h0 m)
    (hc : ContinuousOn V (Ico τ 1)) (hd : DifferentiableOn ℝ V (Ioo τ 1))
    (hdata : ∀ t ∈ Ioo τ 1, LocalData m τ a K V t) :
    AntitoneOn V (Ico τ 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ico τ 1) hc
  · rwa [interior_Ico]
  · rw [interior_Ico]
    intro t ht
    exact value_deriv_nonpos hm hτ ha hu he ht (hd.differentiableAt
      (isOpen_Ioo.mem_nhds ht)) (hdata t ht)

end

end TIN.Heat
