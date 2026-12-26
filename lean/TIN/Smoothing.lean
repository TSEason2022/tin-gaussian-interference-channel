import TIN.TwoLevels
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Positivity

/-!
# Deficit profiles and Gaussian smoothing

The scalar inputs are Costa concavity of a positive entropy power, the
entropy-power representation of the deficit, and differentiability.
The initial derivative uses only the I–MMSE identity at zero SNR.
These statements do not construct a probability law or prove either
information-theoretic input. Smoothing also requires continuity of the
output profile up to signal fraction one.
-/

namespace TIN.Smoothing

open Set Filter

noncomputable section

variable {D g N : ℝ → ℝ}


/-- The perspective of the entropy power at observation strength η. -/
def perspective (N : ℝ → ℝ) (η : ℝ) : ℝ := η * N ((1 - η) / η)

/-- Costa's inequality is given on positive noise variances. Perspective
concavity is proved by reweighting the two variances. -/
theorem perspective_concave (hc : ConcaveOn ℝ (Ioi 0) N) :
    ConcaveOn ℝ (Ioo 0 1) (perspective N) := by
  refine ⟨convex_Ioo _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have h := convex_Ioo (0:ℝ) 1 hx hy ha hb hab
  simp only [smul_eq_mul] at h ⊢
  let z := a*x + b*y
  have hz : 0 < z := h.1
  have hx' := hx.1
  have hy' := hy.1
  have hsum : a*x/z + b*y/z = 1 := by rw [← add_div]; exact div_self hz.ne'
  have heq : a*x/z * ((1-x)/x) + b*y/z * ((1-y)/y) = (1-z)/z := by
    rw [show a*x/z * ((1-x)/x) = a*(1-x)/z by field_simp,
      show b*y/z * ((1-y)/y) = b*(1-y)/z by field_simp, ← add_div]
    congr 1
    unfold z
    linarith
  have hi := hc.2 (Set.mem_Ioi.mpr (div_pos (sub_pos.mpr hx.2) hx'))
    (Set.mem_Ioi.mpr (div_pos (sub_pos.mpr hy.2) hy'))
    (div_nonneg (mul_nonneg ha hx'.le) hz.le) (div_nonneg (mul_nonneg hb hy'.le) hz.le) hsum
  simp only [smul_eq_mul, heq] at hi
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div (b*y), ← add_div, div_le_iff₀ hz] at hi
  unfold perspective
  change a * (x * N _) + b * (y * N _) ≤ z * N ((1-z)/z)
  rw [← mul_assoc, ← mul_assoc b, mul_comm z]
  exact hi

/-- Positivity and concavity of the entropy power imply concavity of its
logarithm, even without any differentiability assumptions. -/
theorem log_perspective_concave (hc : ConcaveOn ℝ (Ioi 0) N)
    (hp : ∀ t : ℝ, 0 < t → 0 < N t) :
    ConcaveOn ℝ (Ioo 0 1) (fun x => Real.log (perspective N x)) := by
  have pos : ∀ x ∈ Ioo (0:ℝ) 1, 0 < perspective N x := fun x hx =>
    mul_pos hx.1 (hp _ (div_pos (sub_pos.mpr hx.2) hx.1))
  refine ⟨convex_Ioo _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hx' : perspective N x ∈ Ioi (0:ℝ) := pos _ hx
  have hy' : perspective N y ∈ Ioi (0:ℝ) := pos _ hy
  have hpos := convex_Ioi (0:ℝ) hx' hy' ha hb hab
  exact (strictConcaveOn_log_Ioi.concaveOn.2 hx' hy' ha hb hab).trans
    (Real.log_le_log hpos ((perspective_concave hc).2 hx hy ha hb hab))

/-- Deficit convexity on the interior, for entropy power normalized so the
standard Gaussian has power one. The scalar n is the block dimension. -/
theorem convex_interior {n : ℝ} (hn : 0 ≤ n) (hc : ConcaveOn ℝ (Ioi 0) N)
    (hp : ∀ t : ℝ, 0 < t → 0 < N t)
    (hD : ∀ x ∈ Ioo (0:ℝ) 1, D x = -(n / 2) * Real.log (perspective N x)) :
    ConvexOn ℝ (Ioo 0 1) D := by
  apply ((log_perspective_concave hc hp).neg.smul (show 0 ≤ n / 2 by positivity)).congr
  intro x hx
  simp only [hD x hx, smul_eq_mul, Pi.neg_apply, mul_neg, neg_mul]

/-- Extend convexity across endpoints using continuity and the monotonicity
of the derivative on the open interval. -/
theorem extend_convex {S : Set ℝ} (hs : Convex ℝ S) (hi : interior S = Ioo 0 1)
    (hc : ConvexOn ℝ (Ioo 0 1) D) (hcont : ContinuousOn D S)
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ D x) : ConvexOn ℝ S D := by
  apply MonotoneOn.convexOn_of_deriv hs hcont
  · rw [hi]
    exact fun x hx => (hd x hx).differentiableWithinAt
  · rw [hi]
    exact hc.monotoneOn_deriv hd

/-- Equation (48) from convexity alone, with the output fraction R/Rs.
The value D 1 denotes the unsmoothed normalized output deficit. -/
theorem smoothing {R Rs : ℝ} (hR : 0 < R) (hs : R ≤ Rs)
    (hD : ConvexOn ℝ (Icc 0 1) D) (hzero : D 0 = 0) :
    Rs / R * D (R / Rs) ≤ D 1 := by
  have hRs := hR.trans_le hs
  have ha := div_pos hR hRs
  have hb := sub_nonneg.mpr ((div_le_one hRs).mpr hs)
  have h := hD.2 (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)
    ha.le hb (add_sub_cancel _ _)
  simp only [smul_eq_mul, mul_one, mul_zero, add_zero, hzero] at h
  apply (mul_le_mul_of_nonneg_left h (div_pos hRs hR).le).trans
  rw [← mul_assoc, div_mul_div_cancel₀ hR.ne', div_self hRs.ne', one_mul]

/-- With R = m + q(m+1) and Rs = m + q(m+s), smoothing is valid at s = 1 as well. -/
theorem two_level_smoothing {m q s : ℝ} (hm : 0 < m) (hq : 0 < q) (hs : 1 ≤ s)
    (hc : ConvexOn ℝ (Icc 0 1) D) (hzero : D 0 = 0) :
    (m + q*(m+s)) / (m + q*(m+1)) * D ((m + q*(m+1)) / (m + q*(m+s))) ≤ D 1 :=
  smoothing (by positivity)
    (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right hs m) hq.le) m) hc hzero


/-- The derivative within the strength interval is monotone, including
the right derivative at zero. -/
theorem profile_mono (hc : ConvexOn ℝ (Ico 0 1) D)
    (hd : ∀ x ∈ Ico (0:ℝ) 1, HasDerivWithinAt D (g x) (Ico 0 1) x) :
    MonotoneOn g (Ico 0 1) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with h | h
  · rw [h]
  exact (hc.le_slope_of_hasDerivWithinAt hx hy h (hd x hx)).trans
    (hc.slope_le_of_hasDerivWithinAt hx hy h (hd y hy))

/-- Darboux's theorem rules out jumps of the derivative profile, including
a jump at zero. No continuity of the derivative is assumed. -/
theorem profile_continuous (hc : ConvexOn ℝ (Ico 0 1) D)
    (hd : ∀ x ∈ Ico (0:ℝ) 1, HasDerivWithinAt D (g x) (Ico 0 1) x) :
    ContinuousOn g (Ico 0 1) := by
  have hmono := profile_mono hc hd
  have hiv := hc.1.ordConnected.image_hasDerivWithinAt hd
  intro x hx
  apply tendsto_order.mpr
  constructor
  · intro a ha
    by_cases h : ∃ y ∈ Ico (0:ℝ) 1, g y ≤ a
    · obtain ⟨y, hy, hya⟩ := h
      obtain ⟨b, hab, hbx⟩ := exists_between ha
      obtain ⟨u, hu, hub⟩ := hiv.out (mem_image_of_mem g hy) (mem_image_of_mem g hx)
        (show b ∈ Icc (g y) (g x) from ⟨hya.trans hab.le, hbx.le⟩)
      have hux : u < x := by
        by_contra! hle
        exact hbx.not_ge ((hmono hx hu hle).trans_eq hub)
      filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
        (eventually_gt_nhds hux)] with v hv hv'
      exact hab.trans_le (hub.ge.trans (hmono hu hv hv'.le))
    · filter_upwards [self_mem_nhdsWithin] with v hv
      exact lt_of_not_ge fun hle => h ⟨v, hv, hle⟩
  · intro a ha
    by_cases h : ∃ y ∈ Ico (0:ℝ) 1, a ≤ g y
    · obtain ⟨y, hy, hya⟩ := h
      obtain ⟨b, hxb, hba⟩ := exists_between ha
      obtain ⟨u, hu, hub⟩ := hiv.out (mem_image_of_mem g hx) (mem_image_of_mem g hy)
        (show b ∈ Icc (g x) (g y) from ⟨hxb.le, hba.le.trans hya⟩)
      have hxu : x < u := by
        by_contra! hle
        exact hxb.not_ge (hub.ge.trans (hmono hu hx hle))
      filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
        (eventually_lt_nhds hxu)] with v hv hv'
      exact ((hmono hv hu hv'.le).trans_eq hub).trans_lt hba
    · filter_upwards [self_mem_nhdsWithin] with v hv
      exact lt_of_not_ge fun hle => h ⟨v, hv, hle⟩


/-- From the right-hand I–MMSE derivative at zero SNR and the scalar
mutual-information representation, obtain both values at zero for the profile. -/
theorem initial_values {n : ℝ} {I : ℝ → ℝ}
    (hI : I 0 = 0) (hmmse : HasDerivWithinAt I (n / 2) (Ici 0) 0)
    (hD : ∀ x ∈ Ico (0:ℝ) 1, D x = -(n/2) * Real.log (1-x) - I (x / (1-x))) :
    D 0 = 0 ∧ HasDerivWithinAt D 0 (Ico 0 1) 0 := by
  have hzero : (0:ℝ) ∈ Ico 0 1 := ⟨le_rfl, zero_lt_one⟩
  have hlin : HasDerivAt (fun x : ℝ => 1 - x) (-1) 0 :=
    (hasDerivAt_id' (0:ℝ)).const_sub 1
  have hratio : HasDerivAt (fun x : ℝ => x / (1-x)) 1 0 := by
    simpa using! (hasDerivAt_id' (0:ℝ)).fun_div hlin (by norm_num)
  have hlog : HasDerivAt (fun x : ℝ => -(n/2) * Real.log (1 - x)) (n/2) 0 := by
    simpa using! (hlin.log (by norm_num)).const_mul (-(n/2))
  have hm : MapsTo (fun x : ℝ => x / (1-x)) (Ico 0 1) (Ici 0) :=
    fun _ hx => div_nonneg hx.1 (sub_pos.mpr hx.2).le
  have hc := hmmse.comp_of_eq 0 hratio.hasDerivWithinAt hm (by simp)
  have hd := hlog.hasDerivWithinAt.sub hc
  rw [mul_one, sub_self] at hd
  exact ⟨by simpa [hI] using hD 0 hzero, hd.congr hD (hD 0 hzero)⟩

/-- The deficit curve and the derivative profile used in the kernel
argument. The assumptions on N and I are scalar inputs from Costa and
I–MMSE, respectively. The derivative at zero is not prescribed for g. -/
theorem profile_of_costa {n : ℝ} {I : ℝ → ℝ} (hn : 0 ≤ n)
    (hc : ConcaveOn ℝ (Ioi 0) N) (hp : ∀ t : ℝ, 0 < t → 0 < N t)
    (hN : ∀ x ∈ Ioo (0:ℝ) 1, D x = -(n / 2) * Real.log (perspective N x))
    (hI : I 0 = 0) (hmmse : HasDerivWithinAt I (n / 2) (Ici 0) 0)
    (hD : ∀ x ∈ Ico (0:ℝ) 1, D x = -(n/2) * Real.log (1-x) - I (x / (1-x)))
    (hd : ∀ x ∈ Ico (0:ℝ) 1, HasDerivWithinAt D (g x) (Ico 0 1) x) :
    ConvexOn ℝ (Ico 0 1) D ∧ D 0 = 0 ∧ g 0 = 0 ∧
      MonotoneOn g (Ico 0 1) ∧ ContinuousOn g (Ico 0 1) := by
  have hzero : (0:ℝ) ∈ Ico 0 1 := ⟨le_rfl, zero_lt_one⟩
  obtain ⟨h0, h0'⟩ := initial_values hI hmmse hD
  have hcont : ContinuousOn D (Ico 0 1) := fun x hx => (hd x hx).continuousWithinAt
  have hinter : ∀ x ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ D x := by
    intro x hx
    have hu := hd x (Ioo_subset_Ico_self hx)
    exact hu.differentiableWithinAt.differentiableAt
      (mem_of_superset (isOpen_Ioo.mem_nhds hx) Ioo_subset_Ico_self)
  have hcv := extend_convex (convex_Ico _ _) interior_Ico
    (convex_interior hn hc hp hN) hcont hinter
  have hu := uniqueDiffOn_Ico (0:ℝ) 1 _ hzero
  exact ⟨hcv, h0, ((hd 0 hzero).derivWithin hu).symm.trans (h0'.derivWithin hu),
    profile_mono hcv hd, profile_continuous hcv hd⟩

/-- Version of (48) starting with Costa concavity and a continuous output
deficit up to observation strength one. -/
theorem smoothing_of_costa {n R Rs : ℝ} (hn : 0 ≤ n)
    (hc : ConcaveOn ℝ (Ioi 0) N) (hp : ∀ t : ℝ, 0 < t → 0 < N t)
    (hN : ∀ x ∈ Ioo (0:ℝ) 1, D x = -(n / 2) * Real.log (perspective N x))
    (hcont : ContinuousOn D (Icc 0 1)) (hd : ∀ x ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ D x)
    (hzero : D 0 = 0) (hR : 0 < R) (hs : R ≤ Rs) :
    Rs / R * D (R / Rs) ≤ D 1 :=
  smoothing hR hs (extend_convex (convex_Icc _ _) interior_Icc
    (convex_interior hn hc hp hN) hcont hd) hzero

/-- Direct input to the single-receiver cancellation in (49), after removing
its separate smoothing hypothesis. The two entropy comparisons are inputs. -/
theorem cancellation {R Rs x L₂ F Gi Gj : ℝ} (hR : 0 < R) (hs : R ≤ Rs)
    (hc : ConvexOn ℝ (Icc 0 1) D) (hzero : D 0 = 0) (hx : 1 < x)
    (h₁ : x * F - TwoLevels.first x L₂ * Gj ≤ Rs / R * D (R / Rs))
    (h₂ : Gi - L₂ * Gj ≤ Rs / R * D (R / Rs)) :
    TwoLevels.alpha x * (Gi - Gj) ≤ Rs / R * D (R / Rs) - F ∧
      Rs / R * D (R / Rs) - F ≤ D 1 - F :=
  TwoLevels.cancellation hx (smoothing hR hs hc hzero) h₁ h₂


/-- An alternative scalar criterion. Here u(x) is the per-coordinate MMSE
at SNR x/(1-x). Its derivative with respect to the signal fraction obeys
u' ≤ -(u/(1-x))² when the usual SNR differential bound is available. -/
def mmseSlope (n : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  n / 2 * ((1 - x - u x) / (1 - x)^2)

theorem mmseSlope_deriv_nonneg {u : ℝ → ℝ} {n x d : ℝ}
    (hn : 0 ≤ n) (hx : x < 1) (hu : HasDerivAt u d x)
    (hd : d ≤ -(u x / (1-x))^2) :
    0 ≤ deriv (mmseSlope n u) x := by
  have hpos := sub_pos.mpr hx
  have hlin := (hasDerivAt_id' x).const_sub 1
  have hs := (((hlin.sub hu).div (hlin.pow 2) (by dsimp; positivity)).const_mul (n / 2))
  rw [show deriv (mmseSlope n u) x = _ from hs.deriv]
  apply mul_nonneg (by positivity)
  apply div_nonneg _ (sq_nonneg _)
  dsimp
  have h := mul_le_mul_of_nonneg_right hd (sq_nonneg (1-x))
  rw [neg_mul, div_pow, div_mul_cancel₀ _ (by positivity)] at h
  linarith only [h, sq_nonneg ((1-x) - u x)]

/-- The differential bound gives monotonicity and convexity with no
appeal to entropy-power concavity in this alternative argument. -/
theorem convex_of_mmse {u : ℝ → ℝ} {n : ℝ}
    (hn : 0 ≤ n) (hu : ContinuousOn u (Ico 0 1))
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, ∃ d, HasDerivAt u d x ∧ d ≤ -(u x / (1-x))^2)
    (hcont : ContinuousOn D (Ico 0 1))
    (hD : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt D (mmseSlope n u x) x) :
    MonotoneOn (mmseSlope n u) (Ico 0 1) ∧ ConvexOn ℝ (Ico 0 1) D := by
  have hl : ContinuousOn (fun x : ℝ => 1 - x) (Ico 0 1) :=
    continuousOn_const.sub continuousOn_id
  have hc : ContinuousOn (mmseSlope n u) (Ico 0 1) :=
    continuousOn_const.mul ((hl.sub hu).div (hl.pow 2)
      (fun _ hx => pow_ne_zero 2 (sub_pos.mpr hx.2).ne'))
  have hm : MonotoneOn (mmseSlope n u) (Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico _ _) hc
    · rw [interior_Ico]
      intro x hx
      obtain ⟨d, h, _⟩ := hd x hx
      have ht := (hasDerivAt_id' x).const_sub 1
      have hs := (((ht.sub h).div (ht.pow 2) (pow_ne_zero 2 (sub_pos.mpr hx.2).ne')).const_mul (n/2))
      exact hs.differentiableAt.differentiableWithinAt
    · rw [interior_Ico]
      intro x hx
      obtain ⟨d, h, hb⟩ := hd x hx
      exact mmseSlope_deriv_nonneg hn hx.2 h hb
  refine ⟨hm, MonotoneOn.convexOn_of_deriv (convex_Ico _ _) hcont ?_ ?_⟩
  · rw [interior_Ico]
    exact fun x hx => (hD x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ico]
    intro x hx y hy hxy
    rw [(hD x hx).deriv, (hD y hy).deriv]
    exact hm (Ioo_subset_Ico_self hx) (Ioo_subset_Ico_self hy) hxy


end

end TIN.Smoothing
