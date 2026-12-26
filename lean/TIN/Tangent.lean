import TIN.BalanceMargins
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The single inflection of the two-level upper bound

We study Γ on the entire positive half-line. The second derivative is
negative before the inflection and positive after it. The first derivative
tends to zero, so it is strictly negative throughout the convex tail.
-/

namespace TIN.Tangent

noncomputable section

open Filter TIN.Transition TIN.TwoLevels
open scoped Topology

/-- The unique positive zero of the numerator of Γ''. -/
def inflection (m t : ℝ) : ℝ :=
  m * ((1 + m) + 1) * ((1 + m) + t) / ((1 + m) ^ 2 - t)

/-- Second derivative of the upper bound, with the factor 1/B included. -/
def Gamma'' (m t s : ℝ) : ℝ :=
  let B := 1 + m
  (1 - t) * m ^ 2 * ((B ^ 2 - t) * s - m * (B + 1) * (B + t)) /
    (B * s ^ 2 * (s + m * (B + 1)) * (t * s + m * (B + t)))

variable {m t s x y : ℝ}

/-- Exact rational form of the second derivative in the transition appendix. -/
theorem Gamma_second_deriv (hm : 0 < m) (ht : 0 < t) (hs : 0 < s) :
    HasDerivAt (Gamma' m t) (Gamma'' m t s) s := by
  have ha := a_pos hm hs
  have hda := a_deriv m s
  have hd₁ := ((Sharp.M_second_deriv hm (mul_pos ht ha)).comp s (hda.const_mul t)).const_mul t
  have hd₂ := (Sharp.M_second_deriv hm ha).comp s hda
  have hd₃ := (Sharp.M_second_deriv hm hs).const_mul (1 - t)
  convert ((hd₁.sub hd₂).sub hd₃).div_const (1 + m) using 1
  · rfl
  dsimp [Gamma'', a]
  field_simp
  ring

/-- The expression agrees with the iterated derivative operator. -/
theorem second_deriv_eq (hm : 0 < m) (ht : 0 < t) (hs : 0 < s) :
    deriv (deriv (Gamma m t)) s = Gamma'' m t s := by
  have h : deriv (Gamma m t) =ᶠ[𝓝 s] Gamma' m t := by
    filter_upwards [lt_mem_nhds hs] with v hv
    exact (Gamma_deriv hm ht hv).deriv
  exact h.deriv_eq.trans (Gamma_second_deriv hm ht hs).deriv

private theorem denominator_pos (hm : 0 < m) (ht₁ : t < 1) : 0 < (1 + m) ^ 2 - t := by
  nlinarith [sq_nonneg m]

theorem inflection_pos (hm : 0 < m) (ht : 0 < t) (ht₁ : t < 1) : 0 < inflection m t :=
  div_pos (by positivity) (denominator_pos hm ht₁)

/-- Strict concavity before the inflection. -/
theorem second_neg_iff (hm : 0 < m) (ht : 0 < t) (ht₁ : t < 1) (hs : 0 < s) :
    Gamma'' m t s < 0 ↔ s < inflection m t := by
  have hp := mul_pos (sub_pos.mpr ht₁) (pow_pos hm 2)
  dsimp [Gamma'', inflection]
  rw [div_lt_iff₀ (by positivity), zero_mul, ← mul_zero ((1 - t) * m ^ 2),
    mul_lt_mul_iff_right₀ hp, sub_neg, lt_div_iff₀ (denominator_pos hm ht₁), mul_comm s]

/-- Strict convexity after the inflection. -/
theorem second_pos_iff (hm : 0 < m) (ht : 0 < t) (ht₁ : t < 1) (hs : 0 < s) :
    0 < Gamma'' m t s ↔ inflection m t < s := by
  have hp := mul_pos (sub_pos.mpr ht₁) (pow_pos hm 2)
  dsimp [Gamma'', inflection]
  rw [div_pos_iff_of_pos_right (by positivity), mul_pos_iff_of_pos_left hp,
    sub_pos, div_lt_iff₀ (denominator_pos hm ht₁), mul_comm s]

/-- Equality occurs precisely at the inflection. -/
theorem second_zero_iff (hm : 0 < m) (ht : 0 < t) (ht₁ : t < 1) (hs : 0 < s) :
    Gamma'' m t s = 0 ↔ s = inflection m t := by
  have hn := second_neg_iff hm ht ht₁ hs
  have hp := second_pos_iff hm ht ht₁ hs
  constructor
  · intro h
    exact le_antisymm (le_of_not_gt fun he => (hp.mpr he).ne h.symm)
      (le_of_not_gt fun he => (hn.mpr he).ne h)
  · intro h
    exact le_antisymm (le_of_not_gt fun he => (hp.mp he).ne h.symm)
      (le_of_not_gt fun he => (hn.mp he).ne h)

private theorem tendsto_M' (m : ℝ) : Tendsto (M' m) atTop (𝓝 0) := by
  have h : Tendsto (fun v : ℝ => m / v) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h₁ := (tendsto_const_nhds (x := (1 : ℝ))).add h
  rw [add_zero] at h₁
  have hlim := (h₁.log one_ne_zero).sub h
  simp only [Real.log_one, sub_zero] at hlim
  exact hlim

/-- The three first-derivative terms all vanish at infinity. -/
theorem tendsto_Gamma' (hm : 0 < m) (ht : 0 < t) :
    Tendsto (Gamma' m t) atTop (𝓝 0) := by
  have ha : Tendsto (a m) atTop atTop :=
    (tendsto_const_nhds.add_atTop tendsto_id).atTop_div_const (by positivity)
  have h := tendsto_M' m
  have hlim := ((((h.comp (ha.const_mul_atTop ht)).const_mul t).sub (h.comp ha)).sub
    (h.const_mul (1 - t))).div_const (1 + m)
  simp only [mul_zero, sub_zero, zero_div] at hlim
  exact hlim

/-- Mean value theorem on any compact subinterval of the positive ray. -/
private theorem increment {f d : ℝ → ℝ}
    (hd : ∀ ⦃u⦄, 0 < u → HasDerivAt f (d u) u) (hx : 0 < x) (hxy : x < y) :
    ∃ c ∈ Set.Ioo x y, f y - f x = d c * (y - x) := by
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f d hxy
    (fun _ hu => (hd (hx.trans_le hu.1)).continuousAt.continuousWithinAt)
    (fun _ hu => hd (hx.trans hu.1))
  exact ⟨c, hc, ((eq_div_iff (sub_pos.mpr hxy).ne').mp he).symm⟩

/-- Γ' is strictly decreasing up to the inflection. -/
theorem slope_falls (hm : 0 < m) (ht : 0 < t) (ht₁ : t < 1)
    (hx : 0 < x) (hxy : x < y) (hy : y ≤ inflection m t) :
    Gamma' m t y < Gamma' m t x := by
  obtain ⟨c, ⟨hxc, hcy⟩, he⟩ := increment (fun {_} hu => Gamma_second_deriv hm ht hu) hx hxy
  have hc := (second_neg_iff hm ht ht₁ (hx.trans hxc)).mpr (hcy.trans_le hy)
  rw [← sub_neg, he]
  exact mul_neg_of_neg_of_pos hc (sub_pos.mpr hxy)

/-- Γ' is strictly increasing from the inflection onward. -/
theorem slope_rises (hm : 0 < m) (ht : 0 < t) (ht₁ : t < 1)
    (hx : inflection m t ≤ x) (hxy : x < y) :
    Gamma' m t x < Gamma' m t y := by
  have hx' := (inflection_pos hm ht ht₁).trans_le hx
  obtain ⟨c, ⟨hxc, _⟩, he⟩ := increment (fun {_} hu => Gamma_second_deriv hm ht hu) hx' hxy
  have hc := (second_pos_iff hm ht ht₁ (hx'.trans hxc)).mpr (hx.trans_lt hxc)
  rw [← sub_pos, he]
  exact mul_pos hc (sub_pos.mpr hxy)

/-- Strict increase to zero forces a strictly negative slope on the tail. -/
theorem tail_slope_neg (hm : 0 < m) (ht : 0 < t) (ht₁ : t < 1)
    (hx : inflection m t ≤ x) : Gamma' m t x < 0 := by
  have hx' : x < x + 1 := lt_add_of_pos_right x zero_lt_one
  refine (slope_rises hm ht ht₁ hx hx').trans_le ?_
  apply ge_of_tendsto (tendsto_Gamma' hm ht)
  filter_upwards [eventually_gt_atTop (x + 1)] with y hy
  exact (slope_rises hm ht ht₁ (hx.trans hx'.le) hy).le

/-- Once the slope is nonpositive, the function drops strictly to the right.
This includes an initial point whose slope is zero. -/
theorem drop_right (hm : 0 < m) (ht : 0 < t) (ht₁ : t < 1)
    (hx : 0 < x) (hd : Gamma' m t x ≤ 0) (hxy : x < y) :
    Gamma m t y < Gamma m t x := by
  obtain ⟨c, ⟨hxc, _⟩, he⟩ := increment (fun {_} hu => Gamma_deriv hm ht hu) hx hxy
  have hc : Gamma' m t c < 0 := by
    rcases le_total c (inflection m t) with h | h
    · exact (slope_falls hm ht ht₁ hx hxc h).trans_le hd
    · exact tail_slope_neg hm ht ht₁ h
  rw [← sub_neg, he]
  exact mul_neg_of_neg_of_pos hc (sub_pos.mpr hxy)

/-- On the concave side, the tangent at x lies above the graph to its left. -/
theorem tangent_left (hm : 0 < m) (ht : 0 < t) (ht₁ : t < 1)
    (hs : 0 < s) (hsx : s ≤ x) (hx : x ≤ inflection m t) :
    Gamma m t s ≤ Gamma m t x + (s - x) * Gamma' m t x := by
  rcases hsx.eq_or_lt with rfl | hsx
  · simp
  obtain ⟨c, ⟨hsc, hcx⟩, he⟩ := increment (fun {_} hu => Gamma_deriv hm ht hu) hs hsx
  have hc := slope_falls hm ht ht₁ (hs.trans hsc) hcx hx
  linarith only [he, mul_lt_mul_of_pos_right hc (sub_pos.mpr hsx)]

/-- A negative-slope tangent with negative value at one excludes the entire
half-line. To the right of x we use the two phases of Γ', without assuming
concavity on the whole ray. -/
theorem tangent_exclusion (hm : 0 < m) (ht : 0 < t) (ht₁ : t < 1)
    (hx : 1 ≤ x) (hbefore : x < inflection m t) (hd : Gamma' m t x < 0)
    (hline : Gamma m t x + (1 - x) * Gamma' m t x < 0) :
    ∀ s, 1 ≤ s → Gamma m t s < 0 := by
  intro s hs
  rcases le_or_gt s x with hsx | hxs
  · refine (tangent_left hm ht ht₁ (zero_lt_one.trans_le hs) hsx hbefore.le).trans_lt ?_
    exact lt_of_le_of_lt (add_le_add_right
      (mul_le_mul_of_nonpos_right (sub_le_sub_right hs x) hd.le) _) hline
  · refine (drop_right hm ht ht₁ (zero_lt_one.trans_le hx) hd.le hxs).trans ?_
    exact lt_of_le_of_lt (le_add_of_nonneg_right
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx) hd.le)) hline

/-- At the logarithmic endpoint, N ≤ 0 excludes a positive upper bound at
every strictly larger second noise level. -/
theorem endpoint_neg (hm : 0 < m) (ht : 0 < t) (ht₁ : t < 1)
    (hPsi : Psi m t = 0) (hN : N m t ≤ 0) (hs : 1 < s) : Gamma m t s < 0 := by
  have h := Gamma_slope hm ht
  rw [hPsi, mul_zero, sub_zero] at h
  have hd : Gamma' m t 1 ≤ 0 :=
    nonpos_of_mul_nonpos_right (h.trans_le hN) (by positivity)
  have hdrop := drop_right hm ht ht₁ zero_lt_one hd hs
  rwa [Gamma_one hm, hPsi] at hdrop

/-- Exclude every second noise level and coefficient using a single tangent.
The conclusion does not require the additional cutoff on the noise level. -/
theorem tangent_no_admissible (hm : 0 < m) (ht : 0 < t) (ht₁ : t < 1)
    (hx : 1 ≤ x) (hbefore : x < inflection m t) (hd : Gamma' m t x < 0)
    (hline : Gamma m t x + (1 - x) * Gamma' m t x < 0) :
    ¬ ∃ s L₂, 1 ≤ s ∧ admissible m (t / (1 + m)) s L₂ :=
  Gamma_excludes_all hm ht ht₁ (tangent_exclusion hm ht ht₁ hx hbefore hd hline)

/-- At Ψ = 0 and N ≤ 0, even weak feasibility forces the original level. -/
theorem endpoint_level_eq (hm : 0 < m) (ht : 0 < t) (ht₁ : t < 1)
    (hPsi : Psi m t = 0) (hN : N m t ≤ 0) {L₂ : ℝ} (hs : 1 ≤ s)
    (hL : admissible m (t / (1 + m)) s L₂) : s = 1 := by
  exact hs.eq_or_lt.elim Eq.symm fun h =>
    ((endpoint_neg hm ht ht₁ hPsi hN h).not_ge (Gamma_nonneg hm ht ht₁ hs hL)).elim

/-- Feasibility at some strictly larger second noise level, allowing weak
margins, is equivalent to a positive N at the logarithmic endpoint. -/
theorem endpoint_feasible_iff (hm : 0 < m) (ht : 0 < t) (ht₁ : t < 1)
    (hPsi : Psi m t = 0) :
    (∃ s L₂ : ℝ, 1 < s ∧ t / (1 + m) * (m + s) < 1 ∧
      admissible m (t / (1 + m)) s L₂) ↔ 0 < N m t := by
  constructor
  · rintro ⟨s, L₂, hs, _, hL⟩
    exact lt_of_not_ge fun hN => hs.ne' (endpoint_level_eq hm ht ht₁ hPsi hN hs.le hL)
  · intro hN
    obtain ⟨s, L₂, hs, hτ, ha, _⟩ := BalanceMargins.exists_strict hm ht ht₁ hPsi hN
    exact ⟨s, L₂, hs, hτ, ha⟩

/-- A positive upper bound at or beyond the first level requires N > 0. -/
theorem N_pos_of_Gamma_pos (hm : 0 < m) (ht : 0 < t) (ht₁ : t < 1)
    (hPsi : Psi m t = 0) (hs : 1 ≤ s) (hpos : 0 < Gamma m t s) : 0 < N m t := by
  rcases hs.eq_or_lt with rfl | hs
  · rw [Gamma_one hm, hPsi] at hpos
    exact (lt_irrefl _ hpos).elim
  · exact lt_of_not_ge fun hN => (endpoint_neg hm ht ht₁ hPsi hN hs).not_gt hpos

/-- Both margins can be made strictly positive exactly when N > 0.
The original level s = 1 is included in the search. -/
theorem endpoint_strict_iff (hm : 0 < m) (ht : 0 < t) (ht₁ : t < 1)
    (hPsi : Psi m t = 0) :
    let q := t / (1 + m)
    (∃ s L₂ : ℝ, 1 ≤ s ∧ q * (m + s) < 1 ∧ 0 < L₂ ∧ L₂ < 1 ∧
      0 < margin m q s 1 (first (ratio m q) L₂) ∧ 0 < margin m q s s L₂) ↔
      0 < N m t := by
  intro q
  constructor
  · rintro ⟨s, L₂, hs, _, hL, hL', h₁, h₂⟩
    have hg := Gamma_pos hm ht ht₁ hs hL hL' h₁ h₂
    exact N_pos_of_Gamma_pos hm ht ht₁ hPsi hs hg
  · intro hN
    obtain ⟨s, L₂, hs, hτ, ha, h₁, h₂⟩ := BalanceMargins.exists_strict hm ht ht₁ hPsi hN
    exact ⟨s, L₂, hs.le, hτ, ha.1, ha.2.1, h₁, h₂⟩

/-- At fixed m and s ≥ 1, raising t strictly lowers Γ. The first term
strictly decreases, and the change of mixing weight cannot compensate. -/
theorem Gamma_strictAnti_t (hm : 0 < m) (ht : 0 < t) {r : ℝ} (hr : t < r)
    (hs : 1 ≤ s) : Gamma m r s < Gamma m t s := by
  have hs' := zero_lt_one.trans_le hs
  have ha := a_pos hm hs'
  have hdec := M_strictAntiOn hm (Set.mem_Ioi.mpr (mul_pos ht ha))
    (Set.mem_Ioi.mpr (mul_pos (ht.trans hr) ha)) (mul_lt_mul_of_pos_right hr ha)
  have hM := (M_strictAntiOn hm).antitoneOn
    (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Ioi.mpr hs') hs
  have hw : (1 - r) / (1 + m) ≤ (1 - t) / (1 + m) :=
    div_le_div_of_nonneg_right (sub_le_sub_left hr.le 1) (by positivity)
  unfold Gamma
  linarith only [hdec, mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hM)]

/-- At fixed m the two-level test extends to some parameter above the
logarithmic endpoint exactly when N is positive. The negative direction
uses the upper bound at the same s, so it covers every candidate r > t. -/
theorem beyond_iff (hm : 0 < m) (ht : 0 < t) (ht₁ : t < 1)
    (hPsi : Psi m t = 0) :
    (∃ r s L₂ : ℝ, t < r ∧ r < 1 ∧ 1 ≤ s ∧ r / (1 + m) * (m + s) < 1 ∧
      admissible m (r / (1 + m)) s L₂) ↔ 0 < N m t := by
  constructor
  · rintro ⟨r, s, L₂, hr, hr₁, hs, _, hL⟩
    have hpos := (Gamma_nonneg hm (ht.trans hr) hr₁ hs hL).trans_lt
      (Gamma_strictAnti_t hm ht hr hs)
    exact N_pos_of_Gamma_pos hm ht ht₁ hPsi hs hpos
  · intro hN
    obtain ⟨s, L₂, hs, h⟩ := BalanceMargins.eventually_beyond hm ht ht₁ hPsi hN
    obtain ⟨r, hr, hr₁, _, hτ, hL, _⟩ := h.exists
    exact ⟨r, s, L₂, hr, hr₁, hs.le, hτ, hL⟩
/-- The logarithmic endpoint is attained and is the greatest parameter
passing the two-level test if and only if N ≤ 0. This includes N = 0.
The upper bound r < 1 follows from the original cutoff. -/
theorem endpoint_isGreatest_iff (hm : 0 < m) (ht : 0 < t) (ht₁ : t < 1)
    (hPsi : Psi m t = 0) :
    IsGreatest {r : ℝ | 0 < r ∧ ∃ s L₂ : ℝ, 1 ≤ s ∧ r / (1 + m) * (m + s) < 1 ∧
      admissible m (r / (1 + m)) s L₂} t ↔ N m t ≤ 0 := by
  constructor
  · intro h
    apply le_of_not_gt
    intro hN
    obtain ⟨r, s, L₂, hr, _, hs, hτ, hL⟩ := (beyond_iff hm ht ht₁ hPsi).mpr hN
    exact hr.not_ge (h.2 ⟨ht.trans hr, s, L₂, hs, hτ, hL⟩)
  · intro hN
    constructor
    · have hq := div_pos ht (add_pos zero_lt_one hm)
      have hbase : 0 ≤ M m (t / (1 + m) * (m + 1)) - 2 * M m 1 := by
        rw [add_comm m 1, div_mul_cancel₀ _ (add_pos zero_lt_one hm).ne']
        exact hPsi.ge
      obtain ⟨hτ, L₂, hL⟩ := (one_level_iff hm hq).mpr hbase
      exact ⟨ht, 1, L₂, le_rfl, hτ, hL⟩
    · rintro r ⟨hr, s, L₂, hs, hτ, hL⟩
      have hq := div_pos hr (add_pos zero_lt_one hm)
      have hr₁ := (mul_le_mul_of_nonneg_left
        (show 1 + m ≤ m + s by linarith only [hs]) hq.le).trans_lt hτ
      rw [div_mul_cancel₀ _ (add_pos zero_lt_one hm).ne'] at hr₁
      exact le_of_not_gt fun h => hN.not_gt ((beyond_iff hm ht ht₁ hPsi).mp
        ⟨r, s, L₂, h, hr₁, hs, hτ, hL⟩)

end

end TIN.Tangent
