import TIN.Rescale

/-!
# Strict comparison under simultaneous changes in power and gain

Keep a = (m+s)/(1+m) and the second comparison coefficient fixed.
When interference power decreases and the squared gain does not rise,
the integral in the rescaled margin increases weakly. Its target cost
decreases strictly for both comparisons. The second assertion follows
from the linear term of the series for φ(z)/z.
-/

namespace TIN.TwoDown

noncomputable section
open TwoLevels Transition Logarithmic

variable {m M q Q s S θ Θ L K u v : ℝ}

private theorem ratio_sum (hu : 0 < u) (hu1 : u < 1) :
    HasSum (fun n : ℕ => u ^ n / ((n:ℝ)+2)) (phi u / u) := by
  refine ((phi_hasSum hu.le hu1).div_const u).congr_fun ?_
  intro n
  rw [pow_succ, div_right_comm, mul_div_cancel_right₀ _ hu.ne']

theorem phi_ratio_strict (hu : 0 < u) (huv : u < v) (hv : v < 1) :
    phi u / u < phi v / v := by
  refine hasSum_lt (i := 1) ?_ ?_ (ratio_sum hu (huv.trans hv)) (ratio_sum (hu.trans huv) hv)
  · intro n
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hu.le huv.le _) (by positivity)
  · simpa only [pow_one] using div_lt_div_of_pos_right huv
      (show 0 < ((1:ℕ):ℝ) + 2 by positivity)

private theorem integrable (hq : 0 < q) (hu : 0 < u) (hL : 0 < L) :
    IntervalIntegrable (Rescale.kernel q u L) MeasureTheory.volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  unfold Rescale.kernel
  refine ContinuousOn.div (f := fun x : ℝ => (1-x)*L) (g := fun x => (q+u*x)*(q+L+u*x))
    (by fun_prop) (by fun_prop) ?_
  intro x hx
  have h := hx.1
  dsimp
  positivity

/-- Non-strict monotonicity of the integral suffices, even when q is fixed. -/
theorem integral_le (hq : 0 < q) (hQ : q ≤ Q) (hu : 0 < u) (huv : u ≤ v)
    (hL : 0 < L) (hK : L ≤ K) :
    (∫ x : ℝ in 0..1, Rescale.kernel Q v L x) ≤
      ∫ x : ℝ in 0..1, Rescale.kernel q u K x := by
  have hQ0 := hq.trans_le hQ
  have hv := hu.trans_le huv
  have hK0 := hL.trans_le hK
  apply intervalIntegral.integral_mono_on zero_le_one
    (integrable hQ0 hv hL) (integrable hq hu hK0)
  intro x hx
  have hx0 := hx.1
  let w := q+u*x
  have hw : 0 < w := by unfold w; positivity
  have hcoef : L / (w*(w+L)) ≤ K / (w*(w+K)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_nonneg (sq_nonneg w) (sub_nonneg.mpr hK)]
  have harg : L / ((Q+v*x)*(Q+v*x+L)) ≤ L / (w*(w+L)) := by
    unfold w
    gcongr
  have h := mul_le_mul_of_nonneg_left (harg.trans hcoef) (sub_nonneg.mpr hx.2)
  simpa only [w, Rescale.kernel, ← mul_div_assoc, add_right_comm Q L, add_right_comm q K]
    using h

private theorem fraction_lt (hm : 0 < m) (hmM : m < M)
    (hs : 0 < s) (hS : 0 < S) (ha : a m s = a M S) :
    m/(m+s) < M/(M+S) := by
  have hM := hm.trans hmM
  have he : m/(m+s) = m/(1+m) / a m s := by unfold a; field_simp
  have he' : M/(M+S) = M/(1+M) / a M S := by unfold a; field_simp
  rw [he, he', ha]
  apply div_lt_div_of_pos_right _ (a_pos hM hS)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [hmM]

private theorem target (hm : 0 < m) (hs : 0 < s) (hθ : 0 < θ) :
    phi (m/(m+θ)) / (m/(m+s)) =
      a m s / a m θ * (phi (m/(m+θ)) / (m/(m+θ))) := by
  unfold a
  field_simp

/-- A single comparison. For the first margin θ = Θ = 1.
For the second margin θ = s and Θ = S. -/
theorem margin_down (hm : 0 < m) (hmM : m < M) (hq : 0 < q) (hQ : q ≤ Q)
    (hs : 0 < s) (hS : 0 < S) (ha : a m s = a M S)
    (hθ : 0 < θ) (hΘ : 0 < Θ) (hb : a m θ = a M Θ)
    (hL : 0 < L) (hK : L ≤ K)
    (h : 0 ≤ margin M Q S Θ L) : 0 < margin m q s θ K := by
  have hM := hm.trans hmM
  have hQ0 := hq.trans_le hQ
  have hn : 0 < m/(m+s) := by positivity
  have hn' := fraction_lt hm hmM hs hS ha
  have hp := fraction_lt hm hmM hθ hΘ hb
  have hc : phi (m/(m+θ)) / (m/(m+s)) < phi (M/(M+Θ)) / (M/(M+S)) := by
    rw [target hm hs hθ, target hM hS hΘ, ha, hb]
    exact mul_lt_mul_of_pos_left
      (phi_ratio_strict (by positivity) hp (by rw [div_lt_one (by positivity)]; linarith))
      (div_pos (a_pos hM hS) (a_pos hM hΘ))
  have hh := div_nonneg (mul_nonneg (show 0 ≤ M+Q*(M+S) by positivity) h)
    (show 0 ≤ M*(M/(M+S)) by positivity)
  rw [Rescale.rescale hM hQ0 hS hΘ hL] at hh
  have hi := integral_le hq hQ hn hn'.le hL hK
  have hv := sub_pos.mpr (hc.trans_le ((sub_nonneg.mp hh).trans hi))
  rw [← Rescale.rescale hm hq hs hθ (hL.trans_le hK), lt_div_iff₀ (mul_pos hm hn),
    zero_mul] at hv
  exact pos_of_mul_pos_right hv (by positivity)


/-- The mixing ratio strictly increases when the interference power drops
and the squared gain does not increase. -/
theorem ratio_up (hm : 0 < m) (hmM : m < M) (hq : 0 < q) (hQ : q ≤ Q) :
    ratio M Q < ratio m q := by
  have hM := hm.trans hmM
  have hQ0 := hq.trans_le hQ
  refine lt_of_le_of_lt (b := ratio M q) ?_ ?_
  · unfold ratio
    gcongr
  · rw [ratio, ratio, div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [hmM]

/-- The new noise level leaves the normalized variance unchanged. -/
theorem rescale_level (hm : 0 < m) (hmM : m < M) (hs : 1 ≤ S) :
    ∃ s : ℝ, 1 ≤ s ∧ a m s = a M S ∧ m+s < M+S := by
  have hM := hm.trans hmM
  have ha : 1 ≤ a M S := by
    rw [a, le_div_iff₀ (by positivity)]
    linarith only [hs]
  let s := 1 + (a M S - 1)*(1+m)
  have ht : 1 ≤ s := le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ha) (by positivity))
  have he : m+s = a M S * (1+m) := by unfold s; ring
  refine ⟨s, ht, by rw [a, he, mul_div_cancel_right₀ _ (by positivity)], ?_⟩
  rw [he]
  have h := mul_lt_mul_of_pos_left (add_lt_add_right hmM 1) (zero_lt_one.trans_le ha)
  simpa only [a, div_mul_cancel₀ _ (show 1+M ≠ 0 by positivity)] using h

/-- Decreasing m strictly, and q weakly, produces two strict margins.
The second coefficient is unchanged, even when q stays fixed. -/
theorem strict_down (hm : 0 < m) (hmM : m < M) (hq : 0 < q) (hQ : q ≤ Q)
    (h : ∃ s L : ℝ, 1 ≤ s ∧ Q*(M+s) < 1 ∧ admissible M Q s L) :
    ∃ s L : ℝ, 1 ≤ s ∧ q*(m+s) < 1 ∧ 0 < L ∧ L < 1 ∧
      0 < margin m q s 1 (first (ratio m q) L) ∧ 0 < margin m q s s L := by
  obtain ⟨S, L, hS, ht, hL, hL1, h1, h2⟩ := h
  obtain ⟨s, hs, ha, he⟩ := rescale_level hm hmM hS
  have hM := hm.trans hmM
  have hQ0 := hq.trans_le hQ
  have hs0 := zero_lt_one.trans_le hs
  have hS0 := zero_lt_one.trans_le hS
  have ht' := (mul_le_mul hQ he.le (add_pos hm hs0).le hQ0.le).trans_lt ht
  have hx := ratio_gt_one hM hQ0 hS ht
  have hpos : 0 < first (ratio M Q) L := mul_pos (sub_pos.mpr hx) (sub_pos.mpr hL1)
  have hle : first (ratio M Q) L ≤ first (ratio m q) L :=
    mul_le_mul_of_nonneg_right (sub_le_sub_right (ratio_up hm hmM hq hQ).le 1)
      (sub_nonneg.mpr hL1.le)
  refine ⟨s, L, hs, ht', hL, hL1, ?_, ?_⟩
  · exact margin_down hm hmM hq hQ hs0 hS0 ha zero_lt_one zero_lt_one
      ((a_one hm).trans (a_one hM).symm) hpos hle h1
  · exact margin_down hm hmM hq hQ hs0 hS0 ha hs0 hS0 ha hL le_rfl h2

theorem down (hm : 0 < m) (hmM : m < M) (hq : 0 < q) (hQ : q ≤ Q)
    (h : ∃ s L : ℝ, 1 ≤ s ∧ Q*(M+s) < 1 ∧ admissible M Q s L) :
    ∃ s L : ℝ, 1 ≤ s ∧ q*(m+s) < 1 ∧ admissible m q s L := by
  obtain ⟨s, L, hs, ht, hL, hL1, h1, h2⟩ := strict_down hm hmM hq hQ h
  exact ⟨s, L, hs, ht, hL, hL1, h1.le, h2.le⟩


private theorem log_margin (hm : 0 < m) (hq : 0 < q) :
    margin m q 1 1 (alpha (ratio m q)) = Psi m (q*(1+m)) / (m+q*(1+m)) := by
  rw [margin, variance_one hm hq, Psi, add_comm m 1]
  ring

/-- The equal-coefficient logarithmic test improves strictly under
the same change in the two channel parameters. -/
theorem log_down (hm : 0 < m) (hmM : m < M) (hq : 0 < q) (hQ : q ≤ Q)
    (h : 0 ≤ Psi M (Q*(1+M))) : 0 < Psi m (q*(1+m)) := by
  have hM := hm.trans hmM
  have hQ0 := hq.trans_le hQ
  have ht : Q*(M+1) < 1 := ((one_level_iff hM hQ0).mpr (by rw [add_comm M 1]; exact h)).1
  have hx := ratio_gt_one hM hQ0 le_rfl ht
  have hL := (alpha_mem hx).1
  have hK : alpha (ratio M Q) ≤ alpha (ratio m q) :=
    sub_le_sub_left (one_div_le_one_div_of_le (zero_lt_one.trans hx)
      (ratio_up hm hmM hq hQ).le) 1
  have h' : 0 ≤ margin M Q 1 1 (alpha (ratio M Q)) := by
    rw [log_margin hM hQ0]
    exact div_nonneg h (by positivity)
  have ha := (a_one hm).trans (a_one hM).symm
  have hz := margin_down hm hmM hq hQ zero_lt_one zero_lt_one ha zero_lt_one zero_lt_one
    ha hL hK h'
  rwa [log_margin hm hq, lt_div_iff₀ (by positivity), zero_mul] at hz

end
end TIN.TwoDown
