import TIN.Logarithmic
import TIN.Gaussian

/-!
# Gain thresholds at fixed positive power

The original logarithmic margin vanishes at q=0. Its quotient by qP
has a positive continuous extension there and decreases strictly. For the
Gaussian margin J we differentiate in q while keeping P fixed.
-/

namespace TIN.FixedPower
noncomputable section

open Logarithmic Filter Set Topology

variable {P q : ℝ}

private theorem Bpos (hP : 0 < P) (hq : 0 ≤ q) : 0 < B P q := by
  unfold B
  positivity

private theorem Spos (hP : 0 < P) (hq : 0 ≤ q) : 0 < S P q := add_pos hP (Bpos hP hq)

private theorem phi_bounds {z : ℝ} (hz : z ∈ Ico 0 1) :
    0 ≤ phi z ∧ phi z ≤ z/(1-z) := by
  obtain ⟨hz, hz1⟩ := hz
  rcases hz.eq_or_lt with rfl | hz
  · simp
  refine ⟨(phi_pos hz hz1).le, ?_⟩
  rw [phi, ite_eq_right hz.ne', sub_le_iff_le_add, div_le_iff₀ hz]
  have h := Real.one_sub_inv_le_log_of_pos (sub_pos.mpr hz1)
  have e : (z / (1-z) + 1) * z = (1-z)⁻¹ - 1 := by
    have hd := sub_pos.mpr hz1
    field_simp
    ring
  linarith only [e, h]

theorem phi_continuous : ContinuousOn phi (Ico 0 1) := by
  intro z hz
  rcases hz.1.eq_or_lt with rfl | h
  · have hc : ContinuousAt (fun z : ℝ => z/(1-z)) 0 :=
      continuousAt_id.div (continuousAt_const.sub continuousAt_id) (show (1:ℝ) - 0 ≠ 0 by norm_num)
    have ht : Tendsto (fun z : ℝ => z/(1-z)) (𝓝[Ico 0 1] 0) (𝓝 0) := by
      simpa using hc.continuousWithinAt (s := Ico 0 1) |>.tendsto
    rw [ContinuousWithinAt, phi_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (eventually_mem_nhdsWithin.mono fun _ hx => (phi_bounds hx).1)
      (eventually_mem_nhdsWithin.mono fun _ hx => (phi_bounds hx).2)
  · have hc : ContinuousAt (fun x : ℝ => -Real.log (1-x) / x - 1) z :=
      (((continuousAt_const.sub continuousAt_id).log (sub_pos.mpr hz.2).ne').neg.div
        continuousAt_id h.ne').sub continuousAt_const
    apply ContinuousAt.continuousWithinAt
    exact hc.congr_of_eventuallyEq (by
      filter_upwards [lt_mem_nhds h] with x hx
      exact (ite_eq_right (show x ≠ 0 from ne_of_gt hx)))

/-- The continuously extended logarithmic margin after division by qP. -/
def normalized (P q : ℝ) := phi (P / S P q) - 2 * phi (q * P / B P q)

private theorem mem_fractions (hP : 0 < P) (hq : 0 ≤ q) :
    P / S P q ∈ Ico 0 1 ∧ q * P / B P q ∈ Ico 0 1 :=
  ⟨⟨(div_pos hP (Spos hP hq)).le, (div_lt_one (Spos hP hq)).mpr
    (lt_add_of_pos_right P (Bpos hP hq))⟩,
   ⟨div_nonneg (mul_nonneg hq hP.le) (Bpos hP hq).le,
    (div_lt_one (Bpos hP hq)).mpr (lt_add_of_pos_left _ zero_lt_one)⟩⟩

theorem normalized_continuous (hP : 0 < P) : ContinuousOn (normalized P) (Ici 0) := by
  have hb : ContinuousOn (B P) (Ici 0) := by unfold B; fun_prop
  have hs : ContinuousOn (S P) (Ici 0) := continuousOn_const.add hb
  have h₁ : ContinuousOn (fun q => P / S P q) (Ici 0) :=
    continuousOn_const.div hs fun _ hq => (Spos hP hq).ne'
  have h₂ : ContinuousOn (fun q => q * P / B P q) (Ici 0) :=
    (continuousOn_id.mul continuousOn_const).div hb fun _ hq => (Bpos hP hq).ne'
  exact (phi_continuous.comp h₁ fun _ hq => (mem_fractions hP hq).1).sub
    (continuousOn_const.mul (phi_continuous.comp h₂ fun _ hq => (mem_fractions hP hq).2))

theorem normalized_strictAnti (hP : 0 < P) : StrictAntiOn (normalized P) (Ici 0) := by
  intro u hu v hv huv
  obtain ⟨hpu, hru⟩ := mem_fractions hP hu
  obtain ⟨hpv, hrv⟩ := mem_fractions hP hv
  have h₁ : P / S P v < P / S P u :=
    div_lt_div_of_pos_left hP (Spos hP hu)
      (add_lt_add_right (add_lt_add_right (mul_lt_mul_of_pos_right huv hP) 1) P)
  have h₂ : u * P / B P u < v * P / B P v := by
    rw [div_lt_div_iff₀ (Bpos hP hu) (Bpos hP hv)]
    unfold B
    linarith only [mul_lt_mul_of_pos_right huv hP]
  exact sub_lt_sub (phi_strictMonoOn hpv hpu h₁)
    (mul_lt_mul_of_pos_left (phi_strictMonoOn hru hrv h₂) (by norm_num))

/-- Exact derivative in the squared cross gain with fixed power. -/
theorem J_deriv (hP : 0 < P) (hq : 0 ≤ q) :
    HasDerivAt (Gaussian.J P)
      (P * ((1 + 2*P)*(S P q + B P q) - (3*S P q-B P q)*B P q*S P q)
        / (B P q * S P q)^2) q := by
  have hb := Bpos hP hq
  have hs := Spos hP hq
  have hB : HasDerivAt (B P) P q := by
    simpa only [one_mul] using! ((hasDerivAt_id' q).mul_const P).const_add 1
  have hS : HasDerivAt (S P) P q := hB.const_add P
  have hL := (hS.div (hB.pow 3) (show B P q^3 ≠ 0 by positivity)).log
    (show S P q / B P q^3 ≠ 0 by positivity)
  have hD := (hasDerivAt_const q (1+2*P)).div (hB.mul hS) (mul_pos hb hs).ne'
  convert (hL.const_add 1).sub hD using 1
  · rfl
  simp only [Pi.pow_apply, Pi.div_apply, Pi.mul_apply, Nat.cast_ofNat,
    show (3:ℕ)-1 = 2 from rfl]
  field_simp
  ring

/-- The sign certificate from the paper, as a function of B with S=P+B. -/
def ratio (P b : ℝ) := (3*(P+b)-b)*b*(P+b)/(P+b+b)

theorem ratio_strictMono (hP : 0 < P) : StrictMonoOn (ratio P) (Ioi 0) := by
  intro u hu v hv huv
  change 0 < u at hu
  change 0 < v at hv
  have hp : 0 < 3*(P+u)-u := by linarith
  have h₁ : 3*(P+u)-u < 3*(P+v)-v := by linarith
  have h₂ : u*(P+u)/(P+u+u) < v*(P+v)/(P+v+v) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hh : 0 < (v-u)*(P^2+P*(v+u)+2*u*v) :=
      mul_pos (sub_pos.mpr huv) (by positivity)
    linarith only [hh]
  unfold ratio
  rw [mul_assoc, mul_assoc (3*(P+v)-v), mul_div_assoc, mul_div_assoc (3*(P+v)-v)]
  exact (mul_lt_mul_of_pos_right h₁ (by positivity)).trans
    (mul_lt_mul_of_pos_left h₂ (hp.trans h₁))

theorem J_deriv_neg (hP : 0 < P) (hq : 0 ≤ q) : deriv (Gaussian.J P) q < 0 := by
  have hb := Bpos hP hq
  have hs := Spos hP hq
  have hr : 1+2*P < ratio P 1 := by
    rw [ratio, lt_div_iff₀ (by positivity)]
    linarith only [sq_pos_of_pos hP]
  have hh : 1+2*P < ratio P (B P q) := hr.trans_le
    ((ratio_strictMono hP).monotoneOn (mem_Ioi.mpr zero_lt_one) (mem_Ioi.mpr hb)
      (le_add_of_nonneg_right (mul_nonneg hq hP.le)))
  change 1+2*P < (3*S P q - B P q)*B P q*S P q/(S P q+B P q) at hh
  rw [lt_div_iff₀ (add_pos hs hb)] at hh
  rw [(J_deriv hP hq).deriv]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hP (sub_neg.mpr hh)) (by positivity)

theorem J_strictAnti (hP : 0 < P) : StrictAntiOn (Gaussian.J P) (Ici 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici 0)
    (fun _ hq => (J_deriv hP hq).continuousAt.continuousWithinAt)
  exact fun _ hq => J_deriv_neg hP (interior_subset hq)

theorem J_positive_zero (hP : 0 < P) : 0 < Gaussian.J P 0 := by
  have h : 1 < P + 1 := lt_add_of_pos_left _ hP
  have hp := zero_lt_one.trans h
  have hlog := Real.log_lt_sub_one_of_pos (inv_pos.mpr hp) (inv_lt_one_of_one_lt₀ h).ne
  rw [Real.log_inv] at hlog
  simp only [Gaussian.J, Gaussian.S, Gaussian.B, zero_mul, add_zero, one_pow, div_one, one_mul]
  have he : (1 + 2*P)/(P+1) = 2 - (P+1)⁻¹ := by field_simp; ring
  linarith only [hlog, he]

theorem J_limit (hP : 0 < P) : Tendsto (Gaussian.J P) atTop atBot := by
  have ht : Tendsto (B P) atTop atTop :=
    tendsto_atTop_mono (f := fun q => q*P) (fun _ => le_add_of_nonneg_left zero_le_one)
      (tendsto_id.atTop_mul_const hP)
  refine tendsto_atBot.mpr fun b => ?_
  filter_upwards [eventually_ge_atTop 0,
    (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop (1+Real.log (P+1)-b))]
    with q hq hl
  have hb := Bpos hP hq
  have hs := Spos hP hq
  have hb1 : 1 ≤ B P q := le_add_of_nonneg_right (mul_nonneg hq hP.le)
  have he : S P q ≤ (P+1) * B P q := by
    unfold S
    linarith only [mul_le_mul_of_nonneg_left hb1 hP.le]
  have hi := Real.log_le_log hs he
  rw [Real.log_mul (by positivity) hb.ne'] at hi
  change 1 + Real.log (P+1) - b ≤ Real.log (B P q) at hl
  change 1 + Real.log (S P q / B P q ^ 3) - (1 + 2 * P) / (B P q * S P q) ≤ b
  rw [Real.log_div hs.ne' (by positivity), Real.log_pow]
  push_cast
  linarith only [hi, hl, Real.log_nonneg hb1,
    show 0 ≤ (1+2*P)/(B P q*S P q) by positivity]

/-- Strict signs to either side of a positive zero. At zero gain F vanishes
identically for all P, so the signs are specified only for positive gains. -/
structure Crossing (f : ℝ → ℝ) (r : ℝ) : Prop where
  pos : 0 < r
  zero : f r = 0
  below : ∀ x, 0 < x → x < r → 0 < f x
  above : ∀ x, r < x → f x < 0

variable {f : ℝ → ℝ} {r : ℝ}

theorem Crossing.unique (h : Crossing f r) : ∃! x, 0 < x ∧ f x = 0 := by
  refine ⟨r, ⟨h.pos, h.zero⟩, fun x hx => ?_⟩
  rcases lt_trichotomy x r with hlt | he | hgt
  · exact ((h.below x hx.1 hlt).ne' hx.2).elim
  · exact he
  · exact ((h.above x hgt).ne hx.2).elim

theorem Crossing.test (h : Crossing f r) {x : ℝ} (hx : 0 < x) :
    0 ≤ f x ↔ x ≤ r := by
  refine ⟨fun h₀ => le_of_not_gt fun h' => (h.above x h').not_ge h₀, ?_⟩
  intro hle
  rcases hle.eq_or_lt with rfl | hlt
  · exact h.zero.ge
  · exact (h.below _ hx hlt).le

private theorem crossing_of_strictAnti (hc : ContinuousOn f (Ici 0))
    (ha : StrictAntiOn f (Ici 0)) (h0 : 0 < f 0) (hh : f (1/2) < 0) :
    ∃ r : ℝ, Crossing f r ∧ r < 1/2 := by
  obtain ⟨r, hr, he⟩ := intermediate_value_Ioo' (show (0:ℝ) ≤ 1/2 by norm_num)
    (hc.mono Icc_subset_Ici_self) (show (0:ℝ) ∈ Ioo (f (1/2)) (f 0) from ⟨hh, h0⟩)
  refine ⟨r, ⟨hr.1, he, ?_, ?_⟩, hr.2⟩
  · intro x hx hxr
    exact he.symm.trans_lt (ha hx.le hr.1.le hxr)
  · intro x hrx
    exact (ha hr.1.le (hr.1.trans hrx).le hrx).trans_eq he

private theorem J_half_neg (hP : 0 < P) : Gaussian.J P (1/2) < 0 := by
  apply Gaussian.J_neg_of_time_division hP (by norm_num)
  unfold Gaussian.B
  linarith only [hP]

theorem gaussian_squared (hP : 0 < P) :
    ∃ r : ℝ, Crossing (Gaussian.J P) r ∧ r < 1/2 :=
  crossing_of_strictAnti (fun _ hq => (J_deriv hP hq).continuousAt.continuousWithinAt)
    (J_strictAnti hP) (J_positive_zero hP) (J_half_neg hP)

theorem logarithmic_squared (hP : 0 < P) :
    ∃ r : ℝ, Crossing (F P) r ∧ r < 1/2 := by
  have h0 : 0 < normalized P 0 := by
    have hm := (mem_fractions hP (le_refl (0:ℝ))).1
    have hh := phi_pos (div_pos hP (Spos hP (le_refl (0:ℝ)))) hm.2
    simpa only [normalized, zero_mul, zero_div, phi_zero, mul_zero, sub_zero] using hh
  have hhalf : normalized P (1/2) < 0 := by
    by_contra! h
    have hf : 0 ≤ F P (1/2) := by
      rw [phi_identity hP (by norm_num)]
      exact mul_nonneg (by positivity) h
    exact (J_half_neg hP).not_ge (Gaussian.J_pos_of_F_nonneg hP (by norm_num) hf).le
  obtain ⟨r, h, hr⟩ := crossing_of_strictAnti (normalized_continuous hP)
    (normalized_strictAnti hP) h0 hhalf
  refine ⟨r, ⟨h.pos, ?_, ?_, ?_⟩, hr⟩
  · rw [phi_identity hP h.pos]
    exact mul_eq_zero_of_right _ h.zero
  · intro x hx hxr
    rw [phi_identity hP hx]
    exact mul_pos (mul_pos hx hP) (h.below x hx hxr)
  · intro x hrx
    have hx := h.pos.trans hrx
    rw [phi_identity hP hx]
    exact mul_neg_of_pos_of_neg (mul_pos hx hP) (h.above x hrx)

theorem Crossing.gain (h : Crossing f r) :
    Crossing (fun g => f (g^2)) (Real.sqrt r) := by
  have hr := Real.sqrt_pos.mpr h.pos
  refine ⟨hr, by simpa only [Real.sq_sqrt h.pos.le] using h.zero, ?_, ?_⟩
  · intro g hg hgr
    exact h.below _ (sq_pos_of_pos hg)
      ((pow_lt_pow_left₀ hgr hg.le (by norm_num : 2 ≠ 0)).trans_eq (Real.sq_sqrt h.pos.le))
  · intro g hrg
    exact h.above _ ((Real.sq_sqrt h.pos.le).symm.trans_lt
      (pow_lt_pow_left₀ hrg hr.le (by norm_num : 2 ≠ 0)))

theorem logarithmic_unique_positive_gain (hP : 0 < P) :
    ∃! g : ℝ, 0 < g ∧ F P (g^2) = 0 := by
  obtain ⟨_, h, _⟩ := logarithmic_squared hP
  exact h.gain.unique

theorem gaussian_unique_positive_gain (hP : 0 < P) :
    ∃! g : ℝ, 0 < g ∧ Gaussian.J P (g^2) = 0 := by
  obtain ⟨_, h, _⟩ := gaussian_squared hP
  exact h.gain.unique

/-- Both tests cut out closed gain intervals starting at zero. Their
positive endpoints are distinct, strictly below the time-division bound,
and characterized by the two-sided strict signs of the original margins. -/
theorem thresholds (hP : 0 < P) :
    ∃ gW gG : ℝ, 0 < gW ∧ gW < gG ∧ gG < 1 / Real.sqrt 2 ∧
      Crossing (fun g => F P (g^2)) gW ∧ Crossing (fun g => Gaussian.J P (g^2)) gG ∧
      (∀ g : ℝ, 0 ≤ g → (logarithmic P g ↔ g ≤ gW)) ∧
      (∀ g : ℝ, 0 ≤ g → (0 ≤ Gaussian.J P (g^2) ↔ g ≤ gG)) := by
  obtain ⟨w, hw, _⟩ := logarithmic_squared hP
  obtain ⟨r, hr, hr'⟩ := gaussian_squared hP
  have hj := Gaussian.J_pos_of_F_nonneg hP hw.pos hw.zero.ge
  have hwr : w < r := ((hr.test hw.pos).mp hj.le).lt_of_ne (fun hw' =>
    hj.ne' (hw' ▸ hr.zero))
  have hs : Real.sqrt r < 1 / Real.sqrt 2 := by
    simpa only [Real.sqrt_div zero_le_one, Real.sqrt_one] using
      Real.sqrt_lt_sqrt hr.pos.le hr'
  refine ⟨Real.sqrt w, Real.sqrt r, hw.gain.pos, Real.sqrt_lt_sqrt hw.pos.le hwr,
    hs, hw.gain, hr.gain, ?_, ?_⟩
  · intro g hg
    rw [← F_iff_logarithmic hP]
    rcases hg.eq_or_lt with rfl | h
    · simp [F, B, hw.gain.pos.le]
    · exact hw.gain.test h
  · intro g hg
    rcases hg.eq_or_lt with rfl | h
    · simpa only [zero_pow (by decide : 2 ≠ 0)] using
        (iff_of_true (J_positive_zero hP).le hr.gain.pos.le)
    · exact hr.gain.test h

end
end TIN.FixedPower
