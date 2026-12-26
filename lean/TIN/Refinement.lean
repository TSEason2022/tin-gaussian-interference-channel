import TIN.Threshold

/-!
# First corrections to the logarithmic and Gaussian power thresholds

This file proves the two outer expansions in Appendix C, including the
stated big-O remainders. Write U = gB, D = g³S. Their difference is
explicit and is only of order g. We keep the exact root identities in
these variables, and bound the two logarithmic remainders quadratically.
All limits are from positive gains. No capacity formula is used.
-/

namespace TIN.Refinement

noncomputable section

open Filter Topology Asymptotics
open TIN.Asymptotic (P_W)
open TIN.Threshold (P_G)

local notation "𝓕" => 𝓝[>] (0 : ℝ)

/-- The common leading coefficient. -/
def C : ℝ := Real.sqrt (Real.exp 1)

/-- Positive for 0 < g < 1. -/
def Λ (g : ℝ) : ℝ := Real.log (1/g)

private theorem Cpos : 0 < C := Real.sqrt_pos_of_pos (Real.exp_pos _)
private theorem logC : Real.log C = 1/2 := by
  rw [C, Real.log_sqrt (Real.exp_pos _).le, Real.log_exp]

private def R (a b : ℝ) : ℝ := a * (Real.log a - Real.log b) - (a-b)
private def K (a : ℝ) : ℝ := a * (Real.log a - Real.log C)
private def D (g u : ℝ) : ℝ := u - g + g^2*u

private theorem remainder_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ R a b ∧ R a b ≤ (a-b)^2 / b := by
  have hlo := Real.one_sub_inv_le_log_of_pos (div_pos ha hb)
  have hhi := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne', inv_div] at hlo
  rw [Real.log_div ha.ne' hb.ne'] at hhi
  constructor
  · unfold R
    apply sub_nonneg.mpr
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hlo ha.le)
    rw [mul_sub, mul_one, mul_div_cancel₀ _ ha.ne']
  · unfold R
    refine le_trans (sub_le_sub (mul_le_mul_of_nonneg_left hhi ha.le) (le_refl (a-b))) ?_
    apply le_of_eq
    field_simp

private theorem tg : Tendsto (fun g : ℝ => g) 𝓕 (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

private theorem mul_bounded {f w k : ℝ → ℝ} {c : ℝ} (hf : f =O[𝓕] w)
    (hk : Tendsto k 𝓕 (𝓝 c)) : (fun g => f g * k g) =O[𝓕] w := by
  simpa only [mul_one] using hf.mul (hk.isBigO_one ℝ)

private theorem R_small {a b w : ℝ → ℝ} (ha : Tendsto a 𝓕 (𝓝 C))
    (hb : Tendsto b 𝓕 (𝓝 C)) (hd : (fun g => a g - b g) =O[𝓕] w) :
    (fun g => R (a g) (b g)) =O[𝓕] (fun g => w g ^ 2) := by
  have h : (fun g => R (a g) (b g)) =O[𝓕] (fun g => (a g - b g)^2 * (b g)⁻¹) := by
    apply IsBigO.of_bound 1
    filter_upwards [ha.eventually_const_lt Cpos, hb.eventually_const_lt Cpos] with g ha' hb'
    obtain ⟨lo,hi⟩ := remainder_bound ha' hb'
    rw [Real.norm_eq_abs, abs_of_nonneg lo, one_mul, Real.norm_eq_abs, ← div_eq_mul_inv]
    exact hi.trans (le_abs_self _)
  exact h.trans (mul_bounded (hd.pow 2) (hb.inv₀ Cpos.ne'))

private theorem transfer {u w δ : ℝ → ℝ} (hu : Tendsto u 𝓕 (𝓝 C))
    (hw : Tendsto w 𝓕 (𝓝 0)) (hδ : δ =O[𝓕] w)
    (he : (fun g => K (u g) + δ g) =O[𝓕] (fun g => w g ^ 2)) :
    (fun g => u g - C + δ g) =O[𝓕] (fun g => w g ^ 2) := by
  have hw2 : (fun g => w g ^ 2) =O[𝓕] w := by
    simpa only [sq] using mul_bounded (isBigO_refl w 𝓕) hw
  have hk : (fun g => K (u g)) =O[𝓕] w := by
    simpa only [add_sub_cancel_right] using (he.trans hw2).sub hδ
  have hl : (fun g => u g - C) =O[𝓕] (fun g => K (u g)) := by
    apply IsBigO.of_bound 2
    filter_upwards [hu.eventually_const_lt (show C/2 < C by linarith [Cpos])] with g ha
    have hpos : 0 < u g := lt_trans (by linarith [Cpos]) ha
    have hlo := (remainder_bound hpos Cpos).1
    have hhi := (remainder_bound Cpos hpos).1
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    unfold R at hlo hhi
    unfold K
    apply abs_le.mpr
    constructor
    · have hm := mul_le_mul_of_nonneg_right (show C ≤ 2*u g by linarith)
        (abs_nonneg (Real.log (u g) - Real.log C))
      rw [abs_mul, abs_of_pos hpos]
      linarith only [hm, hhi, mul_le_mul_of_nonneg_left
        (neg_le_abs (Real.log (u g) - Real.log C)) Cpos.le]
    · linarith only [hlo, le_abs_self (u g * (Real.log (u g) - Real.log C)),
        abs_nonneg (u g * (Real.log (u g) - Real.log C))]
  have hr := R_small hu (tendsto_const_nhds (x := C)) (hl.trans hk)
  refine (he.sub hr).congr' ?_ (by rfl)
  exact Eventually.of_forall fun g => by dsimp [K, R]; ring


private theorem log_identity {P g : ℝ} (hp : 0 < P) (hg : 0 < g)
    (hf : Asymptotic.F P (g^2) = 0) :
    let u := g^3 * P + g
    K u + g*(Λ g+1) = R (D g u) u / 2 + (g^2 * (Λ g+1/2)) * u := by
  let c := g^3 * P
  let u := c + g
  let v := c + g^2*u
  have hc : 0 < c := by unfold c; positivity
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < v := by unfold v; positivity
  have h := (Asymptotic.normalized_scaled hc hg).symm
  rw [show c/g^3 = P by unfold c; field_simp, Asymptotic.normalized, hf, zero_div] at h
  change Real.log v - 3 * Real.log u +
      2 * (g*u - 1) / v * (Real.log u * g - Real.log g * g) + c / v = 0 at h
  have h' : v*(Real.log v - 3*Real.log u) +
      2 * (g*u - 1) * (Real.log u * g - Real.log g * g) + c = 0 := by
    field_simp at h
    linarith only [h]
  change K u + g*(Λ g+1) = R (D g u) u / 2 + (g^2 * (Λ g+1/2)) * u
  rw [K, Λ, one_div, Real.log_inv, logC, R, show D g u = v by unfold D v u; ring]
  unfold v u at h' ⊢
  linarith only [h']

private theorem gaussian_identity {P g : ℝ} (hp : 0 < P) (hg : 0 < g)
    (hj : Gaussian.J P (g^2) = 0) :
    let u := g^3 * P + g
    K u + (3/2)*g = R (D g u) u * (u/(2 * D g u)) +
      g^2*((u^2-1+3*g*u-g^2)/(2*D g u)) := by
  let u := g^3 * P + g
  let v := D g u
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < v := by
    rw [show v = g^3*P + g^2*u by unfold v D u; ring]
    positivity
  have hb : Gaussian.B P (g^2) = u / g := by unfold Gaussian.B u; field_simp; ring
  have hs : Gaussian.S P (g^2) = v / g^3 := by unfold Gaussian.S Gaussian.B v D u; field_simp; ring
  have heq : (1+2*P)/((u/g)*(v/g^3)) = g*(g^3+2*(u-g))/(u*v) := by
    field_simp
    unfold u
    ring
  rw [Gaussian.J, hb, hs, heq, show (v/g^3)/(u/g)^3 = v/u^3 by field_simp,
    Real.log_div hv.ne' (by positivity), Real.log_pow] at hj
  push_cast at hj
  have h' : u*v*(1 + Real.log v - 3*Real.log u) - g*(g^3+2*(u-g)) = 0 := by
    field_simp at hj
    linarith only [hj]
  change K u + (3/2)*g = R v u * (u/(2*v)) + g^2*((u^2-1+3*g*u-g^2)/(2*v))
  rw [K, R, logC]
  field_simp
  unfold v D at h' ⊢
  linarith only [h']

private theorem D_tendsto {u : ℝ → ℝ} (hu : Tendsto u 𝓕 (𝓝 C)) :
    Tendsto (fun g => D g (u g)) 𝓕 (𝓝 C) := by
  simpa only [D, zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero, add_zero] using
    (hu.sub tg).add ((tg.pow 2).mul hu)

private theorem R_bound {u : ℝ → ℝ} (hu : Tendsto u 𝓕 (𝓝 C)) :
    (fun g => R (D g (u g)) (u g)) =O[𝓕] (fun g => g^2) := by
  apply R_small (D_tendsto hu) hu
  have h := mul_bounded (isBigO_refl (fun g : ℝ => g) 𝓕)
    ((tg.mul hu).sub (tendsto_const_nhds (x := (1:ℝ))))
  refine h.congr' ?_ (by rfl)
  exact Eventually.of_forall fun g => by dsimp [D]; ring


private theorem small_gain : ∀ᶠ g : ℝ in 𝓕, 0 < g ∧ g^2 < 1/2 := by
  filter_upwards [eventually_mem_nhdsWithin, (tg.pow 2).eventually_lt_const
    (show (0:ℝ)^2 < 1/2 by norm_num)] with g hg h
  exact ⟨hg,h⟩

private theorem tΛ : Tendsto (fun g => g * Λ g) 𝓕 (𝓝 0) := by
  have hlog : Tendsto (fun g : ℝ => Real.log g * g) 𝓕 (𝓝 0) := by
    simpa only [Real.rpow_one] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  simpa only [Λ, one_div, Real.log_inv, mul_neg, mul_comm, neg_zero] using hlog.neg

private theorem g_small :
    (fun g : ℝ => g) =O[𝓕] (fun g => g * Λ g) := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_mem_nhdsWithin, Real.tendsto_log_nhdsGT_zero.eventually
    (eventually_le_atBot (-1))] with g hg hl
  have hg' : 0 < g := hg
  have hh : 1 ≤ Λ g := by rw [Λ, one_div, Real.log_inv]; linarith only [hl]
  rw [one_mul, Real.norm_eq_abs, abs_of_pos hg', Real.norm_eq_abs]
  exact (le_mul_of_one_le_right hg'.le hh).trans (le_abs_self _)

/-- Appendix C, first line. The logarithmic threshold has a correction
of order g log(1/g), followed by the linear term -2g. -/
theorem logarithmic_expansion :
    (fun g => g^3 * P_W g - (C - g*(Λ g + 2))) =O[𝓕]
      (fun g => g^2 * (Λ g)^2) := by
  let u := fun g => g^3 * P_W g + g
  let w := fun g => g * Λ g
  have hu : Tendsto u 𝓕 (𝓝 C) := by
    simpa only [u, C, add_zero] using Asymptotic.tendsto_P_W.add tg
  have hδ : (fun g => g*(Λ g+1)) =O[𝓕] w := by
    refine ((isBigO_refl w 𝓕).add g_small).congr' ?_ (by rfl)
    exact Eventually.of_forall fun g => by dsimp [w]; ring
  have hr := (R_bound hu).trans (g_small.pow 2)
  have hw : (fun g => g^2*(Λ g+1/2)) =O[𝓕] (fun g => w g^2) := by
    have h := g_small.mul ((isBigO_refl w 𝓕).add (g_small.const_mul_left (1/2)))
    refine h.congr' ?_ ?_ <;> exact Eventually.of_forall fun g => by dsimp [w]; ring
  have he : (fun g => K (u g) + g*(Λ g+1)) =O[𝓕] (fun g => w g^2) := by
    refine ((hr.const_mul_left (1/2)).add (mul_bounded hw hu)).congr' ?_ (by rfl)
    filter_upwards [small_gain] with g hg
    obtain ⟨hh, hf, _⟩ := Threshold.P_W_spec hg.1 hg.2
    have hi := log_identity hh.1.1 hg.1 hf
    change _ = K (g^3*P_W g+g) + g*(Λ g+1)
    rw [hi]
    unfold u
    ring
  refine (transfer hu tΛ hδ he).congr' ?_ ?_
  · exact Eventually.of_forall fun g => by dsimp [u]; ring
  · exact Eventually.of_forall fun g => by dsimp [w]; ring

/-- Appendix C, third line. The Gaussian threshold has linear correction
-5g/2 and the remainder is of order g². -/
theorem gaussian_expansion :
    (fun g => g^3 * P_G g - (C - 5*g/2)) =O[𝓕] (fun g => g^2) := by
  let u := fun g => g^3 * P_G g + g
  have hu : Tendsto u 𝓕 (𝓝 C) := by
    simpa only [u, C, add_zero] using Threshold.tendsto_P_G.add tg
  have hd := (D_tendsto hu).const_mul 2
  have hn : 2*C ≠ 0 := (mul_pos (by norm_num) Cpos).ne'
  have hr := mul_bounded (R_bound hu) (hu.div hd hn)
  have ht := (((hu.pow 2).sub (tendsto_const_nhds (x := 1))).add
    ((tg.const_mul 3).mul hu)).sub (tg.pow 2)
  have hp := mul_bounded (isBigO_refl (fun g : ℝ => g^2) 𝓕) (ht.div hd hn)
  have he : (fun g => K (u g) + (3/2)*g) =O[𝓕] (fun g => g^2) := by
    refine (hr.add hp).congr' ?_ (by rfl)
    filter_upwards [small_gain] with g hg
    obtain ⟨hh, hj, _⟩ := Threshold.P_G_spec hg.1 hg.2
    exact (gaussian_identity hh.1.1 hg.1 hj).symm
  have hδ := isBigO_const_mul_self (3/2 : ℝ) (fun g => g) 𝓕
  refine (transfer hu tg hδ he).congr' ?_ (by rfl)
  exact Eventually.of_forall fun g => by dsimp [u]; ring


/-- The scaled gap between the Gaussian and logarithmic tests.
Here the remainder is bounded at the stronger rate O(g Λ²). -/
theorem gap_expansion :
    (fun g => g^2 * (P_G g - P_W g) - (Λ g - 1/2)) =O[𝓕] (fun g => g * (Λ g)^2) := by
  have hs : (fun g : ℝ => g^2) =O[𝓕] (fun g => g^2 * (Λ g)^2) := by
    simpa only [mul_pow] using g_small.pow 2
  have h := ((gaussian_expansion.trans hs).sub logarithmic_expansion).mul
    (isBigO_refl (fun g : ℝ => g⁻¹) 𝓕)
  refine h.congr' ?_ ?_ <;> filter_upwards [eventually_mem_nhdsWithin] with g hg <;>
    change 0 < g at hg <;> field_simp
  ring

/-- The constant after subtracting the divergent logarithm is -1/2.
This is a statement about the two scalar thresholds. -/
theorem gap_limit :
    Tendsto (fun g => g^2 * (P_G g - P_W g) - Λ g) 𝓕 (𝓝 (-1/2)) := by
  have h := (tendsto_log_mul_rpow_nhdsGT_zero (show (0:ℝ) < 1/2 by norm_num)).pow 2
  have ht : Tendsto (fun g => g * (Λ g)^2) 𝓕 (𝓝 0) := by
    rw [zero_pow (by decide : 2 ≠ 0)] at h
    refine h.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with g hg
    change 0 < g at hg
    rw [Λ, one_div g, Real.log_inv, neg_sq, mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt hg.le,
      mul_comm]
  have he := (gap_expansion.trans_tendsto ht).add (tendsto_const_nhds (x := -1/2))
  rw [zero_add] at he
  refine he.congr' ?_
  exact Eventually.of_forall fun g => by ring

/-- Conditional form for any threshold that agrees with the Gaussian
one for all sufficiently small gains, as in the application of the
separate small-gain capacity result in Appendix C. -/
theorem gap_limit_of_eventually_eq {T : ℝ → ℝ} (hT : T =ᶠ[𝓕] P_G) :
    Tendsto (fun g => g^2 * (T g - P_W g) - Λ g) 𝓕 (𝓝 (-1/2)) := by
  refine gap_limit.congr' ?_
  filter_upwards [hT] with g h
  rw [h]

end
end TIN.Refinement
