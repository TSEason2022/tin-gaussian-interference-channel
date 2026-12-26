import TIN.Weights
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A common disturbance power for two positive reduced parameters

For the second construction in Section III, take B₁ = B₂ = B and both
normalized weights equal to one. The two scalar slacks tend to positive
limits when u₁² and u₂² are strictly below exp 1. This file proves the
existence of such a B for the precise inequalities in TIN.Weights.
-/

namespace TIN.Balanced

noncomputable section

open Filter TIN.Weights
open scoped Topology

/-- Direct signal fraction from the reduced parameter u at common power B. -/
def p (u B : ℝ) : ℝ := (B - 1) / (B - 1 + u ^ 2 / B)

/-- Ratio of the disturbance fraction to the direct signal fraction. -/
def z (u B : ℝ) : ℝ := (B - 1 + u ^ 2 / B) / B

/-- At a signal fraction x tending to one with Bᵏ(1-x) tending to A > 0,
subtract k log B explicitly before taking the limit. -/
theorem tendsto_phi_sub_log {x : ℝ → ℝ} {A : ℝ} {k : ℕ} (hA : 0 < A)
    (hx : Tendsto x atTop (𝓝 1))
    (hscaled : Tendsto (fun B : ℝ => B ^ k * (1 - x B)) atTop (𝓝 A)) :
    Tendsto (fun B : ℝ => phi (x B) - (k : ℝ) * Real.log B) atTop
      (𝓝 (-Real.log A - 1)) := by
  have hgap : ∀ᶠ B : ℝ in atTop, 0 < 1 - x B := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hscaled.eventually_const_lt hA]
      with B hB hpos
    exact (mul_pos_iff_of_pos_left (pow_pos hB k)).mp hpos
  have hgap0 : Tendsto (fun B : ℝ => 1 - x B) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hx, hgap⟩
  have hsmall : Tendsto (fun t : ℝ => Real.log t * t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_one] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  have herror := (hsmall.comp hgap0).div hx one_ne_zero
  have hlim := (((hscaled.log hA.ne').neg).sub
    (tendsto_const_nhds (x := (1 : ℝ)))).sub herror
  simp only [zero_div, sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hx.eventually_const_lt zero_lt_one, hgap]
    with B hB hpos hgap'
  simp only [Pi.div_apply, Function.comp_apply, phi, hpos.ne', ↓reduceIte,
    Real.log_mul (pow_pos hB k).ne' hgap'.ne', Real.log_pow]
  field_simp
  ring


/-- The disturbance ratio approaches one. -/
theorem tendsto_z (u : ℝ) : Tendsto (z u) atTop (𝓝 1) := by
  have hinv : Tendsto (fun B : ℝ => 1 / B) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hu : Tendsto (fun B : ℝ => u / B) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).add (hu.pow 2)
  simp only [sub_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB
  rw [z]
  field_simp

/-- The direct signal fraction approaches one. -/
theorem tendsto_p (u : ℝ) : Tendsto (p u) atTop (𝓝 1) := by
  have hinv : Tendsto (fun B : ℝ => 1 / B) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).div (tendsto_z u) one_ne_zero
  simp only [sub_zero, div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with B hB
  have hB' : 0 < B := zero_lt_one.trans hB
  have hd : 0 < B - 1 + u ^ 2 / B := add_pos_of_pos_of_nonneg (sub_pos.mpr hB) (by positivity)
  simp only [Pi.div_apply, p, z]
  field_simp

/-- The leading term of 1 − pᵢ is uᵢ² / B². -/
theorem tendsto_gap_p (u : ℝ) :
    Tendsto (fun B : ℝ => B ^ 2 * (1 - p u B)) atTop (𝓝 (u ^ 2)) := by
  have h := (tendsto_const_nhds (x := u ^ 2)).div (tendsto_z u) one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with B hB
  have hB' : 0 < B := zero_lt_one.trans hB
  have hd : 0 < B - 1 + u ^ 2 / B := add_pos_of_pos_of_nonneg (sub_pos.mpr hB) (by positivity)
  simp only [Pi.div_apply, p, z]
  field_simp
  ring


/-- The leading term of 1 − zⱼ is 1 / B. -/
theorem tendsto_gap_z (v : ℝ) :
    Tendsto (fun B : ℝ => B * (1 - z v B)) atTop (𝓝 1) := by
  have hv : Tendsto (fun B : ℝ => v ^ 2 / B) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hv
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB
  rw [z]
  field_simp
  ring

/-- For either value of j, the leading term of 1 − zⱼ pᵢ is 1 / B. -/
theorem tendsto_gap_zp (u v : ℝ) :
    Tendsto (fun B : ℝ => B * (1 - z v B * p u B)) atTop (𝓝 1) := by
  have hsmall : Tendsto (fun B : ℝ => B ^ 2 * (1 - p u B) / B) atTop (𝓝 0) :=
    (tendsto_gap_p u).div_atTop tendsto_id
  have h := (tendsto_gap_z v).add ((tendsto_z v).mul hsmall)
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB
  field_simp
  ring

/-- Each disturbance term is log B − 1 + o(1). -/
theorem tendsto_phi_zp (u v : ℝ) :
    Tendsto (fun B : ℝ => phi (z v B * p u B) - Real.log B) atTop (𝓝 (-1)) := by
  have hx : Tendsto (fun B : ℝ => z v B * p u B) atTop (𝓝 1) := by
    simpa using (tendsto_z v).mul (tendsto_p u)
  have h := tendsto_phi_sub_log (k := 1) zero_lt_one hx
    (by simpa only [pow_one] using tendsto_gap_zp u v)
  simpa using h

/-- The limiting slack at receiver i when the reduced parameters are u, v.
The limit depends only on the parameter of transmitter i. -/
theorem tendsto_slack {u : ℝ} (hu : 0 < u) (v : ℝ) :
    Tendsto (fun B : ℝ =>
      phi (p u B) - (phi (z v B * p u B) + phi (z u B * p u B)))
        atTop (𝓝 (1 - Real.log (u ^ 2))) := by
  have hp := tendsto_phi_sub_log (pow_pos hu 2) (tendsto_p u) (tendsto_gap_p u)
  have h := hp.sub ((tendsto_phi_zp u v).add (tendsto_phi_zp u u))
  rw [show -Real.log (u ^ 2) - 1 - (-1 + -1) = 1 - Real.log (u ^ 2) by ring] at h
  refine h.congr' (Eventually.of_forall fun B => ?_)
  norm_num
  ring


/-- The direct signal fraction is in the strict unit interval when B > 1.
The ratio z lies in that interval as soon as B also exceeds u². -/
theorem fractions_mem {u B : ℝ} (hu : 0 < u) (hB : 1 < B) (hBu : u ^ 2 < B) :
    p u B ∈ Set.Ioo (0 : ℝ) 1 ∧ z u B ∈ Set.Ioo (0 : ℝ) 1 := by
  have hB' := zero_lt_one.trans hB
  have hbase := sub_pos.mpr hB
  have ht := div_pos (pow_pos hu 2) hB'
  have hd := add_pos hbase ht
  refine ⟨⟨div_pos hbase hd, (div_lt_one hd).mpr (lt_add_of_pos_right _ ht)⟩,
    ⟨div_pos hd hB', (div_lt_one hB').mpr ?_⟩⟩
  linarith only [(div_lt_one hB').mpr hBu]

/-- The hypothesis u² < exp 1 makes the limiting slack strictly positive. -/
theorem eventually_strict {u : ℝ} (hu : 0 < u) (hu' : u ^ 2 < Real.exp 1) (v : ℝ) :
    ∀ᶠ B : ℝ in atTop, phi (z v B * p u B) + phi (z u B * p u B) < phi (p u B) := by
  have hlog := Real.log_lt_log (pow_pos hu 2) hu'
  rw [Real.log_exp] at hlog
  exact ((tendsto_slack hu v).eventually_const_lt (sub_pos.mpr hlog)).mono
    fun _ h => sub_pos.mp h

/-- Both comparisons hold simultaneously at every sufficiently large B. -/
theorem eventually_normalized {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hu' : u ^ 2 < Real.exp 1) (hv' : v ^ 2 < Real.exp 1) :
    ∀ᶠ B : ℝ in atTop, normalized (p u B) (p v B) (z u B) (z v B) 1 1 := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_gt_atTop (u ^ 2),
    eventually_gt_atTop (v ^ 2), eventually_strict hu hu' v, eventually_strict hv hv' u]
    with B hB hBu hBv h1 h2
  have hzu := (fractions_mem hu hB hBu).2.2
  have hzv := (fractions_mem hv hB hBv).2.2
  exact ⟨hzu, le_rfl, hzv, le_rfl, by simpa using h1.le, by simpa using h2.le⟩

/-- The equal-B construction when both squared reduced parameters are below exp 1. -/
theorem exists_normalized {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hu' : u ^ 2 < Real.exp 1) (hv' : v ^ 2 < Real.exp 1) :
    ∃ B : ℝ, 1 < B ∧ normalized (p u B) (p v B) (z u B) (z v B) 1 1 :=
  ((eventually_gt_atTop 1).and (eventually_normalized hu hv hu' hv')).exists

end

end TIN.Balanced
