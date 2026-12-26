import TIN.CostScale

/-!
# Appendix C. Cancellation at the center of the two-level expansion

With c = g³P the first two terms of the expansion, after multiplication
by c/(2h), cancel d up to an error of order gΛ²/r. Two elementary bounds
for log(c/C) control the remainder on both sides of the center.
-/

namespace TIN.Cost

open Filter Real
open scoped Topology

private theorem deviation {g P K : ℝ}
    (hg : 0 < g) (hr : 0 < r g) (hr' : r g ≤ 1) (hl : 1 ≤ Λ g)
    (hb : |d g P| ≤ K) :
    |g ^ 3 * P - C| ≤ (|K| + 3) * (g * Λ g) := by
  have hh : 0 < h g := mul_pos hg hr
  have ht := hb.trans (le_abs_self K)
  rw [d, abs_div, abs_of_pos hh, div_le_iff₀ hh, center, h] at ht
  have hgr := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hr'.trans hl) hg.le) (abs_nonneg K)
  have hgl := mul_le_mul_of_nonneg_left hl hg.le
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp ht).1, hgr, hgl, hg],
    by linarith only [(abs_le.mp ht).2, hgr, hgl, hg]⟩

private theorem centered_bound {g c t A : ℝ}
    (hg : 0 < g) (hgt : g ≤ t) (hA : 0 ≤ A)
    (hc : C / 2 ≤ c) (hd : |c - C| ≤ A * t) :
    |c - C - (c + g) * (Real.log c - Real.log C)| ≤
      (A^2 + 2 * A) / C * t^2 := by
  have hC := C_pos
  have hc' : 0 < c := (half_pos hC).trans_le hc
  have hlo := Real.one_sub_inv_le_log_of_pos (div_pos hc' hC)
  have hhi := Real.log_le_sub_one_of_pos (div_pos hc' hC)
  rw [Real.log_div hc'.ne' hC.ne', inv_div] at hlo
  rw [Real.log_div hc'.ne' hC.ne'] at hhi
  have hlo' := mul_le_mul_of_nonneg_left hlo hc'.le
  have hhi' := mul_le_mul_of_nonneg_left hhi hC.le
  rw [mul_sub, mul_one, mul_div_cancel₀ _ hc'.ne'] at hlo'
  rw [mul_sub C (c / C) 1, mul_one, mul_div_cancel₀ _ hC.ne'] at hhi'
  have hl := mul_le_mul_of_nonneg_left hlo' (add_pos hc' hg).le
  have hu := mul_le_mul_of_nonneg_left hhi' (add_pos hc' hg).le
  have ht := hg.trans_le hgt
  have hd₂ := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at hd₂
  have hbound := mul_le_mul hgt hd (abs_nonneg _) ht.le
  rw [← abs_of_pos hg, ← abs_mul] at hbound
  have hn := mul_nonneg hA (sq_nonneg t)
  rw [abs_le, div_mul_eq_mul_div, ← neg_div]
  constructor
  · apply (div_le_iff₀ hC).mpr
    linarith only [hu, hd₂, (abs_le.mp hbound).2, hn]
  · apply (le_div_iff₀ hC).mpr
    have he : c - C - (c + g) * (Real.log c - Real.log C) ≤ A * t^2 / c := by
      apply (le_div_iff₀ hc').mpr
      linarith only [hl, (abs_le.mp hbound).1]
    have hm := mul_le_mul_of_nonneg_left hc hn
    have hk : A * t^2 / c ≤ 2 * A * t^2 / C :=
      (div_le_div_iff₀ hc' hC).mpr (by linarith only [hm])
    linarith only [(le_div_iff₀ hC).mp (he.trans hk), mul_nonneg (sq_nonneg A) (sq_nonneg t)]

variable {g P : ℕ → ℝ} {K : ℝ}

private theorem eventually_deviation (hg : Tendsto g atTop (𝓝[>] 0))
    (hb : ∀ᶠ i in atTop, |d (g i) (P i)| ≤ K) :
    ∀ᶠ i in atTop, 0 < g i ∧ 0 < r (g i) ∧ 1 ≤ Λ (g i) ∧
      |g i ^ 3 * P i - C| ≤ (|K| + 3) * (g i * Λ (g i)) := by
  obtain ⟨hr, _, _, _, hp⟩ := scale_limits hg
  filter_upwards [hb, hp, hr.eventually_lt_const zero_lt_one,
    hg.eventually (scale_log_top.eventually (eventually_ge_atTop 1))]
    with i hi ⟨hg',hr',_⟩ hu hl
  exact ⟨hg',hr',hl,deviation hg' hr' hu.le hl hi⟩

/-- A bounded displacement in units of h keeps the scaled power near C. -/
theorem c_limit (hg : Tendsto g atTop (𝓝[>] 0))
    (hb : ∀ᶠ i in atTop, |d (g i) (P i)| ≤ K) :
    Tendsto (fun i => g i ^ 3 * P i) atTop (𝓝 C) := by
  have ht : Tendsto (fun i => (|K| + 3) * (g i * Λ (g i))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, pow_one, mul_zero] using
      ((scale_log_power 1).comp hg).const_mul (|K| + 3)
  have h₁ := (tendsto_const_nhds (x := C)).sub ht
  have h₂ := (tendsto_const_nhds (x := C)).add ht
  rw [sub_zero] at h₁
  rw [add_zero] at h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂ ?_ ?_
  · filter_upwards [eventually_deviation hg hb] with i hi
    linarith only [(abs_le.mp hi.2.2.2).1]
  · filter_upwards [eventually_deviation hg hb] with i hi
    linarith only [(abs_le.mp hi.2.2.2).2]

/-- The linear term in c − C cancels the recentering in d.
The bound is uniform for bounded d, with no limit assumption on d itself. -/
theorem base_limit (hg : Tendsto g atTop (𝓝[>] 0))
    (hb : ∀ᶠ i in atTop, |d (g i) (P i)| ≤ K) :
    let c := fun i => g i ^ 3 * P i
    Tendsto (fun i => (c i * (1 - 2 * Real.log (c i)) -
      2 * g i * (Real.log (c i / g i) + 1)) / (2 * h (g i)) + d (g i) (P i))
      atTop (𝓝 0) := by
  intro c
  let A := |K| + 3
  let M := (A^2 + 2 * A) / C
  have hC := C_pos
  have he := (scale_limits hg).2.1.const_mul M
  rw [mul_zero] at he
  have hE : ∀ᶠ i in atTop,
      |(c i * (1 - 2 * Real.log (c i)) - 2 * g i * (Real.log (c i / g i) + 1)) /
          (2 * h (g i)) + d (g i) (P i)| ≤ M * (g i * Λ (g i)^2 / r (g i)) := by
    filter_upwards [eventually_deviation hg hb, (c_limit hg hb).eventually_const_lt
      (half_lt_self hC)] with i ⟨hgi,hri,hli,hdi⟩ hci
    have hc : C / 2 ≤ c i := hci.le
    have hc' := (half_pos hC).trans_le hc
    have hh : 0 < h (g i) := mul_pos hgi hri
    have hgt : g i ≤ g i * Λ (g i) := le_mul_of_one_le_right hgi.le hli
    have hbound := centered_bound (A := A) hgi hgt (by unfold A; positivity) hc hdi
    have hid :
        (c i * (1 - 2 * Real.log (c i)) - 2 * g i * (Real.log (c i / g i) + 1)) /
            (2 * h (g i)) + d (g i) (P i) =
        (c i - C - (c i + g i) * (Real.log (c i) - Real.log C)) / h (g i) := by
      rw [Real.log_div hc'.ne' hgi.ne', d, center, Λ, one_div, Real.log_inv,
        show Real.log C = 1/2 by rw [C, Real.log_exp]]
      unfold c
      ring
    rw [hid, abs_div, abs_of_pos hh, div_le_iff₀ hh]
    refine hbound.trans_eq ?_
    unfold M h
    field_simp
  have hn := he.neg
  rw [neg_zero] at hn
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hn he
    (hE.mono fun _ hi => (abs_le.mp hi).1)
    (hE.mono fun _ hi => (abs_le.mp hi).2)

end TIN.Cost
