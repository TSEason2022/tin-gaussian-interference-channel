import TIN.Cost

/-!
# An exact remainder for the scalar comparison in Appendix C

Interchanging signal and noise in the function M gives precisely the
remainder after the two leading terms. Its sign and its size follow
from the same bounds used for the inverse search.
-/

namespace TIN.CostM

open Filter Real TwoLevels
open scoped Topology
noncomputable section

def er (m t : ℝ) : ℝ := M t m

theorem expand {m t : ℝ} (hm : 0 < m) (ht : 0 < t) :
    M m t = m * (log m - log t - 1) + t * (log m - log t + 1) + er m t := by
  have hsum := add_pos hm ht
  have hlog : log (1 + m / t) = log m - log t + log (1 + t / m) := by
    rw [show 1 + m / t = (m + t) / t by field_simp; ring,
        show 1 + t / m = (m + t) / m by field_simp,
        Real.log_div hsum.ne' ht.ne', Real.log_div hsum.ne' hm.ne']
    ring
  unfold er M
  rw [hlog]
  ring

theorem er_pos {m t : ℝ} (hm : 0 < m) (ht : 0 < t) : 0 < er m t :=
  M_pos ht hm

theorem er_le {m t : ℝ} (hm : 0 < m) (ht : 0 < t) : |er m t| ≤ t ^ 2 / m := by
  rw [abs_of_pos (er_pos hm ht)]
  exact M_upper ht hm

end

end TIN.CostM

namespace TIN.Cost

open Filter Real TwoLevels
open scoped Topology

/-- Along the rescaled sequences in Appendix C the remainder is negligible
even after division by r(g). The limiting variance a may be zero. -/
theorem M_limit {g c t : ℕ → ℝ} {a : ℝ}
    (hg : Tendsto g atTop (𝓝[>] 0))
    (hg' : Tendsto (fun i => g i / r (g i)) atTop (𝓝 0))
    (hc : Tendsto c atTop (𝓝 C)) (ht : Tendsto t atTop (𝓝 a))
    (htp : ∀ᶠ i in atTop, 0 < t i) :
    let m := fun i => c i / g i
    Tendsto (fun i => (M (m i) (t i) -
      (m i * (Real.log (m i) - Real.log (t i) - 1) +
       t i * (Real.log (m i) - Real.log (t i) + 1))) / r (g i)) atTop (𝓝 0) := by
  let m := fun i => c i / g i
  have hmp : ∀ᶠ i in atTop, 0 < m i := by
    filter_upwards [hc.eventually_const_lt C_pos, hg.eventually eventually_mem_nhdsWithin]
      with i hc' hi
    exact div_pos hc' hi
  have upper := ((ht.pow 2).div hc C_pos.ne').mul hg'
  rw [mul_zero] at upper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper ?_ ?_
  · filter_upwards [hmp, htp] with i hi ti
    rw [CostM.expand hi ti, add_sub_cancel_left]
    exact div_nonneg (CostM.er_pos hi ti).le (Real.sqrt_nonneg _)
  · filter_upwards [hmp, htp] with i hi ti
    rw [CostM.expand hi ti, add_sub_cancel_left]
    refine le_trans (div_le_div_of_nonneg_right
      (le_trans (le_abs_self _) (CostM.er_le hi ti)) (Real.sqrt_nonneg _)) ?_
    apply le_of_eq
    simp only [m, Pi.div_apply, div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring

end TIN.Cost
