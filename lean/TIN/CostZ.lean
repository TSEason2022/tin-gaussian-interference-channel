import TIN.Cost

/-!
# Logarithmic correction to the first comparison

The scaled ratio Z in Appendix C has an exact cancellation of its
first-order gain term. We bound the logarithm between its two tangent
estimates, allowing the scaled coefficient L/h to vary on a bounded set.
-/

namespace TIN.Cost

open Filter Real TwoLevels Asymptotics
open scoped Topology
noncomputable section

def Z (g c L : ℝ) := (c/g)*(g^2 + first (ratio (c/g) (g^2)) L)

private theorem gain_identity {g c L : ℝ} (hg : 0 < g) (hr : 0 < r g) (hc : 0 < c) :
    (Z g c L - 1 + L) / h g =
      c * g * (L / h g) + (1-L) * (g/r g) * (((c*g-1)*(c+g)-c)/(c+g^2*(c+g))) := by
  rw [Z, first, ratio, h]
  field_simp
  ring

private theorem vanishing_product {x y : ℕ → ℝ} (hx : Tendsto x atTop (𝓝 0))
    (hy : y =O[atTop] (fun _ => (1:ℝ))) :
    Tendsto (fun i => x i * y i) atTop (𝓝 0) := by
  have ho : (fun i => x i * y i) =O[atTop] x := by
    simpa only [mul_one] using (isBigO_refl x atTop).mul hy
  exact ho.trans_tendsto hx

private theorem log_limit {z L t : ℕ → ℝ} (hz : Tendsto z atTop (𝓝 1))
    (ht : ∀ᶠ i in atTop, 0 < t i)
    (he : Tendsto (fun i => (z i - 1 + L i) / t i) atTop (𝓝 0))
    (ho : (fun i => (z i - 1) / t i) =O[atTop] (fun _ => (1:ℝ))) :
    Tendsto (fun i => (Real.log (z i) + L i) / t i) atTop (𝓝 0) := by
  have hx : Tendsto (fun i => (z i)⁻¹ - 1) atTop (𝓝 0) := by
    simpa using (hz.inv₀ one_ne_zero).sub_const 1
  have hl := he.add (vanishing_product hx ho)
  rw [add_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl he ?_ ?_
  · filter_upwards [hz.eventually_const_lt zero_lt_one, ht] with i hi hti
    have hl' := div_le_div_of_nonneg_right (add_le_add_left
      (Real.one_sub_inv_le_log_of_pos hi) (L i)) hti.le
    apply le_trans (le_of_eq ?_) hl'
    field_simp
    ring
  · filter_upwards [hz.eventually_const_lt zero_lt_one, ht] with i hi hti
    exact div_le_div_of_nonneg_right
      (add_le_add_left (Real.log_le_sub_one_of_pos hi) (L i)) hti.le

/-- The first-order correction, uniform for bounded L/h. -/
theorem Z_limit {g c L : ℕ → ℝ} (hg : Tendsto g atTop (𝓝[>] 0))
    (hr : Tendsto (fun i => r (g i)) atTop (𝓝 0))
    (hgr : Tendsto (fun i => g i / r (g i)) atTop (𝓝 0))
    (hp : ∀ᶠ i in atTop, 0 < r (g i)) (hc : Tendsto c atTop (𝓝 C))
    (hL : (fun i => L i / h (g i)) =O[atTop] (fun _ => (1:ℝ))) :
    let z := fun i => Z (g i) (c i) (L i)
    Tendsto z atTop (𝓝 1) ∧
    ((fun i => (z i - 1) / h (g i)) =O[atTop] fun _ => (1:ℝ)) ∧
    Tendsto (fun i => (Real.log (z i) + L i) / h (g i)) atTop (𝓝 0) := by
  let z := fun i => Z (g i) (c i) (L i)
  have hg0 : Tendsto g atTop (𝓝 0) := tendsto_nhdsWithin_iff.mp hg |>.1
  have hgpos : ∀ᶠ i in atTop, 0 < g i := tendsto_nhdsWithin_iff.mp hg |>.2
  have hh : Tendsto (fun i => h (g i)) atTop (𝓝 0) := by simpa [h] using hg0.mul hr
  have hhpos : ∀ᶠ i in atTop, 0 < h (g i) := by
    filter_upwards [hgpos,hp] with i hi hi'
    exact mul_pos hi hi'
  have hL0 : Tendsto L atTop (𝓝 0) := by
    refine (vanishing_product hh hL).congr' ?_
    filter_upwards [hhpos] with i hi
    exact mul_div_cancel₀ _ hi.ne'
  have hcg : Tendsto (fun i => c i * g i) atTop (𝓝 0) := by simpa using hc.mul hg0
  have h₁ := vanishing_product hcg hL
  have h₂ := ((tendsto_const_nhds (x := (1:ℝ))).sub hL0).mul hgr
  have h₃ := (((hcg.sub_const 1).mul (hc.add hg0)).sub hc).div
    (hc.add ((hg0.pow 2).mul (hc.add hg0))) (by simpa using C_pos.ne')
  have he : Tendsto (fun i => (z i - 1 + L i) / h (g i)) atTop (𝓝 0) := by
    have ht := h₁.add (h₂.mul h₃)
    simp only [mul_zero, zero_mul, add_zero] at ht
    refine ht.congr' ?_
    filter_upwards [hgpos, hp, hc.eventually_const_lt C_pos] with i hi hi' hi''
    exact (gain_identity hi hi' hi'').symm
  have ho : (fun i => (z i - 1) / h (g i)) =O[atTop] fun _ => (1:ℝ) := by
    refine ((he.isBigO_one ℝ).sub hL).congr' ?_ (by rfl)
    exact Eventually.of_forall fun i => by simp only [add_div, add_sub_cancel_right]
  have hz : Tendsto z atTop (𝓝 1) := by
    have ht := (vanishing_product hh ho).add_const 1
    rw [zero_add] at ht
    refine ht.congr' ?_
    filter_upwards [hhpos] with i hi
    rw [mul_div_cancel₀ _ hi.ne', sub_add_cancel]
  exact ⟨hz, ho, log_limit hz hhpos he ho⟩

end
end TIN.Cost
