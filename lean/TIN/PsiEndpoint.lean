import TIN.Crossover

/-!
# Endpoints of the fixed-interference logarithmic test

For positive interference power m, the function Ψ(m,t) decreases from
positive infinity to a strictly negative value as t increases to one.
-/

namespace TIN.PsiEndpoint

open Filter Set TwoLevels Transition
open scoped Topology

variable {m : ℝ}

/-- For any target b, taking t below m exp(-(b + m + 2 M(1))/m)
already forces the logarithmic margin above b. -/
theorem at_zero (hm : 0 < m) : Tendsto (Psi m) (𝓝[>] 0) atTop := by
  refine tendsto_atTop.2 fun b => ?_
  let z := (b + m + 2 * M m 1) / m
  have hu := div_pos hm (Real.exp_pos z)
  filter_upwards [Ioo_mem_nhdsGT hu] with t ht
  obtain ⟨ht, htu⟩ := ht
  have h : Real.exp z < m / t := by
    rw [lt_div_iff₀ ht, mul_comm]
    exact (lt_div_iff₀ (Real.exp_pos z)).mp htu
  have hz := (Real.lt_log_iff_exp_lt (show 0 < 1 + m / t by positivity)).mpr
    (h.trans (lt_add_of_pos_left _ zero_lt_one))
  have hn := Real.log_nonneg (le_add_of_nonneg_right (div_pos hm ht).le)
  have he : m * z = b + m + 2 * M m 1 := mul_div_cancel₀ _ hm.ne'
  rw [Psi, M]
  linarith only [he, mul_lt_mul_of_pos_left hz hm, mul_nonneg ht.le hn]

/-- At the other endpoint Ψ(m,1) = -M_m(1). -/
theorem at_one (hm : 0 < m) :
    Psi m 1 = m - (1 + m) * Real.log (1 + m) ∧ Psi m 1 < 0 := by
  constructor
  · rw [Psi, M, div_one]
    ring
  · rw [Psi]
    linarith only [M_pos hm zero_lt_one]

/-- The fixed-m logarithmic test, including both limits and its unique zero. -/
theorem characterization (hm : 0 < m) :
    StrictAntiOn (Psi m) (Ioi 0) ∧
    Tendsto (Psi m) (𝓝[>] 0) atTop ∧
    Tendsto (Psi m) (𝓝[<] 1) (𝓝 (m - (1 + m) * Real.log (1 + m))) ∧
    Psi m 1 = m - (1 + m) * Real.log (1 + m) ∧ Psi m 1 < 0 ∧
    ∃! t ∈ Ioo (0:ℝ) 1, Psi m t = 0 := by
  obtain ⟨he, hn⟩ := at_one hm
  refine ⟨fun _ ht _ _ h => Crossover.psi_anti hm ht h, at_zero hm, ?_, he, hn, ?_⟩
  · have hc : ContinuousAt (M m) 1 :=
      (M_continuousOn hm).continuousAt (isOpen_Ioi.mem_nhds (mem_Ioi.mpr zero_lt_one))
    have h : ContinuousAt (Psi m) 1 := hc.sub continuousAt_const
    rw [← he]
    exact h.continuousWithinAt
  · obtain ⟨ht, ht', hz⟩ := Crossover.tLog_spec hm
    exact ⟨Crossover.tLog m, ⟨⟨ht, ht'⟩, hz⟩, fun _ h => Crossover.root_eq hm h.1.1 h.2⟩

end TIN.PsiEndpoint
