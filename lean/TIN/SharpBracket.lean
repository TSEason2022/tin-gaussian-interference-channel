import TIN.Crossover

/-!
# Rational enclosures of the two-level transition

Logarithms are evaluated by a convergent series with an explicit remainder.
Range reduction at 2 and 4 leaves only five terms for each probe. The
constant log 2 is enclosed independently using seventeen terms.
-/

namespace TIN.SharpBracket
noncomputable section

open Crossover Transition TwoLevels

variable {c : ℝ}

set_option maxHeartbeats 2000000 in
private theorem log_two :
    0.693147180559945 < Real.log 2 ∧ Real.log 2 < 0.693147180559946 := by
  have h := Real.sum_range_sub_log_div_le
    (show |(1:ℝ)/3| < 1 by norm_num) 17
  norm_num [Finset.sum_range_succ] at h
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  constructor <;> linarith only [h₁,h₂]

private theorem log_near {z k : ℝ} (hk : 0 < k) (hz : k < z) :
    let r := (z-k)/(z+k)
    |1 / 2 * (Real.log z - Real.log k) - (r + r^3/3 + r^5/5 + r^7/7 + r^9/9)| ≤
      r^11/(1-r^2) := by
  let r := (z-k)/(z+k)
  have hz0 := hk.trans hz
  have hr : 0 < r := div_pos (sub_pos.mpr hz) (by positivity)
  have hr' : r < 1 := (div_lt_one (by positivity : 0 < z+k)).mpr (by linarith)
  have he : (1+r)/(1-r) = z/k := by
    rw [div_eq_div_iff (sub_pos.mpr hr').ne' hk.ne']
    unfold r
    field_simp
    ring
  have h := Real.sum_range_sub_log_div_le (show |r| < 1 by rwa [abs_of_pos hr]) 5
  rw [abs_of_pos hr, he, Real.log_div hz0.ne' hk.ne'] at h
  norm_num [Finset.sum_range_succ] at h
  exact h

set_option maxHeartbeats 1600000 in
theorem lower_probe :
    Psi 1.14394143989 0.3741328815957 < 0 ∧ N 1.14394143989 0.3741328815957 < 0 := by
  have h₁ := abs_le.mp (log_near (show (0:ℝ)<2 by norm_num)
    (show (2:ℝ)<1+1.14394143989 by norm_num))
  have h₂ := abs_le.mp (log_near (show (0:ℝ)<4 by norm_num)
    (show (4:ℝ)<1+1.14394143989/0.3741328815957 by norm_num))
  rw [Real.log_four_eq] at h₂
  norm_num [Psi,M,N] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, log_two.1, log_two.2]

set_option maxHeartbeats 1600000 in
theorem upper_probe :
    0 < Psi 1.14394143990 0.3741328815947 ∧ 0 < N 1.14394143990 0.3741328815947 := by
  have h₁ := abs_le.mp (log_near (show (0:ℝ)<2 by norm_num)
    (show (2:ℝ)<1+1.14394143990 by norm_num))
  have h₂ := abs_le.mp (log_near (show (0:ℝ)<4 by norm_num)
    (show (4:ℝ)<1+1.14394143990/0.3741328815947 by norm_num))
  rw [Real.log_four_eq] at h₂
  norm_num [Psi,M,N] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, log_two.1, log_two.2]

theorem m_bracket (hc : 0 < c) (he : criterion c = 0) :
    1.14394143989 < c ∧ c < 1.14394143990 := by
  have hl := negative_probe (by norm_num) (by norm_num) (by norm_num)
    lower_probe.1 lower_probe.2
  have hu := positive_probe (by norm_num) (by norm_num) (by norm_num)
    upper_probe.1 upper_probe.2
  constructor
  · by_contra! h
    rcases h.eq_or_lt with rfl | hlt
    · exact hl.ne he
    · exact hl.not_ge (propagate hc hlt he.ge).le
  · by_contra! h
    rcases h.eq_or_lt with rfl | hlt
    · exact hu.ne' he
    · exact (propagate (by norm_num) hlt hu.le).ne' he

/-- At each of the two probe levels the first partial derivative of Ψ
is negative throughout the bracket. -/
private theorem psi_decrease {t : ℝ} (ht : 1/3 ≤ t) :
    StrictAntiOn (fun m => Psi m t) (Set.Ici 1) := by
  have ht0 : 0 < t := by linarith
  have hd (m : ℝ) (hm : 1 ≤ m) :=
    psi_deriv (zero_le_one.trans hm) (show 0 < (fun _ : ℝ => t) m from ht0)
      (hasDerivAt_const m t)
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
    (fun m hm => (hd m hm).continuousAt.continuousWithinAt)
  rw [interior_Ici]
  intro m hm
  change 1 < m at hm
  have hm0 := zero_lt_one.trans hm
  rw [(hd m hm.le).deriv, mul_zero, add_zero, sub_neg]
  have h₁ : m / t ≤ 3*m := by
    rw [div_le_iff₀ ht0]
    linarith only [mul_le_mul_of_nonneg_left ht hm0.le]
  have h₂ : 1 + m/t < (1+m)^2 := by
    linarith only [h₁, mul_lt_mul_of_pos_left hm hm0]
  have hl := Real.log_lt_log (show 0 < 1+m/t by positivity) h₂
  rw [Real.log_pow] at hl
  exact_mod_cast hl

theorem t_bracket (hc : 0 < c) (he : criterion c = 0) :
    0.3741328815947 < tLog c ∧ tLog c < 0.3741328815957 := by
  obtain ⟨hlo, hhi⟩ := m_bracket hc he
  obtain ⟨ht, _, hz⟩ := tLog_spec hc
  have hc1 : c ∈ Set.Ici (1:ℝ) := Set.mem_Ici.mpr (by linarith only [hlo])
  have hh := psi_decrease (t := 0.3741328815957) (by norm_num)
    (Set.mem_Ici.mpr (by norm_num : (1:ℝ) ≤ 1.14394143989)) hc1 hlo
  have hl := psi_decrease (t := 0.3741328815947) (by norm_num) hc1
    (Set.mem_Ici.mpr (by norm_num : (1:ℝ) ≤ 1.14394143990)) hhi
  have hneg : Psi c 0.3741328815957 < 0 := hh.trans lower_probe.1
  have hpos : 0 < Psi c 0.3741328815947 := upper_probe.1.trans hl
  constructor
  · apply ((M_strictAntiOn hc).lt_iff_gt ht
      (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < 0.3741328815947))).mp
    exact (sub_eq_zero.mp hz).trans_lt (sub_pos.mp hpos)
  · apply ((M_strictAntiOn hc).lt_iff_gt
      (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < 0.3741328815957)) ht).mp
    exact (sub_neg.mp hneg).trans_eq (sub_eq_zero.mp hz).symm

/-- The probes at fixed squared gain from the transition appendix follow
from the two original probes by the strict decrease of Ψ in t. -/
theorem gain_probes :
    0 < Psi 1.14394143990 (0.174507043257 * (1 + 1.14394143990)) ∧
      Psi 1.14394143989 (0.174507043260 * (1 + 1.14394143989)) < 0 := by
  constructor
  · apply upper_probe.1.trans
    exact psi_anti (by norm_num) (by norm_num) (by norm_num)
  · apply lt_trans _ lower_probe.1
    exact psi_anti (by norm_num) (by norm_num) (by norm_num)

theorem q_bracket (hc : 0 < c) (he : criterion c = 0) :
    0.174507043257 < tLog c / (1+c) ∧ tLog c / (1+c) < 0.174507043260 := by
  obtain ⟨hlo,hhi⟩ := m_bracket hc he
  obtain ⟨htl,htu⟩ := t_bracket hc he
  rw [lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> linarith only [hlo,hhi,htl,htu]

/-- Decimal intervals for the critical gain and critical power. All
hypotheses are satisfied by the unique positive zero of criterion. -/
theorem bracket (hc : 0 < c) (he : criterion c = 0) :
    (0.4177404 < Real.sqrt (tLog c / (1+c)) ∧ Real.sqrt (tLog c / (1+c)) < 0.4177405) ∧
    (6.55527 < c / (tLog c / (1+c)) ∧ c / (tLog c / (1+c)) < 6.55528) := by
  obtain ⟨hlo,hhi⟩ := m_bracket hc he
  obtain ⟨hql,hqu⟩ := q_bracket hc he
  have hq : 0 < tLog c / (1+c) := lt_trans (by norm_num) hql
  constructor
  · rw [Real.lt_sqrt (by norm_num), Real.sqrt_lt hq.le (by norm_num)]
    constructor <;> linarith only [hql,hqu]
  · rw [lt_div_iff₀ hq, div_lt_iff₀ hq]
    constructor <;> linarith only [hlo,hhi,hql,hqu]

end
end TIN.SharpBracket
