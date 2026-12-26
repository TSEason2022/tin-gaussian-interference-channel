import TIN.BridgeSupport
import TIN.Users
import Six.HighTheorem

/-!
# Identification of the first Gaussian transition in the paper

The only import of the all-power theorem is in this module. The theorem
is applied at the squared gain q. The coordinates p and s are those of
Six.LowContact, so the per-user powers are p/q and s/(2q²).
The external result is pinned by lake-manifest.json. References to [10]
are to R. Wydaeghe, Sum capacity at every power for symmetric Gaussian
interference channels with sufficiently weak interference, Theorem 1.
-/

namespace TIN.Wydaeghe

noncomputable section

open Filter Topology Asymptotics
open TIN.FirstTransition TIN.Symmetric TIN.Operational
open Threshold (P_G)
open Asymptotic (P_W)

/-- Gains are ordered by transmitter in the paper and by receiver in Letters.
We need the open first interval only, with no endpoint convention. -/
theorem upper {q : ℝ} (hq : 0 < q) (a b : Bool) (D : Six.Plan q)
    (h : Six.PaperFormulas D (gain b q) (gain a q)) :
    PeakBranch a b q (D.p / q) := by
  intro x hx hxp R hR
  have hb : 0 < 1 + q * x := by positivity
  have hm : q^2 * x ∈ Set.Icc 0 D.mL := by
    refine ⟨by positivity, ?_⟩
    have ht := (lt_div_iff₀ hq).mp hxp
    unfold Six.Plan.mL
    calc
      q^2 * x = q * (x * q) := by ring
      _ ≤ q * D.p := mul_le_mul_of_nonneg_left ht.le hq.le
  have he := (h x hx.le).1 hm
  have hp : 0 < Letters.Operational.sumCapacity (gain b q) (gain a q) x x := by
    rw [he]
    exact Real.log_pos (lt_add_of_pos_right _ (div_pos hx hb))
  have hr := Users.le_sumCapacity_of_ne_zero hR hp.ne'
  rw [he] at hr
  have heq : tin q x = Real.log (1 + x / (1 + q*x)) := by
    unfold tin Gaussian.S Gaussian.B
    rw [add_div, div_self hb.ne', add_comm]
  exact hr.trans_eq heq.symm

/-- Derive the paper's cited branch, including both contacts and an
operational converse in the code model used by the present package. -/
theorem cited_first_branch : CitedFirstBranch := by
  obtain ⟨T, δ, hδ, hall⟩ := Six.sum_capacity_at_every_power
  filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds hδ)] with q hq hlt
  change 0 < q at hq
  obtain ⟨D, _, _, _, hc⟩ := hall q hq hlt
  intro a b
  have hl := D.low
  refine ⟨D.p / q, D.s₀ / (2 * q^2), div_pos hl.private_pos hq,
    div_pos hl.single_pos (by positivity), ?_, ?_⟩
  · exact BridgeSupport.commonSupport hq hl.slope_pos hl.private_pos hl.single_pos
      hl.stationary hl.single hl.price
  · exact upper hq a b D (hc _ _ (gain_sq b (le_of_lt hq)) (gain_sq a (le_of_lt hq))).1

theorem eventual :
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ a b : Bool, P_star (sumCapacity a b) g = P_G g :=
  FirstTransition.eventual cited_first_branch

theorem first_branch :
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ a b : Bool,
      optimalPowers (sumCapacity a b) g = Set.Ioc 0 (P_G g) ∧
      ∀ P, P_G g < P → tin (g^2) P < capacity (sumCapacity a b) g P :=
  FirstTransition.first_branch cited_first_branch

theorem threshold_expansion (a b : Bool) :
    (fun g => g^3 * P_star (sumCapacity a b) g - (Refinement.C - 5*g/2))
      =O[𝓝[>] (0 : ℝ)] (fun g => g^2) :=
  FirstTransition.threshold_expansion cited_first_branch a b

theorem gap_expansion (a b : Bool) :
    (fun g => g^2 * (P_star (sumCapacity a b) g - P_W g) - (Refinement.Λ g - 1/2))
      =O[𝓝[>] (0 : ℝ)] (fun g => g * (Refinement.Λ g)^2) :=
  FirstTransition.gap_expansion cited_first_branch a b

theorem gap_limit (a b : Bool) :
    Tendsto (fun g => g^2 * (P_star (sumCapacity a b) g - P_W g) - Real.log (1/g))
      (𝓝[>] 0) (𝓝 (-1/2)) :=
  FirstTransition.gap_limit cited_first_branch a b

end
end TIN.Wydaeghe
