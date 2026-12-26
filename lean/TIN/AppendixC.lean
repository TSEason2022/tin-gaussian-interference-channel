import TIN.CostFirst
import TIN.CostSecond
import TIN.CostUniform
import TIN.CostLocal

/-!
# Appendix C. The two-level power threshold

The two analytic estimates in Cost are now discharged. The scalar admissible
set is the one in Cost.powers and the supremum is taken over all its powers.
No operational claim or result from a capacity theorem enters the proof.
-/
namespace TIN.Cost

open Filter Real
open scoped Topology
noncomputable section

theorem uniform_expansion : UniformExpansion :=
  uniform_of_sequences first_sequence second_expansion

theorem localized : Localized := localized_of_uniform uniform_expansion

theorem two_level_expansion :
    Tendsto (fun g => (g ^ 3 * P_two g - center g) / h g)
      (𝓝[>] 0) (𝓝 (-Real.exp (-1 / 4))) :=
  third_order uniform_expansion localized

theorem power_advantage :
    Tendsto (fun g => g^2 * (P_two g - Asymptotic.P_W g)) (𝓝[>] 0) (𝓝 (1/2)) :=
  half_gain uniform_expansion localized

theorem parameters_near_optimum (P s L : ℝ → ℝ)
    (hf : ∀ᶠ g : ℝ in 𝓝[>] 0, Feasible g (P g) (s g) (L g))
    (hgap : Tendsto (fun g => g ^ 3 * (P_two g - P g) / h g) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun g => s g * Real.sqrt (g * Λ g)) (𝓝[>] 0) (𝓝 (Real.exp (1/4))) ∧
    Tendsto (fun g => L g / h g) (𝓝[>] 0) (𝓝 (Real.exp (-3/4))) :=
  optimizer_limits uniform_expansion localized P s L hf hgap

end
end TIN.Cost
