import TIN.MainResults
import TIN.ScoreReceiver
import TIN.KernelCapacity

/-!
# Theorems 1–4 for the real Gaussian interference channel

A Boolean selects the sign of each cross gain. 'true' selects the negative
square root. The capacity is the supremum in Operational.sumCapacity, over
separate finite encoders and measurable decoders on the Gaussian channel.
The proof of Theorem 2 never calls a small-gain capacity result.
-/
namespace TIN.Theorems
open Deficits Encoding PhysicalCode TimeDivision Regions Operational
open Filter Coordinates Weights
open scoped Topology
noncomputable section

variable {c : Channel} {g₁ g₂ u v : ℝ}

theorem coding (hg₁ : g₁^2 = c.q₁) (hg₂ : g₂^2 = c.q₂)
    (hp : 0 < c.P₁) (hq : 0 < c.P₂) : Laws c (experiment c g₁ g₂) :=
  MainResults.laws ScoreReceiver.envelopes hg₁ hg₂ hp hq

/-- Theorem 1 on the axes, including the origin and both unit intercepts. -/
theorem axis (a b : Bool) (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : u = 0 ∨ v = 0) :
    (Every (Model.Optimal (sumCapacity a b)) u v ↔ max u v ≤ 1) ∧
    (SomeChannel (Model.Optimal (sumCapacity a b)) u v ↔ max u v ≤ 1) ∧
    (Every (ByRows (family a b)) u v ↔ max u v ≤ 1) ∧
    (SomeChannel (ByRows (family a b)) u v ↔ max u v ≤ 1) :=
  Operational.axes a b hu hv hz

theorem theorem_one (a b : Bool)
    (hu : 0 < u) (hv : 0 < v) :
    (Every (Model.Optimal (sumCapacity a b)) u v ↔ u ^ 2 + v ^ 2 ≤ 1) ∧
    (SomeChannel (Model.Optimal (sumCapacity a b)) u v ↔
      min u v < 1 ∨ max u v < Real.sqrt (Real.exp 1)) ∧
    (Every (ByRows (family a b)) u v ↔ u ^ 2 + v ^ 2 ≤ 1) ∧
    (SomeChannel (ByRows (family a b)) u v ↔
      min u v < 1 ∨ max u v < Real.sqrt (Real.exp 1)) :=
  MainResults.theorem_one ScoreReceiver.envelopes a b hu hv

theorem theorem_two (a b : Bool) :
    (∀ g P : ℝ, 0 ≤ g → 0 < P → Logarithmic.logarithmic P g →
      Symmetric.capacity (sumCapacity a b) g P = Real.log (1 + P / Logarithmic.B P (g ^ 2))) ∧
    (∀ g : ℝ, 0 < g → g < 1 / Real.sqrt 2 →
      IsGreatest {P : ℝ | 0 < P ∧ Logarithmic.logarithmic P g} (Asymptotic.P_W g)) ∧
    Tendsto (fun g : ℝ => g ^ 3 * Asymptotic.P_W g) (𝓝[>] 0) (𝓝 (Real.sqrt (Real.exp 1))) ∧
    Tendsto (fun g : ℝ => g ^ 3 * Symmetric.P_star (sumCapacity a b) g)
      (𝓝[>] 0) (𝓝 (Real.sqrt (Real.exp 1))) :=
  MainResults.theorem_two ScoreReceiver.envelopes a b

theorem theorem_three
    (hg₁ : g₁^2 = c.q₁) (hg₂ : g₂^2 = c.q₂)
    (hp : 0 < c.P₁) (hq : 0 < c.P₂) (h₁ : 0 < c.q₁) (h₂ : 0 < c.q₂)
    (ho : signalFraction c.P₂ c.q₁ c.P₁ ≤ signalFraction c.P₁ c.q₂ c.P₂) :
    let pass := closedTest (signalFraction c.P₁ c.q₂ c.P₂) (signalFraction c.P₂ c.q₁ c.P₁)
      (gainRatio c.q₁ c.q₂ c.P₁ c.P₂) (gainRatio c.q₂ c.q₁ c.P₂ c.P₁)
    (Weighted.W c (Full c g₁ g₂) ↔ pass) ∧
    (Weighted.W c (DiagonalSufficiency.Diagonal c g₁ g₂) ↔ pass) ∧
    (pass → sSup (ratesFor c g₁ g₂) = c.rate) :=
  MainResults.theorem_three ScoreReceiver.envelopes hg₁ hg₂ hp hq h₁ h₂ ho

/-- Theorem 4 for arbitrary finite lists of valid signed-measure comparisons. -/
theorem theorem_four {t : ℝ} {L : Fin 2 → Type*} [∀ i, Fintype (L i)]
    {K : (i : Fin 2) → L i → Fin 2 → MeasureTails.Kernel t}
    {w : (i : Fin 2) → L i → ℝ}
    (hg₁ : g₁^2 = c.q₁) (hg₂ : g₂^2 = c.q₂)
    (hp : 0 < c.P₁) (hq : 0 < c.P₂)
    (rows : KernelCapacity.Rows c g₁ g₂ K)
    (hw : CapacityTail.Feasible K w) :
    sSup (ratesFor c g₁ g₂) = c.rate :=
  KernelCapacity.capacity_eq hg₁ hg₂ hp hq hw rows

/-- The finite tests in Theorem 4 include the right trace at zero. -/
theorem theorem_four_lp {t : ℝ} {L : Fin 2 → Type*} [∀ i, Fintype (L i)]
    (P : KernelLP.Family t L) (w : (i : Fin 2) → L i → ℝ)
    (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    CapacityTail.Feasible (KernelLP.kernels P) w ↔
      (∀ i l, 0 ≤ w i l) ∧ (∀ i, ∑ l, w i l = 1) ∧ KernelLP.Checks P w ht.2 :=
  KernelLP.feasible_iff P w ht

/-- Both bounds hold for the same signs and the operational threshold. -/
theorem symmetric_bounds (a b : Bool) {g : ℝ} (hg : 0 < g) (hg' : g < 1 / Real.sqrt 2) :
    Asymptotic.P_W g ≤ Symmetric.P_star (sumCapacity a b) g ∧
    Symmetric.P_star (sumCapacity a b) g ≤ Threshold.P_G g ∧
    Asymptotic.P_W g < Threshold.P_G g := by
  have h := Symmetric.power_bounds (MainResults.symmetric ScoreReceiver.envelopes a b).model hg hg'
  exact ⟨h.1, h.2.1, h.2.2.1⟩

theorem asymptotically_sharp (a b : Bool) :
    Tendsto (fun g : ℝ => Asymptotic.P_W g / Symmetric.P_star (sumCapacity a b) g)
      (𝓝[>] 0) (𝓝 1) :=
  Symmetric.tendsto_P_W_div_P_star (MainResults.symmetric ScoreReceiver.envelopes a b).model

end
end TIN.Theorems
