import TIN.Capacity
import TIN.EnvelopeReceiver
import TIN.DiagonalSufficiency

/-!
# From the one-receiver principle to the operational statements

The finite-input envelope problem is isolated as a single premise. All
quantization, conditional KL, diagonal necessity and operational coding
steps on the way to the two signs of each cross gain have been discharged.
-/
namespace TIN.MainResults
open Deficits Encoding PhysicalCode TimeDivision Regions Operational
open Filter Coordinates Weights
open scoped Topology
noncomputable section

variable {c : Channel} {g₁ g₂ u v : ℝ}

theorem laws (h : EnvelopeReceiver.Envelopes) (hg₁ : g₁^2 = c.q₁)
    (hg₂ : g₂^2 = c.q₂) (hp : 0 < c.P₁) (hq : 0 < c.P₂) :
    Laws c (experiment c g₁ g₂) :=
  RateBound.physical_laws hg₁ hg₂ (TIN.Padding.padding hg₁ hg₂)
    (EnvelopeReceiver.full_facts hg₁ hg₂ h) (CodeAchieve.sharing hg₁ hg₂ hp hq)

theorem on_pair (h : EnvelopeReceiver.Envelopes) (a b : Bool) (u v : ℝ) :
    OnPair (family a b) u v := by
  intro q t P Q hc
  let d := Model.channel hc
  rw [show family a b q t P Q = experiment d (gain a q) (gain b t) from physical a b d]
  exact laws h (gain_sq a hc.hq₁) (gain_sq b hc.hq₂) hc.hP₁ hc.hP₂

theorem theorem_one (h : EnvelopeReceiver.Envelopes) (a b : Bool)
    (hu : 0 < u) (hv : 0 < v) :
    (Every (Model.Optimal (sumCapacity a b)) u v ↔ u ^ 2 + v ^ 2 ≤ 1) ∧
    (SomeChannel (Model.Optimal (sumCapacity a b)) u v ↔
      min u v < 1 ∨ max u v < Real.sqrt (Real.exp 1)) ∧
    (Every (ByRows (family a b)) u v ↔ u ^ 2 + v ^ 2 ≤ 1) ∧
    (SomeChannel (ByRows (family a b)) u v ↔
      min u v < 1 ∨ max u v < Real.sqrt (Real.exp 1)) :=
  Encoding.theorem_one hu hv (on_pair h a b u v)

theorem symmetric (h : EnvelopeReceiver.Envelopes) (a b : Bool) :
    OnSymmetric (family a b) := by
  intro g P _ hp
  let d := Symmetric.channel g P hp
  rw [show family a b (g^2) (g^2) P P = experiment d (gain a (g^2)) (gain b (g^2))
    from physical a b d]
  exact laws h (gain_sq a d.hq₁) (gain_sq b d.hq₂) hp hp

theorem theorem_two (h : EnvelopeReceiver.Envelopes) (a b : Bool) :
    (∀ g P : ℝ, 0 ≤ g → 0 < P → Logarithmic.logarithmic P g →
      Symmetric.capacity (sumCapacity a b) g P = Real.log (1 + P / Logarithmic.B P (g ^ 2))) ∧
    (∀ g : ℝ, 0 < g → g < 1 / Real.sqrt 2 →
      IsGreatest {P : ℝ | 0 < P ∧ Logarithmic.logarithmic P g} (Asymptotic.P_W g)) ∧
    Tendsto (fun g : ℝ => g ^ 3 * Asymptotic.P_W g) (𝓝[>] 0) (𝓝 (Real.sqrt (Real.exp 1))) ∧
    Tendsto (fun g : ℝ => g ^ 3 * Symmetric.P_star (sumCapacity a b) g)
      (𝓝[>] 0) (𝓝 (Real.sqrt (Real.exp 1))) :=
  Encoding.theorem_two (symmetric h a b)

theorem theorem_three (h : EnvelopeReceiver.Envelopes)
    (hg₁ : g₁^2 = c.q₁) (hg₂ : g₂^2 = c.q₂)
    (hp : 0 < c.P₁) (hq : 0 < c.P₂) (h₁ : 0 < c.q₁) (h₂ : 0 < c.q₂)
    (ho : signalFraction c.P₂ c.q₁ c.P₁ ≤ signalFraction c.P₁ c.q₂ c.P₂) :
    let pass := closedTest (signalFraction c.P₁ c.q₂ c.P₂) (signalFraction c.P₂ c.q₁ c.P₁)
      (gainRatio c.q₁ c.q₂ c.P₁ c.P₂) (gainRatio c.q₂ c.q₁ c.P₂ c.P₁)
    (Weighted.W c (Full c g₁ g₂) ↔ pass) ∧
    (Weighted.W c (DiagonalSufficiency.Diagonal c g₁ g₂) ↔ pass) ∧
    (pass → sSup (ratesFor c g₁ g₂) = c.rate) := by
  intro pass
  have d := laws h hg₁ hg₂ hp hq
  have he := Weighted.theorem_three hp hq h₁ h₂ ho d.comparisons
    (PhysicalDiagonal.contains_diagonal hg₁ hg₂)
  exact ⟨he, DiagonalSufficiency.theorem_three hg₁ hg₂ hp hq h₁ h₂ ho,
    fun ht => Weighted.capacity_of_W d.inputs (he.mpr ht)⟩

end
end TIN.MainResults
