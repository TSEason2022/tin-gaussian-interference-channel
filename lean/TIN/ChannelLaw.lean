import TIN.EntropyKL
import TIN.LowerSC
import TIN.Comparison

/-!
# Receiver comparison on the channel's input and noise laws

For each transmitter the sample space is a product of its input law and an
independent standard Gaussian. The signal of interest is the outgoing scaled
input, so its noisy version at the other receiver has reference variance 1 + m.
All KL costs below refer to the laws of the corresponding channel observations.
-/

namespace TIN.ChannelLaw

noncomputable section

open MeasureTheory ProbabilityTheory
open KernelDPI Deficits

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Independent input and standard Gaussian noise on one common sample space. -/
def sample (μ : Measure E) [IsProbabilityMeasure μ] : ProbabilityMeasure (E × E) :=
  ⟨μ.prod (stdGaussian E), inferInstance⟩

/-- The outgoing signal, indexed by the signed gain. -/
def signal (g : ℝ) (p : E × E) : E := g • p.1

variable (E) in
/-- The white Gaussian probability measure at the specified variance. -/
def reference (v : ℝ) : ProbabilityMeasure E := ⟨white E v, inferInstance⟩

variable (μ : Measure E) [IsProbabilityMeasure μ]

/-- The pushforward used in the approximation theorem agrees with the noisy
input law used to define the differential entropies of the block. -/
theorem map_noisy (g : ℝ) :
    ((sample μ).map (signal g + Prod.snd) : Measure E) = noisy g μ := by
  have he := Measure.map_prod_map μ (stdGaussian E)
    (f := fun x => g • x) (by fun_prop) measurable_id
  rw [Measure.map_id] at he
  rw [noisy, Measure.conv, he, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

open EntropyKL

/-- Identification of the limiting cost in the comparison. There is no
division by the gain, including at g = 0. -/
theorem endpoint_cost (g v : ℝ) :
    (Endpoint.D ((sample μ).map (signal g + Prod.snd), reference E v)).toReal =
      divWhite (noisy g μ) v := by
  unfold Endpoint.D
  dsimp only
  rw [map_noisy]
  rfl

/-- Analytic input for one receiver. In the notation of the channel, m = qP,
τ = qB, Y is the received signal with matched variance S and V the incoming
interference plus noise with matched variance B. Only nonvacuous scalar
tests need an approximating family. -/
def RowData (g m τ : ℝ) (Y V : Measure E) (S B : ℝ) : Prop :=
  0 < m → 0 < τ → τ < 1 →
    Nonempty (Comparison.Approximation (sample μ) (signal g) Prod.snd
      (reference E (1 + m)) m τ (divWhite Y S) (divWhite V B))

/-- The data for one receiver imply its entire family of scalar comparisons.
Joint lower semicontinuity and the signs of the two costs are discharged here. -/
theorem receiver {g m τ S B : ℝ} {Y V : Measure E}
    (h : RowData μ g m τ Y V S B) :
    Chord.Comparison m τ (divWhite Y S) (divWhite (noisy g μ) (1 + m)) (divWhite V B) := by
  intro hm ht ht1
  obtain ⟨p⟩ := h hm ht ht1
  have hc := Comparison.receiver (sample μ) measurable_snd p
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg (fun _ => Endpoint.lowerSemicontinuous_D _)
  rw [endpoint_cost] at hc
  exact hc hm ht ht1

variable (ν : Measure E) [IsProbabilityMeasure ν]

/-- Approximation data for the two receiver rows, with transmitter-indexed
outgoing gains. On a coordinate axis the two rows are unnecessary. -/
def Approximations (c : Channel) (g₁ g₂ : ℝ) : Prop :=
  0 < c.q₁ → 0 < c.q₂ →
    RowData μ g₁ (c.q₁ * c.P₁) (c.q₁ * c.B₁) (μ ∗ noisy g₂ ν) (noisy g₂ ν) c.S₁ c.B₁ ∧
    RowData ν g₂ (c.q₂ * c.P₂) (c.q₂ * c.B₂) (ν ∗ noisy g₁ μ) (noisy g₁ μ) c.S₂ c.B₂

variable {μ ν} {c : Channel} {g₁ g₂ : ℝ}

theorem positiveComparisons (h : Approximations μ ν c g₁ g₂) :
    PositiveComparisons c μ ν g₁ g₂ := by
  intro h₁ h₂
  obtain ⟨p₁, p₂⟩ := h h₁ h₂
  exact ⟨receiver μ p₁, receiver ν p₂⟩

/-- For independent centered inputs of the prescribed powers, approximation
data suffice for every block fact, including both one-sided channel cases. -/
theorem centered_block_facts (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    (hμ : Centered μ c.P₁) (hν : Centered ν c.P₂)
    (h : Approximations μ ν c g₁ g₂) :
    Chord.BlockFacts c (Module.finrank ℝ E) (channelBlock μ ν g₁ g₂) :=
  EntropyKL.centered_block_facts hg₁ hg₂ hμ hν (positiveComparisons h)

/-- Apply the scalar certificate to the actual differential entropies of the
two outputs and their incoming disturbances. -/
theorem centered_block_bound (hu : Chord.Uniform c)
    (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    (hμ : Centered μ c.P₁) (hν : Centered ν c.P₂)
    (h : Approximations μ ν c g₁ g₂) :
    (channelBlock μ ν g₁ g₂).sumI ≤ Module.finrank ℝ E * c.rate := by
  obtain ⟨_, _, _, _, rows⟩ := hu
  exact (rows _ _ (centered_block_facts hg₁ hg₂ hμ hν h)).2

end
end TIN.ChannelLaw

