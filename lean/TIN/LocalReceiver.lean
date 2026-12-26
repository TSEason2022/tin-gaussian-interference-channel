import TIN.EnvelopeReceiver
import TIN.FiniteInput
import TIN.FiniteEnvelope

/-!
# From local data at finite optimizers to full-power block facts

Enumerating only positive-mass atoms gives strictly positive weights and
distinct locations. This preserves the input law and both initial costs,
so the local analytic hypothesis only concerns genuine finite mixtures.
-/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace TIN.LocalReceiver
noncomputable section
open KernelDPI EntropyKL Deficits FiniteKernel EnvelopeCost

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [mE : MeasurableSpace E] [BorelSpace E] [StandardBorelSpace E]
    {m τ : ℝ}

/-- Reduction to an enumeration of the positive-mass support. No cost
is assigned to conditional laws on null sets. -/
theorem of_atoms
    (hp : ∀ (r : ℕ), 0 < r → ∀ (α : Fin r → ℝ) (x : Fin r → E) (U : Fin r → Measure E),
      ∀ (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1), Function.Injective x →
      FiniteCost.Admissible x U → out α U (m + τ) ≠ ∞ → noise α x U τ ≠ ∞ →
      ∀ a, 1 ≤ a → a ≤ (1 + m) / (m + τ) →
        letI := prior_prob hα hs x
        Comparison.EnvelopeRealized
          (⟨prior α x ∗ stdGaussian E, inferInstance⟩ : ProbabilityMeasure E)
          (G E (1 + m)) m τ a (out α U (m + τ)).toReal (noise α x U τ).toReal) :
    EnvelopeReceiver.FiniteEnvelopes E m τ := by
  intro M A W hA hf _hi hW hw he ho hc a ha₁ ha₂
  obtain ⟨r, hr, α, x, U, hα, hs, hx, hU, hprior, hout, hnoise, _⟩ :=
    FiniteInput.represent hA hf hW hw he
  have : IsProbabilityMeasure (prior α x) := prior_prob hα hs x
  have law_eq :
      (⟨(M.map A : Measure E) ∗ stdGaussian E, inferInstance⟩ : ProbabilityMeasure E) =
      (⟨prior α x ∗ stdGaussian E, inferInstance⟩ : ProbabilityMeasure E) := by
    apply ProbabilityMeasure.toMeasure_injective
    exact congrArg (fun μ => μ ∗ stdGaussian E) hprior
  have out_eq : klDiv (M.map W : Measure E) (white E (m + τ)) = out α U (m + τ) := by
    rw [ProbabilityMeasure.toMeasure_map, hout]
    rfl
  have noise_eq : PartitionKL.cost (M : Measure _) A W τ = noise α x U τ := hnoise τ
  unfold divWhite
  rw [law_eq, out_eq, noise_eq]
  rw [out_eq] at ho
  rw [noise_eq] at hc
  exact hp r hr α x U hα hs hx hU ho hc a ha₁ ha₂

/-- The remaining hypothesis is local in time and speaks only about
finite supports with distinct atoms and positive masses. -/
def LocalData : Prop :=
  ∀ n : ℕ, 0 < n → ∀ r : ℕ, 0 < r →
  ∀ (α : Fin r → ℝ) (x : Fin r → PhysicalCode.Space n),
    (∀ i, 0 < α i) → (∑ i, α i) = 1 → Function.Injective x →
    ∀ m τ a : ℝ, 0 < m → 0 < τ → τ < 1 → 1 ≤ a → a ≤ (1 + m) / (m + τ) →
      FiniteEnvelope.Local α x m τ a

/-- Local comparisons at true finite optimizers supply every envelope
needed by the physical-channel converse. -/
theorem envelopes (h : LocalData) : EnvelopeReceiver.Envelopes := by
  intro n hn m τ hm hτ hτ₁
  apply of_atoms
  intro r hr α x U hα hs hx hU ho hc a ha₁ ha₂
  exact FiniteEnvelope.envelope_realized hα hs hx hm hτ hτ₁ ha₁ hU ho hc
    (h n hn r hr α x hα hs hx m τ a hm hτ hτ₁ ha₁ ha₂)

/-- The receiver statements in block form under the remaining local
hypothesis only. -/
theorem full_facts {c : Channel} {g₁ g₂ : ℝ}
    (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    (h : LocalData) (n : ℕ) (e : Block) (hn : 0 < n) (he : PhysicalCode.Full c g₁ g₂ n e) :
    Chord.BlockFacts c n e :=
  EnvelopeReceiver.full_facts hg₁ hg₂ (envelopes h) n e hn he

end
end TIN.LocalReceiver
