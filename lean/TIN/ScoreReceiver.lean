import TIN.LocalReceiver
import TIN.LocalData
import TIN.ActualScores

/-!
# Receiver comparison from the optimizer's actual scores

At each time we use the same tilted laws for the entropy derivative and
the score estimates. The finite-input envelope and the approximation by
conditional means then supply both comparisons for the physical receiver.
-/

namespace TIN.ScoreReceiver
noncomputable section
open MeasureTheory Deficits

variable {ι J E : Type*} [Fintype ι] [Fintype J] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {α : J → ℝ} {x : J → E} {m τ a : ℝ}

/-- The heat-flow estimates are for the exact laws entering the local
calculation, at every positive time and every positive weight. -/
theorem estimates (B : OrthonormalBasis ι ℝ E)
    (hα : ∀ j, 0 < α j) (hs : ∑ j, α j = 1) (hm : 0 < m) :
    LocalData.Estimates B α x m :=
  fun _ _ ht hk _ hp => ActualScores.scores B hα hs hm ht hk hp

/-- Local data at every optimal finite mixture. -/
theorem at_optimizer (B : OrthonormalBasis ι ℝ E)
    (hα : ∀ j, 0 < α j) (hs : ∑ j, α j = 1)
    (hm : 0 < m) (hτ : 0 < τ) (hτ₁ : τ < 1) (ha : 1 ≤ a) :
    FiniteEnvelope.Local α x m τ a :=
  LocalData.local_of_scores B hα hs hm hτ hτ₁ ha (estimates B hα hs hm)

/-- Finite inputs in any finite-dimensional real inner product space. -/
theorem finite [StandardBorelSpace E] (B : OrthonormalBasis ι ℝ E) (m τ : ℝ)
    (hm : 0 < m) (hτ : 0 < τ) (hτ₁ : τ < 1) :
    EnvelopeReceiver.FiniteEnvelopes E m τ := by
  apply LocalReceiver.of_atoms
  intro r _hr α x U hα hs hx hU ho hc a ha _hu
  exact FiniteEnvelope.envelope_realized hα hs hx hm hτ hτ₁ ha hU ho hc
    (at_optimizer B hα hs hm hτ hτ₁ ha)

/-- Specialize the local calculation to the receiver's standard basis. -/
theorem data : LocalReceiver.LocalData := by
  intro n _hn r _hr α x hα hs _hx m τ a hm hτ hτ₁ ha _hu
  exact at_optimizer (EuclideanSpace.basisFun (Fin n) ℝ) hα hs hm hτ hτ₁ ha

/-- Every finite-input envelope required by the physical receiver. -/
theorem envelopes : EnvelopeReceiver.Envelopes :=
  LocalReceiver.envelopes data

/-- Both entropy comparisons on actual channel laws, including the
one-sided cases, at every positive block length. -/
theorem full_facts {c : Channel} {g₁ g₂ : ℝ}
    (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    (n : ℕ) (e : Block) (hn : 0 < n) (he : PhysicalCode.Full c g₁ g₂ n e) :
    Chord.BlockFacts c n e :=
  EnvelopeReceiver.full_facts hg₁ hg₂ envelopes n e hn he

end
end TIN.ScoreReceiver
