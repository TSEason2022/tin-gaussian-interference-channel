import TIN.LowerSC
import TIN.Heat
import TIN.Pinsker
import TIN.Chord

/-!
# Appendix A, from the optimizing flow to both receiver comparisons

This conditional theorem joins the interpolation, heat-flow argument, endpoint
and finite approximation. It records the analytic data needed to use them.
The path data concern probability measures. They do not define an optimizer
by postulating the desired row comparison or its sign.
-/

namespace TIN.Comparison

open MeasureTheory Filter Topology Sharp Endpoint
open scoped ContDiff
noncomputable section

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- One optimizing family for the approximated input. The competitor is tested
at the *initial* coefficient only. The path need not be monotone by assumption. -/
structure Path (P Q : ProbabilityMeasure E) (m τ a out noise : ℝ) (K : ℝ → ℝ) where
  J : ℝ → ProbabilityMeasure (E × E)
  R : ℝ → ProbabilityMeasure (E × E)
  G : ℝ → ProbabilityMeasure E
  V : ℝ → ℝ
  continuous : ContinuousOn V (Set.Ico τ 1)
  differentiable : DifferentiableOn ℝ V (Set.Ioo τ 1)
  data : ∀ t ∈ Set.Ioo τ 1, Heat.LocalData m τ a K V t
  realized : ∀ t ∈ Set.Ico τ 1, D (output (J t), G t) ≠ ⊤ ∧ D (J t, R t) ≠ ⊤ ∧
      V t = weight τ a t * (D (output (J t), G t)).toReal +
        weight τ a t * K t * (D (J t, R t)).toReal
  competitor : V τ ≤ out + K τ * noise
  weakOutput : Tendsto (fun t => output (R t)) (𝓝[<] 1) (𝓝 P)
  weakReference : Tendsto G (𝓝[<] 1) (𝓝 Q)

variable {m τ a k out noise : ℝ} {P Q : ProbabilityMeasure E}

/-- Only smooth solutions of the scalar interpolation problem are needed. -/
def Realized (P Q : ProbabilityMeasure E) (m τ a out noise : ℝ) : Prop :=
  ∀ K : ℝ → ℝ,
    (∀ t ∈ Set.Ico τ 1, 0 < K t ∧ weight τ a t * H m t (K t) = a * h0 m) →
    ContDiffOn ℝ ∞ K (Set.Ico τ 1) → Nonempty (Path P Q m τ a out noise K)

theorem finite_input (hm : 0 < m) (ht : 0 < τ) (ht1 : τ < 1)
    (ha : 1 ≤ a) (hk : 0 < k) (test : scalarTest m τ k a) (hn : 0 ≤ noise)
    (opt : Realized P Q m τ a out noise)
    (lsc : LowerSemicontinuousAt D (P,Q)) :
    D (P,Q) ≠ ⊤ ∧ a * (D (P,Q)).toReal ≤ out + k * noise := by
  obtain ⟨K,he,hinit,hs,_⟩ := smooth_interpolation hm ht ht1 hk ha test
  obtain ⟨p⟩ := opt K he hs
  have hv := Heat.value_antitoneOn hm ht ha test.1 he p.continuous p.differentiable p.data
  obtain ⟨hf,hl⟩ := Pinsker.endpoint hm ht ht1 ha he hv p.realized
    p.weakOutput p.weakReference lsc
  exact ⟨hf,hl.trans (p.competitor.trans (by gcongr))⟩

/-- A mean-square approximation, its conditional change of mean, and
realizations at the approximants suffice for the full receiver row. -/
structure Approximation (M : ProbabilityMeasure Ω) (X Z : Ω → E)
    (Q : ProbabilityMeasure E) (m τ out noise : ℝ) where
  A : ℕ → Ω → E
  cost : ℕ → ℝ
  meas : ∀ i, Measurable (A i)
  lp : ∀ i, MemLp (A i - X) 2 (M : Measure Ω)
  mse : Tendsto (fun i => ∫ x, ‖A i x - X x‖ ^ 2 ∂(M : Measure Ω)) atTop (𝓝 0)
  nonneg : ∀ i, 0 ≤ cost i
  change : ∀ i, cost i ≤ noise + (∫ x, ‖A i x - X x‖ ^ 2 ∂(M : Measure Ω)) / (2 * τ)
  path : ∀ i a, 1 ≤ a → a ≤ (1+m)/(m+τ) →
    Realized (M.map (A i + Z)) Q m τ a out (cost i)

/-- Receiver-level form for arbitrary input, including the finite-cost check.
The general-input comparison is never a field of the approximation data. -/
theorem receiver (M : ProbabilityMeasure Ω) {X Z : Ω → E} (hz : Measurable Z)
    (p : Approximation M X Z Q m τ out noise) (ho : 0 ≤ out) (hn : 0 ≤ noise)
    (lsc : ∀ P : ProbabilityMeasure E, LowerSemicontinuousAt D (P,Q)) :
    Chord.Comparison m τ out (D (M.map (X+Z),Q)).toReal noise := by
  intro hm ht ht1 a k ha hk test
  exact (arbitrary_input M p.meas hz p.lp p.mse (zero_lt_one.trans_le ha) hk.le ht ho hn
    (fun i => finite_input hm ht ht1 ha hk test (p.nonneg i) (p.path i a ha test.1)
      (lsc _)) p.change (lsc _)).2

/-- The same result with lower semicontinuity proved by KL duality. -/
theorem receiver_of_paths (M : ProbabilityMeasure Ω) {X Z : Ω → E} (hz : Measurable Z)
    (p : Approximation M X Z Q m τ out noise) (ho : 0 ≤ out) (hn : 0 ≤ noise) :
    Chord.Comparison m τ out (D (M.map (X+Z),Q)).toReal noise :=
  receiver M hz p ho hn (fun P => lowerSemicontinuous_D (P,Q))

end
end TIN.Comparison
