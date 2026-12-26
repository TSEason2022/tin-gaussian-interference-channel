import TIN.FiniteKernel
import TIN.EnvelopeCost

/-!
# From the finite-input Gaussian minimum to an envelope path

The finite-dimensional dual supplies actual optimizing laws at each time.
Only the fixed-time differential and score information about these laws
is handed to the envelope argument as an additional analytic hypothesis.
-/

namespace TIN.FiniteEnvelope

noncomputable section

open MeasureTheory ProbabilityTheory Set
open TIN.Coercive TIN.FiniteCost TIN.FiniteKernel TIN.EnvelopeCost TIN.Sharp TIN.Comparison
open scoped ContDiff

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {α : ι → ℝ} {x : ι → E} {m τ a : ℝ} {K : ℝ → ℝ} {Q : ℝ → ι → Measure E}
  {U : ι → Measure E}

/-- At this time the selected laws are Gaussian tilts at an actual
minimum of the unconstrained finite-dimensional dual. -/
def Tilted (α : ι → ℝ) (x : ι → E) (m : ℝ) (K : ℝ → ℝ)
    (Q : ℝ → ι → Measure E) (t : ℝ) : Prop :=
  let W := (1 + K t) / (1 / (m + t) + K t / t)
  let w := K t / (1 + K t)
  ∃ p : Params ι E, (∀ q, objective α x W w p ≤ objective α x W w q) ∧
    Q t = (fun i => FiniteCost.law W (Stationary.density α x w p i))

/-- Local analytic data only at the true finite-input optimizers. -/
def Local (α : ι → ℝ) (x : ι → E) (m τ a : ℝ) : Prop :=
  ∀ K : ℝ → ℝ,
    (∀ t ∈ Ico τ 1, 0 < K t ∧ weight τ a t * H m t (K t) = a * h0 m) →
    ContDiffOn ℝ ∞ K (Ico τ 1) →
    ∀ Q, Optimal α x m τ a K Q →
    ∀ t ∈ Ioo τ 1, Tilted α x m K Q t → Heat.LocalData m τ a K (value α x m τ a K Q) t

/-- Selection needs no regularity in time of the individual optimizing
laws. Each is obtained from the finite-dimensional minimum. -/
theorem select_optimal (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
    (x : ι → E) (hm : 0 < m) (hτ : 0 < τ) (hτ1 : τ < 1) (ha : 1 ≤ a)
    (he : ∀ t ∈ Ico τ 1, 0 < K t ∧ weight τ a t * H m t (K t) = a * h0 m) :
    ∃ Q, Optimal α x m τ a K Q ∧ ∀ t ∈ Ico τ 1, Tilted α x m K Q t := by
  have hex (t : ℝ) : ∃ U : ι → Measure E, t ∈ Ico τ 1 →
      (Admissible x U ∧ measureCost α x (weight τ a t) (K t) (m + t) t U ≠ ⊤ ∧
        ∀ C, Admissible x C →
          measureCost α x (weight τ a t) (K t) (m + t) t U ≤
          measureCost α x (weight τ a t) (K t) (m + t) t C) ∧
      Tilted α x m K (fun _ => U) t := by
    by_cases ht : t ∈ Ico τ 1
    · have ht₀ := hτ.trans_le ht.1
      obtain ⟨p, hp, hU, hfin, _, hmin⟩ := measure_minimum hα hs
        (weight_pos hτ1 ht.1 ha) (he t ht).1 (add_pos hm ht₀) ht₀ x
      exact ⟨_, fun _ => ⟨⟨hU, hfin, hmin⟩, p, hp, rfl⟩⟩
    · exact ⟨fun _ => 0, fun h => (ht h).elim⟩
  choose Q hQ using hex
  exact ⟨Q, fun t ht => (hQ t ht).1, fun t ht => (hQ t ht).2⟩

omit [BorelSpace E] in
/-- At the initial time the proposed finite input-output pair is a
competitor at its own conditional-noise cost. -/
theorem initial_bound (hτ1 : τ < 1) (hk : 0 < K τ)
    (hopt : Optimal α x m τ a K Q) (hU : Admissible x U)
    (ho : out α U (m + τ) ≠ ⊤) (hn : noise α x U τ ≠ ⊤) :
    value α x m τ a K Q τ ≤ (out α U (m + τ)).toReal + K τ * (noise α x U τ).toReal := by
  have he : measureCost α x (weight τ a τ) (K τ) (m + τ) τ U =
      out α U (m + τ) + ENNReal.ofReal (K τ) * noise α x U τ := by
    rw [(weight_endpoints hτ1 a).1, measureCost, ENNReal.ofReal_one, one_mul, one_mul]
    rfl
  have hb := (hopt τ ⟨le_rfl, hτ1⟩).2.2 U hU
  rw [he] at hb
  have hf := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hn (a := ENNReal.ofReal (K τ))
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ho, hf⟩) hb
  rwa [ENNReal.toReal_add ho hf, ENNReal.toReal_mul, ENNReal.toReal_ofReal hk.le] at h

/-- Build the entire finite-input path from its local analytic data.
The optimizer, initial test, lower semicontinuity, endpoint reference laws
and their interpretation as the actual KL costs are all supplied here. -/
theorem envelope_realized (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
    (hx : Function.Injective x) (hm : 0 < m) (hτ : 0 < τ) (hτ1 : τ < 1) (ha : 1 ≤ a)
    (hU : Admissible x U) (ho : out α U (m + τ) ≠ ⊤) (hn : noise α x U τ ≠ ⊤)
    (hl : Local α x m τ a) :
    EnvelopeRealized (⟨prior α x ∗ stdGaussian E, by
      have := prior_prob hα hs x
      infer_instance⟩ : ProbabilityMeasure E) (G E (1 + m)) m τ a
        (out α U (m + τ)).toReal (noise α x U τ).toReal := by
  intro K he hsmooth
  obtain ⟨Q, hopt, htlt⟩ := select_optimal hα hs x hm hτ hτ1 ha he
  obtain ⟨hlo, hini⟩ := regularity hα hs hm hτ hτ1 ha he hopt
  exact ⟨{
    J := fun t => J hα hs x (Q t)
    R := R hα hs x
    G := fun t => G E (m + t)
    V := value α x m τ a K Q
    lower := hlo.mono Ioo_subset_Ico_self
    initial := hini
    data := fun t ht => hl K he hsmooth Q hopt t ht (htlt t (Ioo_subset_Ico_self ht))
    realized := fun t ht => FiniteKernel.realized hα hs hx (hopt t ht).1
      (weight_pos hτ1 ht.1 ha) (he t ht).1 (hopt t ht).2.1
    competitor := initial_bound hτ1 (he τ ⟨le_rfl, hτ1⟩).1 hopt hU ho hn
    weakOutput := weakOutput hα hs x
    weakReference := weakReference E m
  }⟩

end
end TIN.FiniteEnvelope
