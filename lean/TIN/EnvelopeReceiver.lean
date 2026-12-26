import TIN.Envelope
import TIN.FiniteReceiver
import TIN.PhysicalCode

/-!
# Receiver comparison from finite-input envelopes

At a finite input the minimizing distributions may be chosen separately at
each time. We transfer the resulting comparison to arbitrary centered laws
using conditional means. All conditional costs refer to the same physical
output throughout this approximation.
-/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace TIN.EnvelopeReceiver
noncomputable section
open KernelDPI ChannelLaw EntropyKL FiniteReceiver Deficits

/-- Only the input A must have finite support. The given output W serves
as a competitor at the initial time, with its own two KL costs. -/
def FiniteEnvelopes (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [mE : MeasurableSpace E] [BorelSpace E] [StandardBorelSpace E]
    (m v : ℝ) : Prop :=
  ∀ (M : ProbabilityMeasure ((E × E) × E)) (A W : (E × E) × E → E),
    Measurable A → (Set.range A).Finite → MemLp A 2 (M : Measure _) → Measurable W →
    MemLp W 2 (M : Measure _) → (M : Measure _)[W | mE.comap A] =ᵐ[(M : Measure _)] A →
    klDiv (M.map W : Measure E) (white E (m + v)) ≠ ∞ →
    PartitionKL.cost (M : Measure _) A W v ≠ ∞ →
    ∀ a, 1 ≤ a → a ≤ (1 + m) / (m + v) →
      Comparison.EnvelopeRealized
        (⟨(M.map A : Measure E) ∗ stdGaussian E, inferInstance⟩ : ProbabilityMeasure E)
        (reference E (1 + m)) m v a (divWhite (M.map W : Measure E) (m + v))
        (PartitionKL.cost (M : Measure _) A W v).toReal

/-- A channel-independent finite-input hypothesis in positive dimensions. -/
def Envelopes : Prop :=
  ∀ n : ℕ, 0 < n → ∀ m v : ℝ, 0 < m → 0 < v → v < 1 →
    FiniteEnvelopes (PhysicalCode.Space n) m v

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [mE : MeasurableSpace E] [BorelSpace E] [StandardBorelSpace E]
    {m v : ℝ}

/-- The former finite-input hypothesis is sufficient. -/
theorem of_paths (hv : v < 1) (h : FinitePaths E m v) : FiniteEnvelopes E m v := by
  intro M A W hA ha hi hW hw he ho hc a ha₁ ha₂ K hk hs
  obtain ⟨p⟩ := h M A W hA ha hi hW hw he ho hc a ha₁ ha₂ K hk hs
  exact ⟨p.toEnvelope hv⟩

/-- The change in conditional KL is controlled by the actual squared
quantization error. No smoothness of the optimizing value is used. -/
theorem receiver_of_finite {Ω : Type*} [MeasurableSpace Ω] (M : ProbabilityMeasure Ω)
    {X Y Z : Ω → E} {Q : ProbabilityMeasure E} {out : ℝ}
    (hv : 0 < v) (hX : Measurable X)
    (hiX : MemLp X 2 (M : Measure Ω)) (hiY : MemLp Y 2 (M : Measure Ω))
    (hm : (M : Measure Ω)[Y | mE.comap X] =ᵐ[(M : Measure Ω)] X)
    (hZ : Measurable Z) (ho : 0 ≤ out) (hf : PartitionKL.cost (M : Measure Ω) X Y v ≠ ∞)
    (hp : ∀ B : Ω → E, Measurable[mE.comap X] B → (Set.range B).Finite →
      MemLp B 2 (M : Measure Ω) → (M : Measure Ω)[Y | mE.comap B] =ᵐ[(M : Measure Ω)] B →
      PartitionKL.cost (M : Measure Ω) B Y v ≠ ∞ → ∀ a, 1 ≤ a → a ≤ (1 + m) / (m + v) →
        Comparison.EnvelopeRealized (M.map (B + Z)) Q m v a out
          (PartitionKL.cost (M : Measure Ω) B Y v).toReal) :
    Chord.Comparison m v out (Endpoint.D (M.map (X + Z), Q)).toReal
      (PartitionKL.cost (M : Measure Ω) X Y v).toReal := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have h (n : ℕ) := PartitionKL.physical_cost_le hv hX hiX hiY hm (Quantize.A_of_X _ hX n)
    ((Quantize.A_lp _ hX hiX n).sub hiX) hf
  refine Comparison.receiver_of_envelopes M hZ
    (cost := fun n => (PartitionKL.cost (M : Measure Ω) (Quantize.A _ hX n) Y v).toReal)
    (Quantize.measurable_A _ hX) (fun n => (Quantize.A_lp _ hX hiX n).sub hiX)
    (Quantize.mse _ hX hiX) (fun _ => ENNReal.toReal_nonneg) (fun n => (h n).2)
    ?_ ho ENNReal.toReal_nonneg
  intro n
  exact hp _ (Quantize.A_of_X _ hX n) (Quantize.A_finite _ hX n)
    (Quantize.A_lp _ hX hiX n) (Quantize.barycenter _ hX hm n) (h n).1

variable {μ V : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure V]
    {g P B : ℝ}

/-- The comparison for a scaled receiver with an independent incoming
disturbance. The added Gaussian reference noise remains independent of
every quantizer of X. -/
theorem row (hμ : Centered μ P) (hV : Centered V B) (hP : 0 ≤ P)
    (hB : 0 < B) (hle : V ≤ volume)
    (hp : 0 < g ^ 2 * P → 0 < g ^ 2 * B → g ^ 2 * B < 1 →
      FiniteEnvelopes E (g ^ 2 * P) (g ^ 2 * B)) :
    Chord.Comparison (g ^ 2 * P) (g ^ 2 * B) (divWhite (μ ∗ V) (P + B))
      (divWhite (noisy g μ) (1 + g ^ 2 * P)) (divWhite V B) := by
  intro hm ht ht1
  have hg : g ≠ 0 := by intro h; simp [h] at ht
  have hc := cost_eq μ V hg hB.le
  have hf : PartitionKL.cost (experiment μ V : Measure ((E × E) × E))
      (X g) (Y g) (g ^ 2 * B) ≠ ∞ := by
    rw [hc]
    exact finite_of_le_volume hle hB hV.second
  have ho : klDiv ((experiment μ V).map (Y g) : Measure E)
      (white E (g ^ 2 * P + g ^ 2 * B)) = klDiv (μ ∗ V) (white E (P + B)) := by
    rw [ProbabilityMeasure.toMeasure_map, map_output, ← mul_add, kl_scale _ hg (add_nonneg hP hB.le)]
  have hfo : klDiv ((experiment μ V).map (Y g) : Measure E)
      (white E (g ^ 2 * P + g ^ 2 * B)) ≠ ∞ := by
    rw [ho]
    exact finite_of_le_volume (conv_le_volume μ hle) (add_pos_of_nonneg_of_pos hP hB)
      (hμ.conv hV).second
  obtain ⟨hx, hy, hmean⟩ := physical_moments hμ hV g
  let M := experiment μ V
  let m := g ^ 2 * P
  let τ := g ^ 2 * B
  have hpath : ∀ A : (E × E) × E → E, Measurable[mE.comap (X g)] A → (Set.range A).Finite →
      MemLp A 2 (M : Measure _) → (M : Measure _)[Y g | mE.comap A] =ᵐ[(M : Measure _)] A →
      PartitionKL.cost (M : Measure _) A (Y g) τ ≠ ∞ → ∀ a, 1 ≤ a → a ≤ (1 + m) / (m + τ) →
      Comparison.EnvelopeRealized (M.map (A + Z)) (reference E (1 + m)) m τ a
        (divWhite (μ ∗ V) (P + B)) (PartitionKL.cost (M : Measure _) A (Y g) τ).toReal := by
    intro A hA ha hi he hcost a ha₁ ha₂
    have hr := hp hm ht ht1 M A (Y g) (hA.mono (measurable_X g).comap_le le_rfl) ha hi
      (measurable_Y g) hy he hfo hcost a ha₁ ha₂
    have hRef : M.map (A + Z) =
        (⟨(M.map A : Measure E) ∗ stdGaussian E, inferInstance⟩ : ProbabilityMeasure E) :=
      ProbabilityMeasure.toMeasure_injective (reference_law μ V hA)
    rw [hRef]
    unfold divWhite at hr ⊢
    rw [ho] at hr
    exact hr

  have he := receiver_of_finite M ht (measurable_X g) hx hy hmean measurable_Z
    ENNReal.toReal_nonneg hf hpath
  have hsignal : (M.map (X g + Z) : Measure E) = noisy g μ := by
    rw [reference_law μ V (Measurable.of_comap_le le_rfl), ProbabilityMeasure.toMeasure_map,
      map_signal]
    rfl
  unfold Endpoint.D at he
  dsimp only at he
  rw [hsignal, hc] at he
  exact he hm ht ht1

variable {c : Channel} {g₁ g₂ : ℝ} {ν : Measure E} [IsProbabilityMeasure ν]

/-- Both comparisons for independent centered full-power laws. Signed
nonzero gains are handled by KL invariance under scaling. -/
theorem comparisons (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    (hμ : Centered μ c.P₁) (hν : Centered ν c.P₂)
    (hp : ∀ m v : ℝ, 0 < m → 0 < v → v < 1 → FiniteEnvelopes E m v) :
    PositiveComparisons c μ ν g₁ g₂ := by
  intro _ _
  have : IsProbabilityMeasure (noisy g₁ μ) := by unfold noisy; infer_instance
  have : IsProbabilityMeasure (noisy g₂ ν) := by unfold noisy; infer_instance
  have hV₁ : Centered (noisy g₂ ν) c.B₁ := by
    rw [Channel.B₁, ← hg₂]
    exact hν.noisy g₂
  have hV₂ : Centered (noisy g₁ μ) c.B₂ := by
    rw [Channel.B₂, ← hg₁]
    exact hμ.noisy g₁
  have hle₁ : noisy g₂ ν ≤ volume := by
    unfold noisy
    exact conv_le_volume _ stdGaussian_le_volume
  have hle₂ : noisy g₁ μ ≤ volume := by
    unfold noisy
    exact conv_le_volume _ stdGaussian_le_volume
  constructor
  · rw [Channel.B₂, ← hg₁]
    exact row hμ hV₁ c.hp₁ c.B₁_pos hle₁ (hp _ _)
  · rw [Channel.B₁, ← hg₂]
    exact row hν hV₂ c.hp₂ c.B₂_pos hle₂ (hp _ _)


/-- Full-power block facts for the operational converse. Both coordinate
axes are handled by the channel's data-processing inequalities. -/
theorem full_facts (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    (hp : Envelopes) (n : ℕ) (e : Block) (hn : 0 < n) (he : PhysicalCode.Full c g₁ g₂ n e) :
    Chord.BlockFacts c n e := by
  obtain ⟨μ, ν, hμ, hν, rfl⟩ := he
  have hf := EntropyKL.centered_block_facts hg₁ hg₂ hμ hν
    (comparisons hg₁ hg₂ hμ hν (hp n hn))
  rw [finrank_euclideanSpace_fin] at hf
  exact hf

end
end TIN.EnvelopeReceiver
