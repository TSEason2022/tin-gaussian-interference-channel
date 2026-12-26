import TIN.Encoding
import TIN.ChannelLaw

/-!
# Physical interpretation of a finite Gaussian interference channel code

A deterministic encoder induces the uniform mixture of its codewords, with
multiplicities retained. The two receiver probabilities are computed from the
signed gains and independent standard Gaussian noise. Centering the words
preserves all four observation entropies and cannot increase either power.
-/

namespace TIN.PhysicalCode

noncomputable section

open MeasureTheory ProbabilityTheory Deficits Encoding EntropyKL KernelDPI
open scoped ENNReal RealInnerProductSpace

variable {M N n : ℕ}

/-- Empirical probability law, including repeated words. -/
def law {E : Type*} [MeasurableSpace E] (_hM : 0 < M) (x : Fin M → E) : Measure E :=
  (M : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (x i)

instance law_probability {E : Type*} [MeasurableSpace E] (hM : 0 < M) (x : Fin M → E) :
    IsProbabilityMeasure (law hM x) := by
  constructor
  simp only [law, smul_apply, smul_eq_mul, sum_apply,
    measure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (by positivity) (by simp)

theorem map_law {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (hM : 0 < M) (x : Fin M → E) {f : E → F} (hf : Measurable f) :
    (law hM x).map f = law hM (fun i => f (x i)) := by
  simp only [law, ← Measure.mapₗ_apply_of_measurable hf, map_smul, map_sum]
  simp only [Measure.mapₗ_apply_of_measurable hf, Measure.map_dirac' hf]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Conditional output laws mixed according to the uniform message. -/
theorem law_conv (hM : 0 < M) (x : Fin M → E) (V : Measure E) [IsProbabilityMeasure V] :
    law hM x ∗ V = (M : ℝ≥0∞)⁻¹ • ∑ i, V.map (fun y => x i + y) := by
  rw [law, Measure.conv, Measure.prod_smul_left, Measure.map_smul _ (by fun_prop),
    ← Measure.sum_fintype, Measure.prod_sum_left, Measure.map_sum (by fun_prop),
    Measure.sum_fintype]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Measure.dirac_conv (x i) V

theorem noisy_law (hN : 0 < N) (y : Fin N → E) (g : ℝ) :
    noisy g (law hN y) = (N : ℝ≥0∞)⁻¹ • ∑ k,
      (stdGaussian E).map (fun z => g • y k + z) := by
  rw [noisy, map_law hN y (by fun_prop), law_conv]

theorem noisy_law_integrable (hN : 0 < N) (y : Fin N → E) (g : ℝ) :
    Integrable (fun z => ‖z‖ ^ 2) (noisy g (law hN y)) := by
  rw [noisy_law]
  apply Integrable.smul_measure _ (ENNReal.inv_ne_top.mpr (by positivity))
  refine integrable_finsetSum_measure.mpr fun k _ => ?_
  rw [integrable_map_measure (by fun_prop) (by fun_prop)]
  have hz : MemLp id 2 (stdGaussian E) :=
    (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mpr
      (stdGaussian_centered (E := E)).second
  have hs := (memLp_const (g • y k)).add hz
  exact (memLp_two_iff_integrable_sq_norm hs.aestronglyMeasurable).mp hs

/-- The probability of each estimate, conditional on both messages, is the
Gaussian probability of its decoding region after translation. -/
def Decodes (d : Decoder M N) (x : Fin M → E) (y : Fin N → E) (g : ℝ) : Prop :=
  ∃ f : E → Fin M, Measurable f ∧ ∀ i k j,
    d.prob i k j = ((stdGaussian E).map (fun z => f (x i + (g • y k + z)))).real {j}

theorem Decodes.table {d : Decoder M N} {x : Fin M → E} {y : Fin N → E} {g : ℝ}
    (h : Decodes d x y g) (hM : 0 < M) (hN : 0 < N) :
    ∃ f : E → Fin M, Measurable f ∧ ∀ i j, (d.table hM hN).p i j =
      (1 / (M : ℝ)) * (((noisy g (law hN y)).map (fun z => x i + z)).map f).real {j} := by
  obtain ⟨f, hf, h⟩ := h
  refine ⟨f, hf, fun i j => ?_⟩
  simp only [Decoder.table, h, noisy_law]
  rw [Measure.map_map hf (by fun_prop)]
  have hmap : Measurable (f ∘ fun z => x i + z) := hf.comp (by fun_prop)
  rw [← Measure.mapₗ_apply_of_measurable hmap, map_smul, map_sum]
  have ht (k : Fin N) : Measurable (fun z : E => g • y k + z) := by fun_prop
  simp only [Measure.mapₗ_apply_of_measurable hmap, Measure.map_map hmap (ht _),
    measureReal_def, smul_apply, smul_eq_mul, sum_apply,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
  rw [ENNReal.toReal_sum (by intros; exact measure_ne_top _ _)]
  rfl

/-- The Euclidean geometry of the transmitted block. -/
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def word (x : Fin M → Fin n → ℝ) (i : Fin M) : Space n :=
  WithLp.toLp 2 (x i)

/-- A record contains the channel's actual entropies and decoding probabilities.
No power assumption is built into realizability. -/
structure Realizes (g₁ g₂ : ℝ) (w : Trial) : Prop where
  block : w.block = channelBlock (law w.hm (word w.x₁)) (law w.hk (word w.x₂)) g₁ g₂
  first : Decodes w.d₁ (word w.x₁) (word w.x₂) g₂
  second : Decodes w.d₂ (word w.x₂) (word w.x₁) g₁

/-- Centered laws using at most the power budgets. -/
def Admissible (c : Channel) (g₁ g₂ : ℝ) (n : ℕ) (e : Block) : Prop :=
  ∃ (μ ν : ProbabilityMeasure (Space n)) (P Q : ℝ),
    0 ≤ P ∧ P ≤ c.P₁ ∧ 0 ≤ Q ∧ Q ≤ c.P₂ ∧
    Centered (μ : Measure (Space n)) P ∧ Centered (ν : Measure (Space n)) Q ∧
    e = channelBlock (μ : Measure (Space n)) (ν : Measure (Space n)) g₁ g₂

/-- Centered laws using the full power budgets. -/
def Full (c : Channel) (g₁ g₂ : ℝ) (n : ℕ) (e : Block) : Prop :=
  ∃ (μ ν : ProbabilityMeasure (Space n)),
    Centered (μ : Measure (Space n)) c.P₁ ∧ Centered (ν : Measure (Space n)) c.P₂ ∧
    e = channelBlock (μ : Measure (Space n)) (ν : Measure (Space n)) g₁ g₂

def experiment (c : Channel) (g₁ g₂ : ℝ) : Experiment :=
  ⟨Realizes g₁ g₂, Admissible c g₁ g₂, Full c g₁ g₂⟩

/-- Translation invariance of the differential entropy integral. Translation
preserves volume and transports the Radon–Nikodym derivative almost everywhere. -/
theorem entropy_translate (a : E) (μ : Measure E) [IsProbabilityMeasure μ] :
    entropy (Measure.dirac a ∗ μ) = entropy μ := by
  have he := (measurableEmbedding_addLeft a).rnDeriv_map μ volume
  rw [map_add_left_eq_self volume a] at he
  rw [Measure.dirac_conv, entropy, entropy, ← integral_add_left_eq_self _ a]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [he] with x hx
  simp only [density, hx]

theorem law_shift (hM : 0 < M) (x : Fin M → E) (a : E) :
    law hM (fun i => a + x i) = Measure.dirac a ∗ law hM x := by
  rw [Measure.dirac_conv, map_law _ _ (by fun_prop)]

theorem noisy_shift (hM : 0 < M) (x : Fin M → E) (g : ℝ) (a : E) :
    noisy g (law hM (fun i => a + x i)) =
      Measure.dirac (g • a) ∗ noisy g (law hM x) := by
  rw [noisy, noisy, map_law _ _ (by fun_prop), map_law _ _ (by fun_prop)]
  simp_rw [smul_add]
  rw [law_shift, Measure.conv_assoc]

private theorem entropy_two_shifts (a b : E) (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    entropy ((Measure.dirac a ∗ μ) ∗ (Measure.dirac b ∗ ν)) = entropy (μ ∗ ν) := by
  rw [Measure.conv_assoc, entropy_translate, Measure.conv_comm μ, Measure.conv_assoc,
    entropy_translate, Measure.conv_comm ν]

/-- Removing any deterministic offset from either codebook leaves the entire
entropy record unchanged, even with signed cross gains. -/
theorem block_shift (hM : 0 < M) (hN : 0 < N) (x : Fin M → E) (y : Fin N → E)
    (g₁ g₂ : ℝ) (a b : E) :
    channelBlock (law hM (fun i => a + x i)) (law hN (fun j => b + y j)) g₁ g₂ =
    channelBlock (law hM x) (law hN y) g₁ g₂ := by
  have : IsProbabilityMeasure (noisy g₁ (law hM x)) := by unfold noisy; infer_instance
  have : IsProbabilityMeasure (noisy g₂ (law hN y)) := by unfold noisy; infer_instance
  rw [channelBlock, channelBlock, noisy_shift, noisy_shift, law_shift, law_shift, block, block,
    entropy_two_shifts, entropy_two_shifts, entropy_translate, entropy_translate]

theorem integrable_law {F : Type*} [NormedAddCommGroup F] (hM : 0 < M)
    (x : Fin M → E) (f : E → F) : Integrable f (law hM x) := by
  apply Integrable.smul_measure _ (ENNReal.inv_ne_top.mpr (by positivity))
  exact integrable_finsetSum_measure.mpr fun i _ => integrable_dirac (by simp)

theorem integral_law {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (hM : 0 < M) (x : Fin M → E) (f : E → F) :
    ∫ z, f z ∂(law hM x) = (M : ℝ)⁻¹ • ∑ i, f (x i) := by
  rw [law, integral_smul_measure, integral_finsetSum_measure (fun i _ => integrable_dirac (by simp))]
  simp [integral_dirac]

/-- Add this deterministic vector to every word to obtain a zero-mean codebook. -/
def offset (x : Fin M → E) : E := -((M : ℝ)⁻¹ • ∑ i, x i)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem sum_centered (hM : 0 < M) (x : Fin M → E) :
    ∑ i, (offset x + x i) = 0 := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, offset, smul_neg, smul_inv_smul₀ (by positivity), neg_add_cancel]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The energy removed by centering is exactly the message count times
the squared norm of the mean. -/
theorem energy_decomposition (hM : 0 < M) (x : Fin M → E) :
    ∑ i, ‖x i‖ ^ 2 = (∑ i, ‖offset x + x i‖ ^ 2) + M * ‖offset x‖ ^ 2 := by
  calc
    ∑ i, ‖x i‖ ^ 2 = ∑ i, ‖(offset x + x i) - offset x‖ ^ 2 := by simp
    _ = _ := by
      simp only [norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← sum_inner, sum_centered hM, inner_zero_left, mul_zero, sub_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The empirical input of the centered encoder has some exact per-coordinate
power between zero and the budget. -/
theorem centered_budget (hM : 0 < M) (hn : 0 < n) (x : Fin M → Fin n → ℝ) {P : ℝ}
    (hx : (∑ i, ∑ t, x i t ^ 2) ≤ M * (n * P)) :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ P ∧
      Centered (law hM (fun i => offset (word x) + word x i)) p := by
  let y := fun i => offset (word x) + word x i
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hraw : ∑ i, ‖word x i‖ ^ 2 ≤ M * (n * P) := by
    simpa only [EuclideanSpace.real_norm_sq_eq, word, WithLp.ofLp_toLp] using hx
  have hle : ∑ i, ‖y i‖ ^ 2 ≤ M * (n * P) := by
    rw [energy_decomposition hM] at hraw
    exact le_trans (le_add_of_nonneg_right (by positivity)) hraw
  refine ⟨(∑ i, ‖y i‖ ^ 2) / M / n, by positivity, ?_, integrable_law _ _ _, ?_,
    integrable_law _ _ _, ?_⟩
  · rw [div_le_iff₀ hn', div_le_iff₀ hM', mul_comm P, mul_comm _ (M : ℝ)]
    exact hle
  · rw [integral_law, sum_centered hM, smul_zero]
  · rw [integral_law, finrank_euclideanSpace_fin, smul_eq_mul]
    change (M : ℝ)⁻¹ * (∑ i, ‖y i‖ ^ 2) = (n : ℝ) * ((∑ i, ‖y i‖ ^ 2) / M / n)
    rw [mul_div_cancel₀ _ hn'.ne', div_eq_inv_mul]

variable {c : Channel} {g₁ g₂ : ℝ} {w : Trial}

/-- From a genuine finite trial and its two budget inequalities to the
admissible centered laws of the same dimension and exactly the same block. -/
theorem admissibility (hw : Realizes g₁ g₂ w) (hb : w.Budget c.P₁ c.P₂) :
    Admissible c g₁ g₂ w.n w.block := by
  obtain ⟨p, hp, hpc, hμ⟩ := centered_budget w.hm w.hn w.x₁ hb.1
  obtain ⟨q, hq, hqc, hν⟩ := centered_budget w.hk w.hn w.x₂ hb.2
  refine ⟨⟨law w.hm (fun i => offset (word w.x₁) + word w.x₁ i), inferInstance⟩,
    ⟨law w.hk (fun i => offset (word w.x₂) + word w.x₂ i), inferInstance⟩,
    p, q, hp, hpc, hq, hqc, hμ, hν, ?_⟩
  exact hw.block.trans (block_shift w.hm w.hk (word w.x₁) (word w.x₂) g₁ g₂
    (offset (word w.x₁)) (offset (word w.x₂))).symm

/-- The remaining comparison input, explicitly quantified over finite-dimensional
full-power laws. No decoder, Fano bound, or sum-rate assertion is part of it. -/
def Paths (c : Channel) (g₁ g₂ : ℝ) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (μ ν : ProbabilityMeasure (Space n)),
    Centered (μ : Measure (Space n)) c.P₁ → Centered (ν : Measure (Space n)) c.P₂ →
    ChannelLaw.Approximations (μ : Measure (Space n)) (ν : Measure (Space n)) c g₁ g₂

theorem full_facts (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    (h : Paths c g₁ g₂) (n : ℕ) (e : Block) (hn : 0 < n) (he : Full c g₁ g₂ n e) :
    Chord.BlockFacts c n e := by
  obtain ⟨μ, ν, hμ, hν, rfl⟩ := he
  have hf := ChannelLaw.centered_block_facts hg₁ hg₂ hμ hν (h n hn μ ν hμ hν)
  rw [finrank_euclideanSpace_fin] at hf
  exact hf

/-- Every measurable decision rule gives a normalized decoding table. -/
def decoder (x : Fin M → E) (y : Fin N → E) (g : ℝ)
    (f : E → Fin M) (hf : Measurable f) : Decoder M N where
  prob i k j :=
    ((stdGaussian E).map (fun z => f (x i + (g • y k + z)))).real {j}
  nonneg _ _ _ := measureReal_nonneg
  total i k := by
    have h : Measurable (fun z => f (x i + (g • y k + z))) := by fun_prop
    have : IsProbabilityMeasure ((stdGaussian E).map (fun z => f (x i + (g • y k + z)))) :=
      (Measure.isProbabilityMeasure_map_iff h.aemeasurable).mpr inferInstance
    simp

/-- Build a finite record directly from two encoders and two measurable
decision rules. The input budgets are checked separately. -/
def trial (hn : 0 < n) (hM : 0 < M) (hN : 0 < N)
    (x : Fin M → Fin n → ℝ) (y : Fin N → Fin n → ℝ) (g₁ g₂ : ℝ)
    (f₁ : Space n → Fin M) (f₂ : Space n → Fin N) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    Trial where
  n := n
  M := M
  N := N
  hn := hn
  hm := hM
  hk := hN
  x₁ := x
  x₂ := y
  d₁ := decoder (word x) (word y) g₂ f₁ hf₁
  d₂ := decoder (word y) (word x) g₁ f₂ hf₂
  block := channelBlock (law hM (word x)) (law hN (word y)) g₁ g₂

theorem trial_realizes (hn : 0 < n) (hM : 0 < M) (hN : 0 < N)
    (x : Fin M → Fin n → ℝ) (y : Fin N → Fin n → ℝ) (g₁ g₂ : ℝ)
    (f₁ : Space n → Fin M) (f₂ : Space n → Fin N) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    Realizes g₁ g₂ (trial hn hM hN x y g₁ g₂ f₁ f₂ hf₁ hf₂) :=
  ⟨rfl, ⟨f₁, hf₁, fun _ _ _ => rfl⟩, ⟨f₂, hf₂, fun _ _ _ => rfl⟩⟩


end
end TIN.PhysicalCode
