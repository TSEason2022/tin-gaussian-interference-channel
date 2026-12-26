import TIN.DeterministicKL
import TIN.EnvelopeReceiver
import TIN.ScoreReceiver

/-!
# The single-receiver comparison for general square-integrable laws

The proof of sufficiency uses finite-input envelopes as its only analytic
hypothesis, discharged below by the score estimates. The joint law of
X and Y is transported to a canonical space
and tensored with fresh standard Gaussian noise. This preserves the
conditional barycenter and conditional KL, and realizes the smoothed
observation for every finite conditional mean on the same space.
-/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace TIN.LemmaOne
noncomputable section

open KernelDPI ChannelLaw PartitionKL EnvelopeReceiver

variable {Ω Λ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [mE : MeasurableSpace E] [BorelSpace E] [StandardBorelSpace E]
    {m t k a : ℝ}

section Transfer
variable {μ : Measure Ω} {ν : Measure Λ}
    {X Y : Ω → E} {A W : Λ → E}

omit [StandardBorelSpace E] in
private theorem lp_transfer (hX : Measurable X) (hA : Measurable A)
    (he : ν.map A = μ.map X) (hi : MemLp X 2 μ) : MemLp A 2 ν := by
  have h : MemLp id 2 (μ.map X) :=
    (memLp_map_measure_iff (by fun_prop) hX.aemeasurable).mpr hi
  rw [← he] at h
  exact (memLp_map_measure_iff (by fun_prop) hA.aemeasurable).mp h

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- The conditional barycenter is a property of the joint law. -/
theorem transfer (hX : Measurable X) (hY : Measurable Y)
    (hA : Measurable A) (hW : Measurable W)
    (he : ν.map (fun z => (A z, W z)) = μ.map (fun z => (X z, Y z)))
    (hiX : MemLp X 2 μ) (hiY : MemLp Y 2 μ)
    (hbar : μ[Y | mE.comap X] =ᵐ[μ] X) :
    ν.map A = μ.map X ∧ ν.map W = μ.map Y ∧ MemLp A 2 ν ∧ MemLp W 2 ν ∧
    ν[W | mE.comap A] =ᵐ[ν] A ∧ cost ν A W t = cost μ X Y t := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have ha := congrArg Measure.fst he
  rw [Measure.fst_map_prodMk hA hW, Measure.fst_map_prodMk hX hY] at ha
  have hw := congrArg Measure.snd he
  rw [Measure.snd_map_prodMk hA hW, Measure.snd_map_prodMk hX hY] at hw
  have hiW := lp_transfer hY hW hw hiY
  refine ⟨ha, hw, lp_transfer hX hA ha hiX, hiW, ?_, ?_⟩
  · have hd : condDistrib W A ν = condDistrib Y X μ := by
      rw [condDistrib, condDistrib]
      congr 1
    have hi := (condExp_ae_eq_integral_condDistrib' hX
      (hiY.integrable (by norm_num))).symm.trans hbar
    have hf : Measurable (fun x => ∫ y, y ∂condDistrib Y X μ x) :=
      (StronglyMeasurable.integral_kernel (κ := condDistrib Y X μ)
        (show StronglyMeasurable (fun y : E => y) from stronglyMeasurable_id)).measurable
    have hmean : ∀ᵐ x ∂μ.map X, (∫ y, y ∂condDistrib Y X μ x) = x :=
      (ae_map_iff hX.aemeasurable (measurableSet_eq_fun hf measurable_id)).mpr hi
    rw [← ha] at hmean
    refine (condExp_ae_eq_integral_condDistrib' hA (hiW.integrable (by norm_num))).trans ?_
    rw [hd]
    exact ae_of_ae_map hA.aemeasurable hmean
  · have hh := congrArg (Measure.map (fun p : E × E => (p.1, p.2 - p.1))) he
    rw [Measure.map_map (by fun_prop) (hA.prodMk hW),
      Measure.map_map (by fun_prop) (hX.prodMk hY)] at hh
    rw [cost_eq_joint hA hW.aemeasurable, cost_eq_joint hX hY.aemeasurable, ha]
    exact congrArg (fun ρ => klDiv ρ ((μ.map X).prod (white E t))) hh

end Transfer

section Canonical

/-- Law of the pair tensored with a fresh, independent Gaussian. -/
def sampleLaw (ρ : Measure (E × E)) [IsProbabilityMeasure ρ] :
    ProbabilityMeasure ((E × E) × E) := ⟨ρ.prod (stdGaussian E), inferInstance⟩

def signal (p : (E × E) × E) := p.1.1

def observation (p : (E × E) × E) := p.1.2

variable (ρ : Measure (E × E)) [IsProbabilityMeasure ρ]

omit [StandardBorelSpace E] in
omit [BorelSpace E] in
theorem sampleLaw_joint :
    (sampleLaw ρ : Measure ((E × E) × E)).map (fun p => (signal p, observation p)) = ρ := by
  change (ρ.prod (stdGaussian E)).map Prod.fst = ρ
  rw [Measure.map_fst_prod, measure_univ, one_smul]

/-- Each quantized signal shares the same independent Gaussian. -/
theorem smooth {B : (E × E) × E → E}
    (hB : Measurable[mE.comap signal] B) :
    ((sampleLaw ρ).map (B + Prod.snd) : Measure E) =
      ((sampleLaw ρ).map B : Measure E) ∗ stdGaussian E := by
  obtain ⟨f,hf,rfl⟩ := hB.exists_eq_measurable_comp
  have hu : Measurable (f ∘ (Prod.fst : E × E → E)) := hf.comp measurable_fst
  have hx : ((sampleLaw ρ).map (f ∘ signal) : Measure E) =
      ρ.map (f ∘ Prod.fst) := by
    rw [ProbabilityMeasure.toMeasure_map]
    change (ρ.prod (stdGaussian E)).map ((f ∘ Prod.fst) ∘ Prod.fst) = _
    rw [← Measure.map_map hu measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  have h := Measure.map_prod_map ρ (stdGaussian E) hu measurable_id
  rw [Measure.map_id] at h
  rw [hx, Measure.conv, h, Measure.map_map (by fun_prop) (hu.prodMap measurable_id),
    ProbabilityMeasure.toMeasure_map]
  rfl

/-- Finite conditional means approximate the signal in the original
coupling with the output. The reference cost is finite in the limit
whenever the original output and conditional costs are finite. -/
theorem canonical_finite (env : FiniteEnvelopes E m t)
    (hm : 0 < m) (ht : 0 < t) (ht1 : t < 1) (hk : 0 < k) (ha : 1 ≤ a)
    (test : Sharp.scalarTest m t k a)
    (hiX : MemLp signal 2 (sampleLaw ρ : Measure ((E × E) × E)))
    (hiY : MemLp observation 2 (sampleLaw ρ : Measure ((E × E) × E)))
    (hbar : (sampleLaw ρ : Measure ((E × E) × E))[observation | mE.comap signal]
      =ᵐ[(sampleLaw ρ : Measure ((E × E) × E))] signal)
    (ho : klDiv ((sampleLaw ρ).map observation : Measure E) (white E (m + t)) ≠ ∞)
    (hc : cost (sampleLaw ρ : Measure ((E × E) × E)) signal observation t ≠ ∞) :
    let d := klDiv (((sampleLaw ρ).map signal : Measure E) ∗ stdGaussian E) (white E (1 + m))
    d ≠ ∞ ∧ a * d.toReal ≤
      (klDiv ((sampleLaw ρ).map observation : Measure E) (white E (m + t))).toReal +
        k * (cost (sampleLaw ρ : Measure ((E × E) × E)) signal observation t).toReal := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let M := sampleLaw ρ
  let ν := (M : Measure ((E × E) × E))
  have hX : Measurable (signal (E := E)) := measurable_fst.comp measurable_fst
  have hY : Measurable (observation (E := E)) := measurable_snd.comp measurable_fst
  let A (i : ℕ) := Quantize.A ν hX i
  have hmse (i : ℕ) := physical_cost_le ht hX hiX hiY hbar (Quantize.A_of_X _ hX i)
    ((Quantize.A_lp _ hX hiX i).sub hiX) hc
  have hfinite (i : ℕ) := env M (A i) observation (Quantize.measurable_A ν hX i)
    (Quantize.A_finite ν hX i) (Quantize.A_lp ν hX hiX i) hY hiY
    (Quantize.barycenter ν hX hbar i) ho (hmse i).1 a ha test.1
  have hlim := Endpoint.arbitrary_input M (X := signal) (A := A)
    (Q := reference E (1 + m)) (out := (klDiv (M.map observation : Measure E)
      (white E (m + t))).toReal) (cond := (cost ν signal observation t).toReal)
    (cost := fun i => (cost ν (A i) observation t).toReal)
    (Quantize.measurable_A ν hX) measurable_snd
    (fun i => (Quantize.A_lp ν hX hiX i).sub hiX) (Quantize.mse ν hX hiX)
    (zero_lt_one.trans_le ha) hk.le ht ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    (fun i => by
      have he : M.map (A i + Prod.snd) =
          (⟨(M.map (A i) : Measure E) ∗ stdGaussian E, inferInstance⟩ : ProbabilityMeasure E) :=
        ProbabilityMeasure.toMeasure_injective (smooth ρ (Quantize.A_of_X ν hX i))
      rw [he]
      exact Comparison.finite_input_of_envelope hm ht ht1 ha hk test
        ENNReal.toReal_nonneg (hfinite i))
    (fun i => (hmse i).2) (Endpoint.lowerSemicontinuous_D _)
  unfold Endpoint.D at hlim
  dsimp only [M] at hlim
  rw [smooth ρ (Measurable.of_comap_le le_rfl)] at hlim
  exact hlim

end Canonical

section General
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → E}

/-- Transfer the finite-cost comparison back to the given sample space. -/
theorem finite (env : FiniteEnvelopes E m t) (hm : 0 < m) (ht : 0 < t) (ht1 : t < 1)
    (hk : 0 < k) (ha : 1 ≤ a) (test : Sharp.scalarTest m t k a)
    (hX : Measurable X) (hY : Measurable Y) (hiX : MemLp X 2 μ) (hiY : MemLp Y 2 μ)
    (hbar : μ[Y | mE.comap X] =ᵐ[μ] X)
    (ho : klDiv (μ.map Y) (white E (m + t)) ≠ ∞) (hc : cost μ X Y t ≠ ∞) :
    let d := klDiv ((μ.map X) ∗ stdGaussian E) (white E (1 + m))
    d ≠ ∞ ∧ a * d.toReal ≤
      (klDiv (μ.map Y) (white E (m + t))).toReal + k * (cost μ X Y t).toReal := by
  let ρ := μ.map (fun z => (X z, Y z))
  have : IsProbabilityMeasure ρ := by unfold ρ; infer_instance
  obtain ⟨hx, hy, hiA, hiW, hb, he⟩ := transfer (t := t) (A := signal) (W := observation) hX hY
    (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst)
    (sampleLaw_joint ρ) hiX hiY hbar
  have h := canonical_finite ρ env hm ht ht1 hk ha test hiA hiW hb
  dsimp only at h
  simp only [ProbabilityMeasure.toMeasure_map] at h
  rw [hx, hy, he] at h
  exact h ho hc

/-- The extended-real inequality includes singular outputs and infinite
conditional cost. In either case its right-hand side is infinite. -/
theorem of_finite_envelopes (env : FiniteEnvelopes E m t)
    (hm : 0 < m) (ht : 0 < t) (ht1 : t < 1) (hk : 0 < k) (ha : 1 ≤ a)
    (test : Sharp.scalarTest m t k a)
    (hX : Measurable X) (hY : Measurable Y) (hiX : MemLp X 2 μ) (hiY : MemLp Y 2 μ)
    (hbar : μ[Y | mE.comap X] =ᵐ[μ] X) :
    ENNReal.ofReal a * klDiv ((μ.map X) ∗ stdGaussian E) (white E (1 + m)) ≤
      klDiv (μ.map Y) (white E (m + t)) + ENNReal.ofReal k * cost μ X Y t := by
  by_cases ho : klDiv (μ.map Y) (white E (m + t)) = ∞
  · rw [ho, top_add]
    exact le_top
  by_cases hc : cost μ X Y t = ∞
  · rw [hc, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hk).ne', add_top]
    exact le_top
  obtain ⟨hd, hle⟩ := finite env hm ht ht1 hk ha test hX hY hiX hiY hbar ho hc
  have hkc := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc (a := ENNReal.ofReal k)
  apply (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hd)
    (ENNReal.add_ne_top.mpr ⟨ho, hkc⟩)).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (zero_le_one.trans ha),
    ENNReal.toReal_add ho hkc, ENNReal.toReal_mul, ENNReal.toReal_ofReal hk.le]
  exact hle

end General

open PhysicalCode

/-- Sufficiency of the two scalar tests on arbitrary probability spaces. -/
theorem sufficient (env : Envelopes) {n : ℕ} (hn : 0 < n)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → Space n}
    (hm : 0 < m) (ht : 0 < t) (ht1 : t < 1) (hk : 0 < k) (ha : 1 ≤ a)
    (test : Sharp.scalarTest m t k a)
    (hX : Measurable X) (hY : Measurable Y) (hiX : MemLp X 2 μ) (hiY : MemLp Y 2 μ)
    (hbar : μ[Y | (inferInstance : MeasurableSpace (Space n)).comap X] =ᵐ[μ] X) :
    ENNReal.ofReal a * klDiv ((μ.map X) ∗ stdGaussian (Space n)) (white (Space n) (1 + m)) ≤
      klDiv (μ.map Y) (white (Space n) (m + t)) + ENNReal.ofReal k * cost μ X Y t :=
  of_finite_envelopes (env n hn m t hm ht ht1) hm ht ht1 hk ha test hX hY hiX hiY hbar

/-- The comparison for every pair in a fixed dimension, with no prescribed
distribution of the input or independence assumption on the residual. -/
def Universal (n : ℕ) (m t k a : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → Space n}, Measurable X → Measurable Y → MemLp X 2 μ → MemLp Y 2 μ →
    μ[Y | (inferInstance : MeasurableSpace (Space n)).comap X] =ᵐ[μ] X →
    ENNReal.ofReal a * klDiv ((μ.map X) ∗ stdGaussian (Space n)) (white (Space n) (1 + m)) ≤
      klDiv (μ.map Y) (white (Space n) (m + t)) + ENNReal.ofReal k * cost μ X Y t

/-- Necessity uses only constant signals and translated Gaussian outputs. -/
theorem necessary {n : ℕ} (hn : 0 < n) (hm : 0 < m) (ht : 0 < t)
    (hk : 0 < k) (ha : 1 ≤ a) (h : Universal n m t k a) : Sharp.scalarTest m t k a := by
  apply DeterministicKL.necessary hn hm ht hk (zero_le_one.trans ha)
  intro μ _ X Y hX hY hiX hiY hbar
  exact h hX hY hiX hiY hbar

/-- Conditional on finite-input envelopes, the scalar characterization
already holds separately in each positive dimension. -/
theorem fixed_dim_iff (env : Envelopes) {n : ℕ} (hn : 0 < n)
    (hm : 0 < m) (ht : 0 < t) (ht1 : t < 1) (hk : 0 < k) (ha : 1 ≤ a) :
    Universal n m t k a ↔ Sharp.scalarTest m t k a := by
  refine ⟨necessary hn hm ht hk ha, ?_⟩
  intro test Ω _ μ _ X Y
  exact sufficient env hn hm ht ht1 hk ha test

/-- Lemma 1 with a single analytic hypothesis on finite-input envelopes. -/
theorem all_dimensions_iff (env : Envelopes) (hm : 0 < m) (ht : 0 < t) (ht1 : t < 1)
    (hk : 0 < k) (ha : 1 ≤ a) :
    (∀ n : ℕ, 0 < n → Universal n m t k a) ↔ Sharp.scalarTest m t k a :=
  ⟨fun h => necessary one_pos hm ht hk ha (h 1 one_pos),
    fun test _ hn => (fixed_dim_iff env hn hm ht ht1 hk ha).mpr test⟩

/-- Sufficiency in an arbitrary finite-dimensional real inner product space,
with no envelope premise and no restriction on the underlying probability space. -/
theorem comparison {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → E}
    (hm : 0 < m) (ht : 0 < t) (ht1 : t < 1) (hk : 0 < k) (ha : 1 ≤ a)
    (test : Sharp.scalarTest m t k a)
    (hX : Measurable X) (hY : Measurable Y) (hiX : MemLp X 2 μ) (hiY : MemLp Y 2 μ)
    (hbar : μ[Y | mE.comap X] =ᵐ[μ] X) :
    ENNReal.ofReal a * klDiv ((μ.map X) ∗ stdGaussian E) (white E (1 + m)) ≤
      klDiv (μ.map Y) (white E (m + t)) + ENNReal.ofReal k * cost μ X Y t :=
  of_finite_envelopes (ScoreReceiver.finite (stdOrthonormalBasis ℝ E) m t hm ht ht1)
    hm ht ht1 hk ha test hX hY hiX hiY hbar

/-- The comparison holds for all square-integrable martingale pairs in
any single fixed positive dimension exactly under the two scalar tests. -/
theorem fixed_dimension {n : ℕ} (hn : 0 < n)
    (hm : 0 < m) (ht : 0 < t) (ht1 : t < 1) (hk : 0 < k) (ha : 1 ≤ a) :
    Universal n m t k a ↔
      a ≤ (1 + m) / (m + t) ∧ a * Sharp.h0 m ≤ Sharp.H m t k :=
  fixed_dim_iff ScoreReceiver.envelopes hn hm ht ht1 hk ha

/-- Lemma 1. The same two coefficients work in every positive dimension
and on every probability space exactly under the slope and intercept tests.
Smoothing is convolution with an independent standard Gaussian. -/
theorem characterization (hm : 0 < m) (ht : 0 < t) (ht1 : t < 1)
    (hk : 0 < k) (ha : 1 ≤ a) :
    (∀ n : ℕ, 0 < n → Universal n m t k a) ↔
      a ≤ (1 + m) / (m + t) ∧ a * Sharp.h0 m ≤ Sharp.H m t k :=
  all_dimensions_iff ScoreReceiver.envelopes hm ht ht1 hk ha

end
end TIN.LemmaOne
