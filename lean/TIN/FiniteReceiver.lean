import TIN.ChannelLaw
import TIN.PartitionKL
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Basic

/-!
# From finite input realizations to the physical receiver

The sample contains the transmitted vector, fresh Gaussian noise for the
reference observation, and an independent incoming disturbance. Both the
received signal and the intended input are scaled by the signed outgoing
gain. Finite quantization only changes the input, leaving the output fixed.
-/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace TIN.FiniteReceiver
noncomputable section
open KernelDPI ChannelLaw EntropyKL

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [mE : MeasurableSpace E] [BorelSpace E]
  {μ V : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure V]
  {g v P B : ℝ}

/-- Scaling the observation and its reference by the same nonzero gain
preserves KL, also for a negative gain or an infinite original divergence. -/
theorem kl_scale (μ : Measure E) [IsProbabilityMeasure μ] (hg : g ≠ 0) (hv : 0 ≤ v) :
    klDiv (μ.map (fun x => g • x)) (white E (g ^ 2 * v)) = klDiv μ (white E v) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hw : (white E v).map (fun x => g • x) = white E (g ^ 2 * v) := by
    apply Measure.ext_of_charFun
    funext x
    rw [charFun_map_smul, charFun_white hv, charFun_white (mul_nonneg (sq_nonneg g) hv),
      norm_smul, Real.norm_eq_abs, ← Complex.ofReal_pow, mul_pow, sq_abs]
    push_cast
    congr 1
    ring
  rw [← hw]
  refine le_antisymm (klDiv_map_le _ _ (by fun_prop)) ?_
  have h := klDiv_map_le (μ.map (fun x => g • x)) ((white E v).map (fun x => g • x))
    (show Measurable (fun x : E => g⁻¹ • x) by fun_prop)
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)] at h
  simpa only [Function.comp_def, smul_smul, inv_mul_cancel₀ hg, one_smul,
    show (fun x : E => x) = id from rfl, Measure.map_id] using h

/-- Attach the incoming disturbance to the reference-observation sample. -/
def experiment (μ V : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure V] :
    ProbabilityMeasure ((E × E) × E) :=
  ⟨((sample μ : Measure (E × E)).prod V), inferInstance⟩

def X (g : ℝ) (p : (E × E) × E) : E := signal g p.1
def Z (p : (E × E) × E) : E := p.1.2
def Y (g : ℝ) (p : (E × E) × E) : E := X g p + g • p.2

omit [FiniteDimensional ℝ E] in
@[fun_prop] theorem measurable_X (g : ℝ) : Measurable (X (E := E) g) := by
  unfold X signal
  fun_prop

@[fun_prop] theorem measurable_Y (g : ℝ) : Measurable (Y (E := E) g) := by
  unfold Y
  fun_prop

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
@[fun_prop] theorem measurable_Z : Measurable (Z (E := E)) := by unfold Z; fun_prop

omit [IsProbabilityMeasure μ] in
private theorem map_fst {A D F : Type*} [MeasurableSpace A] [MeasurableSpace D]
    [MeasurableSpace F] (ρ : Measure A) (ν : Measure D) [IsProbabilityMeasure ν]
    {f : A → F} (hf : Measurable f) :
    (ρ.prod ν).map (fun p => f p.1) = ρ.map f := by
  rw [← show f ∘ Prod.fst = fun p : A × D => f p.1 from rfl,
    ← Measure.map_map hf measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]

theorem map_signal (μ V : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure V] (g : ℝ) :
    (experiment μ V : Measure ((E × E) × E)).map (X g) = μ.map (fun x => g • x) := by
  change ((μ.prod (stdGaussian E)).prod V).map (fun p => g • p.1.1) = _
  rw [map_fst _ _ (show Measurable (fun p : E × E => g • p.1) by fun_prop),
    map_fst _ _ (show Measurable (fun x : E => g • x) by fun_prop)]

theorem map_output (μ V : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure V] (g : ℝ) :
    (experiment μ V : Measure ((E × E) × E)).map (Y g) = (μ ∗ V).map (fun x => g • x) := by
  have h := Measure.map_prod_map (μ.prod (stdGaussian E)) V measurable_fst measurable_id
  rw [Measure.map_fst_prod, measure_univ, one_smul, Measure.map_id] at h
  rw [Measure.conv, h, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, smul_add]
  rfl

/-- Square integrability and the conditional-mean constraint for the
actual receiver, before any discretization. -/
theorem physical_moments (hμ : Centered μ P) (hV : Centered V B) (g : ℝ) :
    let ρ := (experiment μ V : Measure ((E × E) × E))
    MemLp (X g) 2 ρ ∧ MemLp (Y g) 2 ρ ∧ ρ[Y g | mE.comap (X g)] =ᵐ[ρ] X g := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let ρ := (experiment μ V : Measure ((E × E) × E))
  let N (p : (E × E) × E) := g • p.2
  have hN : Measurable N := by unfold N; fun_prop
  have h₁ : MemLp (fun x : E => x) 2 μ :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr hμ.second
  have h₂ : MemLp (fun x : E => x) 2 V :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr hV.second
  have hx : MemLp (X g) 2 ρ := ((h₁.const_smul g).comp_fst (stdGaussian E)).comp_fst V
  have hn : MemLp N 2 ρ := (h₂.const_smul g).comp_snd _
  have hind : IndepFun (X g) N ρ :=
    indepFun_prod (show Measurable (signal (E := E) g) by unfold signal; fun_prop)
      (show Measurable (fun x : E => g • x) by fun_prop)
  have he : ρ[N | mE.comap (X g)] =ᵐ[ρ] fun _ => ∫ p, N p ∂ρ :=
    condExp_indep_eq hN.comap_le (measurable_X g).comap_le
      (Measurable.of_comap_le le_rfl).stronglyMeasurable hind.symm
  have hz : (∫ p, N p ∂ρ) = 0 := by
    change (∫ p, g • p.2 ∂(μ.prod (stdGaussian E)).prod V) = 0
    rw [integral_fun_snd (fun x : E => g • x), integral_smul, hV.mean, smul_zero, smul_zero]
  have hself := condExp_of_stronglyMeasurable (measurable_X g).comap_le
    (Measurable.of_comap_le le_rfl).stronglyMeasurable (hx.integrable (by norm_num))
  refine ⟨hx, hx.add hn, (condExp_add (hx.integrable (by norm_num))
    (hn.integrable (by norm_num)) _).trans ?_⟩
  rw [hself]
  filter_upwards [he] with p hp
  simp only [Pi.add_apply, hp, hz, add_zero]

/-- Removing the scaled input from the output leaves a scaled copy
of the independent incoming disturbance. -/
theorem map_signal_residual (μ V : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure V]
    (g : ℝ) :
    (experiment μ V : Measure ((E × E) × E)).map (fun p => (X g p, Y g p - X g p)) =
      (μ.map (fun y => g • y)).prod (V.map (fun y => g • y)) := by
  have h := Measure.map_prod_map (μ.prod (stdGaussian E)) V
    (show Measurable (signal (E := E) g) by unfold signal; fun_prop)
    (show Measurable (fun y : E => g • y) by fun_prop)
  have hm : (μ.prod (stdGaussian E)).map (signal g) = μ.map (fun y => g • y) :=
    map_fst _ _ (by fun_prop)
  rw [hm] at h
  simp only [Y, add_sub_cancel_left]
  exact h.symm

/-- The independent reference noise stays independent of every finite
quantizer of X. No independence between the quantizer and Y is imposed. -/
theorem reference_law (μ V : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure V]
    {A : (E × E) × E → E} (hA : Measurable[mE.comap (X g)] A) :
    ((experiment μ V).map (A + Z) : Measure E) =
      ((experiment μ V).map A : Measure E) ∗ stdGaussian E := by
  obtain ⟨f, hf, rfl⟩ := hA.exists_eq_measurable_comp
  let F : E → E := fun y => f (g • y)
  have hF : Measurable F := hf.comp (by fun_prop)
  have he : ((experiment μ V).map (f ∘ X g) : Measure E) = μ.map F := by
    rw [ProbabilityMeasure.toMeasure_map, ← Measure.map_map hf (measurable_X g),
      map_signal, Measure.map_map hf (by fun_prop)]
    rfl
  have h := Measure.map_prod_map μ (stdGaussian E) hF measurable_id
  rw [Measure.map_id] at h
  rw [he, Measure.conv, h, Measure.map_map (by fun_prop) (by fun_prop),
    ProbabilityMeasure.toMeasure_map]
  exact map_fst (μ.prod (stdGaussian E)) V
    (show Measurable (fun p : E × E => F p.1 + p.2) by fun_prop)

variable [StandardBorelSpace E]

/-- The initial conditional cost is the disturbance deficit on the
unscaled physical channel. The product factor cancels from KL. -/
theorem cost_eq (μ V : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure V]
    (hg : g ≠ 0) (hB : 0 ≤ B) :
    PartitionKL.cost (experiment μ V : Measure ((E × E) × E)) (X g) (Y g) (g ^ 2 * B) =
      klDiv V (white E B) := by
  rw [PartitionKL.cost_eq_joint (measurable_X g) (measurable_Y g).aemeasurable,
    map_signal_residual, map_signal]
  have he := PartitionKL.kl_compProd (μ.map (fun x => g • x))
    (Kernel.const E (V.map (fun x => g • x))) (Kernel.const E (white E (g ^ 2 * B)))
  rw [Measure.compProd_const, Measure.compProd_const] at he
  simpa only [Kernel.const_apply, lintegral_const, measure_univ, mul_one, kl_scale V hg hB]
    using he

/-- A finite-input path has the actual output KL and conditional noise
cost. The only input required to have finite range is A. -/
def FinitePaths (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [mE : MeasurableSpace E] [BorelSpace E] [StandardBorelSpace E]
    (m v : ℝ) : Prop :=
  ∀ (M : ProbabilityMeasure ((E × E) × E)) (A W : (E × E) × E → E),
    Measurable A → (Set.range A).Finite → MemLp A 2 (M : Measure _) → Measurable W →
    MemLp W 2 (M : Measure _) → (M : Measure _)[W | mE.comap A] =ᵐ[(M : Measure _)] A →
    klDiv (M.map W : Measure E) (white E (m + v)) ≠ ∞ →
    PartitionKL.cost (M : Measure _) A W v ≠ ∞ →
    ∀ a, 1 ≤ a → a ≤ (1 + m) / (m + v) →
      Comparison.Realized
        (⟨(M.map A : Measure E) ∗ stdGaussian E, inferInstance⟩ : ProbabilityMeasure E)
        (reference E (1 + m)) m v a (divWhite (M.map W : Measure E) (m + v))
        (PartitionKL.cost (M : Measure _) A W v).toReal

omit [StandardBorelSpace E] in
/-- The quantizers factor through the transmitted signal. Their laws with
the reference observation and the mean square errors are unchanged when
we remove the auxiliary disturbance from the sample space. -/
theorem project_approx {Q : ProbabilityMeasure E} {m τ out noise : ℝ}
    (p : Comparison.Approximation (experiment μ V) (X g) Z Q m τ out noise)
    (ha : ∀ n, Measurable[mE.comap (X g)] (p.A n)) :
    Nonempty (Comparison.Approximation (sample μ) (signal g) Prod.snd Q m τ out noise) := by
  let A (i : ℕ) (z : E × E) := p.A i (z, 0)
  have hm (i : ℕ) : Measurable (A i) :=
    (p.meas i).comp (show Measurable (fun z : E × E => (z, (0 : E))) by fun_prop)
  have hlift (i : ℕ) : p.A i = fun w => A i w.1 := by
    obtain ⟨f, _, hf⟩ := (ha i).exists_eq_measurable_comp
    unfold A
    rw [hf]
    rfl
  have hδ (i : ℕ) :
      (∫ w, ‖p.A i w - X g w‖ ^ 2 ∂(experiment μ V : Measure ((E × E) × E))) =
      ∫ z, ‖A i z - signal g z‖ ^ 2 ∂(sample μ : Measure _) := by
    rw [hlift i]
    simpa only [probReal_univ, one_smul] using!
      (integral_fun_fst (μ := (sample μ : Measure _)) (ν := V)
        (fun z => ‖A i z - signal g z‖ ^ 2))
  refine ⟨A, p.cost, hm, ?_, ?_, p.nonneg, ?_, ?_⟩
  · intro i
    have hi := (memLp_two_iff_integrable_sq_norm (p.lp i).aestronglyMeasurable).mp (p.lp i)
    rw [hlift i] at hi
    apply (memLp_two_iff_integrable_sq_norm ((hm i).sub
      (show Measurable (signal (E := E) g) by unfold signal; fun_prop)).aestronglyMeasurable).mpr
    exact Integrable.of_comp_fst (ν := V) hi (NeZero.ne V)
  · have h := p.mse
    simp_rw [hδ] at h
    exact h
  · intro i
    rw [← hδ i]
    exact p.change i
  · intro i a ha₁ ha₂
    have hmap : (experiment μ V).map (p.A i + Z) = (sample μ).map (A i + Prod.snd) := by
      rw [hlift i]
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
      simp only [Pi.add_def, Z]
      exact map_fst (sample μ : Measure (E × E)) V
        (f := fun z : E × E => A i z + z.2) ((hm i).add measurable_snd)
    rw [← hmap]
    exact p.path i a ha₁ ha₂

/-- A receiver with a centered independent disturbance of density at most
one requires only finite-input realizations. This condition on the density
holds automatically for interference plus standard Gaussian noise. -/
theorem rowData_of_finite (hμ : Centered μ P) (hV : Centered V B) (hP : 0 ≤ P)
    (hB : 0 < B) (hle : V ≤ volume)
    (hp : 0 < g ^ 2 * P → 0 < g ^ 2 * B → g ^ 2 * B < 1 →
      FinitePaths E (g ^ 2 * P) (g ^ 2 * B)) :
    RowData μ g (g ^ 2 * P) (g ^ 2 * B) (μ ∗ V) V (P + B) B := by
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
      Comparison.Realized (M.map (A + Z)) (reference E (1 + m)) m τ a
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
  let p := PartitionKL.approximation_of_finite M (measurable_X g) hx hy hmean hf ht hpath
  have hr := project_approx p (fun n => Quantize.A_of_X _ (measurable_X g) n)
  rw [hc] at hr
  exact hr

open Deficits

variable {c : Channel} {g₁ g₂ : ℝ} {ν : Measure E} [IsProbabilityMeasure ν]

/-- The physical channel supplies the perturbation and cost estimates
for both receivers, including arbitrary square-integrable inputs. -/
theorem approximations (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    (hμ : Centered μ c.P₁) (hν : Centered ν c.P₂)
    (hp : ∀ m v : ℝ, 0 < m → 0 < v → v < 1 → FinitePaths E m v) :
    Approximations μ ν c g₁ g₂ := by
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
  · rw [← hg₁]
    exact rowData_of_finite hμ hV₁ c.hp₁ c.B₁_pos hle₁ (hp _ _)
  · rw [← hg₂]
    exact rowData_of_finite hν hV₂ c.hp₂ c.B₂_pos hle₂ (hp _ _)

/-- The only analytic hypothesis in the block facts is a finite-input
path. The remaining inputs may be continuous, discrete, or mixed. -/
theorem centered_block_facts (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    (hμ : Centered μ c.P₁) (hν : Centered ν c.P₂)
    (hp : ∀ m v : ℝ, 0 < m → 0 < v → v < 1 → FinitePaths E m v) :
    Chord.BlockFacts c (Module.finrank ℝ E) (channelBlock μ ν g₁ g₂) :=
  ChannelLaw.centered_block_facts hg₁ hg₂ hμ hν (approximations hg₁ hg₂ hμ hν hp)

/-- The scalar certificate and finite paths suffice at every block length. -/
theorem centered_block_bound (hu : Chord.Uniform c)
    (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    (hμ : Centered μ c.P₁) (hν : Centered ν c.P₂)
    (hp : ∀ m v : ℝ, 0 < m → 0 < v → v < 1 → FinitePaths E m v) :
    (channelBlock μ ν g₁ g₂).sumI ≤ Module.finrank ℝ E * c.rate :=
  ChannelLaw.centered_block_bound hu hg₁ hg₂ hμ hν (approximations hg₁ hg₂ hμ hν hp)

end
end TIN.FiniteReceiver
