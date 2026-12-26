import TIN.Padding
import TIN.PhysicalCode
import TIN.Symmetric

/-!
# Raising both powers at fixed symmetric gains

The same operation is applied independently to the two input laws. At each
receiver the entire disturbance is simply rescaled. The output is rescaled
and convolved with a fresh Gaussian. The resulting comparison of the actual
entropy deficits propagates any strict block improvement to higher powers.
-/

namespace TIN.ThresholdShift

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open Deficits EntropyKL KernelDPI PhysicalCode TIN.Symmetric
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {a d V P Q g g₁ g₂ : ℝ}

/-- Scale by a and add an independent Gaussian of variance d. -/
def shift (a d : ℝ) (μ : Measure E) : Measure E :=
  μ.map (fun x ↦ a • x) ∗ white E d

instance shift_probability (a d : ℝ) (μ : Measure E) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (shift a d μ) := by
  unfold shift
  infer_instance

/-- The operation preserves centering and uses the stated power exactly. -/
theorem centered_shift {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : Centered μ P) (hd : 0 ≤ d) (ha : a ^ 2 * P + d = Q) :
    Centered (shift a d μ) Q := by
  rw [← ha]
  exact (hμ.scale a).conv (Padding.centered_white hd)

private theorem scale_conv (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (a : ℝ) :
    (μ ∗ ν).map (fun x ↦ a • x) =
      μ.map (fun x ↦ a • x) ∗ ν.map (fun x ↦ a • x) :=
  Measure.map_conv_continuousLinearMap (a • ContinuousLinearMap.id ℝ E)

/-- For either sign of the cross gain the two sources of Gaussian noise in
the new disturbance combine to give just the rescaled old noise. -/
theorem disturbance_law (μ : Measure E) [IsProbabilityMeasure μ]
    (ha : 0 ≤ a) (hd : 0 ≤ d) (h : 1 + g ^ 2 * d = a ^ 2) :
    noisy g (shift a d μ) = (noisy g μ).map (fun x ↦ a • x) := by
  have hw := Padding.noisy_white (E := E) hd g
  rw [h] at hw
  conv_rhs at hw => rw [white, Real.sqrt_sq ha]
  unfold noisy at hw ⊢
  rw [shift, scale_conv, Measure.conv_assoc, hw, scale_conv,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, smul_smul, mul_comm g a]

/-- Consequently the new output is obtained by applying the same shift
to the old output law. -/
theorem output_law (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ha : 0 ≤ a) (hd : 0 ≤ d) (h : 1 + g ^ 2 * d = a ^ 2) :
    shift a d μ ∗ noisy g (shift a d ν) = shift a d (μ ∗ noisy g ν) := by
  have : IsProbabilityMeasure (noisy g ν) := by unfold noisy; infer_instance
  rw [disturbance_law ν ha hd h, shift, shift, scale_conv, Measure.conv_assoc,
    Measure.conv_assoc, Measure.conv_comm (white E d)]

omit [FiniteDimensional ℝ E] in
/-- Simultaneously scaling the law and its white reference leaves the
normalized observation unchanged. -/
theorem normalize_scale (μ : Measure E) (ha : 0 < a) :
    (μ.map (fun x ↦ a • x)).map (fun x ↦ (Real.sqrt (a ^ 2 * V))⁻¹ • x) =
      μ.map (fun x ↦ (Real.sqrt V)⁻¹ • x) := by
  rw [Measure.map_map (by fun_prop) (by fun_prop), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq ha.le]
  simp [Function.comp_def, smul_smul, ha.ne']

theorem divWhite_scale (μ : Measure E) [IsProbabilityMeasure μ] (ha : 0 < a) (hV : 0 < V) :
    divWhite (μ.map (fun x ↦ a • x)) (a ^ 2 * V) = divWhite μ V := by
  rw [divWhite, divWhite, ← normalize_klDiv _ (mul_pos (pow_pos ha 2) hV),
    normalize_scale μ ha, normalize_klDiv μ hV]

variable (E) in
private def kernel (a d : ℝ) : Kernel E E :=
  (Kernel.id ×ₖ Kernel.const E (white E d)).map (fun p : E × E ↦ a • p.1 + p.2)

private instance kernel_markov (a d : ℝ) : IsMarkovKernel (kernel E a d) :=
  Kernel.IsMarkovKernel.map _ (by fun_prop)

private theorem kernel_comp (μ : Measure E) [IsProbabilityMeasure μ] (a d : ℝ) :
    kernel E a d ∘ₘ μ = shift a d μ := by
  rw [kernel, ← Measure.map_comp _ _ (by fun_prop),
    ← Measure.compProd_eq_comp_prod, Measure.compProd_const, shift, Measure.conv]
  conv_rhs => arg 2; arg 2; rw [← Measure.map_id (μ := white E d)]
  rw [Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- The same Gaussian kernel carries the comparison law to the new white
reference. Finiteness is derived at the old output before taking real KL. -/
theorem divWhite_shift_le {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : Matched μ V) (hV : 0 < V) (ha : 0 ≤ a) (hd : 0 ≤ d) :
    divWhite (shift a d μ) (a ^ 2 * V + d) ≤ divWhite μ V := by
  have hw : kernel E a d ∘ₘ white E V = white E (a ^ 2 * V + d) := by
    rw [kernel_comp, shift, ← Padding.white_conv (by positivity : 0 ≤ a ^ 2 * V) hd,
      white, Measure.map_map (by fun_prop) (by fun_prop)]
    simp only [white,
      Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha, Function.comp_def, smul_smul]
  exact (finite_dpi (kernel E a d) (kernel_comp μ a d) hw (klDiv_matched hV hμ).1).2

/-- The scale factor is the ratio of disturbance standard deviations. -/
def factor (g P Q : ℝ) : ℝ := Real.sqrt ((1 + g ^ 2 * Q) / (1 + g ^ 2 * P))

/-- The fresh independent noise power in each new input. -/
def added (g P Q : ℝ) : ℝ := (Q - P) / (1 + g ^ 2 * P)

theorem parameters (g : ℝ) (hP : 0 ≤ P) (hPQ : P ≤ Q) :
    let a := factor g P Q
    let d := added g P Q
    0 < a ∧ 0 ≤ d ∧ a ^ 2 * P + d = Q ∧ 1 + g ^ 2 * d = a ^ 2 ∧
      1 + g ^ 2 * Q = a ^ 2 * (1 + g ^ 2 * P) := by
  have hQ := hP.trans hPQ
  have hb : 0 < 1 + g ^ 2 * P := by positivity
  dsimp only [factor, added]
  rw [Real.sq_sqrt (by positivity)]
  refine ⟨by positivity, div_nonneg (sub_nonneg.mpr hPQ) hb.le, ?_, ?_, ?_⟩
  all_goals field_simp
  all_goals ring

private instance noisy_probability (g : ℝ) (μ : Measure E) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (noisy g μ) := by
  unfold noisy
  infer_instance

/-- Comparison of the four physical entropy deficits for arbitrary centered
laws in a common Euclidean space. The disturbance indices are transmitter
indices, so the first output contains the second transmitter's disturbance. -/
theorem channel_shift {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hg₁ : g₁ ^ 2 = g ^ 2) (hg₂ : g₂ ^ 2 = g ^ 2)
    (hP : 0 < P) (hPQ : P < Q) (hμ : Centered μ P) (hν : Centered ν P) :
    let c := channel g P hP
    let c' := channel g Q (hP.trans hPQ)
    let n := Module.finrank ℝ E
    let μ' := shift (factor g P Q) (added g P Q) μ
    let ν' := shift (factor g P Q) (added g P Q) ν
    let e := channelBlock μ ν g₁ g₂
    let e' := channelBlock μ' ν' g₁ g₂
    Centered μ' Q ∧ Centered ν' Q ∧
      F₁ c' n e' = F₁ c n e ∧ F₂ c' n e' = F₂ c n e ∧
      E₁ c' n e' ≤ E₁ c n e ∧ E₂ c' n e' ≤ E₂ c n e := by
  intro c c' n μ' ν' e e'
  let a := factor g P Q
  let d := added g P Q
  obtain ⟨ha, hd, hp, hv, hb⟩ := parameters g hP.le hPQ.le
  have hμ' : Centered μ' Q := centered_shift hμ hd hp
  have hν' : Centered ν' Q := centered_shift hν hd hp
  have hv₁ : 1 + g₁ ^ 2 * d = a ^ 2 := by rw [hg₁]; exact hv
  have hv₂ : 1 + g₂ ^ 2 * d = a ^ 2 := by rw [hg₂]; exact hv
  have hB : c'.B₁ = a ^ 2 * c.B₁ := hb
  have hS : c'.S₁ = a ^ 2 * c.S₁ + d := by
    change Q + c'.B₁ = a ^ 2 * (P + c.B₁) + d
    rw [hB, mul_add, add_right_comm, show a ^ 2 * P + d = Q from hp]
  have hB₂ : c'.B₂ = a ^ 2 * c.B₂ := hB
  have hS₂ : c'.S₂ = a ^ 2 * c.S₂ + d := hS
  obtain ⟨y₁, y₂, v₁, v₂⟩ := channel_matched (c := c) hg₁ hg₂ hμ hν
  obtain ⟨y₁', y₂', v₁', v₂'⟩ := channel_matched (c := c') hg₁ hg₂ hμ' hν'
  obtain ⟨he₁, he₂, hf₁, hf₂⟩ := block_deficits (c := c) y₁ y₂ v₁ v₂
  obtain ⟨he₁', he₂', hf₁', hf₂'⟩ := block_deficits (c := c') y₁' y₂' v₁' v₂'
  refine ⟨hμ', hν', ?_, ?_, ?_, ?_⟩
  · change F₁ c' n (block _ _ _ _) = F₁ c n (block _ _ _ _)
    rw [hf₁', hf₁, hB₂, disturbance_law μ ha.le hd hv₁, divWhite_scale _ ha c.B₂_pos]
  · change F₂ c' n (block _ _ _ _) = F₂ c n (block _ _ _ _)
    rw [hf₂', hf₂, hB, disturbance_law ν ha.le hd hv₂, divWhite_scale _ ha c.B₁_pos]
  · change E₁ c' n (block _ _ _ _) ≤ E₁ c n (block _ _ _ _)
    rw [he₁', he₁, hS, output_law μ ν ha.le hd hv₂]
    exact divWhite_shift_le y₁ c.S₁_pos ha.le hd
  · change E₂ c' n (block _ _ _ _) ≤ E₂ c n (block _ _ _ _)
    rw [he₂', he₂, hS₂, output_law ν μ ha.le hd hv₁]
    exact divWhite_shift_le y₂ c.S₂_pos ha.le hd

variable {n : ℕ} {e : Block}

/-- Every physical full-power block at P gives a block of the same length
at Q with the two disturbance deficits unchanged and both output deficits
weakly smaller. -/
theorem full_shift (hg₁ : g₁ ^ 2 = g ^ 2) (hg₂ : g₂ ^ 2 = g ^ 2)
    (hP : 0 < P) (hPQ : P < Q) (he : Full (channel g P hP) g₁ g₂ n e) :
    let c := channel g P hP
    let c' := channel g Q (hP.trans hPQ)
    ∃ e', Full c' g₁ g₂ n e' ∧ F₁ c' n e' = F₁ c n e ∧ F₂ c' n e' = F₂ c n e ∧
      E₁ c' n e' ≤ E₁ c n e ∧ E₂ c' n e' ≤ E₂ c n e := by
  obtain ⟨μ, ν, hμ, hν, rfl⟩ := he
  have h := channel_shift hg₁ hg₂ hP hPQ hμ hν
  simp only [Space, finrank_euclideanSpace_fin] at h
  let μ' := shift (factor g P Q) (added g P Q) (μ : Measure (Space n))
  let ν' := shift (factor g P Q) (added g P Q) (ν : Measure (Space n))
  exact ⟨channelBlock μ' ν' g₁ g₂,
    ⟨⟨μ', inferInstance⟩, ⟨ν', inferInstance⟩, h.1, h.2.1, rfl⟩, h.2.2⟩

/-- The TIN gap cannot grow under this construction. -/
theorem gap_shift (hg₁ : g₁ ^ 2 = g ^ 2) (hg₂ : g₂ ^ 2 = g ^ 2)
    (hP : 0 < P) (hPQ : P < Q) (he : Full (channel g P hP) g₁ g₂ n e) :
    let c := channel g P hP
    let c' := channel g Q (hP.trans hPQ)
    ∃ e', Full c' g₁ g₂ n e' ∧ n * c'.rate - e'.sumI ≤ n * c.rate - e.sumI := by
  obtain ⟨e', he', hf₁, hf₂, hy₁, hy₂⟩ := full_shift hg₁ hg₂ hP hPQ he
  refine ⟨e', he', ?_⟩
  rw [sum_identity, sum_identity, hf₁, hf₂]
  exact add_le_add (sub_le_sub hy₁ le_rfl) (sub_le_sub hy₂ le_rfl)

/-- A strict improvement at one power persists at every higher power. -/
theorem strict_upward (hg₁ : g₁ ^ 2 = g ^ 2) (hg₂ : g₂ ^ 2 = g ^ 2)
    (hP : 0 < P) (hPQ : P < Q) (he : Full (channel g P hP) g₁ g₂ n e)
    (hi : n * (channel g P hP).rate < e.sumI) :
    let c' := channel g Q (hP.trans hPQ)
    ∃ e', Full c' g₁ g₂ n e' ∧ n * c'.rate < e'.sumI := by
  obtain ⟨e', he', h⟩ := gap_shift hg₁ hg₂ hP hPQ he
  exact ⟨e', he', sub_neg.mp (h.trans_lt (sub_neg.mpr hi))⟩

/-- Thus the all-block TIN upper bound holds at every smaller positive power. -/
theorem upper_downward (hg₁ : g₁ ^ 2 = g ^ 2) (hg₂ : g₂ ^ 2 = g ^ 2)
    (hP : 0 < P) (hPQ : P < Q)
    (hu : ∀ n e, 0 < n → Full (channel g Q (hP.trans hPQ)) g₁ g₂ n e →
      e.sumI ≤ n * (channel g Q (hP.trans hPQ)).rate) :
    ∀ n e, 0 < n → Full (channel g P hP) g₁ g₂ n e →
      e.sumI ≤ n * (channel g P hP).rate := by
  intro n e hn he
  obtain ⟨e', he', h⟩ := gap_shift hg₁ hg₂ hP hPQ he
  exact sub_nonneg.mp ((sub_nonneg.mpr (hu n e' hn he')).trans h)

/-- The same implication for centered physical inputs with power inequalities,
using independent repetitions and one scalar Gaussian padding coordinate. -/
theorem admissible_downward (hg₁ : g₁ ^ 2 = g ^ 2) (hg₂ : g₂ ^ 2 = g ^ 2)
    (hP : 0 < P) (hPQ : P < Q)
    (hu : ∀ n e, 0 < n → Admissible (channel g Q (hP.trans hPQ)) g₁ g₂ n e →
      e.sumI ≤ n * (channel g Q (hP.trans hPQ)).rate) :
    ∀ n e, 0 < n → Admissible (channel g P hP) g₁ g₂ n e →
      e.sumI ≤ n * (channel g P hP).rate := by
  refine full_power_reduction _ (Padding.padding (c := channel g P hP) hg₁ hg₂)
    (upper_downward hg₁ hg₂ hP hPQ ?_)
  rintro n e hn ⟨μ, ν, hμ, hν, he⟩
  exact hu n e hn ⟨μ, ν, Q, Q, (hP.trans hPQ).le, le_rfl, (hP.trans hPQ).le, le_rfl,
    hμ, hν, he⟩

end

end TIN.ThresholdShift
