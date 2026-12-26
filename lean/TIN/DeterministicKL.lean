import TIN.PhysicalCode
import TIN.PartitionKL
import TIN.VarianceKL
import TIN.Sharp

/-!
# Necessity in the sharp comparison

Already in a single positive dimension, a constant signal and a centered
white Gaussian residual of variance v₀ test both scalar conditions. All
three divergences are computed from their probability laws.
-/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace TIN.DeterministicKL
noncomputable section
open KernelDPI EntropyKL Sharp PhysicalCode

variable {n : ℕ} {m t k a v w : ℝ}

/-- The comparison restricted to pairs on the observation space itself.
The noise and output laws can have infinite relative entropy. -/
def Universal (n : ℕ) (m t k a : ℝ) : Prop :=
  ∀ {μ : Measure (Space n)} [IsProbabilityMeasure μ] {X Y : Space n → Space n},
    Measurable X → Measurable Y → MemLp X 2 μ → MemLp Y 2 μ →
    μ[Y | (inferInstance : MeasurableSpace (Space n)).comap X] =ᵐ[μ] X →
    ENNReal.ofReal a * klDiv ((μ.map X) ∗ stdGaussian (Space n)) (white (Space n) (1 + m)) ≤
      klDiv (μ.map Y) (white (Space n) (m + t)) + ENNReal.ofReal k * PartitionKL.cost μ X Y t

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem centered (hv : 0 < v) : Centered (white E v) v := by
  simpa only [white, Real.sq_sqrt hv.le, mul_one] using
    (stdGaussian_centered (E := E)).scale (Real.sqrt v)

/-- Changing the reference variance for a white Gaussian law yields ψ. -/
theorem white_kl (hv : 0 < v) (hw : 0 < w) :
    klDiv (white E v) (white E w) ≠ ∞ ∧
    (klDiv (white E v) (white E w)).toReal =
      (Module.finrank ℝ E : ℝ) / 2 * psi (v / w) := by
  obtain ⟨hf, he⟩ := VarianceKL.change_exact (μ := white E v) hv (by simp) hw
  refine ⟨hf, ?_⟩
  rw [he, klDiv_self, ENNReal.toReal_zero, (centered hv).power, VarianceKL.Z,
    VarianceKL.Z, psi, Real.log_div hv.ne' hw.ne',
    Real.log_mul (by positivity) hw.ne', Real.log_mul (by positivity) hv.ne']
  field_simp
  ring

/-- A shifted Gaussian adds a squared-distance term to the variance cost. -/
theorem shifted_kl (hv : 0 < v) (hw : 0 < w) (x : E) :
    klDiv ((white E v).map (fun y => y + x)) (white E w) ≠ ∞ ∧
    (klDiv ((white E v).map (fun y => y + x)) (white E w)).toReal =
      (Module.finrank ℝ E : ℝ) / 2 * psi (v / w) + ‖x‖ ^ 2 / (2 * w) := by
  obtain ⟨hf, he⟩ := white_kl (E := E) hv hw
  rw [Competitor.klDiv_shift hw (centered hv).second (centered hv).mean x]
  refine ⟨ENNReal.add_ne_top.mpr ⟨hf, ENNReal.ofReal_ne_top⟩, ?_⟩
  rw [ENNReal.toReal_add hf ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity), he]

variable [StandardBorelSpace E]

omit [BorelSpace E] in
/-- Given a constant signal, the conditional noise cost is the divergence
of the unconditional residual law. -/
theorem noise_cost (μ : Measure E) [IsProbabilityMeasure μ] (x : E) (t : ℝ) :
    PartitionKL.cost μ (fun _ => x) (fun y => y + x) t = klDiv μ (white E t) := by
  have h := condDistrib_comp_map (μ := μ) (X := fun _ => x)
    measurable_const.aemeasurable measurable_id.aemeasurable
  rw [Measure.map_const, measure_univ, one_smul, Measure.dirac_bind (Kernel.measurable _),
    Measure.map_id] at h
  have he : (fun y : E => y + x) - (fun _ => x) = id :=
    funext fun _ => add_sub_cancel_right _ _
  rw [PartitionKL.cost, he, Measure.map_const, measure_univ, one_smul, lintegral_dirac, h]

omit [StandardBorelSpace E] in
private theorem reference (hm : 0 < m) (x : E) :
    (klDiv (Measure.dirac x ∗ stdGaussian E) (white E (1 + m))).toReal =
      (Module.finrank ℝ E : ℝ) / 2 * h0 m + ‖x‖ ^ 2 / (2 * (1 + m)) := by
  rw [Measure.dirac_conv, show (fun y => x + y) = (fun y => y + x) from funext (add_comm x),
    ← white_one, (shifted_kl one_pos (by positivity) x).2, psi_reference hm]

private theorem test_at (hm : 0 < m) (ht : 0 < t) (hk : 0 < k) (ha : 0 ≤ a)
    (h : Universal n m t k a) (x : Space n) :
    a * (n / 2 * h0 m + ‖x‖ ^ 2 / (2 * (1 + m))) ≤
      n / 2 * H m t k + ‖x‖ ^ 2 / (2 * (m + t)) := by
  have hv : 0 < v0 m t k := ht.trans (v0_between hm ht hk).1
  let μ := white (Space n) (v0 m t k)
  have hc : Centered μ (v0 m t k) := centered hv
  have hi : MemLp (fun y : Space n => y) 2 μ :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr hc.second
  have he : μ[fun y => y + x | (inferInstance : MeasurableSpace (Space n)).comap
      (fun _ => x)] =ᵐ[μ] (fun _ => x) := by
    rw [MeasurableSpace.comap_const, condExp_bot, integral_add hc.first (integrable_const x)]
    simp [hc.mean]
  have htest := h (μ := μ) (X := fun _ => x) (Y := fun y => y + x)
    measurable_const (by fun_prop) (memLp_const _) (hi.add (memLp_const _)) he
  rw [Measure.map_const, measure_univ, one_smul, noise_cost] at htest
  obtain ⟨ho, heo⟩ := shifted_kl hv (show 0 < m + t by positivity) x
  obtain ⟨hn, hen⟩ := white_kl (E := Space n) hv ht
  have hn' := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hn (a := ENNReal.ofReal k)
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ho, hn'⟩) htest
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha, reference hm,
    ENNReal.toReal_add ho hn', heo, ENNReal.toReal_mul, ENNReal.toReal_ofReal hk.le, hen] at hr
  simp only [Space, finrank_euclideanSpace, Fintype.card_fin] at hr
  rw [← gaussian_minimum hm ht hk]
  linarith only [hr]

/-- Any comparison valid for all martingale pairs in one positive
dimension forces the slope and intercept tests of Lemma 1. -/
theorem necessary (hn : 0 < n) (hm : 0 < m) (ht : 0 < t)
    (hk : 0 < k) (ha : 0 ≤ a) (h : Universal n m t k a) : scalarTest m t k a := by
  apply (zero_residual_iff hm ht hn).mp
  intro e he
  let b := EuclideanSpace.single (⟨0, hn⟩ : Fin n) (Real.sqrt e)
  have hb : ‖b‖ ^ 2 = e := by simp [b, Real.sq_sqrt he]
  simpa only [hb] using test_at hm ht hk ha h b

end
end TIN.DeterministicKL
