import TIN.PhysicalCode
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Data processing from a Gaussian mixture to its decoded message

The intended message is uniform. Its conditional output laws are translates
of a common disturbance, and the marginal is the finite average of those
laws. We compute the average conditional-to-marginal KL divergence and
apply data processing separately to each conditional law. This avoids any
injectivity assumption on the codebook or positivity assumption on the cells.
-/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace TIN.DecoderDPI
noncomputable section

variable {M : ℕ}

/-- Evaluate Mathlib KL on the finite output alphabet. A null cell under
the reference has zero actual mass, so it contributes zero. -/
theorem finite_kl {P Q : Measure (Fin M)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : klDiv P Q ≠ ∞) :
    (klDiv P Q).toReal =
      ∑ j, P.real {j} * Real.log (P.real {j} / Q.real {j}) := by
  obtain ⟨hac, hi⟩ := klDiv_ne_top_iff.mp h
  rw [toReal_klDiv_of_measure_eq hac (by simp), integral_fintype hi]
  apply Finset.sum_congr rfl
  intro j _
  have he := Measure.setIntegral_toReal_rnDeriv hac {j}
  rw [integral_singleton, smul_eq_mul] at he
  rw [smul_eq_mul, llr]
  by_cases hq : Q.real {j} = 0
  · rw [hq, zero_mul] at he
    rw [← he, zero_mul, zero_mul]
  · rw [← he, mul_div_cancel_left₀ _ hq]

section Decoder

variable {A : Type*} [MeasurableSpace A] {Y : Measure A} [IsProbabilityMeasure Y]
  {W : Fin M → Measure A} [∀ i, IsProbabilityMeasure (W i)]

omit [IsProbabilityMeasure Y] [∀ i, IsProbabilityMeasure (W i)] in
/-- Each conditional law is dominated by M times the output law. -/
theorem component_le (hM : 0 < M) (hy : Y = (M : ℝ≥0∞)⁻¹ • ∑ i, W i) (i : Fin M) :
    W i ≤ (M : ℝ≥0∞) • Y := by
  have hm : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast hM.ne'
  rw [hy, smul_smul, ENNReal.mul_inv_cancel hm (ENNReal.natCast_ne_top _), one_smul]
  exact Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ i)

/-- Relative entropy decreases under a measurable detector. The identity
between the joint table and the conditional probabilities fixes both marginals. -/
theorem table_dpi (d : Fano.Joint M) (hy : Y = (M : ℝ≥0∞)⁻¹ • ∑ i, W i)
    (f : A → Fin M) (hf : Measurable f)
    (hd : ∀ i j, d.p i j = (1 / (M : ℝ)) * ((W i).map f).real {j})
    (hfin : ∀ i, klDiv (W i) Y ≠ ∞) :
    d.information ≤ (1 / (M : ℝ)) * ∑ i, (klDiv (W i) Y).toReal := by
  have hm := d.size_real_pos
  have hm' : 1 / (M : ℝ) ≠ 0 := (one_div_pos.mpr hm).ne'
  have ho (j : Fin M) : d.output j = (Y.map f).real {j} := by
    simp only [Fano.Joint.output, hd, ← Finset.mul_sum, measureReal_def,
      Measure.map_apply hf (measurableSet_singleton j)]
    rw [hy, smul_apply, smul_eq_mul, sum_apply, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_sum (fun i _ => measure_ne_top (W i) _), one_div]
  rw [Fano.Joint.information, Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have : IsProbabilityMeasure (Y.map f) := by infer_instance
  have : IsProbabilityMeasure ((W i).map f) := by infer_instance
  have hle := klDiv_map_le (W i) Y hf
  have hkl := ENNReal.toReal_mono (hfin i) hle
  rw [finite_kl (ne_top_of_le_ne_top (hfin i) hle)] at hkl
  apply le_trans _ (mul_le_mul_of_nonneg_left hkl (one_div_pos.mpr hm).le)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [Fano.Joint.input, d.uniform, ho, hd, mul_div_mul_left _ _ hm', mul_assoc]

omit [IsProbabilityMeasure Y] [∀ i, IsProbabilityMeasure (W i)] in
private theorem average_integral {f : A → ℝ}
    (hy : Y = (M : ℝ≥0∞)⁻¹ • ∑ i, W i) (hi : ∀ i, Integrable f (W i)) :
    (∫ z, f z ∂Y) = (1 / (M : ℝ)) * ∑ i, ∫ z, f z ∂W i := by
  rw [hy, integral_smul_measure, integral_finsetSum_measure (fun i _ => hi i),
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, one_div]

end Decoder

open EntropyKL KernelDPI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {V Y : Measure E} [IsProbabilityMeasure V] [IsProbabilityMeasure Y]

/-- Bounded density and a finite second moment imply integrability of
the log density with respect to the actual probability law. -/
theorem integrable_log_density (hle : V ≤ volume)
    (hi : Integrable (fun y ↦ ‖y‖ ^ 2) V) : Integrable (llr V volume) V := by
  have h := finite_of_le_volume hle one_pos hi
  rw [white_eq_tilted one_pos] at h
  have hq : Integrable (quadratic (1 / (2 * 1))) V := hi.const_mul _
  have hexp := integrable_exp_quadratic (E := E) (by norm_num : (0 : ℝ) < 1 / (2 * 1))
  have hl := (klDiv_ne_top_iff.mp h).2.congr
    (llr_tilted_right (Measure.absolutelyContinuous_of_le hle) hexp)
  have hh := hl.sub (hq.neg.add
    (integrable_const (Real.log (∫ x : E, Real.exp (quadratic (1 / (2 * 1)) x)))))
  exact hh.congr (ae_of_all _ fun x => by simp)

/-- Chain rule for log densities on the support of the first measure. -/
theorem llr_sub_log_density (hac : V ≪ Y) (hy : Y ≪ volume) :
    llr V Y =ᵐ[V] fun z => llr V volume z - llr Y volume z := by
  filter_upwards [hac.ae_le (Measure.rnDeriv_mul_rnDeriv' (μ := V) hy),
    Measure.rnDeriv_pos hac, hac.ae_le (Measure.rnDeriv_pos hy),
    hac.ae_le (Measure.rnDeriv_ne_top V Y),
    (hac.trans hy).ae_le (Measure.rnDeriv_ne_top Y volume)] with z he hp hq hf hg
  rw [Pi.mul_apply] at he
  simp only [llr, ← he, ENNReal.toReal_mul,
    Real.log_mul (ENNReal.toReal_pos hp.ne' hf).ne' (ENNReal.toReal_pos hq.ne' hg).ne',
    add_sub_cancel_right]

/-- A translation preserves entropy. The Radon–Nikodym identity follows
from the measurable embedding and translation invariance of volume. -/
theorem translate_entropy (hac : V ≪ volume) (x : E) :
    entropy (V.map (fun y => x + y)) = entropy V := by
  have he := (MeasurableEquiv.addLeft x).measurableEmbedding.rnDeriv_map V volume
  change (fun y => (V.map (fun z => x + z)).rnDeriv
    (volume.map (fun z => x + z)) (x + y)) =ᵐ[volume] V.rnDeriv volume at he
  rw [Measure.IsAddLeftInvariant.map_add_left_eq_self (μ := (volume : Measure E)) x] at he
  have ht : V.map (fun y => x + y) ≪ volume := by
    have h := (MeasurableEquiv.addLeft x).measurableEmbedding.absolutelyContinuous_map hac
    change V.map (fun z => x + z) ≪ volume.map (fun z => x + z) at h
    rwa [Measure.IsAddLeftInvariant.map_add_left_eq_self (μ := (volume : Measure E)) x] at h
  change -(∫ z, ((V.map (fun y => x + y)).rnDeriv volume z).toReal *
    Real.log ((V.map (fun y => x + y)).rnDeriv volume z).toReal) =
      -(∫ z, (V.rnDeriv volume z).toReal * Real.log (V.rnDeriv volume z).toReal)
  rw [integral_rnDeriv_mul_log ht, integral_rnDeriv_mul_log hac,
    integral_map (by fun_prop) (measurable_llr _ _).aestronglyMeasurable]
  congr 1
  apply integral_congr_ae
  filter_upwards [hac.ae_le he] with y hy
  simp only [llr, hy]

theorem translate_second_moment (hi : Integrable (fun y ↦ ‖y‖ ^ 2) V) (x : E) :
    Integrable (fun y ↦ ‖y‖ ^ 2) (V.map (fun y => x + y)) := by
  rw [integrable_map_measure (by fun_prop) (by fun_prop)]
  refine (((integrable_const (‖x‖ ^ 2)).add hi).const_mul (2 : ℝ)).mono'
    (by fun_prop) (ae_of_all _ fun y => ?_)
  change ‖(‖x + y‖ ^ 2 : ℝ)‖ ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2).trans ?_
  nlinarith only [sq_nonneg (‖x‖ - ‖y‖)]

theorem entropy_eq_neg_llr (hac : V ≪ volume) :
    entropy V = -(∫ z, llr V volume z ∂V) := by
  rw [← integral_rnDeriv_mul_log hac]
  rfl

/-- Split the divergence relative to the output law into the conditional
entropy and an expected log density under that output law. -/
theorem kl_component (hac : V ≪ Y) (hy : Y ≪ volume)
    (hv : Integrable (llr V volume) V) (hi : Integrable (llr Y volume) V) :
    klDiv V Y ≠ ∞ ∧
      (klDiv V Y).toReal = -entropy V - ∫ z, llr Y volume z ∂V := by
  have he := llr_sub_log_density hac hy
  refine ⟨klDiv_ne_top hac ((hv.sub hi).congr he.symm), ?_⟩
  rw [toReal_klDiv_of_measure_eq hac (by simp), integral_congr_ae he, integral_sub hv hi,
    entropy_eq_neg_llr (hac.trans hy), neg_neg]

variable {W : Fin M → Measure E} [∀ i, IsProbabilityMeasure (W i)]

/-- If every component has entropy H, the average divergence to the mixture
is exactly the entropy increase due to mixing. All divergences are finite. -/
theorem mixture_identity (hM : 0 < M) (hy : Y = (M : ℝ≥0∞)⁻¹ • ∑ i, W i)
    (hY : Y ≤ volume) (hW : ∀ i, W i ≤ volume)
    (hs : ∀ i, Integrable (fun z ↦ ‖z‖ ^ 2) (W i)) {H : ℝ} (he : ∀ i, entropy (W i) = H) :
    (∀ i, klDiv (W i) Y ≠ ∞) ∧
    (1 / (M : ℝ)) * ∑ i, (klDiv (W i) Y).toReal = entropy Y - H := by
  have hn : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast hM.ne'
  have hys : Integrable (fun z ↦ ‖z‖ ^ 2) Y := by
    rw [hy]
    exact (integrable_finsetSum_measure.mpr (fun i _ => hs i)).smul_measure
      (ENNReal.inv_ne_top.mpr hn)
  have ha := Measure.absolutelyContinuous_of_le hY
  have hi (i : Fin M) : Integrable (llr Y volume) (W i) :=
    (integrable_log_density hY hys).of_measure_le_smul (ENNReal.natCast_ne_top M)
      (component_le hM hy i)
  have hac (i : Fin M) : W i ≪ Y :=
    (Measure.absolutelyContinuous_of_le (component_le hM hy i)).trans
      (Measure.AbsolutelyContinuous.rfl.smul_left _)
  have h (i : Fin M) := kl_component (hac i) ha (integrable_log_density (hW i) (hs i)) (hi i)
  refine ⟨fun i => (h i).1, ?_⟩
  rw [entropy_eq_neg_llr ha, average_integral hy hi]
  simp only [fun i => (h i).2, he, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hm : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
  rw [mul_sub, ← mul_assoc, one_div_mul_cancel hm, one_mul]
  ring

open PhysicalCode

/-- Receiver data processing for a uniform encoder and additive disturbance.
The disturbance need not be Gaussian. The hypotheses are implied by
Gaussian smoothing of any finite interfering codebook. -/
theorem decoder_information_le (d : Fano.Joint M) (x : Fin M → E)
    (V : Measure E) [IsProbabilityMeasure V] (f : E → Fin M) (hf : Measurable f)
    (hV : V ≤ volume) (hi : Integrable (fun y => ‖y‖ ^ 2) V)
    (hd : ∀ i j, d.p i j = (1 / (M : ℝ)) * ((V.map (fun y => x i + y)).map f).real {j}) :
    d.information ≤ Deficits.I (entropy (law d.size_pos x ∗ V)) (entropy V) := by
  let U (i : Fin M) := V.map (fun y => x i + y)
  have : ∀ i, IsProbabilityMeasure (U i) := fun i => by unfold U; infer_instance
  have hU (i : Fin M) : U i ≤ volume := by
    have ht := Measure.map_mono hV (show Measurable (fun y => x i + y) by fun_prop)
    rwa [Measure.IsAddLeftInvariant.map_add_left_eq_self (μ := (volume : Measure E))] at ht
  have hm : law d.size_pos x ∗ V = (M : ℝ≥0∞)⁻¹ • ∑ i, U i := law_conv d.size_pos x V
  obtain ⟨hfin, he⟩ := mixture_identity d.size_pos hm (conv_le_volume _ hV) hU
    (fun i => translate_second_moment hi (x i))
    (fun i => translate_entropy (Measure.absolutelyContinuous_of_le hV) (x i))
  exact (table_dpi d hm f hf hd hfin).trans_eq he

/-- The decoder probabilities and both codebook sizes determine the exact
finite joint table, including possible duplicate codewords. -/
theorem receiver_dpi {N : ℕ} {d : Encoding.Decoder M N} {x : Fin M → E} {y : Fin N → E}
    {g : ℝ} (hd : Decodes d x y g) (hm : 0 < M) (hn : 0 < N) :
    (d.table hm hn).information ≤
      Deficits.I (entropy (law hm x ∗ noisy g (law hn y))) (entropy (noisy g (law hn y))) := by
  obtain ⟨f, hf, he⟩ := hd.table hm hn
  have : IsProbabilityMeasure (noisy g (law hn y)) := by unfold noisy; infer_instance
  have hv : noisy g (law hn y) ≤ volume := by
    unfold noisy
    exact conv_le_volume _ stdGaussian_le_volume
  exact decoder_information_le (d.table hm hn) x _ f hf hv (noisy_law_integrable hn y g) he

/-- Both decoder data-processing inequalities hold for every physical trial.
The power budget and the entropy-comparison criterion play no role here. -/
theorem processing {g₁ g₂ : ℝ} {w : Encoding.Trial} (hw : Realizes g₁ g₂ w) : w.DPI := by
  rw [Encoding.Trial.DPI, hw.block]
  exact ⟨receiver_dpi hw.first w.hm w.hk, receiver_dpi hw.second w.hk w.hm⟩

end
end TIN.DecoderDPI
