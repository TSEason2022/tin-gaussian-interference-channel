import TIN.ZeroSplit
import TIN.ScalarNormalize
import TIN.FullQuantize
import TIN.VarianceKL

/-!
# The initial slope of the signal-strength deficit

Use the standard noise law as the reference before matching the variance.
An independent split of the Gaussian noise bounds the resulting divergence
by the divergence for a finite approximation at twice the SNR plus a
linear cost in the mean-square approximation error. We first take the
right derivative with the approximation fixed and then let its error go
to zero. This requires only a finite second moment.
-/

namespace TIN.ZeroCurve

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open TIN.KernelDPI TIN.EntropyKL
open scoped Topology ENNReal
noncomputable section

private abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {P : ℝ} {μ : Measure (V n)} [IsProbabilityMeasure μ]

private def loss (μ : Measure (V n)) (P r : ℝ) :=
  (n : ℝ) / 2 * r -
    (entropy (noisy (Real.sqrt (r/P)) μ) - entropy (stdGaussian (V n)))

private theorem start (μ : Measure (V n)) [IsProbabilityMeasure μ] (P : ℝ) :
    loss μ P 0 = 0 := by
  simp [loss, noisy_zero]

/-- Changing the matched reference to variance one replaces log(1+r)
by r, without changing the first derivative at the origin. -/
private theorem divergence (hP : 0 < P) (hx : Centered μ P) {r : ℝ} (hr : 0 ≤ r) :
    klDiv (noisy (Real.sqrt (r/P)) μ) (stdGaussian (V n)) ≠ ∞ ∧
      (klDiv (noisy (Real.sqrt (r/P)) μ) (stdGaussian (V n))).toReal = loss μ P r := by
  let g := Real.sqrt (r/P)
  have hg : g^2 * P = r := by
    rw [show g = Real.sqrt (r/P) from rfl, Real.sq_sqrt (div_nonneg hr hP.le),
      div_mul_cancel₀ _ hP.ne']
  have hc := hx.noisy g
  rw [hg] at hc
  have hv : 0 < 1+r := by positivity
  have hl : noisy g μ ≤ volume := conv_le_volume _ stdGaussian_le_volume
  have : IsProbabilityMeasure (noisy g μ) := by unfold noisy; infer_instance
  obtain ⟨hfinite,hval⟩ := klDiv_matched hv (hc.matched hv hl)
  obtain ⟨hf,he⟩ := VarianceKL.change_exact hv hfinite one_pos
  rw [white_one] at hf he
  refine ⟨hf, he.trans ?_⟩
  rw [hval, hc.power, Deficits.h, VarianceKL.Z, VarianceKL.Z, Real.log_sqrt hv.le,
    Real.log_mul (by positivity : 2 * Real.pi ≠ 0) hv.ne', mul_one, loss,
    entropy_stdGaussian, finrank_euclideanSpace, Fintype.card_fin]
  unfold g
  field_simp
  ring

private theorem finite_zero (hn : 0 < n) (hP : 0 < P) {m : ℕ} (hm : 0 < m)
    {p : Fin m → ℝ} {x : Fin m → V n} (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (hx : Centered (MatrixKL.law p x) P) :
    HasDerivWithinAt (loss (MatrixKL.law p x) P) 0 (Ici 0) 0 := by
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have := MatrixKL.law_prob hp hs x
  obtain ⟨hmean,hpow⟩ := ScalarNormalize.unit_moments hx hP hp
  have hn' : 0 < (Module.finrank ℝ (V n) : ℝ) := by simpa [V] using (Nat.cast_pos (α := ℝ)).mpr hn
  have hI := ScalarMMSE.information_snr_zero hp hs hn' hmean (by simpa [V] using hpow)
  simp only [V, finrank_euclideanSpace, Fintype.card_fin] at hI
  have hl := (((hasDerivAt_id' (0:ℝ)).const_mul ((n:ℝ)/2)).hasDerivWithinAt (s := Ici 0)).sub hI
  rw [mul_one, sub_self] at hl
  apply hl.congr_of_eventuallyEq_of_mem _ (show (0:ℝ) ∈ Ici 0 from by simp)
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [loss, ← MatrixKL.scaled_entropy hp hs x, Real.sqrt_div (show 0 ≤ r from hr)]
  unfold ScalarMMSE.signal
  simp only [Pi.sub_apply, smul_smul, div_eq_mul_inv]

private theorem half_normalize {A : V n → V n} (ha : Measurable A) {r : ℝ} :
    klDiv (μ.map (fun x => Real.sqrt (r/P) • A x) ∗ white (V n) (1/2)) (white (V n) (1/2)) =
    klDiv (noisy (Real.sqrt ((2*r)/P)) (μ.map A)) (stdGaussian (V n)) := by
  let a := (Real.sqrt (1/2))⁻¹
  have h : 0 < (1:ℝ)/2 := by norm_num
  have ha' : a * Real.sqrt (r/P) = Real.sqrt ((2*r)/P) := by
    unfold a
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  let ν := μ.map (fun x => Real.sqrt (r/P) • A x)
  have hlin : (ν ∗ white (V n) (1/2)).map (fun x => a • x) =
      ν.map (fun x => a • x) ∗ (white (V n) (1/2)).map (fun x => a • x) :=
    Measure.map_conv_continuousLinearMap (a • ContinuousLinearMap.id ℝ (V n))
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  change klDiv (ν ∗ _) _ = _
  rw [← normalize_klDiv _ h, hlin, show (white (V n) (1/2)).map (fun x => a • x) =
    stdGaussian (V n) from normalize_white h, noisy]
  unfold ν
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) ha]
  simp only [Function.comp_def, smul_smul, ha']

private theorem comparison (hP : 0 < P) (hx : Centered μ P)
    (F : FullQuantize.Family μ P) (i : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ loss μ P r ∧ loss μ P r ≤ loss (μ.map (F.A i)) P (2*r) +
      r/P * (∫ x, ‖F.A i x - x‖ ^ 2 ∂μ) := by
  have : IsProbabilityMeasure (μ.map (F.A i)) :=
    (Measure.isProbabilityMeasure_map_iff (F.meas i).aemeasurable).mpr inferInstance
  let g := Real.sqrt (r/P)
  have he (x : V n) : ‖g • x - g • F.A i x‖ ^ 2 = r/P * ‖F.A i x - x‖ ^ 2 := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sub_rev,
      show g^2 = r/P from Real.sq_sqrt (div_nonneg hr hP.le)]
  have h₁ := (F.lp i).sub F.base_lp
  have hi : Integrable (fun x => ‖F.A i x - x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm h₁.aestronglyMeasurable).mp h₁
  have hj : Integrable (fun x => ‖g • x - g • F.A i x‖ ^ 2) μ := by
    simp_rw [he]
    exact hi.const_mul _
  have hA : Measurable (fun x => g • F.A i x) :=
    (measurable_const_smul g).comp (F.meas i)
  have h := ZeroSplit.split_le μ (measurable_const_smul g) hA hj
    (by norm_num : 0 < (1:ℝ)/2)
  simp_rw [he] at h
  rw [integral_const_mul, show 2 * ((1:ℝ)/2) = 1 by norm_num, div_one,
    show (1:ℝ)/2 + 1/2 = 1 by norm_num, white_one, half_normalize (r := r) (P := P) (F.meas i)] at h
  obtain ⟨_,hval⟩ := divergence hP hx hr
  obtain ⟨hfin,hval'⟩ := divergence hP (F.centered i) (by positivity : 0 ≤ 2*r)
  rw [← hval, ← hval']
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  have he' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨hfin, ENNReal.ofReal_ne_top⟩) h
  rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal
    (mul_nonneg (div_nonneg hr hP.le) (integral_nonneg fun _ => sq_nonneg _))] at he'
  exact he'

private theorem slope_zero (hn : 0 < n) (hP : 0 < P) (hx : Centered μ P) :
    HasDerivWithinAt (loss μ P) 0 (Ici 0) 0 := by
  obtain ⟨F⟩ := FullQuantize.exists_family hx
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [slope_def_field, start, sub_zero, sub_zero]
    exact ha.trans_le (div_nonneg (comparison hP hx F 0 hr.1).1 hr.1)
  intro b hb
  obtain ⟨i,hi⟩ := (F.mse.eventually_lt_const (mul_pos hb hP)).exists
  let m := ∫ x, ‖F.A i x - x‖ ^ 2 ∂μ
  have hb' : 0 < b - m/P := sub_pos.mpr ((div_lt_iff₀ hP).mpr hi)
  have : IsProbabilityMeasure (μ.map (F.A i)) :=
    (Measure.isProbabilityMeasure_map_iff (F.meas i).aemeasurable).mpr inferInstance
  have hd : HasDerivWithinAt (loss (μ.map (F.A i)) P) 0 (Ici 0) 0 := by
    obtain ⟨k,hk,p,x,hp,hs,he⟩ := F.atoms i
    rw [he]
    exact finite_zero hn hP hk hp hs (he ▸ F.centered i)
  have hv := hd.comp_of_eq (0:ℝ) (((hasDerivAt_id' (0:ℝ)).const_mul 2).hasDerivWithinAt
    (s := Ici 0)) (fun x h => mul_nonneg (by norm_num) h) (by simp)
  rw [zero_mul] at hv
  have hv' := (hasDerivWithinAt_iff_tendsto_slope.mp hv).eventually_lt_const hb'
  filter_upwards [self_mem_nhdsWithin, hv'] with r hr h
  have hr' : 0 < r := (show 0 ≤ r from hr.1).lt_of_ne ((show r ≠ 0 from hr.2).symm)
  simp only [slope_def_field, Function.comp_apply, mul_zero, start, sub_zero] at h ⊢
  have hu := (div_lt_iff₀ hr').mp h
  rw [div_lt_iff₀ hr']
  refine (comparison hP hx F i hr'.le).2.trans_lt ?_
  change loss _ _ _ + r/P * m < _
  rw [show r/P*m = m/P*r by ring]
  linarith only [hu]

/-- Zero initial derivative for every centered finite-power law in the
original dimension, including singular and unbounded inputs. -/
theorem at_zero {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hn : 0 < n) (hP : 0 < P) (hx : Centered μ P) :
    HasDerivWithinAt (ScalarNormalize.value μ P) 0 (Ici 0) 0 := by
  have hd := slope_zero hn hP hx
  have hsnr : HasDerivAt ScalarMMSE.snr 1 0 := by
    have ht := hasDerivAt_id' (0:ℝ)
    unfold ScalarMMSE.snr
    simpa only [sub_zero, one_pow, mul_one, zero_mul, div_one] using!
      ht.fun_div (ht.const_sub 1) (by norm_num)
  have hzero : ScalarMMSE.snr 0 = 0 := by simp [ScalarMMSE.snr]
  have hm : MapsTo ScalarMMSE.snr (Ico 0 1) (Ici 0) := by
    intro r hr
    exact div_nonneg hr.1 (sub_nonneg.mpr hr.2.le)
  have he := hd.comp_of_eq 0 hsnr.hasDerivWithinAt hm hzero.symm
  have hlog := (hsnr.const_add 1).log (by rw [hzero]; norm_num)
  have hdiff := (hlog.fun_sub hsnr).const_mul ((n:ℝ)/2)
  rw [hzero, add_zero, div_one, sub_self, mul_zero] at hdiff
  have hsum := he.add hdiff.hasDerivWithinAt
  rw [zero_mul, add_zero] at hsum
  apply (hsum.mono_of_mem_nhdsWithin (Ico_mem_nhdsGE zero_lt_one)).congr_of_eventuallyEq_of_mem
    _ (show 0 ∈ Ici (0:ℝ) from by simp)
  exact Eventually.of_forall fun r => by
    simp only [ScalarNormalize.value, Pi.add_apply, Function.comp_apply, loss]
    ring

end
end TIN.ZeroCurve
