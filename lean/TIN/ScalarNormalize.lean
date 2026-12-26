import TIN.ScalarMMSE
import TIN.MatrixKL

/-!
# Normalization of the diagonal observation

The matrix path uses an input of power P, usually π in the paper.
The scalar deficit takes a unit-power input and an observation strength η.
The substitution η = P a carries the observed means, the white reference
term, and the derivative from one convention to the other.
-/

namespace TIN.ScalarNormalize

noncomputable section

open Set Filter
open scoped Topology

/-- One diagonal entry of the Gram-channel deficit before normalization. -/
def raw {n : ℕ} {ι : Type*} [Fintype ι] (P : ℝ) (p : ι → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin n)) (a : ℝ) :=
  (n : ℝ)/2 * Real.log (1 + P * (a/(1-P*a))) -
    MatrixMI.information p (fun i => Real.sqrt (a/(1-P*a)) • x i)


variable {n : ℕ} {ι : Type*} [Fintype ι] {P a : ℝ}
  {p : ι → ℝ} {x : ι → EuclideanSpace ℝ (Fin n)}

/-- The change of signal strength preserves the means and turns the
Gaussian log term into the scalar reference term. -/
theorem raw_eq_deficit (hP : 0 < P) (ha : P*a ∈ Ico (0:ℝ) 1)
    (p : ι → ℝ) (x : ι → EuclideanSpace ℝ (Fin n)) :
    raw P p (fun i => Real.sqrt P • x i) a = ScalarMMSE.deficit p x (P*a) := by
  have hd := sub_pos.mpr ha.2
  have hlog : 1 + P * (a / (1-P*a)) = (1-P*a)⁻¹ := by
    field_simp
    ring
  have he : (fun i => Real.sqrt (a/(1-P*a)) • Real.sqrt P • x i) =
      ScalarMMSE.signal x (Real.sqrt (ScalarMMSE.snr (P*a))) := by
    funext i
    rw [smul_smul, mul_comm, ← Real.sqrt_mul hP.le, ← mul_div_assoc]
    rfl
  rw [raw, hlog, Real.log_inv, he, ScalarMMSE.deficit, finrank_euclideanSpace,
    Fintype.card_fin, mul_neg, neg_mul]

/-- The profile is a right derivative at the initial point. Restricting
the comparison to a neighborhood on the nonnegative ray avoids the pole. -/
theorem profile_raw_eq (hP : 0 < P) (ha : P*a ∈ Ico (0:ℝ) 1)
    (p : ι → ℝ) (x : ι → EuclideanSpace ℝ (Fin n)) :
    PathIntegral.profile (raw P p (fun i => Real.sqrt P • x i)) a =
      PathIntegral.profile (fun t => ScalarMMSE.deficit p x (P*t)) a := by
  have he : raw P p (fun i => Real.sqrt P • x i) =ᶠ[𝓝[Ici 0] a]
      (fun t => ScalarMMSE.deficit p x (P*t)) := by
    have ht : ContinuousAt (fun z : ℝ => P*z) a := by fun_prop
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (ht.eventually (eventually_lt_nhds ha.2))] with t ht0 ht1
    exact raw_eq_deficit hP ⟨mul_nonneg hP.le ht0, ht1⟩ p x
  exact he.derivWithin_eq_of_mem (nonneg_of_mul_nonneg_right ha.1 hP)

variable [Nonempty ι]

/-- The unit-power scalar curve with the dimension written explicitly as n. -/
def unitCurve (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) (hn : 0 < n)
    (hm : ∑ i, p i • x i = 0) (hw : ∑ i, p i * ‖x i‖^2 = (n:ℝ)) : Profiles.Curve :=
  ScalarMMSE.curve hp hs (by simpa using (Nat.cast_pos (α := ℝ)).mpr hn)
    hm (by simpa using hw)

/-- The diagonal contribution is the normalized scalar curve from the
path argument on the entire admissible strength interval. -/
theorem raw_eq_normalized (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) (hn : 0 < n)
    (hm : ∑ i, p i • x i = 0) (hw : ∑ i, p i * ‖x i‖^2 = (n:ℝ))
    (hP : 0 < P) (ha : P*a ∈ Ico (0:ℝ) 1) :
    raw P p (fun i => Real.sqrt P • x i) a = (unitCurve hp hs hn hm hw).normalized P a :=
  raw_eq_deficit hP ha p x

/-- The factor P in the scaled slope accounts for the change of variable.
The identity includes a = 0. -/
theorem profile_raw (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) (hn : 0 < n)
    (hm : ∑ i, p i • x i = 0) (hw : ∑ i, p i * ‖x i‖^2 = (n:ℝ))
    (hP : 0 < P) (ha : P*a ∈ Ico (0:ℝ) 1) :
    PathIntegral.profile (raw P p (fun i => Real.sqrt P • x i)) a =
      (unitCurve hp hs hn hm hw).scaled P a :=
  (profile_raw_eq hP ha p x).trans ((unitCurve hp hs hn hm hw).scaled_eq_profile hP ha).symm


open MeasureTheory ProbabilityTheory EntropyKL

omit [Nonempty ι] in
/-- Evaluate a Bochner integral by summing over the original signal labels.
Different labels can represent the same signal. -/
theorem integral_law {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (hp : ∀ i, 0 < p i) (x : ι → EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → F) :
    (∫ z, f z ∂(MatrixKL.law p x)) = ∑ i, p i • f (x i) := by
  rw [MatrixKL.law, integral_finsetSum_measure
    (fun i _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  simp only [integral_smul_measure, integral_dirac, fun i => ENNReal.toReal_ofReal (hp i).le]

omit [Nonempty ι] in
/-- Unit-power normalization of a centered discrete law, including the
passage from the measure's moments to the sums used by the MMSE curve. -/
theorem unit_moments (hx : Centered (MatrixKL.law p x) P) (hP : 0 < P)
    (hp : ∀ i, 0 < p i) :
    let u := fun i => (Real.sqrt P)⁻¹ • x i
    (∑ i, p i • u i = 0) ∧ (∑ i, p i * ‖u i‖^2 = (n:ℝ)) := by
  have hu := hx.scale (Real.sqrt P)⁻¹
  rw [MatrixKL.map_law p x (measurable_const_smul _), inv_pow, Real.sq_sqrt hP.le,
    inv_mul_cancel₀ hP.ne'] at hu
  have hm := hu.mean
  have hw := hu.power
  rw [integral_law hp] at hm hw
  exact ⟨hm, by simpa only [smul_eq_mul, finrank_euclideanSpace, Fintype.card_fin, mul_one] using hw⟩


open MatrixMI

omit [Nonempty ι] in
/-- Simultaneously reflecting the finite means and the Gaussian noise
preserves the information. No symmetry of the input law is required. -/
theorem information_neg (p : ι → ℝ) (x : ι → EuclideanSpace ℝ (Fin n)) :
    information p (fun i => -x i) = information p x := by
  let E := EuclideanSpace ℝ (Fin n)
  have hneg : (stdGaussian E).map (fun z : E => -z) = stdGaussian E :=
    stdGaussian_map (LinearIsometryEquiv.neg ℝ)
  unfold information
  refine Finset.sum_congr rfl fun i _ => congrArg (p i * ·) ?_
  have hm : Measurable (infoDensity p (fun j => -x j) i) := by
    unfold infoDensity
    exact (by fun_prop : Measurable (fun z : EuclideanSpace ℝ (Fin n) => -‖z‖^2 / 2)).sub
      (((mix_continuous p _).measurable.comp (measurable_add_const _)).log)
  have ht := integral_map (μ := stdGaussian E)
    (show AEMeasurable (fun z : E => -z) (stdGaussian E) from by fun_prop)
    hm.aestronglyMeasurable
  rw [hneg] at ht
  refine ht.trans ?_
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have ht' (u v : EuclideanSpace ℝ (Fin n)) : ‖-u - -v‖ = ‖u - v‖ := by
    rw [neg_sub_neg, norm_sub_rev]
  simp only [infoDensity, mix, likelihood, ← neg_add, ht', norm_neg]

omit [Nonempty ι] in
theorem information_of_sq_eq (p : ι → ℝ) (x : ι → EuclideanSpace ℝ (Fin n))
    {g r : ℝ} (h : g^2 = r^2) :
    information p (fun i => g • x i) = information p (fun i => r • x i) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with rfl | e
  · rfl
  · simp only [e, neg_smul]
    exact information_neg p (fun i => r • x i)

/-- Entropy deficit of the physical noisy observation at any signed gain. -/
theorem deficit_eq_entropy (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (x : ι → EuclideanSpace ℝ (Fin n)) {P q g : ℝ} (hP : 0 < P)
    (hq : 0 < q) (hg : g^2 = q) :
    ScalarMMSE.deficit p (fun i => (Real.sqrt P)⁻¹ • x i) (Scaling.fraction (q*P)) =
      entropy (stdGaussian (EuclideanSpace ℝ (Fin n))) -
      Deficits.h n (entropy (KernelDPI.noisy g (MatrixKL.law p x))) (1+q*P) := by
  have hv := add_pos one_pos (mul_pos hq hP)
  have hd : 1 - Scaling.fraction (q*P) = (1+q*P)⁻¹ := by
    unfold Scaling.fraction
    field_simp
    ring
  have hsnr : ScalarMMSE.snr (Scaling.fraction (q*P)) = q*P := by
    rw [ScalarMMSE.snr, hd, Scaling.fraction]
    field_simp
  have hsq : (Real.sqrt (q*P) * (Real.sqrt P)⁻¹)^2 = g^2 := by
    rw [mul_pow, Real.sq_sqrt (mul_pos hq hP).le, inv_pow, Real.sq_sqrt hP.le,
      hg, mul_inv_cancel_right₀ hP.ne']
  rw [ScalarMMSE.deficit, hd, hsnr, finrank_euclideanSpace, Fintype.card_fin, Real.log_inv,
    Deficits.h, Real.log_sqrt hv.le]
  unfold ScalarMMSE.signal
  simp only [smul_smul]
  rw [information_of_sq_eq p x hsq, MatrixKL.scaled_entropy hp hs x g]
  ring


omit [Fintype ι] [Nonempty ι] in
theorem param_mem (hP : 0 < P) (ha : a ∈ Ico 0 (1/P)) : P*a ∈ Ico (0:ℝ) 1 :=
  ⟨mul_nonneg hP.le ha.1, by rw [mul_comm]; exact (lt_div_iff₀ hP).mp ha.2⟩

omit [Nonempty ι] in
/-- An arbitrary gain with the required output power gives the same
diagonal curve, including when its sign changes between receivers. -/
theorem raw_eq_signed (p : ι → ℝ) (x : ι → EuclideanSpace ℝ (Fin n))
    {P R d : ℝ} (hP : 0 < P) (hR : 0 < R) (hd : d^2 * P = R)
    (ha : a ∈ Ico 0 (1/R)) :
    raw R p (fun i => d • x i) a =
      ScalarMMSE.deficit p (fun i => (Real.sqrt P)⁻¹ • x i) (R*a) := by
  rw [← raw_eq_deficit hR (param_mem hR ha)]
  have hsq (g : ℝ) : (g*d)^2 = (g*(Real.sqrt R * (Real.sqrt P)⁻¹))^2 := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hR.le, inv_pow, Real.sq_sqrt hP.le,
      ← hd, mul_inv_cancel_right₀ hP.ne']
  unfold raw
  simp only [smul_smul]
  rw [information_of_sq_eq p x (hsq (Real.sqrt (a/(1-R*a))))]

/-- One scalar curve simultaneously represents the physical interference
deficit and all of its diagonal copies at either receiver. -/
theorem normalize (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (hn : 0 < n)
    (x : ι → EuclideanSpace ℝ (Fin n)) {P q g : ℝ} (hP : 0 < P) (hq : 0 < q)
    (hg : g^2 = q) (hx : Centered (MatrixKL.law p x) P) :
    ∃ F : Profiles.Curve,
      F.D (Scaling.fraction (q*P)) = entropy (stdGaussian (EuclideanSpace ℝ (Fin n))) -
        Deficits.h n (entropy (KernelDPI.noisy g (MatrixKL.law p x))) (1+q*P) ∧
      ∀ d : ℝ, d^2 * P = Scaling.fraction (q*P) →
        ∀ a ∈ Ico 0 (1/Scaling.fraction (q*P)),
          raw (Scaling.fraction (q*P)) p (fun i => d • x i) a =
            F.normalized (Scaling.fraction (q*P)) a := by
  obtain ⟨hm, hw⟩ := unit_moments hx hP hp
  refine ⟨unitCurve hp h1 hn hm hw, deficit_eq_entropy hp h1 x hP hq hg, ?_⟩
  intro d hd a ha
  exact raw_eq_signed p x hP (by unfold Scaling.fraction; positivity) hd ha


/-- The scalar deficit of a general input, with strength η and power P.
At zero the observation is exactly the standard Gaussian. -/
def value (μ : Measure (EuclideanSpace ℝ (Fin n))) (P η : ℝ) : ℝ :=
  (n:ℝ)/2 * Real.log (1 + ScalarMMSE.snr η) -
    (entropy (KernelDPI.noisy (Real.sqrt (ScalarMMSE.snr η / P)) μ) -
      entropy (stdGaussian (EuclideanSpace ℝ (Fin n))))

theorem value_zero (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ]
    (P : ℝ) : value μ P 0 = 0 := by
  simp [value, ScalarMMSE.snr, KernelDPI.noisy_zero]

/-- Rewriting the finite scalar curve by the entropy of the actual output
law does not require a moment condition. -/
theorem value_finite (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (x : ι → EuclideanSpace ℝ (Fin n)) {P η : ℝ} (_hP : 0 < P)
    (hη : η ∈ Ico (0:ℝ) 1) :
    value (MatrixKL.law p x) P η =
      ScalarMMSE.deficit p (fun i => (Real.sqrt P)⁻¹ • x i) η := by
  have hd := sub_pos.mpr hη.2
  have he : 1 + ScalarMMSE.snr η = (1-η)⁻¹ := by
    unfold ScalarMMSE.snr
    field_simp
    ring
  rw [value, he, Real.log_inv, ← MatrixKL.scaled_entropy hp hs x, ScalarMMSE.deficit,
    Real.sqrt_div (show 0 ≤ ScalarMMSE.snr η from div_nonneg hη.1 hd.le),
    div_eq_mul_inv (Real.sqrt _) (Real.sqrt P), finrank_euclideanSpace, Fintype.card_fin]
  unfold ScalarMMSE.signal
  simp only [smul_smul, mul_neg, neg_mul]

/-- The finite entropy representation holds simultaneously along the
entire scalar curve and for every admissible diagonal input scaling. -/
theorem curve_entropy (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (hn : 0 < n)
    (x : ι → EuclideanSpace ℝ (Fin n)) {P : ℝ} (hP : 0 < P)
    (hx : Centered (MatrixKL.law p x) P) :
    ∃ F : Profiles.Curve, (∀ η ∈ Ico (0:ℝ) 1, F.D η = value (MatrixKL.law p x) P η) ∧
      ∀ R : ℝ, 0 < R → ∀ d : ℝ, d^2 * P = R → ∀ a ∈ Ico 0 (1/R),
        raw R p (fun i => d • x i) a = F.normalized R a := by
  obtain ⟨hm, hw⟩ := unit_moments hx hP hp
  refine ⟨unitCurve hp h1 hn hm hw, fun _ ht => (value_finite hp h1 x hP ht).symm, ?_⟩
  intro R hR d hd a ha
  exact raw_eq_signed p x hP hR hd ha

end
end TIN.ScalarNormalize
