import TIN.ScalarNormalize
import TIN.FullQuantize
import TIN.SmoothContinuity
import TIN.InteriorCurve
import TIN.ZeroCurve
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Scalar curve for arbitrary centered inputs

Pass convexity through finite approximations of the signal, keeping the
power fixed. The derivative at positive strengths comes from smoothing.
At the origin only a right derivative is needed. Convexity then forces
the slope to be continuous on the full half-open interval.
-/

namespace TIN.GeneralCurve

open MeasureTheory ProbabilityTheory Set Filter EntropyKL ScalarNormalize
open scoped Topology

noncomputable section


section Calculus

variable {f : ℝ → ℝ}

/-- Slopes of a convex function differentiable up to its left endpoint
are continuous there as well as in the interior. A nearby secant gives
an intermediate derivative, then monotonicity controls the entire side. -/
theorem continuous_deriv (hc : ConvexOn ℝ (Ico 0 1) f)
    (hd : DifferentiableOn ℝ f (Ico 0 1)) :
    ContinuousOn (derivWithin f (Ico 0 1)) (Ico 0 1) := by
  let S := Ico (0 : ℝ) 1
  let d := derivWithin f S
  have hm := hc.monotoneOn_derivWithin hd
  have secant {u v : ℝ} (hu : u ∈ S) (hv : v ∈ S) (huv : u < v) :
      ∃ z ∈ S, u < z ∧ z < v ∧ d z = slope f u v := by
    have hsub : Icc u v ⊆ S := (convex_Ico _ _).ordConnected.out hu hv
    obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope f d huv (hd.continuousOn.mono hsub)
      (fun t ht => (hd t (hsub (Ioo_subset_Icc_self ht))).hasDerivWithinAt.hasDerivAt
        (Ico_mem_nhds (hu.1.trans_lt ht.1) (ht.2.trans hv.2)))
    exact ⟨z, hsub (Ioo_subset_Icc_self hz), hz.1, hz.2, by rw [slope_def_field, he]⟩
  intro x hx
  have hdx := (hd x hx).hasDerivWithinAt
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
  · rcases hx.1.eq_or_lt with h | h
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact ha.trans_le (hm hx hy (h ▸ hy.1))
    have hlt : S ∈ 𝓝[<] x := mem_of_superset (Ico_mem_nhdsLT h)
      (Ico_subset_Ico_right hx.2.le)
    have hs := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp
      (hdx.mono_of_mem_nhdsWithin hlt)
    obtain ⟨u, hu, hux, hus⟩ := ((eventually_mem_set.mpr hlt).and
      ((eventually_mem_set.mpr self_mem_nhdsWithin).and (hs.eventually (lt_mem_nhds ha)))).exists
    obtain ⟨z, hz, _, hzx, he⟩ := secant hu hx hux
    rw [slope_comm] at hus
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds hzx)] with y hy hzy
    exact (hus.trans_eq he.symm).trans_le (hm hz hy (le_of_lt hzy))
  · have hgt : S ∈ 𝓝[>] x := mem_of_superset (Ico_mem_nhdsGT hx.2)
      (Ico_subset_Ico_left hx.1)
    have hs := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
      (hdx.mono_of_mem_nhdsWithin hgt)
    obtain ⟨v, hv, hxv, hvs⟩ := ((eventually_mem_set.mpr hgt).and
      ((eventually_mem_set.mpr self_mem_nhdsWithin).and (hs.eventually (gt_mem_nhds hb)))).exists
    obtain ⟨z, hz, hxz, _, he⟩ := secant hx hv hxv
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds hxz)] with y hy hyz
    exact (hm hy hz (le_of_lt hyz)).trans_lt (he.trans_lt hvs)

/-- The right derivative at zero and the interior derivative suffice
to recover all the properties in the path definition of a curve. -/
def of_convex (hc : ConvexOn ℝ (Ico 0 1) f) (hf : f 0 = 0)
    (hz : HasDerivWithinAt f 0 (Ici 0) 0)
    (hi : ∀ t ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ f t) : Profiles.Curve :=
  let hd : DifferentiableOn ℝ f (Ico 0 1) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | h
    · exact hz.differentiableWithinAt.mono Ico_subset_Ici_self
    exact (hi t ⟨h, ht.2⟩).differentiableWithinAt
  { D := f
    slope := derivWithin f (Ico 0 1)
    D_zero := hf
    slope_zero := (hz.mono Ico_subset_Ici_self).derivWithin
      (uniqueDiffOn_Ico _ _ _ (left_mem_Ico.mpr zero_lt_one))
    cont := hd.continuousOn
    slope_cont := continuous_deriv hc hd
    mono := hc.monotoneOn_derivWithin hd
    deriv := fun t ht => (hd t (Ioo_subset_Ico_self ht)).hasDerivWithinAt.hasDerivAt
      (Ico_mem_nhds ht.1 ht.2) }

end Calculus


variable {n : ℕ} {P : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}

section Approximation

/-- The observation gain is held fixed during quantization. Mean-square
convergence survives multiplication by any real gain. -/
theorem entropy_limit [IsProbabilityMeasure μ] (A : FullQuantize.Family μ P) (g : ℝ) :
    Tendsto (fun i => entropy (KernelDPI.noisy g (μ.map (A.A i)))) atTop
      (𝓝 (entropy (KernelDPI.noisy g μ))) := by
  have hm : Tendsto (fun i => ∫ x, ‖g • A.A i x - g • x‖^2 ∂μ) atTop (𝓝 0) := by
    simp only [← smul_sub, norm_smul, mul_pow, integral_const_mul]
    simpa only [mul_zero] using A.mse.const_mul (‖g‖^2)
  have ht := SmoothContinuity.entropy_tendsto
    (fun i => (A.meas i).const_smul g) (measurable_const_smul g)
    (fun i => (A.lp i).const_smul g) (A.base_lp.const_smul g) hm
  unfold KernelDPI.noisy
  refine ht.congr' (Eventually.of_forall fun i => ?_)
  dsimp only
  rw [Measure.map_map (by fun_prop) (A.meas i)]
  rfl

/-- Pointwise convergence of the scalar deficits, including zero. -/
theorem value_limit [IsProbabilityMeasure μ] (A : FullQuantize.Family μ P) (η : ℝ) :
    Tendsto (fun i => value (μ.map (A.A i)) P η) atTop (𝓝 (value μ P η)) :=
  ((entropy_limit A _).sub_const _).const_sub _

/-- The MMSE argument for finite priors implies convexity for every
centered input with finite second moment, without a derivative limit. -/
theorem convex [IsProbabilityMeasure μ] (hn : 0 < n) (hP : 0 < P) (hx : Centered μ P) :
    ConvexOn ℝ (Ico 0 1) (value μ P) := by
  obtain ⟨A⟩ := FullQuantize.exists_family hx
  have hc (i : ℕ) : ConvexOn ℝ (Ico 0 1) (value (μ.map (A.A i)) P) := by
    obtain ⟨m, hm, p, x, hp, h1, he⟩ := A.atoms i
    let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    rw [he]
    exact (ScalarMMSE.deficit_convex hp h1 (by simpa using (Nat.cast_pos (α := ℝ)).mpr hn)
      (fun i => (Real.sqrt P)⁻¹ • x i)).congr fun _ ht => (value_finite hp h1 x hP ht).symm
  refine ⟨convex_Ico _ _, ?_⟩
  intro x hx' y hy a b ha hb hab
  simp only [smul_eq_mul]
  exact le_of_tendsto_of_tendsto' (value_limit A _)
    (((value_limit A x).const_mul a).add ((value_limit A y).const_mul b))
    (fun i => (hc i).2 hx' hy ha hb hab)

end Approximation


/-- Only the low-strength endpoint remains in this intermediate formulation.
Interior differentiability follows by the Gaussian heat flow. -/
def curve_of_zero [IsProbabilityMeasure μ] (hn : 0 < n) (hP : 0 < P) (hx : Centered μ P)
    (hz : HasDerivWithinAt (value μ P) 0 (Ici 0) 0) : Profiles.Curve :=
  of_convex (convex hn hP hx) (value_zero μ P) hz
    (fun _ hη => InteriorCurve.interior hn hP hx hη)


variable [IsProbabilityMeasure μ]

/-- The scalar curve of a centered law of positive power, with arbitrary
dependence among its coordinates. -/
def curve (hn : 0 < n) (hP : 0 < P) (hx : Centered μ P) : Profiles.Curve :=
  curve_of_zero hn hP hx (ZeroCurve.at_zero hn hP hx)

theorem curve_exists (hn : 0 < n) (hP : 0 < P) (hx : Centered μ P) :
    ∃ F : Profiles.Curve, F.D = value μ P :=
  ⟨curve hn hP hx, rfl⟩

/-- The path derivative and the continuous slope of the constructed curve
agree everywhere on the strength interval, including zero. -/
theorem profile_eq (hn : 0 < n) (hP : 0 < P) (hx : Centered μ P) :
    EqOn (PathIntegral.profile (value μ P)) (curve hn hP hx).slope (Ico 0 1) :=
  fun t ht => ((curve hn hP hx).right ht).derivWithin (uniqueDiffOn_Ici _ t ht.1)


/-- The observation entropy depends on the squared gain. This follows
by reflecting the Gaussian noise for each finite approximation before
passing to the limit. -/
theorem entropy_of_sq_eq (hx : Centered μ P) {g r : ℝ} (h : g^2 = r^2) :
    entropy (KernelDPI.noisy g μ) = entropy (KernelDPI.noisy r μ) := by
  obtain ⟨A⟩ := FullQuantize.exists_family hx
  refine tendsto_nhds_unique ((entropy_limit A g).congr' ?_) (entropy_limit A r)
  refine Eventually.of_forall fun i => ?_
  obtain ⟨m, hm, p, x, hp, h1, he⟩ := A.atoms i
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have ht := information_of_sq_eq p x h
  rw [MatrixKL.scaled_entropy hp h1, MatrixKL.scaled_entropy hp h1] at ht
  dsimp only
  rw [he]
  exact sub_left_injective ht

/-- At the outgoing interference fraction the curve equals the physical
deficit for either sign of the gain, including a zero gain. -/
theorem value_fraction (hP : 0 < P) (hx : Centered μ P) {q g : ℝ} (hg : g^2 = q) :
    value μ P (Scaling.fraction (q*P)) =
      entropy (stdGaussian (EuclideanSpace ℝ (Fin n))) -
      Deficits.h n (entropy (KernelDPI.noisy g μ)) (1+q*P) := by
  have hq : 0 ≤ q := hg ▸ sq_nonneg g
  have hv := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hq hP.le)
  have hs : ScalarMMSE.snr (Scaling.fraction (q*P)) = q*P := by
    have hd : 1 - Scaling.fraction (q*P) = (1+q*P)⁻¹ := by
      unfold Scaling.fraction
      field_simp
      ring
    rw [ScalarMMSE.snr, hd, Scaling.fraction]
    field_simp
  rw [value, hs, mul_div_cancel_right₀ _ hP.ne',
    entropy_of_sq_eq hx ((Real.sq_sqrt hq).trans hg.symm), Deficits.h, Real.log_sqrt hv.le]
  ring

end
end TIN.GeneralCurve
