import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.MeasureTheory.Function.L2Space

/-!
# A single smoothing sequence for two local square errors

The normalized bump of outer radius 1/(n+1) is independent of the function.
For an L² function, the square of the mollified function is bounded by
the mollification of its square. The resulting error envelope has constant
integral, so truncating the nonnegative difference reduces the proof to
dominated convergence. A compact cutoff then permits any continuous
multiplier, even when the product fails to be globally square integrable.
-/

namespace TIN.Mollify
open MeasureTheory Filter Set ContinuousLinearMap
open scoped Convolution Topology ContDiff
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {f W : E → ℝ}

/-- Inner radius half of the specified outer radius. -/
def bump (n : ℕ) : ContDiffBump (0 : E) :=
  ⟨1 / (n+1 : ℝ) / 2, 1 / (n+1 : ℝ), by positivity, half_lt_self (by positivity)⟩

/-- Unit-mass smooth nonnegative mollifier for the given Haar measure. -/
def phi (μ : Measure E) (n : ℕ) : E → ℝ := (bump n).normed μ

omit [BorelSpace E] in
theorem smooth (μ : Measure E) (n : ℕ) : ContDiff ℝ ∞ (phi μ n) :=
  (bump n).contDiff_normed

theorem compact (μ : Measure E) [μ.IsAddHaarMeasure] (n : ℕ) :
    HasCompactSupport (phi μ n) := (bump n).hasCompactSupport_normed

private theorem ae_limit (hf : LocallyIntegrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n => (phi μ n ⋆[lsmul ℝ ℝ, μ] f) x) atTop (𝓝 (f x)) := by
  refine ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ := fun n => bump n) (K := 2) tendsto_one_div_add_atTop_nhds_zero_nat ?_ hf
  filter_upwards with n
  simp only [bump]
  linarith

private theorem swap (f : E → ℝ) (n : ℕ) (x : E) :
    (f ⋆[lsmul ℝ ℝ, μ] phi μ n) x = (phi μ n ⋆[lsmul ℝ ℝ, μ] f) x := by
  rw [convolution_eq_swap, convolution_def]
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)

private theorem sq_bound (hf : MemLp f 2 μ) (n : ℕ) (x : E) :
    ((phi μ n ⋆[lsmul ℝ ℝ, μ] f) x)^2 ≤
      (phi μ n ⋆[lsmul ℝ ℝ, μ] fun y => f y ^ 2) x := by
  let a := (phi μ n ⋆[lsmul ℝ ℝ, μ] f) x
  have hi : Integrable (fun y => phi μ n y * f (x-y)) μ :=
    (compact μ n).convolutionExists_left (lsmul ℝ ℝ) (bump n).continuous_normed
      (hf.locallyIntegrable (by norm_num)) x
  have hi₂ : Integrable (fun y => phi μ n y * (f (x-y))^2) μ :=
    (compact μ n).convolutionExists_left (lsmul ℝ ℝ) (bump n).continuous_normed
      hf.integrable_sq.locallyIntegrable x
  have hp : Integrable (phi μ n) μ := (bump n).integrable_normed
  have hn : ∫ y, phi μ n y ∂μ = 1 := (bump n).integral_normed
  have ht := integral_mono ((hi.const_mul (2*a)).sub (hp.const_mul (a^2))) hi₂ (by
    intro y
    have hpos : 0 ≤ phi μ n y := (bump n).nonneg_normed y
    change 2*a*(phi μ n y * f (x-y)) - a^2*phi μ n y ≤ phi μ n y*(f (x-y))^2
    linarith only [mul_nonneg hpos (sq_nonneg (f (x-y)-a))])
  simp only [Pi.sub_apply] at ht
  rw [integral_sub (hi.const_mul _) (hp.const_mul _), integral_const_mul, integral_const_mul, hn] at ht
  change 2*a*a - a^2*1 ≤ _ at ht
  change a^2 ≤ ∫ y, phi μ n y*(f (x-y))^2 ∂μ
  linarith only [ht]

private theorem squeeze_integral {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {D B : ℕ → X → ℝ} {b : X → ℝ}
    (hD : ∀ n, AEStronglyMeasurable (D n) ν)
    (hB : ∀ n, Integrable (B n) ν) (hb : Integrable b ν)
    (h0 : ∀ x, 0 ≤ b x)
    (hle : ∀ n x, 0 ≤ D n x ∧ D n x ≤ B n x)
    (hint : ∀ n, ∫ x, B n x ∂ν = ∫ x, b x ∂ν)
    (hl : ∀ᵐ x ∂ν, Tendsto (fun n => B n x - D n x) atTop (𝓝 (b x))) :
    Tendsto (fun n => ∫ x, D n x ∂ν) atTop (𝓝 0) := by
  let A (n : ℕ) (x : X) := min (b x) (B n x - D n x)
  have hm (n : ℕ) : AEStronglyMeasurable (A n) ν :=
    hb.aestronglyMeasurable.inf ((hB n).aestronglyMeasurable.sub (hD n))
  have hA (n : ℕ) : ∀ᵐ x ∂ν, ‖A n x‖ ≤ b x := by
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ A n x from
      le_min (h0 x) (sub_nonneg.mpr (hle n x).2))]
    exact min_le_left _ _
  have hlim : ∀ᵐ x ∂ν, Tendsto (fun n => A n x) atTop (𝓝 (b x)) := by
    filter_upwards [hl] with x hx
    simpa [A] using (tendsto_const_nhds (x := b x)).min hx
  have ht := (tendsto_const_nhds (x := ∫ x, b x ∂ν)).sub
    (tendsto_integral_of_dominated_convergence b hm hb hA hlim)
  rw [sub_self] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
  · intro n
    exact integral_nonneg fun x => (hle n x).1
  · intro n
    dsimp
    rw [← hint n, ← integral_sub (hB n) (hb.mono' (hm n) (hA n))]
    apply integral_mono_of_nonneg (Eventually.of_forall fun x => (hle n x).1)
      ((hB n).sub (hb.mono' (hm n) (hA n)))
    exact Eventually.of_forall fun x => le_sub_comm.mpr (min_le_right _ _)

/-- Global mean-square convergence along the chosen sequence. -/
theorem globalL2 (hf : MemLp f 2 μ) :
    Tendsto (fun n => ∫ x, (f x - (f ⋆[lsmul ℝ ℝ, μ] phi μ n) x)^2 ∂μ)
      atTop (𝓝 0) := by
  let F (n : ℕ) := phi μ n ⋆[lsmul ℝ ℝ, μ] f
  let S (n : ℕ) := phi μ n ⋆[lsmul ℝ ℝ, μ] (fun y => f y ^ 2)
  let B (n : ℕ) (x : E) := 2 * f x ^ 2 + 2 * S n x
  let b (x : E) := 4 * f x ^ 2
  have hl := hf.locallyIntegrable (by norm_num)
  have h₂ := hf.integrable_sq
  have hi (n : ℕ) : Integrable (S n) μ :=
    (bump n).integrable_normed.integrable_convolution (lsmul ℝ ℝ) h₂
  simp only [swap]
  refine squeeze_integral (B := B) (b := b) ?_
    (fun n => (h₂.const_mul 2).add ((hi n).const_mul 2)) (h₂.const_mul 4)
    (fun x => by unfold b; positivity) ?_ ?_ ?_
  · intro n
    have hc : Continuous (F n) :=
      (compact μ n).continuous_convolution_left (lsmul ℝ ℝ) (bump n).continuous_normed hl
    exact (hf.aestronglyMeasurable.sub hc.aestronglyMeasurable).pow 2
  · intro n x
    refine ⟨sq_nonneg _, ?_⟩
    change (f x - F n x)^2 ≤ 2*f x^2 + 2*S n x
    have hs : F n x ^ 2 ≤ S n x := sq_bound hf n x
    linarith only [hs, sq_nonneg (f x + F n x)]
  · intro n
    have hS : ∫ x, S n x ∂μ = ∫ x, f x^2 ∂μ := by
      unfold S phi
      rw [integral_convolution (lsmul ℝ ℝ) (bump n).integrable_normed h₂,
        ContDiffBump.integral_normed, lsmul_apply, one_smul]
    unfold B b
    rw [integral_add (h₂.const_mul _) ((hi n).const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, hS]
    ring
  · filter_upwards [ae_limit hl, ae_limit h₂.locallyIntegrable] with x hx hy
    have ht := ((tendsto_const_nhds (x := 2*f x^2)).add (hy.const_mul 2)).sub
      (((tendsto_const_nhds (x := f x)).sub hx).pow 2)
    rw [show 2*f x^2 + 2*f x^2 - (f x - f x)^2 = b x by unfold b; ring] at ht
    exact ht

/-- The global errors here are genuine integrable functions. -/
theorem memLp_phi (hf : MemLp f 2 μ) (n : ℕ) :
    MemLp (f ⋆[lsmul ℝ ℝ, μ] phi μ n) 2 μ := by
  have hs : f ⋆[lsmul ℝ ℝ, μ] phi μ n = phi μ n ⋆[lsmul ℝ ℝ, μ] f :=
    funext (swap f n)
  rw [hs]
  have hc : Continuous (phi μ n ⋆[lsmul ℝ ℝ, μ] f) :=
    (compact μ n).continuous_convolution_left (lsmul ℝ ℝ)
      (bump n).continuous_normed (hf.locallyIntegrable (by norm_num))
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
  have hS := (bump n).integrable_normed.integrable_convolution (lsmul ℝ ℝ) hf.integrable_sq
  refine hS.mono' (hc.pow 2).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact sq_bound hf n x

theorem on_set (hf : MemLp f 2 μ) (K : Set E) :
    Tendsto (fun n => ∫ x in K, (f x - (f ⋆[lsmul ℝ ℝ, μ] phi μ n) x)^2 ∂μ)
      atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (globalL2 hf)
  · intro n
    exact integral_nonneg fun x => sq_nonneg _
  · intro n
    exact setIntegral_le_integral (hf.sub (memLp_phi hf n)).integrable_sq
      (Eventually.of_forall fun _ => sq_nonneg _)

private theorem in_ball (n : ℕ) {y : E} (hy : phi μ n y ≠ 0) :
    y ∈ Metric.closedBall (0 : E) 1 := by
  have h : y ∈ Function.support ((bump n).normed μ) := hy
  rw [ContDiffBump.support_normed_eq, Metric.mem_ball] at h
  exact Metric.mem_closedBall.mpr (h.le.trans
    (show 1 / (n+1 : ℝ) ≤ 1 by rw [div_le_iff₀ (by positivity)]; simp))

/-- On a compact set we can truncate Wf to its compact unit neighborhood,
which contains every point used by the mollifiers at every index. -/
theorem localL2 (hf : MemLp f 2 μ) (hW : Continuous W) (K : Set E) (hK : IsCompact K) :
    Tendsto (fun n => ∫ x in K, (W x * f x -
      ((W * f) ⋆[lsmul ℝ ℝ, μ] phi μ n) x)^2 ∂μ) atTop (𝓝 0) := by
  let J := (fun p : E × E => p.1 - p.2) '' (K ×ˢ Metric.closedBall (0 : E) 1)
  have hJ : IsCompact J := (hK.prod (isCompact_closedBall _ _)).image
    (continuous_fst.sub continuous_snd)
  have hmem {x y : E} (hx : x ∈ K) (hy : y ∈ Metric.closedBall (0 : E) 1) :
      x-y ∈ J := ⟨(x,y),⟨hx,hy⟩,rfl⟩
  let F := J.indicator (W * f)
  obtain ⟨M,hM⟩ := hJ.exists_bound_of_continuousOn hW.continuousOn
  have hm : MemLp F 2 μ := by
    apply (hf.const_mul M).mono
      ((hW.aestronglyMeasurable.mul hf.aestronglyMeasurable).indicator hJ.measurableSet)
    filter_upwards with x
    by_cases hx : x ∈ J
    · simp only [indicator_of_mem hx, Pi.mul_apply, norm_mul]
      exact mul_le_mul_of_nonneg_right ((hM x hx).trans (le_abs_self M)) (norm_nonneg _)
    · rw [indicator_of_notMem hx, norm_zero]
      exact norm_nonneg _
  apply (on_set hm K).congr'
  filter_upwards with n
  apply setIntegral_congr_fun hK.measurableSet
  intro x hx
  have hxJ : x ∈ J := by
    simpa using hmem hx (Metric.mem_closedBall_self (zero_le_one : (0:ℝ) ≤ 1))
  have he : (F ⋆[lsmul ℝ ℝ, μ] phi μ n) x = ((W*f) ⋆[lsmul ℝ ℝ, μ] phi μ n) x := by
    rw [convolution_eq_swap, convolution_eq_swap]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : phi μ n y = 0
    · simp [hy]
    · rw [show F (x-y) = (W*f) (x-y) from indicator_of_mem (hmem hx (in_ball n hy)) _]
  dsimp only
  rw [he, show F x = W x * f x from indicator_of_mem hxJ (W*f)]

/-- One smooth compactly supported function achieves both accuracy goals. -/
theorem approximate (hf : MemLp f 2 μ) (hW : Continuous W) (K : Set E) (hK : IsCompact K)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ φ : E → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∫ x in K, (f x - (f ⋆[lsmul ℝ ℝ, μ] φ) x)^2 ∂μ) ≤ ε ∧
      (∫ x in K, (W x * f x - ((W * f) ⋆[lsmul ℝ ℝ, μ] φ) x)^2 ∂μ) ≤ ε := by
  obtain ⟨n, hn, hw⟩ := (((on_set hf K).eventually_lt_const hε).and
    ((localL2 hf hW K hK).eventually_lt_const hε)).exists
  exact ⟨phi μ n, smooth μ n, compact μ n, hn.le, hw.le⟩

end
end TIN.Mollify

