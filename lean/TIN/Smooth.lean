import TIN.Sharp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Smoothness of the constant-intercept interpolation

The bridge identity in (22) expresses the shifted variance as a local
inverse of M evaluated at a smooth function of time. Strict decrease
gives a single inverse on the positive half-line. Its local smoothness
follows from the nonvanishing derivative. All regularity conclusions
are restricted to the half-open interpolation interval.
-/

namespace TIN.Sharp

open Filter Topology
open scoped ContDiff

noncomputable section

variable {m t τ a k : ℝ}

theorem M_smooth (hm : 0 < m) (ht : 0 < t) : ContDiffAt ℝ ∞ (M m) t := by
  have hc : ContDiffAt ℝ ∞ (fun v : ℝ => 1 + m / v) t :=
    contDiffAt_const.add (contDiffAt_const.div contDiffAt_id ht.ne')
  exact ((contDiffAt_const.add contDiffAt_id).mul
    (hc.log (by dsimp; positivity))).sub contDiffAt_const

/-- Inverse on the positive branch. Values outside the range are unused. -/
def invM (m : ℝ) : ℝ → ℝ := Function.invFunOn (M m) (Set.Ioi 0)

theorem invM_M (hm : 0 < m) (ht : 0 < t) : invM m (M m t) = t :=
  (M_strictAntiOn hm).injOn.leftInvOn_invFunOn ht

theorem invM_smooth (hm : 0 < m) (ht : 0 < t) :
    ContDiffAt ℝ ∞ (invM m) (M m t) := by
  have hu : 1 < 1 + m / t := lt_add_of_pos_right _ (div_pos hm ht)
  have hd : Real.log (1 + m / t) - m / t < 0 := by
    simpa using Real.log_lt_sub_one_of_pos (zero_lt_one.trans hu) hu.ne'
  have hd' := (M_deriv hm ht).hasFDerivAt_equiv hd.ne
  have hM := M_smooth hm ht
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  apply (hM.to_localInverse hd' hn).congr_of_eventuallyEq
  have hleft : ∀ᶠ x in 𝓝 t, invM m (M m x) = x := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    exact invM_M hm hx
  exact (hM.hasStrictFDerivAt hd' hn).localInverse_unique hleft

theorem weight_smooth (τ a t : ℝ) : ContDiffAt ℝ ∞ (weight τ a) t :=
  contDiffAt_const.add
    (((contDiffAt_id.sub contDiffAt_const).div_const _).mul contDiffAt_const)

/-- M evaluated at the shifted variance, using only the prescribed
intercept. -/
def shiftedValue (m τ a t : ℝ) : ℝ :=
  M m t - (m + t) * (a * h0 m) / weight τ a t

theorem shiftedValue_eq (hm : 0 < m) (hτ : 0 < τ) (ht : t ∈ Set.Ico τ 1)
    (ha : 1 ≤ a) (hk : 0 < k) (he : weight τ a t * H m t k = a * h0 m) :
    shiftedValue m τ a t = M m (t + k * (m + t)) := by
  have hw := weight_pos (ht.1.trans_lt ht.2) ht.1 ha
  unfold shiftedValue
  rw [← he, mul_left_comm, mul_div_cancel_left₀ _ hw.ne',
    bridge_weighted hm (hτ.trans_le ht.1) hk, sub_sub_cancel]

theorem shiftedValue_smooth (hm : 0 < m) (hτ : 0 < τ) (ht : t ∈ Set.Ico τ 1)
    (ha : 1 ≤ a) : ContDiffAt ℝ ∞ (shiftedValue m τ a) t :=
  (M_smooth hm (hτ.trans_le ht.1)).sub
    (((contDiffAt_const.add contDiffAt_id).mul contDiffAt_const).div
      (weight_smooth τ a t) (weight_pos (ht.1.trans_lt ht.2) ht.1 ha).ne')

/-- Every positive solution of the constant-intercept equation is
smooth on the whole interpolation interval, including the initial
point in the sense of one-sided derivatives. -/
theorem interpolation_smooth (hm : 0 < m) (hτ : 0 < τ) (ha : 1 ≤ a)
    {K : ℝ → ℝ}
    (he : ∀ t ∈ Set.Ico τ 1, 0 < K t ∧ weight τ a t * H m t (K t) = a * h0 m) :
    ContDiffOn ℝ ∞ K (Set.Ico τ 1) := by
  let L := fun t => (invM m (shiftedValue m τ a t) - t) / (m + t)
  have hL : ContDiffOn ℝ ∞ L (Set.Ico τ 1) := by
    intro t ht
    have ht0 := hτ.trans_le ht.1
    obtain ⟨hk, hke⟩ := he t ht
    have hi : ContDiffAt ℝ ∞ (invM m) (shiftedValue m τ a t) := by
      rw [shiftedValue_eq hm hτ ht ha hk hke]
      exact invM_smooth hm (by positivity)
    have hs := hi.comp t (shiftedValue_smooth hm hτ ht ha)
    have hLt : ContDiffAt ℝ ∞ L t :=
      (hs.sub contDiffAt_id).div (contDiffAt_const.add contDiffAt_id)
        (show m + t ≠ 0 by positivity)
    exact hLt.contDiffWithinAt
  apply hL.congr
  intro t ht
  have ht0 := hτ.trans_le ht.1
  obtain ⟨hk, hke⟩ := he t ht
  unfold L
  rw [shiftedValue_eq hm hτ ht ha hk hke, invM_M hm (by positivity),
    add_sub_cancel_left, mul_div_cancel_right₀ _ (by positivity)]

/-- Smooth interpolation with the three monotonicities and endpoint
limits of Appendix A. The two scalar conditions are the only bounds
on λ and the initial coefficient, besides positivity and λ ≥ 1. -/
theorem smooth_interpolation (hm : 0 < m) (hτ : 0 < τ) (hτ1 : τ < 1)
    (hk : 0 < k) (ha : 1 ≤ a) (h : scalarTest m τ k a) :
    ∃ K : ℝ → ℝ,
      (∀ t ∈ Set.Ico τ 1, 0 < K t ∧ weight τ a t * H m t (K t) = a * h0 m) ∧
      K τ ≤ k ∧
      ContDiffOn ℝ ∞ K (Set.Ico τ 1) ∧
      ContDiffOn ℝ ∞ (fun t => weight τ a t * K t) (Set.Ico τ 1) ∧
      ContDiffOn ℝ ∞ (fun t => t + t / K t) (Set.Ico τ 1) ∧
      StrictMonoOn K (Set.Ico τ 1) ∧
      StrictMonoOn (fun t => weight τ a t * K t) (Set.Ico τ 1) ∧
      StrictAntiOn (fun t => t + t / K t) (Set.Ico τ 1) ∧
      Tendsto K (𝓝[<] 1) atTop ∧
      Tendsto (fun t => weight τ a t * K t) (𝓝[<] 1) atTop ∧
      Tendsto (fun t => t + t / K t) (𝓝[<] 1) (𝓝 1) := by
  obtain ⟨K, he, hi, hrest⟩ := interpolation hm hτ hτ1 hk ha h
  have hK := interpolation_smooth hm hτ ha he
  have hweight : ContDiffOn ℝ ∞ (weight τ a) (Set.Ico τ 1) :=
    fun t _ => (weight_smooth τ a t).contDiffWithinAt
  refine ⟨K, he, hi, hK, hweight.mul hK, ?_, hrest⟩
  exact contDiffOn_id.add (contDiffOn_id.div hK (fun t ht => (he t ht).1.ne'))

end

end TIN.Sharp
