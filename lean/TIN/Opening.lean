import TIN.Theorems
import TIN.TableOld
import TIN.Examples

/-!
# Reduced parameters and the two introductory channels

The earlier sufficient condition has a simple endpoint in the symmetric
reduced coordinate. We also treat zero interference directly by the set
of optimal powers. All capacity statements refer to operational codes.
-/
namespace TIN.Opening

open Filter Set Operational TIN.Symmetric
open scoped Topology
noncomputable section

/-- Values of the common reduced parameter u certified by the older test
at a specified gain magnitude, with arbitrary positive symmetric power. -/
def previousRegion (g : ℝ) : Set ℝ :=
  {u | ∃ P : ℝ, 0 < P ∧ u = g * Examples.B P g ∧ Chord.previous (g^2) (g^2) P P}

/-- The positive root of u² + gu = 1. -/
def previousEndpoint (g : ℝ) : ℝ := (Real.sqrt (g ^ 2 + 4) - g) / 2

private theorem previous_scalar (g P : ℝ) :
    Chord.previous (g^2) (g^2) P P ↔
      (g * Examples.B P g)^2 + g * (g * Examples.B P g) ≤ 1 := by
  rw [TableOld.previous_iff]
  unfold TableOld.previous Examples.B
  ring_nf

/-- Each positive power gives u > g. Conversely the power (u-g)/g³
realizes any u in the stated interval, including its right endpoint. -/
theorem previousRegion_eq {g : ℝ} (hg : 0 < g) :
    previousRegion g = Ioc g (previousEndpoint g) := by
  ext u
  have hs := Real.sq_sqrt (show 0 ≤ g ^ 2 + 4 by positivity)
  have hn := Real.sqrt_nonneg (g ^ 2 + 4)
  constructor
  · rintro ⟨P,hP,rfl,h⟩
    have hu : g < g * Examples.B P g := by
      unfold Examples.B
      exact lt_mul_of_one_lt_right hg (lt_add_of_pos_right 1 (by positivity))
    refine ⟨hu, ?_⟩
    replace h := (previous_scalar g P).mp h
    unfold previousEndpoint
    by_contra! ht
    nlinarith only [hs, h, mul_pos
      (show 0 < 2 * (g * Examples.B P g) + g - Real.sqrt (g^2 + 4) by linarith only [ht])
      (show 0 < 2 * (g * Examples.B P g) + g + Real.sqrt (g^2 + 4) by
        linarith only [hu,hg,hn])]
  · rintro ⟨hu,he⟩
    let P := (u - g) / g ^ 3
    have hp : 0 < P := div_pos (sub_pos.mpr hu) (by positivity)
    have heq : u = g * Examples.B P g := by
      unfold Examples.B P
      field_simp
      ring
    refine ⟨P, hp, heq, (previous_scalar g P).mpr ?_⟩
    rw [← heq]
    unfold previousEndpoint at he
    nlinarith only [hs, mul_nonneg
      (show 0 ≤ Real.sqrt (g^2 + 4) - (2*u + g) by linarith only [he])
      (show 0 ≤ Real.sqrt (g^2 + 4) + (2*u + g) by linarith only [hn,hu,hg])]

theorem previous_isGreatest {g : ℝ} (hg : 0 < g) (hg' : g < 1 / Real.sqrt 2) :
    IsGreatest (previousRegion g) (previousEndpoint g) := by
  have hq := pow_lt_pow_left₀ hg' hg.le (by norm_num : (2 : ℕ) ≠ 0)
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hq
  have hlt : g < previousEndpoint g := by
    unfold previousEndpoint
    have hs : 3*g < Real.sqrt (g^2+4) := by
      nlinarith [Real.sqrt_nonneg (g^2+4), Real.sq_sqrt (show 0 ≤ g^2+4 by positivity)]
    linarith
  rw [previousRegion_eq hg]
  exact ⟨⟨hlt,le_rfl⟩, fun _ h => h.2⟩

/-- As g decreases to zero, the largest certified u in the old test tends to one. -/
theorem previous_limit :
    Tendsto (fun g => sSup (previousRegion g)) (𝓝[>] 0) (𝓝 1) := by
  have hc : Continuous previousEndpoint := by unfold previousEndpoint; fun_prop
  have hz : previousEndpoint 0 = 1 := by
    have hs : Real.sqrt 4 = 2 := by
      nlinarith [Real.sqrt_nonneg 4, Real.sq_sqrt (show (0:ℝ) ≤ 4 by norm_num)]
    norm_num [previousEndpoint, hs]
  rw [← hz]
  refine hc.continuousWithinAt.tendsto.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin, eventually_lt_nhds
    (show (0:ℝ) < 1 / Real.sqrt 2 by positivity) |>.filter_mono nhdsWithin_le_nhds]
    with g hg hg'
  exact (previous_isGreatest hg hg').csSup_eq.symm

/-- At g = 0 every positive power attains the TIN rate. In this case the
set of powers is unbounded, so the real supremum is not a power threshold. -/
theorem zero_gain (a b : Bool) :
    optimalPowers (sumCapacity a b) 0 = Ioi 0 ∧
    ¬ BddAbove (optimalPowers (sumCapacity a b) 0) := by
  have he : optimalPowers (sumCapacity a b) 0 = Ioi 0 := by
    ext P
    exact ⟨fun h => h.1, fun h => ⟨h, (Theorems.theorem_two a b).1 0 P le_rfl h
      (by simp [Logarithmic.logarithmic, Logarithmic.B])⟩⟩
  exact ⟨he, by rw [he]; exact not_bddAbove_Ioi (0:ℝ)⟩

/-- Equal time division is attainable in the sense of a capacity lower bound.
Each user transmits with power 2P for half the uses. -/
theorem td_le_capacity (a b : Bool) {P g : ℝ} (hp : 0 < P) (hg : 0 ≤ g) :
    Examples.td P ≤ capacity (sumCapacity a b) g P := by
  obtain ⟨d⟩ := (MainResults.symmetric ScoreReceiver.envelopes a b).model g P hg hp
  have h := Model.upper d.capacity (d.sharing (1/2) (2*P) 0 0 (2*P)
    (by norm_num) (by norm_num) (by positivity) le_rfl le_rfl (by positivity)
    (by change (1:ℝ)/2 * (2*P) + (1-1/2) * 0 = P; ring)
    (by change (1:ℝ)/2 * 0 + (1-1/2) * (2*P) = P; ring))
  have hB : 1 + g ^ 2 * (2 * P) ≠ 0 := by positivity
  norm_num [Symmetric.channel, TimeDivision.tinRate, TimeDivision.noisePower,
    div_self hB, add_comm (2*P) 1] at h
  unfold Examples.td sumCapacity
  linarith only [h]

/-- Channel I at the common reduced pair (1,1). -/
theorem channel_I (a b : Bool) :
    Examples.reducedPair (9/8) (2/3) = (1,1) ∧
    Examples.tin (9/8) (2/3) = Real.log (7/4) ∧
    Real.log (7/4) < Real.log (13/4) / 2 ∧
    Real.log (13/4) / 2 ≤ capacity (sumCapacity a b) (2/3) (9/8) := by
  obtain ⟨ht,hd,hl⟩ := Examples.channel_I_rates
  rw [ht,hd] at hl
  exact ⟨Examples.same_reduced_pair.2.2.1, ht, hl,
    hd.symm.trans_le (td_le_capacity a b (by norm_num) (by norm_num))⟩

/-- Channel II at the same reduced pair (1,1). -/
theorem channel_II (a b : Bool) :
    Examples.reducedPair 100 (1/5) = (1,1) ∧
    Examples.tin 100 (1/5) = Real.log 21 ∧
    capacity (sumCapacity a b) (1/5) 100 = Real.log 21 := by
  refine ⟨Examples.same_reduced_pair.2.2.2, Examples.channel_II_rates.1, ?_⟩
  have h := (Theorems.theorem_two a b).1 (1/5) 100 (by norm_num) (by norm_num)
    Examples.channel_II_improvement.2
  norm_num [Logarithmic.B] at h
  exact h

/-- The two channels have identical reduced parameters and opposite
operational TIN classifications for every choice of cross-gain signs. -/
theorem same_pair_opposite_answers (a b : Bool) :
    Examples.reducedPair (9/8) (2/3) = Examples.reducedPair 100 (1/5) ∧
    9/8 ∉ optimalPowers (sumCapacity a b) (2/3) ∧
    100 ∈ optimalPowers (sumCapacity a b) (1/5) := by
  obtain ⟨hu, _, hlt, hle⟩ := channel_I a b
  obtain ⟨hv, _, heq⟩ := channel_II a b
  refine ⟨hu.trans hv.symm, ?_, by norm_num, ?_⟩
  · rintro ⟨_, hc⟩
    norm_num [Logarithmic.B] at hc
    exact (hlt.trans_le hle).ne hc.symm
  · norm_num [Logarithmic.B]
    exact heq

end

end TIN.Opening
