import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The small-gain limit of the symmetric logarithmic test

Section IV-A sets the common power to `P = c / g^3` and the squared
cross gain to `q = g^2`. The limit is from positive gains and the
logarithm is natural. All objects in this file are real scalars.
-/

namespace TIN.Asymptotic

noncomputable section

open Filter
open scoped Topology

/-- Disturbance power at one receiver. -/
def B (P q : ℝ) := 1 + q * P

/-- Output power at one receiver. -/
def S (P q : ℝ) := P + B P q

/-- The left side of the symmetric logarithmic test minus its right side. -/
def F (P q : ℝ) : ℝ :=
  q * S P q * Real.log (S P q / B P q) - 2 * B P q * Real.log (B P q) + B P q - 1

/-- The normalized margin appearing in Section IV-A. -/
def normalized (P q : ℝ) : ℝ := F P q / (q * S P q)

variable {c g P q : ℝ}

/-- Rescale B and S before passing to the limit. The factors U = gB and
D = g³S both tend to c, and the divergent log g occurs only in g log g. -/
theorem normalized_scaled (hc : 0 < c) (hg : 0 < g) :
    let U := c + g
    let D := c + g ^ 2 * U
    normalized (c / g ^ 3) (g ^ 2) =
      Real.log D - 3 * Real.log U +
      2 * (g * U - 1) / D * (Real.log U * g - Real.log g * g) + c / D := by
  intro U D
  have hU : 0 < U := add_pos hc hg
  have hD : 0 < D := add_pos hc (mul_pos (pow_pos hg 2) hU)
  have hB : B (c / g ^ 3) (g ^ 2) = U / g := by
    unfold B U
    field_simp
    ring
  have hS : S (c / g ^ 3) (g ^ 2) = D / g ^ 3 := by
    unfold S D
    rw [hB]
    field_simp
  have hR : g ^ 2 * S (c / g ^ 3) (g ^ 2) = D / g := by
    rw [hS]
    field_simp
  unfold normalized F
  rw [hR, hS, hB, Real.log_div (by positivity) (by positivity),
    Real.log_div hD.ne' (by positivity), Real.log_pow, Real.log_div hU.ne' hg.ne']
  norm_num
  field_simp
  unfold D U
  ring

/-- Section IV-A, the limit of F(P,q)/(qS) at every fixed c > 0. -/
theorem tendsto_normalized (hc : 0 < c) :
    Tendsto (fun g : ℝ => normalized (c / g ^ 3) (g ^ 2)) (𝓝[>] 0)
      (𝓝 (1 - 2 * Real.log c)) := by
  let U := fun g : ℝ => c + g
  let D := fun g : ℝ => c + g ^ 2 * U g
  have hg : Tendsto (fun g : ℝ => g) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hconst : Tendsto (fun _ : ℝ => c) (𝓝[>] 0) (𝓝 c) := tendsto_const_nhds
  have hU : Tendsto U (𝓝[>] 0) (𝓝 c) := by
    simpa [U] using hconst.add hg
  have hD : Tendsto D (𝓝[>] 0) (𝓝 c) := by
    simpa [D] using hconst.add ((hg.pow 2).mul hU)
  have hlog : Tendsto (fun g : ℝ => Real.log g * g) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_one] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  have hmain := (hD.log hc.ne').sub ((hU.log hc.ne').const_mul 3)
  have hcoeff := (((hg.mul hU).sub (tendsto_const_nhds (x := 1))).const_mul 2).div hD hc.ne'
  have hrem := hcoeff.mul (((hU.log hc.ne').mul hg).sub hlog)
  have h := (hmain.add hrem).add (hconst.div hD hc.ne')
  have hlim : Real.log c - 3 * Real.log c + 0 + 1 = 1 - 2 * Real.log c := by ring
  simp only [mul_zero, sub_zero, div_self hc.ne', hlim] at h
  refine h.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with g hg'
  exact (normalized_scaled hc (show 0 < g from hg')).symm

/-- The positive side of the small-gain limit is a strict feasible point. -/
theorem eventually_F_pos (hc : 0 < c) (hc' : c < Real.sqrt (Real.exp 1)) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, 0 < F (c / g ^ 3) (g ^ 2) := by
  have h := Real.log_lt_log hc hc'
  rw [Real.log_sqrt (Real.exp_pos _).le, Real.log_exp] at h
  have hlim : 0 < 1 - 2 * Real.log c := by linarith
  filter_upwards [eventually_mem_nhdsWithin, (tendsto_normalized hc).eventually_const_lt hlim]
    with g hg hpos
  change 0 < g at hg
  have hden : 0 < g ^ 2 * S (c / g ^ 3) (g ^ 2) := by unfold S B; positivity
  exact (div_pos_iff_of_pos_right hden).mp hpos

/-- For t ≥ 1, the logarithmic term (B - 1 + t) log x at
x = (B - 1 + t)/t is bounded by B log B. -/
private theorem log_comparison {x y t : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ht : 1 ≤ t) (hrel : t * x = y - 1 + t) :
    (y - 1 + t) * Real.log x ≤ y * Real.log y := by
  have hxy := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at hxy
  have h₁ := mul_le_mul_of_nonneg_right hxy hy.le
  rw [sub_mul (x / y), div_mul_cancel₀ _ hy.ne'] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx) (sub_nonneg.mpr ht)
  linarith only [h₁, h₂, hrel]

/-- The logarithmic condition forces qB < 1. This proof uses only
the scalar formula and the tangent bound for the logarithm. -/
theorem qB_lt_one (hP : 0 < P) (hq : 0 < q) (hf : 0 ≤ F P q) :
    q * B P q < 1 := by
  have hB₁ : 1 < B P q := lt_add_of_pos_right _ (mul_pos hq hP)
  have hB := zero_lt_one.trans hB₁
  have hS : 0 < S P q := add_pos hP hB
  have hR : q * S P q = B P q - 1 + q * B P q := by unfold S B; ring
  by_contra! ht
  have hx : q * B P q * (S P q / B P q) = B P q - 1 + q * B P q := by
    rw [mul_assoc, mul_div_cancel₀ _ hB.ne', hR]
  have h₁ := log_comparison (div_pos hS hB) hB ht hx
  have h₂ := Real.log_lt_sub_one_of_pos (div_pos zero_lt_one hB)
    (ne_of_lt ((div_lt_one hB).mpr hB₁))
  rw [Real.log_div one_ne_zero hB.ne', Real.log_one] at h₂
  have h₃ := mul_lt_mul_of_pos_right h₂ hB
  rw [sub_mul (1 / B P q), div_mul_cancel₀ _ hB.ne'] at h₃
  unfold F at hf
  rw [hR] at hf
  linarith only [hf, h₁, h₃]

/-- The reduced parameter gB is strictly below √e whenever the scalar
test succeeds, independently of any hypothesis about sum capacity. -/
theorem scaled_power_lt (hP : 0 < P) (hg : 0 < g) (hf : 0 ≤ F P (g ^ 2)) :
    g + g ^ 3 * P < Real.sqrt (Real.exp 1) := by
  let q := g ^ 2
  have hq : 0 < q := pow_pos hg _
  have hB₁ : 1 < B P q := lt_add_of_pos_right _ (mul_pos hq hP)
  have hB := zero_lt_one.trans hB₁
  have hS : 0 < S P q := add_pos hP hB
  have hR : q * S P q = B P q - 1 + q * B P q := by unfold S B; ring
  have hlt : q * S P q < B P q := by linarith only [hR, qB_lt_one hP hq hf]
  have hratio : S P q / B P q ≤ 1 / q := by
    rw [div_le_div_iff₀ hB hq, one_mul, mul_comm]
    exact hlt.le
  have hlog := Real.log_le_log (div_pos hS hB) hratio
  rw [Real.log_div one_ne_zero hq.ne', Real.log_one,
    show Real.log q = 2 * Real.log g by unfold q; rw [Real.log_pow]; norm_num] at hlog
  rw [show g + g ^ 3 * P = g * B P q by unfold B q; ring,
      ← Real.log_lt_log_iff (mul_pos hg hB) (Real.sqrt_pos_of_pos (Real.exp_pos _)),
      Real.log_mul hg.ne' hB.ne', Real.log_sqrt (Real.exp_pos _).le, Real.log_exp]
  by_contra! h
  have hlog' : Real.log (S P q / B P q) ≤ 2 * Real.log (B P q) - 1 := by
    linarith only [h, hlog]
  have h₁ := mul_le_mul_of_nonneg_left hlog' (mul_pos hq hS).le
  have h₂ := mul_le_mul_of_nonneg_right hlt.le (Real.log_nonneg hB₁.le)
  change 0 ≤ F P q at hf
  unfold F at hf
  linarith only [hf, h₁, h₂, hR, mul_pos hq hB]

/-- At and above √e the candidate power fails the test for every positive gain. -/
theorem F_neg (hc : Real.sqrt (Real.exp 1) ≤ c) (hg : 0 < g) :
    F (c / g ^ 3) (g ^ 2) < 0 := by
  have hc₀ : 0 < c := lt_of_lt_of_le (Real.sqrt_pos_of_pos (Real.exp_pos 1)) hc
  by_contra! hf
  have h := scaled_power_lt (div_pos hc₀ (pow_pos hg 3)) hg hf
  rw [mul_div_cancel₀ _ (pow_pos hg 3).ne'] at h
  linarith only [hc, hg, h]

/-- Positive powers that pass the symmetric logarithmic test. -/
def logPowers (g : ℝ) : Set ℝ := {P | 0 < P ∧ 0 ≤ F P (g ^ 2)}

/-- The power threshold of the logarithmic test. We prove below that for
all sufficiently small positive gains it is the greatest feasible power. -/
def P_W (g : ℝ) : ℝ := sSup (logPowers g)

theorem logPowers_bddAbove (hg : 0 < g) : BddAbove (logPowers g) := by
  refine ⟨(Real.sqrt (Real.exp 1) - g) / g ^ 3, ?_⟩
  intro P hP
  rw [le_div_iff₀ (pow_pos hg 3), mul_comm]
  linarith only [scaled_power_lt hP.1 hg hP.2]

theorem continuousAt_F (hP : 0 < P) (hq : 0 < q) :
    ContinuousAt (fun p => F p q) P := by
  have hB : 0 < B P q := by unfold B; positivity
  have hS : 0 < S P q := add_pos hP hB
  have cB : ContinuousAt (fun p => B p q) P :=
    continuousAt_const.add (continuousAt_id.const_mul q)
  have cS : ContinuousAt (fun p => S p q) P := continuousAt_id.add cB
  have cLog := (cS.div cB hB.ne').log (div_pos hS hB).ne'
  exact ((((cS.const_mul q).mul cLog).sub
    ((cB.const_mul 2).mul (cB.log hB.ne'))).add cB).sub continuousAt_const

/-- Attainment whenever a positive feasible power exists. -/
theorem P_W_isGreatest (hg : 0 < g) (hne : (logPowers g).Nonempty) :
    IsGreatest (logPowers g) (P_W g) := by
  have hb := logPowers_bddAbove hg
  have hub : P_W g ∈ upperBounds (logPowers g) := fun _ h => le_csSup hb h
  have hpos : 0 < P_W g := by
    obtain ⟨p, hp⟩ := hne
    exact hp.1.trans_le (hub hp)
  have : (𝓝[logPowers g] (P_W g)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (csSup_mem_closure hne hb)
  refine ⟨⟨hpos, ?_⟩, hub⟩
  have hcont := continuousAt_F hpos (pow_pos hg 2)
  apply ge_of_tendsto (hcont.tendsto.mono_left
    (nhdsWithin_le_nhds (s := logPowers g)))
  filter_upwards [eventually_mem_nhdsWithin] with p hp
  exact hp.2

theorem eventually_P_W_isGreatest :
    ∀ᶠ g : ℝ in 𝓝[>] 0, IsGreatest (logPowers g) (P_W g) := by
  obtain ⟨c, hc, hc'⟩ := exists_between (Real.sqrt_pos_of_pos (Real.exp_pos 1))
  filter_upwards [eventually_mem_nhdsWithin, eventually_F_pos hc hc'] with g hg hf
  change 0 < g at hg
  exact P_W_isGreatest hg ⟨c / g ^ 3, div_pos hc (pow_pos hg 3), hf.le⟩

/-- The first limit in the symmetric theorem. This is unconditional for
the scalar test, with neither uniqueness nor an interval hypothesis. -/
theorem tendsto_P_W :
    Tendsto (fun g : ℝ => g ^ 3 * P_W g) (𝓝[>] 0) (𝓝 (Real.sqrt (Real.exp 1))) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨c, hac, hc'⟩ := exists_between
      (max_lt_iff.mpr ⟨ha, Real.sqrt_pos_of_pos (Real.exp_pos 1)⟩)
    have hc : 0 < c := (le_max_right a 0).trans_lt hac
    filter_upwards [eventually_mem_nhdsWithin, eventually_F_pos hc hc'] with g hg hf
    change 0 < g at hg
    have hm : c / g ^ 3 ∈ logPowers g := ⟨div_pos hc (pow_pos hg 3), hf.le⟩
    have hle : c / g ^ 3 ≤ P_W g := le_csSup (logPowers_bddAbove hg) hm
    rw [div_le_iff₀ (pow_pos hg 3), mul_comm] at hle
    exact ((le_max_left a 0).trans_lt hac).trans_le hle
  · intro b hb
    filter_upwards [eventually_mem_nhdsWithin, eventually_P_W_isGreatest] with g hg hw
    change 0 < g at hg
    have h := scaled_power_lt hw.1.1 hg hw.1.2
    linarith only [h, hg, hb]

/-- The squeeze for the second limit in Section IV-A. For the true
threshold the two hypotheses come from sufficiency of the logarithmic
test and the outer bound on the reduced parameters, respectively.
Neither information-theoretic hypothesis is asserted in this file. -/
theorem tendsto_threshold (T : ℝ → ℝ)
    (hlower : ∀ᶠ g : ℝ in 𝓝[>] 0, P_W g ≤ T g)
    (hupper : ∀ᶠ g : ℝ in 𝓝[>] 0, g ^ 3 * T g ≤ Real.sqrt (Real.exp 1) - g) :
    Tendsto (fun g : ℝ => g ^ 3 * T g) (𝓝[>] 0) (𝓝 (Real.sqrt (Real.exp 1))) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_P_W tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_mem_nhdsWithin, hlower] with g hg h
    exact mul_le_mul_of_nonneg_left h (pow_nonneg (show 0 < g from hg).le 3)
  · filter_upwards [eventually_mem_nhdsWithin, hupper] with g hg h
    exact h.trans (sub_le_self _ (show 0 < g from hg).le)

/-- Apply the squeeze to the supremum of any family of admissible powers.
For fixed signs of the gains, take A g to consist of the positive powers
where TIN is optimal. The assumptions are precisely the two pointwise
implications needed from the channel analysis. No assumption that A g is
an interval or closed is needed. -/
theorem tendsto_power_supremum (A : ℝ → Set ℝ)
    (hsuff : ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ P : ℝ, 0 < P → 0 ≤ F P (g ^ 2) → P ∈ A g)
    (hnec : ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ P ∈ A g, g + g ^ 3 * P < Real.sqrt (Real.exp 1)) :
    Tendsto (fun g : ℝ => g ^ 3 * sSup (A g)) (𝓝[>] 0) (𝓝 (Real.sqrt (Real.exp 1))) := by
  have hs : ∀ᶠ g : ℝ in 𝓝[>] 0,
      P_W g ≤ sSup (A g) ∧ g ^ 3 * sSup (A g) ≤ Real.sqrt (Real.exp 1) - g := by
    filter_upwards [eventually_mem_nhdsWithin, hsuff, hnec, eventually_P_W_isGreatest]
      with g hg hpass hbound hw
    change 0 < g at hg
    have hwA := hpass (P_W g) hw.1.1 hw.1.2
    have hub : (Real.sqrt (Real.exp 1) - g) / g ^ 3 ∈ upperBounds (A g) := by
      intro P hp
      rw [le_div_iff₀ (pow_pos hg 3), mul_comm]
      linarith only [hbound P hp]
    refine ⟨le_csSup ⟨_, hub⟩ hwA, ?_⟩
    rw [mul_comm, ← le_div_iff₀ (pow_pos hg 3)]
    exact csSup_le ⟨P_W g, hwA⟩ (fun _ h => hub h)
  exact tendsto_threshold (fun g => sSup (A g)) (hs.mono fun _ h => h.1)
    (hs.mono fun _ h => h.2)

/-- The logarithmic bound captures the leading term of the admissible
power under the same pointwise hypotheses. -/
theorem tendsto_power_ratio (A : ℝ → Set ℝ)
    (hsuff : ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ P : ℝ, 0 < P → 0 ≤ F P (g ^ 2) → P ∈ A g)
    (hnec : ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ P ∈ A g, g + g ^ 3 * P < Real.sqrt (Real.exp 1)) :
    Tendsto (fun g : ℝ => P_W g / sSup (A g)) (𝓝[>] 0) (𝓝 1) := by
  have hne := (Real.sqrt_pos_of_pos (Real.exp_pos 1)).ne'
  have h := tendsto_P_W.div (tendsto_power_supremum A hsuff hnec) hne
  rw [div_self hne] at h
  refine h.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with g hg
  exact mul_div_mul_left _ _ (pow_pos (show 0 < g from hg) 3).ne'

end

end TIN.Asymptotic
