import TIN.ThresholdInterval
import TIN.Refinement
import TIN.Expurgate
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# First transition for weak symmetric interference

The only literature input is the proposition `CitedFirstBranch`. It records
two contacts and the open first-branch converse for per-codeword powers
from Wydaeghe [10, Theorem 1 and Lemma 2]. The identification of the
contacts, passage to average powers, closure at the endpoint, and gap
expansion are proved here. All rates use natural logarithms.
-/

namespace TIN.FirstTransition

noncomputable section

open Filter Topology Asymptotics Operational TIN.Symmetric
open Gaussian (B S J d)
open Threshold (P_G)
open Asymptotic (P_W)

variable {q P Q g x : ℝ} {a b : Bool}

/-- Symmetric TIN sum rate as a function of per-sender power. -/
def tin (q P : ℝ) : ℝ := Real.log (S P q / B P q)

/-- Sum rate under equal time division, doubling each active power. -/
def td (Q : ℝ) : ℝ := Real.log (1 + 2*Q) / 2

theorem tin_deriv (hP : 0 < P) (hq : 0 ≤ q) : HasDerivAt (tin q) (d P q) P := by
  have hb : 0 < B P q := by unfold B; positivity
  have hs : 0 < S P q := add_pos hP hb
  have hi := hasDerivAt_id' P
  have hB : HasDerivAt (fun x => B x q) q P := by
    simpa [B] using (hi.const_mul q).const_add 1
  have hS : HasDerivAt (fun x => S x q) (1+q) P := hi.add hB
  convert (hS.div hB hb.ne').log (div_pos hs hb).ne' using 1
  · rfl
  simp only [d, Pi.div_apply]
  field_simp
  unfold S B
  ring

theorem td_deriv (hQ : 0 < Q) : HasDerivAt td (1 / (1 + 2*Q)) Q := by
  have h := ((hasDerivAt_id' Q).const_mul 2).const_add 1
  convert (h.log (by dsimp; positivity)).div_const 2 using 1
  · rfl
  ring

/-- In the scaled power coordinate of [10], the abscissa is q² times
the physical power. Both rates touch the same affine upper bound. -/
def CommonSupport (q P Q : ℝ) : Prop :=
  ∃ m t : ℝ, (∀ x, 0 < x → tin q x ≤ m * (q^2*x) + t) ∧
    (∀ x, 0 < x → td x ≤ m * (q^2*x) + t) ∧
    tin q P = m * (q^2*P) + t ∧ td Q = m * (q^2*Q) + t

private theorem contact_slope {f : ℝ → ℝ} {v m t : ℝ} (hx : 0 < x)
    (hf : HasDerivAt f v x) (hu : ∀ y, 0 < y → f y ≤ m * (q^2*y) + t)
    (he : f x = m * (q^2*x) + t) : v = m * q^2 := by
  have hl : IsLocalMax (fun y => f y - (m * (q^2*y) + t)) x := by
    filter_upwards [lt_mem_nhds hx] with y hy
    rw [he, sub_self, sub_nonpos]
    exact hu y hy
  have hd := (((hasDerivAt_id' x).const_mul (q^2)).const_mul m).add_const t
  simpa only [mul_one, sub_eq_zero] using hl.hasDerivAt_eq_zero (hf.sub hd)

/-- Equality of slopes fixes the time-division contact. Equality of
intercepts is the scalar equation defining the Gaussian threshold. -/
theorem contact_equations (hq : 0 ≤ q) (hP : 0 < P) (hQ : 0 < Q)
    (hc : CommonSupport q P Q) :
    Q = (B P q * S P q - 1) / 2 ∧
    2 * tin q P + 2 * (Q-P) / (B P q * S P q) - Real.log (1+2*Q) = J P q ∧
    J P q = 0 := by
  obtain ⟨m, t, h₁, h₂, hp, hq'⟩ := hc
  have hm := contact_slope hP (tin_deriv hP hq) h₁ hp
  have hslope := hm.trans (contact_slope hQ (td_deriv hQ) h₂ hq').symm
  simp only [d, one_div, inv_inj] at hslope
  have hj := Gaussian.contact_gap hP.le hq
  rw [Gaussian.rate_diag] at hj
  change 2 * tin q P + d P q * _ - _ = _ at hj
  rw [hslope] at hj
  refine ⟨by linarith only [hslope], ?_, ?_⟩
  · rw [← hj, d, hslope]
    ring
  · rw [← hj, hm, hp]
    unfold td at hq'
    linarith only [hq']

/-- The positive TIN contact cannot be the zero-power root. -/
theorem identify (hg : 0 < g) (hq : g^2 < 1/2) (hP : 0 < P) (hQ : 0 < Q)
    (hc : CommonSupport (g^2) P Q) : P = P_G g := by
  obtain ⟨hG, hj, _⟩ := Threshold.P_G_spec hg hq
  exact (Gaussian.unique_positive_root (pow_pos hg 2) hq).unique
    ⟨hP, (contact_equations (sq_nonneg g) hP hQ hc).2.2⟩ ⟨hG.1.1, hj⟩


/-- The per-codeword upper bound is needed only strictly inside
the first branch, at powers arbitrarily close to each interior point. -/
def PeakBranch (a b : Bool) (q P : ℝ) : Prop :=
  ∀ x, 0 < x → x < P →
    tin q x ∈ upperBounds (Expurgate.PeakRates (gain a q) (gain b q) x x)

/-- External input from [10, Theorem 1 and Lemma 2]. No value of the
small-gain cutoff, endpoint equality, or later branch is assumed. -/
def CitedFirstBranch : Prop :=
  ∀ᶠ q : ℝ in 𝓝[>] 0, ∀ a b : Bool,
    ∃ P Q : ℝ, 0 < P ∧ 0 < Q ∧ CommonSupport q P Q ∧ PeakBranch a b q P

private theorem tin_eq (hx : 0 < x) (hq : 0 ≤ q) :
    tin q x = Real.log (1 + x / Logarithmic.B x q) := by
  have hb : 0 < B x q := by unfold B; positivity
  rw [tin, S, add_div, div_self hb.ne', add_comm]
  rfl

private theorem tendsto_zero : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

/-- Expurgate at each fixed positive power slack, then let the slack
vanish. Only continuity of the explicit TIN formula is needed. -/
theorem optimal_below (h : PeakBranch a b (g^2) P) (hx : 0 < x) (hlt : x < P) :
    x ∈ optimalPowers (sumCapacity a b) g := by
  have hi : Tendsto (fun ε : ℝ => x + ε) (𝓝[>] 0) (𝓝 x) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := x)).add tendsto_zero
  have ht : Tendsto (fun ε : ℝ => tin (g^2) (x+ε)) (𝓝[>] 0) (𝓝 (tin (g^2) x)) :=
    (tin_deriv hx (sq_nonneg g)).continuousAt.tendsto.comp hi
  refine ⟨hx, le_antisymm ?_ ((rate_eq g hx).symm.trans_le
    (ThresholdInterval.tin_le_capacity a b g hx))⟩
  rw [← tin_eq hx (sq_nonneg g)]
  apply (capacity_is_lub a b (channel g x hx)).2
  apply Expurgate.limit_upper (c := channel g x hx) (g₁ := gain a (g^2))
    (g₂ := gain b (g^2)) ht
  filter_upwards [eventually_mem_nhdsWithin, hi.eventually_lt_const hlt] with ε hε hlt'
  exact h (x+ε) (add_pos hx hε) hlt'

/-- The internal endpoint argument supplies equality at the contact.
The Gaussian necessity argument rules out every larger power. -/
theorem greatest (hg : 0 < g) (hq : g^2 < 1/2) (hP : 0 < P) (hQ : 0 < Q)
    (hc : CommonSupport (g^2) P Q) (h : PeakBranch a b (g^2) P) :
    IsGreatest (optimalPowers (sumCapacity a b) g) (P_G g) := by
  refine ⟨?_, fun _ hx => (Threshold.P_G_spec hg hq).1.2 (gaussian_necessary a b g hx)⟩
  rw [← identify hg hq hP hQ hc]
  exact ThresholdInterval.optimal_endpoint hP (fun _ hx hlt => optimal_below h hx hlt)

/-- The cutoff is uniform over both independently chosen cross-link signs. -/
theorem eventual (h : CitedFirstBranch) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ a b : Bool, P_star (sumCapacity a b) g = P_G g := by
  have hs : Tendsto (fun g : ℝ => g^2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using tendsto_zero.pow 2, ?_⟩
    filter_upwards [eventually_mem_nhdsWithin] with g hg
    exact pow_pos (show 0 < g from hg) 2
  filter_upwards [eventually_mem_nhdsWithin, (tendsto_zero.pow 2).eventually_lt_const
    (show (0 : ℝ)^2 < 1/2 by norm_num), hs.eventually h] with g hg hq h'
  intro a b
  obtain ⟨P, Q, hP, hQ, hc, hp⟩ := h' a b
  exact (greatest hg hq hP hQ hc hp).csSup_eq


/-- Full-power TIN attains capacity through the first transition,
with a strict gap above it. -/
theorem first_branch (h : CitedFirstBranch) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ a b : Bool,
      optimalPowers (sumCapacity a b) g = Set.Ioc 0 (P_G g) ∧
      ∀ P, P_G g < P → tin (g^2) P < capacity (sumCapacity a b) g P := by
  filter_upwards [eventually_mem_nhdsWithin, eventual h,
    Threshold.eventually_strict_and_root] with g hg he hr
  intro a b
  refine ⟨(ThresholdInterval.interval a b hg).trans (by rw [he]), ?_⟩
  intro P hP
  have hp := hr.2.1.trans hP
  rw [tin_eq hp (sq_nonneg g)]
  exact ThresholdInterval.strict_above hg hp ((he a b).trans_lt hP)

theorem eventually_eq (h : CitedFirstBranch) (a b : Bool) :
    P_star (sumCapacity a b) =ᶠ[𝓝[>] (0 : ℝ)] P_G :=
  (eventual h).mono (fun _ he => he a b)

/-- First correction to the operational power threshold. -/
theorem threshold_expansion (h : CitedFirstBranch) (a b : Bool) :
    (fun g => g^3 * P_star (sumCapacity a b) g - (Refinement.C - 5*g/2))
      =O[𝓝[>] (0 : ℝ)] (fun g => g^2) := by
  refine Refinement.gaussian_expansion.congr' ?_ (by rfl)
  filter_upwards [eventually_eq h a b] with g he
  rw [he]

/-- The scaled operational gap has remainder O(g log²(1/g)). -/
theorem gap_expansion (h : CitedFirstBranch) (a b : Bool) :
    (fun g => g^2 * (P_star (sumCapacity a b) g - P_W g) - (Refinement.Λ g - 1/2))
      =O[𝓝[>] (0 : ℝ)] (fun g => g * (Refinement.Λ g)^2) := by
  refine Refinement.gap_expansion.congr' ?_ (by rfl)
  filter_upwards [eventually_eq h a b] with g he
  rw [he]

/-- Appendix C, with the operational threshold in place of the
Gaussian one. The constant following the logarithm is −1/2. -/
theorem gap_limit (h : CitedFirstBranch) (a b : Bool) :
    Tendsto (fun g => g^2 * (P_star (sumCapacity a b) g - P_W g) - Real.log (1/g))
      (𝓝[>] 0) (𝓝 (-1/2)) :=
  Refinement.gap_limit_of_eventually_eq (eventually_eq h a b)

end

end TIN.FirstTransition
