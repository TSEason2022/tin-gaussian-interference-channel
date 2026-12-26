import TIN.TwoLevels
import TIN.Sharp
import TIN.Deficits

/-!
# Two-level cancellation from the sharp comparison

In (46)–(49) the coefficients and the margins are real scalars. We identify
the exact slack in the second sharp test and prove equality in the first.
For the entropy step, the hypotheses below concern only unscaled deficits
of Gaussian observations of inputs and outputs. Output-profile convexity
and the sharp entropy comparison for the normalized smoothed pairs remain
law-level inputs. The conditional capacity statement uses the same padding,
coding and achievability assumptions as the single-observation converse.
-/

namespace TIN.TwoComparison

noncomputable section

open TwoLevels

variable {m q s θ L L₂ : ℝ}

/-- Average power per coordinate after adding noise of variance s−1 and
multiplying the smoothed output by the outgoing cross gain. -/
def R (m q s : ℝ) := m + q * (m + s)

theorem R_pos (hm : 0 < m) (hq : 0 < q) (hs : 0 < s) : 0 < R m q s :=
  add_pos hm (mul_pos hq (add_pos hm hs))

/-- The original output accounts for the fraction R₁ / Rₛ of the
smoothed output power, since the added noise accounts for q(s−1). -/
theorem output_power (P q s : ℝ) :
    R (q * P) q 1 = q * (P + (1 + q * P)) ∧
    R (q * P) q s = R (q * P) q 1 + q * (s - 1) := by
  unfold R
  constructor <;> ring

/-- Reference multiplier λ in the proof of Proposition 2. -/
def reference (m q s θ : ℝ) := (m + θ) / R m q s
/-- Conditional-noise multiplier k in the proof of Proposition 2. -/
def noise (m q s L : ℝ) := L * (m + s) / R m q s

theorem slope_eq (hm : 0 < m) (hq : 0 < q) (hs : 0 < s) (hθ : 0 < θ) :
    reference m q s θ = (1 + m / θ) / (m / θ + q * (m + s) / θ) := by
  unfold reference R
  rw [← add_div, div_div_eq_mul_div]
  field_simp
  ring

theorem H_scale (m t k : ℝ) (hθ : 0 < θ) :
    Sharp.H (m / θ) (t / θ) k = Sharp.H m t k := by
  unfold Sharp.H
  rw [div_right_comm t θ k, ← add_div, div_div_div_cancel_right₀ hθ.ne',
    div_div_div_cancel_right₀ hθ.ne']

theorem reference_scale (hm : 0 < m) (hθ : 0 < θ) :
    (m + θ) * Sharp.h0 (m / θ) = M m θ := by
  have he : m / θ / (1 + m / θ) = m / (m + θ) := by
    field_simp
    ring
  unfold Sharp.h0 M
  rw [he, mul_sub, mul_div_cancel₀ _ (add_pos hm hθ).ne']

/-- The margin in (46) is the exact slack in the second inequality of (24),
including when it is zero. -/
theorem margin_eq (hm : 0 < m) (hq : 0 < q) (hs : 0 < s) (hθ : 0 < θ) (hL : 0 < L) :
    margin m q s θ L =
      Sharp.H (m / θ) (q * (m + s) / θ) (noise m q s L) -
        reference m q s θ * Sharp.h0 (m / θ) := by
  have hτ := mul_pos hq (add_pos hm hs)
  have hR := R_pos hm hq hs
  have hk : 0 < noise m q s L := div_pos (mul_pos hL (add_pos hm hs)) hR
  have hv : q * (m + s) + noise m q s L * R m q s = (q + L) * (m + s) := by
    rw [noise, div_mul_cancel₀ _ hR.ne', add_mul]
  change (M m (q * (m + s)) - M m ((q + L) * (m + s)) - M m θ) / R m q s = _
  rw [H_scale _ _ _ hθ, div_eq_iff hR.ne', mul_comm _ (R m q s), mul_sub,
    ← mul_assoc _ (reference m q s θ), reference, mul_div_cancel₀ _ hR.ne',
    reference_scale hm hθ]
  have h := Sharp.bridge_weighted hm hτ hk
  change R m q s * _ = _ - Sharp.M m (q * (m + s) + noise m q s L * R m q s) at h
  rw [hv] at h
  rw [h]
  rfl

/-- Both scalar constraints for the actual normalized parameters. -/
theorem margin_iff_scalar (hm : 0 < m) (hq : 0 < q) (hs : 0 < s)
    (hθ : 0 < θ) (hL : 0 < L) :
    0 ≤ margin m q s θ L ↔
    Sharp.scalarTest (m / θ) (q * (m + s) / θ) (noise m q s L) (reference m q s θ) := by
  rw [margin_eq hm hq hs hθ hL, sub_nonneg, Sharp.scalarTest,
    and_iff_right (slope_eq hm hq hs hθ).le]

/-- The auxiliary observation at noise variance θ in (45), using the
deficit profile D indexed by signal fraction. -/
def G (m q θ : ℝ) (D : ℝ → ℝ) := (m + θ) / R m q 1 * D (m / (m + θ))

/-- The scaled smoothed deficit (48) as a function of the output deficit
profile U. Its argument is the signal fraction of the original output. -/
def smoothed (m q s : ℝ) (U : ℝ → ℝ) := R m q s / R m q 1 * U (R m q 1 / R m q s)

variable {D D' U : ℝ → ℝ} {E F : ℝ}

theorem G_one (hF : D (m / (m + 1)) = F) :
    G m q 1 D = ratio m q * F := by
  rw [G, hF, R, ratio, add_comm m 1]

/-- Convexity between zero and the original observation proves the
smoothing inequality, with no need to assume it for each noise level. -/
theorem smoothing (hm : 0 < m) (hq : 0 < q) (hs : 1 ≤ s)
    (hc : ConvexOn ℝ (Set.Icc 0 1) U) (h0 : U 0 = 0) (h1 : U 1 = E) :
    smoothed m q s U ≤ E := by
  have hR := R_pos hm hq zero_lt_one
  have hS := R_pos hm hq (zero_lt_one.trans_le hs)
  have hRS : R m q 1 ≤ R m q s :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl hs) hq.le)
  have hρ := div_pos hR hS
  have hρ₁ := (div_le_one hS).mpr hRS
  have h := hc.2 (Set.right_mem_Icc.mpr zero_le_one) (Set.left_mem_Icc.mpr zero_le_one)
    hρ.le (sub_nonneg.mpr hρ₁) (add_sub_cancel _ _)
  simp only [smul_eq_mul, mul_one, mul_zero, add_zero, h0, h1] at h
  unfold smoothed
  apply (mul_le_mul_of_nonneg_left h (div_pos hS hR).le).trans
  rw [← mul_assoc, div_mul_div_cancel₀ hR.ne', div_self hS.ne', one_mul]

/-- Law-level inputs for a receiver of a centered full-power block.
U is its normalized output deficit profile, D is the direct transmitter's
profile, D' is the other transmitter's profile. The final field is (23)
for the pair scaled by the outgoing cross gain divided by √θ, with the
cross term and the extra Gaussian noise included in its conditional noise.
Only θ = 1,s are needed. All deficits here are finite real numbers in nats. -/
structure Receiver (m q s E F : ℝ) (U D D' : ℝ → ℝ) : Prop where
  convex : ConvexOn ℝ (Set.Icc 0 1) U
  pure : U 0 = 0
  output : U 1 = E
  disturbance : D (m / (m + 1)) = F
  compare : ∀ θ, (θ = 1 ∨ θ = s) → 0 < m / θ → 0 < q * (m + s) / θ →
    q * (m + s) / θ < 1 → ∀ k a, 0 < k → 1 ≤ a →
    Sharp.scalarTest (m / θ) (q * (m + s) / θ) k a →
    a * D (m / (m + θ)) ≤ U (R m q 1 / R m q s) + k * D' (m / (m + s))

/-- One of the two inequalities just before (49). -/
theorem Receiver.bound (h : Receiver m q s E F U D D')
    (hm : 0 < m) (hq : 0 < q) (hs : 1 ≤ s) (hτ : q * (m + s) < 1)
    (hθ : θ = 1 ∨ θ = s) (hL : 0 < L) (hδ : 0 ≤ margin m q s θ L) :
    G m q θ D - L * G m q s D' ≤ smoothed m q s U := by
  have hs0 := zero_lt_one.trans_le hs
  have hθ1 : 1 ≤ θ := hθ.elim (fun h => h.ge) (fun h => h.symm ▸ hs)
  have hθ0 := zero_lt_one.trans_le hθ1
  have hR := R_pos hm hq zero_lt_one
  have hS := R_pos hm hq hs0
  have htest := (margin_iff_scalar hm hq hs0 hθ0 hL).mp hδ
  have hk : 0 < noise m q s L := div_pos (mul_pos hL (add_pos hm hs0)) hS
  have ha : 1 ≤ reference m q s θ :=
    (one_le_div hS).mpr (add_le_add le_rfl (hτ.le.trans hθ1))
  have hu := h.compare θ hθ (div_pos hm hθ0)
    (div_pos (mul_pos hq (add_pos hm hs0)) hθ0) ((div_lt_one hθ0).mpr (hτ.trans_le hθ1))
    _ _ hk ha htest
  have ha' : R m q s / R m q 1 * reference m q s θ = (m + θ) / R m q 1 := by
    rw [reference, mul_comm, div_mul_div_cancel₀ hS.ne']
  have hk' : R m q s / R m q 1 * noise m q s L = L * ((m + s) / R m q 1) := by
    rw [noise, mul_comm, div_mul_div_cancel₀ hS.ne', mul_div_assoc]
  have he := mul_le_mul_of_nonneg_left hu (div_pos hS hR).le
  rw [mul_add, ← mul_assoc, ha', ← mul_assoc _ (noise m q s L), hk', mul_assoc L] at he
  exact sub_le_iff_le_add.mpr he

/-- Both comparisons are consequences of the same admissible coefficients.
The output-profile convexity is used only for the smoothing term. -/
theorem Receiver.bounds (h : Receiver m q s E F U D D')
    (hm : 0 < m) (hq : 0 < q) (hs : 1 ≤ s) (hτ : q * (m + s) < 1)
    (ha : admissible m q s L₂) :
    smoothed m q s U ≤ E ∧
    ratio m q * F - first (ratio m q) L₂ * G m q s D' ≤ smoothed m q s U ∧
    G m q s D - L₂ * G m q s D' ≤ smoothed m q s U := by
  obtain ⟨hL, hL', h₁, h₂⟩ := ha
  have hfirst : 0 < first (ratio m q) L₂ :=
    mul_pos (sub_pos.mpr (ratio_gt_one hm hq hs hτ)) (sub_pos.mpr hL')
  refine ⟨smoothing hm hq hs h.convex h.pure h.output, ?_,
    h.bound hm hq hs hτ (.inr rfl) hL h₂⟩
  rw [← G_one h.disturbance]
  exact h.bound hm hq hs hτ (.inl rfl) hfirst h₁

/-- Equation (49), retaining the smoothing loss at a single receiver. -/
theorem Receiver.cancel (h : Receiver m q s E F U D D')
    (hm : 0 < m) (hq : 0 < q) (hs : 1 ≤ s) (hτ : q * (m + s) < 1)
    (ha : admissible m q s L₂) :
    alpha (ratio m q) * (G m q s D - G m q s D') ≤ smoothed m q s U - F ∧
    smoothed m q s U - F ≤ E - F := by
  obtain ⟨hu, h₁, h₂⟩ := h.bounds hm hq hs hτ ha
  exact cancellation (ratio_gt_one hm hq hs hτ) hu h₁ h₂

open Deficits

variable {c : Channel} {n : ℕ} {e : Block}

/-- Full-power block facts required for a symmetric channel. The identical
profile D₁ occurs as direct signal at receiver 1 and interferer at receiver 2,
and conversely for D₂. The block hypotheses are independent of L₂. -/
def BlockFacts (c : Channel) (s : ℝ) (n : ℕ) (e : Block) : Prop :=
  ∃ U₁ U₂ D₁ D₂,
    Receiver (c.q₁ * c.P₁) c.q₁ s (E₁ c n e) (F₁ c n e) U₁ D₁ D₂ ∧
    Receiver (c.q₂ * c.P₂) c.q₂ s (E₂ c n e) (F₂ c n e) U₂ D₂ D₁

theorem block_bound (hP : 0 < c.P₁) (hq : 0 < c.q₁)
    (hsymP : c.P₂ = c.P₁) (hsymq : c.q₂ = c.q₁)
    (hs : 1 ≤ s) (hτ : c.q₁ * (c.q₁ * c.P₁ + s) < 1)
    (ha : admissible (c.q₁ * c.P₁) c.q₁ s L₂) (hf : BlockFacts c s n e) :
    e.sumI ≤ n * c.rate := by
  obtain ⟨U₁, U₂, D₁, D₂, h₁, h₂⟩ := hf
  rw [hsymP, hsymq] at h₂
  have hm := mul_pos hq hP
  obtain ⟨hu, h₁₁, h₁₂⟩ := h₁.bounds hm hq hs hτ ha
  obtain ⟨hv, h₂₁, h₂₂⟩ := h₂.bounds hm hq hs hτ ha
  obtain ⟨hpos, hgap⟩ := cancellation_sum (ratio_gt_one hm hq hs hτ) hu hv h₁₁ h₁₂ h₂₁ h₂₂
  exact (sum_bound_iff c n e).mpr (hpos.trans hgap)

variable {allowed full : ℕ → Block → Prop} {rates : Set ℝ} {C : ℝ}

/-- Conditional Proposition 2. One choice of s and L₂ works for all block
lengths and all centered full-power input pairs. The coding hypotheses
are independent of these two parameters. No attainment of C is required. -/
theorem capacity_eq (hP : 0 < c.P₁) (hq : 0 < c.q₁)
    (hsymP : c.P₂ = c.P₁) (hsymq : c.q₂ = c.q₁)
    (hs : 1 ≤ s) (hτ : c.q₁ * (c.q₁ * c.P₁ + s) < 1)
    (ha : admissible (c.q₁ * c.P₁) c.q₁ s L₂)
    (pad : Padding c allowed full)
    (facts : ∀ n e, 0 < n → full n e → BlockFacts c s n e)
    (capacity : IsLUB rates C) (codes : ∀ r ∈ rates, Supported allowed r)
    (achieve : ∀ ε : ℝ, 0 < ε → ∃ r ∈ rates, c.rate - ε ≤ r) :
    C = c.rate := by
  apply le_antisymm
  · apply capacity.2
    intro r hr
    apply supported_bound c _ (codes r hr)
    apply full_power_reduction c pad
    intro n e hn he
    exact block_bound hP hq hsymP hsymq hs hτ ha (facts n e hn he)
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨r, hr, hrate⟩ := achieve ε hε
    exact sub_le_iff_le_add.mp (hrate.trans (capacity.1 hr))

/-- It suffices to invert M once as in (51), then check the first margin
at the lower endpoint. The value of L₂ need not be supplied. -/
theorem capacity_of_lower_endpoint (hP : 0 < c.P₁) (hq : 0 < c.q₁)
    (hsymP : c.P₂ = c.P₁) (hsymq : c.q₂ = c.q₁)
    (hs : 1 ≤ s) (hτ : c.q₁ * (c.q₁ * c.P₁ + s) < 1)
    (test : let m := c.q₁ * c.P₁
            let L := Lmin m c.q₁ s s
            L < 1 ∧ 0 ≤ margin m c.q₁ s 1 (first (ratio m c.q₁) L))
    (pad : Padding c allowed full)
    (facts : ∀ n e, 0 < n → full n e → BlockFacts c s n e)
    (capacity : IsLUB rates C) (codes : ∀ r ∈ rates, Supported allowed r)
    (achieve : ∀ ε : ℝ, 0 < ε → ∃ r ∈ rates, c.rate - ε ≤ r) :
    C = c.rate := by
  obtain ⟨L₂, ha⟩ := (lower_endpoint_iff (mul_pos hq hP) hq hs hτ).mpr test
  exact capacity_eq hP hq hsymP hsymq hs hτ ha pad facts capacity codes achieve

end

end TIN.TwoComparison
