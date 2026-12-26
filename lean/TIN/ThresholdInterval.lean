import TIN.ThresholdShift
import TIN.Capacity
import TIN.BlockCoding

/-!
# The operational power threshold, including its endpoint

At any fixed pair of signs the all-block upper bound is equivalent to
operational TIN optimality. It propagates to lower powers by Gaussian
smoothing. To close the interval, repeat a putative improving block and
append one silent coordinate. This lowers the power strictly, at a cost
bounded independently of the number of copies.
-/

namespace TIN.ThresholdInterval

noncomputable section

open Deficits PhysicalCode Operational TIN.Symmetric

variable {a b : Bool} {g g₁ g₂ P Q : ℝ}

/-- The symmetric TIN sum rate is nondecreasing in the common power. -/
theorem rate_mono (g : ℝ) (hP : 0 < P) (hQ : 0 < Q) (h : P ≤ Q) :
    (channel g P hP).rate ≤ (channel g Q hQ).rate := by
  rw [rate_eq, rate_eq, Logarithmic.B, Logarithmic.B]
  apply Real.log_le_log (by positivity)
  apply add_le_add_right
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h]

/-- The universal block bound for the actual signed gains. -/
def Upper (g g₁ g₂ P : ℝ) (hP : 0 < P) : Prop :=
  ∀ n e, 0 < n → Full (channel g P hP) g₁ g₂ n e →
    e.sumI ≤ n * (channel g P hP).rate

/-- A silent coordinate after m copies gives power strictly below P
and preserves the total information in the m active blocks. -/
theorem dilute {n m : ℕ} {e : Block} (hg₁ : g₁ ^ 2 = g ^ 2) (hg₂ : g₂ ^ 2 = g ^ 2)
    (hP : 0 < P) (hn : 0 < n) (hm : 0 < m)
    (he : Full (channel g P hP) g₁ g₂ n e) :
    ∃ (Q : ℝ) (hQ : 0 < Q) (e' : Block), Q < P ∧
      Full (channel g Q hQ) g₁ g₂ (m * n + 1) e' ∧ e'.sumI = m * e.sumI := by
  let d : Channel := ⟨0, 0, g^2, g^2, le_rfl, le_rfl, sq_nonneg _, sq_nonneg _⟩
  let k : ℝ := ((m * n : ℕ) : ℝ)
  have hk : 0 < k := by unfold k; positivity
  let Q := k * P / (k + 1)
  have hQ : 0 < Q := by unfold Q; positivity
  have hlt : Q < P := by
    unfold Q
    rw [div_lt_iff₀ (by positivity)]
    linarith only [hP]
  have hb : ((m * n : ℕ) : ℝ) * P + ((1 : ℕ) : ℝ) * 0 = ((m * n + 1 : ℕ) : ℝ) * Q := by
    rw [Nat.cast_add, Nat.cast_one, mul_zero, add_zero]
    exact (mul_div_cancel₀ _ (by positivity : k + 1 ≠ 0)).symm
  have hc := Padding.Full.repeat (c := channel g P hP) he hg₁ hg₂ m hm
  have hz := Padding.scalar_full (c := d) hg₁ hg₂
  refine ⟨Q, hQ, _, hlt,
    Padding.Full.add (r := channel g Q hQ) hc hz hg₁ hg₂ hg₁ hg₂ hb hb, ?_⟩
  simp only [Block.sumI, I, Padding.plus, Padding.copies, Padding.scalar,
    Channel.S₁, Channel.S₂, Channel.B₁, Channel.B₂, d, mul_zero, add_zero, zero_add,
    Real.log_one, zero_div]
  ring

/-- The endpoint follows directly from the block bound on the open interval.
Any fixed positive excess beats the cost of one silent symbol after sufficiently
many repetitions. -/
theorem upper_endpoint (hg₁ : g₁ ^ 2 = g ^ 2) (hg₂ : g₂ ^ 2 = g ^ 2)
    (hP : 0 < P) (hu : ∀ Q (hQ : 0 < Q), Q < P → Upper g g₁ g₂ Q hQ) :
    Upper g g₁ g₂ P hP := by
  intro n e hn he
  by_contra! hi
  let r := (channel g P hP).rate
  have hgap : 0 < e.sumI - n * r := sub_pos.mpr hi
  obtain ⟨m, hm⟩ := exists_nat_gt (r / (e.sumI - n * r))
  have hm' : 0 < m := Nat.cast_pos.mp
    ((div_nonneg (channel g P hP).rate_nonneg hgap.le).trans_lt hm)
  obtain ⟨Q, hQ, e', hlt, he', hsum⟩ := dilute hg₁ hg₂ hP hn hm' he
  have ht := (hu Q hQ hlt _ _ (Nat.succ_pos _) he').trans
    (mul_le_mul_of_nonneg_left (rate_mono g hQ hP hlt.le) (Nat.cast_nonneg _))
  rw [hsum, Nat.cast_succ, Nat.cast_mul] at ht
  change m * e.sumI ≤ (m * (n : ℝ) + 1) * r at ht
  linarith only [ht, (div_lt_iff₀ hgap).mp hm]

/-- The Gaussian code construction gives the lower bound for either sign
on each link. -/
theorem tin_le_capacity (a b : Bool) (g : ℝ) (hP : 0 < P) :
    (channel g P hP).rate ≤ capacity (sumCapacity a b) g P := by
  let c := channel g P hP
  change c.rate ≤ sumCapacity a b c.q₁ c.q₂ c.P₁ c.P₂
  unfold sumCapacity Encoding.capacity
  rw [physical a b c]
  exact achieves_tin (c := c) (gain_sq a c.hq₁) (gain_sq b c.hq₂) hP hP

/-- Arbitrary-block achievability supplies the forward direction. The
reverse direction uses Fano's inequality and the Gaussian TIN lower bound. -/
theorem optimal_iff_upper (a b : Bool) (g : ℝ) (hP : 0 < P) :
    P ∈ optimalPowers (sumCapacity a b) g ↔
      Upper g (gain a (g^2)) (gain b (g^2)) P hP := by
  let c := channel g P hP
  have hc := capacity_is_lub a b c
  constructor
  · rintro ⟨_, he⟩ n e hn hf
    have he' : sumCapacity a b c.q₁ c.q₂ c.P₁ c.P₂ = c.rate :=
      he.trans (rate_eq g hP).symm
    rw [he'] at hc
    exact BlockCoding.full_bound (c := c) hP hP hn hf hc
  · intro hu
    refine ⟨hP, Eq.trans ?_ (rate_eq g hP)⟩
    exact le_antisymm (hc.2 (RateBound.full_upper (c := c)
      (gain_sq a c.hq₁) (gain_sq b c.hq₂) hu)) (tin_le_capacity a b g hP)

/-- Operational optimality propagates to all smaller positive powers. -/
theorem optimal_downward (hP : 0 < P) (hPQ : P < Q)
    (h : Q ∈ optimalPowers (sumCapacity a b) g) :
    P ∈ optimalPowers (sumCapacity a b) g := by
  exact (optimal_iff_upper a b g hP).mpr
    (ThresholdShift.upper_downward (gain_sq a (sq_nonneg g)) (gain_sq b (sq_nonneg g))
      hP hPQ ((optimal_iff_upper a b g (hP.trans hPQ)).mp h))

/-- If all smaller positive powers are optimal, so is the endpoint. -/
theorem optimal_endpoint (hP : 0 < P)
    (h : ∀ Q, 0 < Q → Q < P → Q ∈ optimalPowers (sumCapacity a b) g) :
    P ∈ optimalPowers (sumCapacity a b) g := by
  apply (optimal_iff_upper a b g hP).mpr
  apply upper_endpoint (gain_sq a (sq_nonneg g)) (gain_sq b (sq_nonneg g))
  exact fun Q hQ hlt => (optimal_iff_upper a b g hQ).mp (h Q hQ hlt)

/-- Below the supremum there is always a larger optimal power. -/
theorem below_star (hP : 0 < P) (hlt : P < P_star (sumCapacity a b) g) :
    P ∈ optimalPowers (sumCapacity a b) g := by
  have hn : (optimalPowers (sumCapacity a b) g).Nonempty := by
    by_contra h
    rw [P_star, Set.not_nonempty_iff_eq_empty.mp h, Real.sSup_empty] at hlt
    exact (hP.trans hlt).false
  obtain ⟨Q, hQ, hPQ⟩ := exists_lt_of_lt_csSup hn hlt
  exact optimal_downward hP hPQ hQ

/-- The supremum is attained whenever it is positive and finite. In the
real-valued convention an empty or unbounded set has supremum zero. -/
theorem attained (h : 0 < P_star (sumCapacity a b) g) :
    IsGreatest (optimalPowers (sumCapacity a b) g) (P_star (sumCapacity a b) g) := by
  have hb : BddAbove (optimalPowers (sumCapacity a b) g) := by
    by_contra h'
    exact h.ne' (Real.sSup_of_not_bddAbove h')
  exact ⟨optimal_endpoint h (fun _ hp hlt => below_star hp hlt), fun _ hp => le_csSup hb hp⟩

/-- The optimal powers at positive gain form precisely the interval
(0, P_star]. This also covers the empty set at large gains. -/
theorem interval (a b : Bool) (hg : 0 < g) :
    optimalPowers (sumCapacity a b) g = Set.Ioc 0 (P_star (sumCapacity a b) g) := by
  have hb := (Threshold.gaussianPowers_bddAbove hg).mono (gaussian_necessary a b g)
  ext P
  constructor
  · intro hp
    exact ⟨hp.1, le_csSup hb hp⟩
  · rintro ⟨hp, hle⟩
    rcases hle.eq_or_lt with h | h
    · exact h.symm ▸ (attained (hp.trans_eq h)).1
    · exact below_star hp h

/-- Above the threshold the physical sum capacity is strictly larger
than the Gaussian TIN formula. -/
theorem strict_above (hg : 0 < g) (hP : 0 < P) (hlt : P_star (sumCapacity a b) g < P) :
    Real.log (1 + P / Logarithmic.B P (g ^ 2)) < capacity (sumCapacity a b) g P := by
  refine lt_of_le_of_ne ((rate_eq g hP).symm.trans_le (tin_le_capacity a b g hP)) ?_
  intro he
  have hm : P ∈ optimalPowers (sumCapacity a b) g := ⟨hP, he.symm⟩
  rw [interval a b hg] at hm
  exact hlt.not_ge hm.2

end

end TIN.ThresholdInterval
