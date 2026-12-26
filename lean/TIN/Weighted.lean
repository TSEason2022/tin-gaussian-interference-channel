import TIN.Model
import TIN.Necessity

/-!
# Weighted entropy comparisons (Theorem 3)

The predicate full identifies the allowed centered full-power blocks. Each
block records entropies, not a probability law. Necessity uses only the
presence of the numerical profiles of diagonal Gaussian allocations.
Sufficiency uses the entropy implications in Chord.BlockFacts. Neither
assumption contains a choice of weights. The final capacity corollary
also requires the coding and rate-set hypotheses in Model.Inputs.
-/

namespace TIN.Weighted

open Deficits Necessity Coordinates Weights Sharp

noncomputable section

/-- A single real coefficient vector must work at all positive block lengths. -/
def W (c : Channel) (full : ℕ → Block → Prop) : Prop :=
  ∃ a₁ a₂ b₁ b₂ : ℝ, ∀ n e, 0 < n → full n e → Rows c n e a₁ a₂ b₁ b₂

/-- Twice the output deficit at the intended receiver of the user with
power P. Its diagonal powers are x and the interferer's are y. -/
def outputCost (P q' P' : ℝ) {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ i, psi ((x i + (1 + q' * y i)) / (P + (1 + q' * P')))

/-- Twice the disturbance deficit caused by the user with powers x at
the other receiver. The outgoing squared gain is q. -/
def disturbanceCost (q P : ℝ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i, psi ((1 + q * x i) / (1 + q * P))

/-- Literal membership of a block with the four numerical deficits of every
full-trace diagonal Gaussian allocation. The same block must realize both
receiver profiles. There is no hypothesis here about which comparisons hold. -/
def ContainsDiagonal (c : Channel) (full : ℕ → Block → Prop) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ x y : Fin n → ℝ,
    (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) →
    (∑ i, x i) = n * c.P₁ → (∑ i, y i) = n * c.P₂ →
    ∃ e : Block, full n e ∧
      2 * E₁ c n e = outputCost c.P₁ c.q₂ c.P₂ x y ∧
      2 * E₂ c n e = outputCost c.P₂ c.q₁ c.P₁ y x ∧
      2 * F₁ c n e = disturbanceCost c.q₁ c.P₁ x ∧
      2 * F₂ c n e = disturbanceCost c.q₂ c.P₂ y

/-- Cancel the outgoing gain from both variance ratios at the intended
receiver. This relates the unscaled deficits to the scaled test (27). -/
theorem sum_slack {q : ℝ} (hq : 0 < q) (q' P P' a b : ℝ) {n : ℕ} (x y : Fin n → ℝ) :
    (∑ i, slack (q * P) (q * (1 + q' * P')) a b (q * x i) (q * (1 + q' * y i))) =
      outputCost P q' P' x y + b * disturbanceCost q' P' y - a * disturbanceCost q P x := by
  simp only [outputCost, disturbanceCost, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [slack, ← mul_add q (x i), ← mul_add q P, mul_div_mul_left _ _ hq.ne',
    mul_div_mul_left _ _ hq.ne', add_comm (q * x i) 1]

variable {c : Channel} {full : ℕ → Block → Prop} {a₁ a₂ b₁ b₂ : ℝ}

/-- Preserve the very same coefficients when reducing to diagonal powers.
Length one gives the two balance inequalities. For the empty allocation
the scalar sum is zero, so no length-zero block is required. -/
theorem restrict_diagonal (hq₁ : 0 < c.q₁) (hq₂ : 0 < c.q₂)
    (diag : ContainsDiagonal c full)
    (h : ∀ n e, 0 < n → full n e → Rows c n e a₁ a₂ b₁ b₂) :
    DiagonalRows c a₁ a₂ b₁ b₂ := by
  obtain ⟨e, he, _⟩ := diag 1 Nat.one_pos (fun _ => c.P₁) (fun _ => c.P₂)
    (fun _ => c.hp₁) (fun _ => c.hp₂) (by simp) (by simp)
  obtain ⟨_, _, ha₁, ha₂⟩ := h 1 e Nat.one_pos he
  refine ⟨ha₁, ha₂, ?_, ?_⟩
  · intro n x y hx hy hsx hsy
    cases n with
    | zero => simp
    | succ n =>
      obtain ⟨u, hu, hE, _, hF, hG⟩ := diag _ (Nat.succ_pos n) x y hx hy hsx hsy
      rw [sum_slack hq₁, ← hE, ← hG, ← hF]
      linarith only [(h _ u (Nat.succ_pos n) hu).1]
  · intro n y x hy hx hsy hsx
    cases n with
    | zero => simp
    | succ n =>
      obtain ⟨u, hu, _, hE, hF, hG⟩ := diag _ (Nat.succ_pos n) x y hx hy hsx hsy
      rw [sum_slack hq₂, ← hE, ← hF, ← hG]
      linarith only [(h _ u (Nat.succ_pos n) hu).2.1]


/-- Diagonal inputs determine even the validity of a *specified* coefficient
vector on the full class. Both directions use the original coefficients. -/
theorem rows_iff_diagonal (h₁ : 0 < c.P₁) (h₂ : 0 < c.P₂)
    (hq₁ : 0 < c.q₁) (hq₂ : 0 < c.q₂)
    (facts : ∀ n e, 0 < n → full n e → Chord.BlockFacts c n e)
    (diag : ContainsDiagonal c full) :
    (∀ n e, 0 < n → full n e → Rows c n e a₁ a₂ b₁ b₂) ↔
      DiagonalRows c a₁ a₂ b₁ b₂ := by
  refine ⟨restrict_diagonal hq₁ hq₂ diag, ?_⟩
  intro hd n e hn he
  exact (scalar_rows_of_diagonal h₁ h₂ hq₁ hq₂ hd).rows h₁ h₂ (facts n e hn he)

/-- Necessity uses only the numerical diagonal membership hypothesis. -/
theorem test_of_W (h₁ : 0 < c.P₁) (h₂ : 0 < c.P₂)
    (hq₁ : 0 < c.q₁) (hq₂ : 0 < c.q₂) (diag : ContainsDiagonal c full)
    (h : W c full) : Test c.q₁ c.q₂ c.P₁ c.P₂ := by
  obtain ⟨_, _, _, _, hrows⟩ := h
  exact test_of_diagonal h₁ h₂ hq₁ hq₂ (restrict_diagonal hq₁ hq₂ diag hrows)

/-- Sufficiency uses the conditional entropy comparison on each allowed
block. It needs no Gaussian membership or coding assumptions. -/
theorem W_of_test (h₁ : 0 < c.P₁) (h₂ : 0 < c.P₂)
    (facts : ∀ n e, 0 < n → full n e → Chord.BlockFacts c n e)
    (ht : Test c.q₁ c.q₂ c.P₁ c.P₂) : W c full := by
  obtain ⟨a, b, k, l, h⟩ := Converse.test_uniform h₁ h₂ ht
  exact ⟨a, b, k, l, fun n e hn he => (h n e (facts n e hn he)).1⟩

/-- The normalized characterization (29) before sorting the users. -/
theorem W_iff_test (h₁ : 0 < c.P₁) (h₂ : 0 < c.P₂)
    (hq₁ : 0 < c.q₁) (hq₂ : 0 < c.q₂)
    (facts : ∀ n e, 0 < n → full n e → Chord.BlockFacts c n e)
    (diag : ContainsDiagonal c full) :
    W c full ↔ Test c.q₁ c.q₂ c.P₁ c.P₂ :=
  ⟨test_of_W h₁ h₂ hq₁ hq₂ diag, W_of_test h₁ h₂ facts⟩

/-- Theorem 3 for an entropy-block class satisfying the stated hypotheses.
The equivalence concerns weighted comparisons, not unrestricted optimality. -/
theorem theorem_three (h₁ : 0 < c.P₁) (h₂ : 0 < c.P₂)
    (hq₁ : 0 < c.q₁) (hq₂ : 0 < c.q₂)
    (hord : signalFraction c.P₂ c.q₁ c.P₁ ≤ signalFraction c.P₁ c.q₂ c.P₂)
    (facts : ∀ n e, 0 < n → full n e → Chord.BlockFacts c n e)
    (diag : ContainsDiagonal c full) :
    W c full ↔ closedTest (signalFraction c.P₁ c.q₂ c.P₂) (signalFraction c.P₂ c.q₁ c.P₁)
      (gainRatio c.q₁ c.q₂ c.P₁ c.P₂) (gainRatio c.q₂ c.q₁ c.P₂ c.P₁) :=
  (W_iff_test h₁ h₂ hq₁ hq₂ facts diag).trans (test_iff_closedTest hq₁ hq₂ h₁ h₂ hord)

/-- Passing a weighted comparison implies equality in the rate-set model.
Only the nonnegative disturbance deficits from BlockFacts are used once the
rows are known. No diagonal membership is required in this direction. -/
theorem capacity_of_W {C : ℝ} (d : Model.Inputs c C) (hw : W c d.full) : C = c.rate := by
  obtain ⟨_, _, _, _, hrows⟩ := hw
  refine le_antisymm ?_ (Model.upper d.capacity d.fullRate)
  apply weighted_capacity_bound c d.pad _ hrows d.capacity d.codes
  intro n e hn he
  have hf := d.facts n e hn he
  exact ⟨hf.hf₁, hf.hf₂⟩

end

end TIN.Weighted
