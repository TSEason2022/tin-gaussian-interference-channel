import TIN.DiagonalSufficiency
import TIN.ScoreReceiver

/-!
# Equation (28) at either receiver

Fix the coefficients a and b of just one comparison. Its validity on
independent centered inputs of full power in every positive dimension is
equivalent to the scalar bound in (28). For necessity it suffices to use
diagonal Gaussian inputs with the same prescribed traces. Neither a
comparison at the other receiver nor a balance constraint is needed.
The two gain signs are independent and the users need not be ordered.
-/

namespace TIN.SingleRow

open Deficits PhysicalCode PhysicalDiagonal DiagonalSufficiency
open Coordinates Weights Weighted Necessity

variable {a b g₁ g₂ : ℝ} {c : Channel}

/-- The strict noise floor follows from positive interfering power.
The silent and large-signal tests are taken only in this row. -/
private theorem bound_of_input {q q' P P' : ℝ}
    (hq : 0 < q) (hq' : 0 < q') (hP : 0 < P) (hP' : 0 < P')
    (hb : 0 < b) (h : inputRow q q' P P' a b) :
    a ≤ rowBound (signalFraction P q' P') (gainRatio q q' P P') b := by
  have ht : q < q * (1 + q' * P') :=
    lt_mul_of_one_lt_right hq (lt_add_of_pos_right _ (mul_pos hq' hP'))
  have hG := gaussian_of_diagonal (mul_pos hq hP) hq ht (diagonal_of_input hq hq' h)
  exact (Converse.physical_row_iff hq hq' hP hP' hb a).mpr
    (scalar_of_gaussian (mul_pos hq hP) hq ht.le hb hG)

variable (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    (hp₁ : 0 < c.P₁) (hp₂ : 0 < c.P₂) (hq₁ : 0 < c.q₁) (hq₂ : 0 < c.q₂)
    (ha : 1 ≤ a) (hb : 0 < b)

include hg₁ hg₂ in
private theorem diagonal_profiles : ContainsDiagonal c (Diagonal c g₁ g₂) := by
  intro n _ x y hx hy htx hty
  have hr₁ := receiver_profiles g₂ c.hp₁ c.hp₂ hx hy htx hty
  have hr₂ := receiver_profiles g₁ c.hp₂ c.hp₁ hy hx hty htx
  rw [hg₂] at hr₁
  rw [hg₁] at hr₂
  exact ⟨_, ⟨x, y, hx, hy, htx, hty, rfl⟩, hr₁.1, hr₂.1, hr₂.2, hr₁.2⟩

include hg₁ hg₂ hp₁ hp₂ hq₁ hq₂ ha hb

/-- Rx-1. Here q₁ is the squared outgoing gain of Tx-1, and F₂ is
the disturbance deficit at Rx-1. Only t₁ must be below one. -/
theorem receiver_one (ht : c.q₁ * c.B₁ < 1) :
    let bound := rowBound (signalFraction c.P₁ c.q₂ c.P₂)
      (gainRatio c.q₁ c.q₂ c.P₁ c.P₂) b
    ((∀ n e, 0 < n → Full c g₁ g₂ n e →
      a * F₁ c n e ≤ E₁ c n e + b * F₂ c n e) ↔ a ≤ bound) ∧
    ((∀ n e, 0 < n → Diagonal c g₁ g₂ n e →
      a * F₁ c n e ≤ E₁ c n e + b * F₂ c n e) ↔ a ≤ bound) := by
  intro bound
  have nec (h : ∀ n e, 0 < n → Diagonal c g₁ g₂ n e →
      a * F₁ c n e ≤ E₁ c n e + b * F₂ c n e) : a ≤ bound := by
    apply bound_of_input hq₁ hq₂ hp₁ hp₂ hb
    intro n x y hx hy htx hty
    cases n with
    | zero => simp
    | succ n =>
      obtain ⟨e, he, hE, _, hF, hG⟩ :=
        diagonal_profiles hg₁ hg₂ _ (Nat.succ_pos n) x y hx hy htx hty
      rw [sum_slack hq₁, ← hE, ← hG, ← hF]
      linarith only [h _ e (Nat.succ_pos n) he]
  have suff (h : a ≤ bound) (n : ℕ) (e : Block) (hn : 0 < n) (he : Full c g₁ g₂ n e) :
      a * F₁ c n e ≤ E₁ c n e + b * F₂ c n e :=
    (ScoreReceiver.full_facts hg₁ hg₂ n e hn he).compare₁ hq₁ hq₂
      (mul_pos hq₁ hp₁) (mul_pos hq₁ c.B₁_pos) ht a b ha hb
      ((Converse.physical_row_iff hq₁ hq₂ hp₁ hp₂ hb a).mp h)
  exact ⟨⟨fun h => nec (fun n e hn he => h n e hn (diagonal_full he)), suff⟩,
    ⟨nec, fun h n e hn he => suff h n e hn (diagonal_full he)⟩⟩

/-- Rx-2. The two diagonal allocations exchange roles. No condition
on t₁ is imposed when testing this receiver. -/
theorem receiver_two (ht : c.q₂ * c.B₂ < 1) :
    let bound := rowBound (signalFraction c.P₂ c.q₁ c.P₁)
      (gainRatio c.q₂ c.q₁ c.P₂ c.P₁) b
    ((∀ n e, 0 < n → Full c g₁ g₂ n e →
      a * F₂ c n e ≤ E₂ c n e + b * F₁ c n e) ↔ a ≤ bound) ∧
    ((∀ n e, 0 < n → Diagonal c g₁ g₂ n e →
      a * F₂ c n e ≤ E₂ c n e + b * F₁ c n e) ↔ a ≤ bound) := by
  intro bound
  have nec (h : ∀ n e, 0 < n → Diagonal c g₁ g₂ n e →
      a * F₂ c n e ≤ E₂ c n e + b * F₁ c n e) : a ≤ bound := by
    apply bound_of_input hq₂ hq₁ hp₂ hp₁ hb
    intro n y x hy hx hty htx
    cases n with
    | zero => simp
    | succ n =>
      obtain ⟨e, he, _, hE, hF, hG⟩ :=
        diagonal_profiles hg₁ hg₂ _ (Nat.succ_pos n) x y hx hy htx hty
      rw [sum_slack hq₂, ← hE, ← hF, ← hG]
      linarith only [h _ e (Nat.succ_pos n) he]
  have suff (h : a ≤ bound) (n : ℕ) (e : Block) (hn : 0 < n) (he : Full c g₁ g₂ n e) :
      a * F₂ c n e ≤ E₂ c n e + b * F₁ c n e :=
    (ScoreReceiver.full_facts hg₁ hg₂ n e hn he).compare₂ hq₁ hq₂
      (mul_pos hq₂ hp₂) (mul_pos hq₂ c.B₂_pos) ht a b ha hb
      ((Converse.physical_row_iff hq₂ hq₁ hp₂ hp₁ hb a).mp h)
  exact ⟨⟨fun h => nec (fun n e hn he => h n e hn (diagonal_full he)), suff⟩,
    ⟨nec, fun h n e hn he => suff h n e hn (diagonal_full he)⟩⟩

end TIN.SingleRow
