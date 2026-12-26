import TIN.DiagonalSufficiency
import TIN.ScoreReceiver

/-!
# Weights allowed to vary with the block length

The diagonal Gaussian comparison regions decrease as coordinates are added.
Two explicit length-two allocations bound all four real coefficients. A
compact intersection therefore supplies a single tuple that works at every
dimension. The full-input conclusion uses the proved receiver inequality.
-/

namespace TIN.DimensionWeights

noncomputable section

open Deficits Sharp Weighted PhysicalCode PhysicalDiagonal Coordinates Weights
open DiagonalSufficiency (Diagonal)

variable {c : Channel} {g₁ g₂ : ℝ} {full : ℕ → Block → Prop} {n : ℕ}

/-- For each positive block length one can choose a fresh tuple, common to
all admissible input distributions at that length. -/
def ByLength (c : Channel) (full : ℕ → Block → Prop) : Prop :=
  ∀ n, 0 < n → ∃ a₁ a₂ b₁ b₂ : ℝ, ∀ e, full n e → Rows c n e a₁ a₂ b₁ b₂

theorem byLength_of_uniform (h : W c full) : ByLength c full := by
  obtain ⟨a₁,a₂,b₁,b₂,hr⟩ := h
  exact fun n hn => ⟨a₁,a₂,b₁,b₂,fun e => hr n e hn⟩

/-- The entries are ((a₁,a₂),(b₁,b₂)). -/
private abbrev Coeff := (ℝ × ℝ) × (ℝ × ℝ)

private def feasible (c : Channel) (n : ℕ) : Set Coeff :=
  {u | ∀ x y : Fin n → ℝ, (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) →
    (∑ i, x i) = n * c.P₁ → (∑ i, y i) = n * c.P₂ →
    u.1.1 * disturbanceCost c.q₁ c.P₁ x ≤
      outputCost c.P₁ c.q₂ c.P₂ x y + u.2.1 * disturbanceCost c.q₂ c.P₂ y ∧
    u.1.2 * disturbanceCost c.q₂ c.P₂ y ≤
      outputCost c.P₂ c.q₁ c.P₁ y x + u.2.2 * disturbanceCost c.q₁ c.P₁ x ∧
    1 + u.2.2 ≤ u.1.1 ∧ 1 + u.2.1 ≤ u.1.2}

private theorem closed (c : Channel) (n : ℕ) : IsClosed (feasible c n) := by
  unfold feasible
  simp only [Set.ofPred_forall, Set.ofPred_and]
  refine isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun hx =>
    isClosed_iInter fun hy => isClosed_iInter fun htx => isClosed_iInter fun hty => ?_
  exact (isClosed_le (by fun_prop) (by fun_prop)).inter
    ((isClosed_le (by fun_prop) (by fun_prop)).inter
      ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))))

private theorem nonempty (hd : ContainsDiagonal c full) (h : ByLength c full)
    (hn : 0 < n) : (feasible c n).Nonempty := by
  obtain ⟨a₁,a₂,b₁,b₂,hr⟩ := h n hn
  refine ⟨((a₁,a₂),(b₁,b₂)), ?_⟩
  intro x y hx hy htx hty
  obtain ⟨e,he,h₁,h₂,h₃,h₄⟩ := hd n hn x y hx hy htx hty
  obtain ⟨hr₁,hr₂,ha₁,ha₂⟩ := hr e he
  rw [← h₁, ← h₂, ← h₃, ← h₄]
  exact ⟨by dsimp; linarith only [hr₁], by dsimp; linarith only [hr₂], ha₁, ha₂⟩

private theorem prepend {P : ℝ} {x : Fin n → ℝ} (hP : 0 ≤ P) (hx : ∀ i, 0 ≤ x i)
    (ht : (∑ i, x i) = n * P) :
    (∀ i, 0 ≤ (Fin.cons P x : Fin (n + 1) → ℝ) i) ∧
    (∑ i, (Fin.cons P x : Fin (n + 1) → ℝ) i) = ((n+1 : ℕ) : ℝ) * P := by
  constructor
  · intro i
    exact Fin.cases (by simpa using hP) (fun j => by simpa using hx j) i
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, ht, Nat.cast_succ]
    ring

/-- Append a white coordinate to both inputs. Its four costs vanish. -/
private theorem nested (c : Channel) (n : ℕ) :
    feasible c (n + 1) ⊆ feasible c n := by
  intro u hu x y hx hy htx hty
  obtain ⟨hx',htx'⟩ := prepend c.hp₁ hx htx
  obtain ⟨hy',hty'⟩ := prepend c.hp₂ hy hty
  have hh := hu _ _ hx' hy' htx' hty'
  have hB₁ : 1 + c.q₂ * c.P₂ ≠ 0 := c.B₁_pos.ne'
  have hB₂ : 1 + c.q₁ * c.P₁ ≠ 0 := c.B₂_pos.ne'
  have hS₁ : c.P₁ + (1 + c.q₂ * c.P₂) ≠ 0 := c.S₁_pos.ne'
  have hS₂ : c.P₂ + (1 + c.q₁ * c.P₁) ≠ 0 := c.S₂_pos.ne'
  simp only [outputCost, disturbanceCost, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    div_self hB₁, div_self hB₂, div_self hS₁, div_self hS₂, psi_one, zero_add] at hh
  exact hh


private def uneven (P : ℝ) : Fin 2 → ℝ := ![0, 2 * P]

private theorem uneven_spec {P q : ℝ} (hP : 0 < P) (hq : 0 < q) :
    (∀ i, 0 ≤ uneven P i) ∧ (∑ i, uneven P i) = (2 : ℕ) * P ∧
      0 < disturbanceCost q P (uneven P) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [uneven, hP.le]
  · simp [uneven, Fin.sum_univ_two]
  · simp only [disturbanceCost, Fin.sum_univ_two, uneven, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, add_zero]
    exact add_pos_of_pos_of_nonneg (psi_pos (by positivity)
      ((div_lt_one (by positivity)).mpr (lt_add_of_pos_right _ (mul_pos hq hP))).ne)
      (psi_nonneg (by positivity))

private theorem white_zero {P q : ℝ} (hP : 0 < P) (hq : 0 < q) :
    disturbanceCost q P (fun _ : Fin 2 => P) = 0 := by
  simp [disturbanceCost, div_self (show 1 + q * P ≠ 0 by positivity)]

/-- A single positive disturbance deficit bounds one coefficient above
and the other below. Balance gives both remaining endpoints. -/
private theorem bounds {a b d r s : ℝ} (hd : 0 < d) (h₁ : a * d ≤ r)
    (h₂ : 0 ≤ s + b * d) (h : 1 + b ≤ a) :
    (1 + -s / d ≤ a ∧ -s / d ≤ b) ∧ (a ≤ r / d ∧ b ≤ r / d - 1) := by
  have ha := (le_div_iff₀ hd).mpr h₁
  have hb := (div_le_iff₀ hd).mpr (show -s ≤ b * d by linarith only [h₂])
  exact ⟨⟨by linarith only [h,hb], hb⟩, ha, by linarith only [h,ha]⟩

/-- Length two already confines the four coefficients to a fixed box. -/
private theorem compact_two (hp : 0 < c.P₁) (hq : 0 < c.P₂)
    (h₁ : 0 < c.q₁) (h₂ : 0 < c.q₂) : IsCompact (feasible c 2) := by
  let x := uneven c.P₁
  let y := uneven c.P₂
  let X := fun _ : Fin 2 => c.P₁
  let Y := fun _ : Fin 2 => c.P₂
  let d₁ := disturbanceCost c.q₁ c.P₁ x
  let d₂ := disturbanceCost c.q₂ c.P₂ y
  let l₁ := -outputCost c.P₂ c.q₁ c.P₁ Y x / d₁
  let l₂ := -outputCost c.P₁ c.q₂ c.P₂ X y / d₂
  let u₁ := outputCost c.P₁ c.q₂ c.P₂ x Y / d₁
  let u₂ := outputCost c.P₂ c.q₁ c.P₁ y X / d₂
  let lo : Coeff := ((1+l₁,1+l₂),(l₂,l₁))
  let hi : Coeff := ((u₁,u₂),(u₂-1,u₁-1))
  apply (isCompact_Icc (a := lo) (b := hi)).of_isClosed_subset (closed c 2)
  intro u hu
  obtain ⟨hx,htx,hx'⟩ := uneven_spec hp h₁
  obtain ⟨hy,hty,hy'⟩ := uneven_spec hq h₂
  have hxy := hu x Y hx (fun _ => hq.le) htx (by simp [Y])
  have hyx := hu X y (fun _ => hp.le) hy (by simp [X]) hty
  simp only [Y, white_zero hq h₂, mul_zero, add_zero] at hxy
  simp only [X, white_zero hp h₁, mul_zero, add_zero] at hyx
  obtain ⟨⟨la,ld⟩,ua,ud⟩ := bounds hx' hxy.1 hxy.2.1 hxy.2.2.1
  obtain ⟨⟨lb,lc⟩,ub,uc⟩ := bounds hy' hyx.2.1 hyx.1 hyx.2.2.2
  exact ⟨⟨⟨la,lb⟩,lc,ld⟩,⟨ua,ub⟩,uc,ud⟩

private theorem common (hp : 0 < c.P₁) (hq : 0 < c.P₂)
    (h₁ : 0 < c.q₁) (h₂ : 0 < c.q₂)
    (hd : ContainsDiagonal c full) (h : ByLength c full) :
    ∃ u : Coeff, ∀ n, u ∈ feasible c n := by
  obtain ⟨u,hu⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => feasible c (n + 2)) (fun n => nested c (n+2))
    (fun _ => nonempty hd h (by omega)) (compact_two hp hq h₁ h₂)
    (fun _ => closed c _)
  exact ⟨u, fun n => nested c n (nested c (n + 1) (Set.mem_iInter.mp hu n))⟩


/-- Length-dependent feasibility on any class containing the diagonal
Gaussian profiles supplies one tuple for all diagonal inputs. -/
theorem common_rows (hp : 0 < c.P₁) (hq : 0 < c.P₂) (h₁ : 0 < c.q₁) (h₂ : 0 < c.q₂)
    (hd : ContainsDiagonal c full) (h : ByLength c full) :
    ∃ a₁ a₂ b₁ b₂, Necessity.DiagonalRows c a₁ a₂ b₁ b₂ := by
  obtain ⟨u,hu⟩ := common hp hq h₁ h₂ hd h
  have hb := hu 1 (fun _ => c.P₁) (fun _ => c.P₂) (fun _ => hp.le) (fun _ => hq.le)
    (by simp) (by simp)
  refine ⟨u.1.1,u.1.2,u.2.1,u.2.2,hb.2.2.1,hb.2.2.2,?_,?_⟩
  · intro n x y hx hy htx hty
    rw [sum_slack h₁]
    exact sub_nonneg.mpr (hu n x y hx hy htx hty).1
  · intro n y x hy hx hty htx
    rw [sum_slack h₂]
    exact sub_nonneg.mpr (hu n x y hx hy htx hty).2.1

theorem test_of_byLength (hp : 0 < c.P₁) (hq : 0 < c.P₂) (h₁ : 0 < c.q₁) (h₂ : 0 < c.q₂)
    (hd : ContainsDiagonal c full) (h : ByLength c full) :
    Test c.q₁ c.q₂ c.P₁ c.P₂ := by
  obtain ⟨_,_,_,_,hr⟩ := common_rows hp hq h₁ h₂ hd h
  exact Necessity.test_of_diagonal hp hq h₁ h₂ hr

private theorem diagonal_profiles (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂) :
    ContainsDiagonal c (Diagonal c g₁ g₂) := by
  intro n _ x y hx hy htx hty
  have hr₁ := receiver_profiles g₂ c.hp₁ c.hp₂ hx hy htx hty
  have hr₂ := receiver_profiles g₁ c.hp₂ c.hp₁ hy hx hty htx
  rw [hg₂] at hr₁
  rw [hg₁] at hr₂
  exact ⟨_, ⟨x,y,hx,hy,htx,hty,rfl⟩,hr₁.1,hr₂.1,hr₂.2,hr₁.2⟩

/-- Purely diagonal version of the compactness assertion. -/
theorem diagonal_iff_uniform (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    (hp : 0 < c.P₁) (hq : 0 < c.P₂) (h₁ : 0 < c.q₁) (h₂ : 0 < c.q₂) :
    ByLength c (Diagonal c g₁ g₂) ↔ W c (Diagonal c g₁ g₂) := by
  refine ⟨fun h => ?_, byLength_of_uniform⟩
  obtain ⟨a₁,a₂,b₁,b₂,hr⟩ := common_rows hp hq h₁ h₂ (diagonal_profiles hg₁ hg₂) h
  exact ⟨a₁,a₂,b₁,b₂,(DiagonalSufficiency.physical_rows_iff hg₁ hg₂ h₁ h₂).mpr hr⟩

/-- On the full class the witnesses need not be chosen coherently, nor
need they be assumed bounded or nonnegative. -/
theorem full_iff_uniform (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    (hp : 0 < c.P₁) (hq : 0 < c.P₂) (h₁ : 0 < c.q₁) (h₂ : 0 < c.q₂) :
    ByLength c (Full c g₁ g₂) ↔ W c (Full c g₁ g₂) := by
  refine ⟨fun h => ?_, byLength_of_uniform⟩
  obtain ⟨a₁,a₂,b₁,b₂,hr⟩ := common_rows hp hq h₁ h₂ (contains_diagonal hg₁ hg₂) h
  exact ⟨a₁,a₂,b₁,b₂,(rows_iff_diagonal hp hq h₁ h₂ (ScoreReceiver.full_facts hg₁ hg₂)
    (contains_diagonal hg₁ hg₂)).mpr hr⟩

/-- The normalized test requires no ordering of the users. -/
theorem normalized (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    (hp : 0 < c.P₁) (hq : 0 < c.P₂) (h₁ : 0 < c.q₁) (h₂ : 0 < c.q₂) :
    (ByLength c (Full c g₁ g₂) ↔ Test c.q₁ c.q₂ c.P₁ c.P₂) ∧
    (ByLength c (Diagonal c g₁ g₂) ↔ Test c.q₁ c.q₂ c.P₁ c.P₂) :=
  ⟨(full_iff_uniform hg₁ hg₂ hp hq h₁ h₂).trans
    (Weighted.W_iff_test hp hq h₁ h₂ (ScoreReceiver.full_facts hg₁ hg₂)
      (contains_diagonal hg₁ hg₂)),
   (diagonal_iff_uniform hg₁ hg₂ hp hq h₁ h₂).trans
    (DiagonalSufficiency.W_iff_test hg₁ hg₂ hp hq h₁ h₂)⟩

/-- Theorem 3, allowing the coefficients to vary with the block length.
The same closed condition decides both classes of physical inputs. -/
theorem theorem_three (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    (hp : 0 < c.P₁) (hq : 0 < c.P₂) (h₁ : 0 < c.q₁) (h₂ : 0 < c.q₂)
    (ho : signalFraction c.P₂ c.q₁ c.P₁ ≤ signalFraction c.P₁ c.q₂ c.P₂) :
    let pass := closedTest (signalFraction c.P₁ c.q₂ c.P₂) (signalFraction c.P₂ c.q₁ c.P₁)
      (gainRatio c.q₁ c.q₂ c.P₁ c.P₂) (gainRatio c.q₂ c.q₁ c.P₂ c.P₁)
    (ByLength c (Full c g₁ g₂) ↔ pass) ∧ (ByLength c (Diagonal c g₁ g₂) ↔ pass) := by
  obtain ⟨hf,hd⟩ := normalized hg₁ hg₂ hp hq h₁ h₂
  have ht := test_iff_closedTest h₁ h₂ hp hq ho
  exact ⟨hf.trans ht, hd.trans ht⟩

end
end TIN.DimensionWeights
