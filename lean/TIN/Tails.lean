import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Finite atomic tail comparisons

For signed masses supported on a finite subset of [0,1), partial summation
reduces testing against increasing profiles that vanish at zero to checking
finitely many inclusive tails. The row aggregation theorem then applies to
arbitrary finite lists of comparisons, using a common choice of weights
across columns. It takes the individual row inequalities as input.
-/

namespace TIN.Tails

open Finset

/-- Signed mass at and above the threshold. -/
noncomputable def tail (s : Finset ℝ) (k : ℝ → ℝ) (τ : ℝ) : ℝ :=
  ∑ x ∈ s with τ ≤ x, k x

/-- Partial summation by peeling off the value of the profile at its least
support point. Tails at points where the profile vanishes need no sign. -/
theorem sum_nonneg_of_tails (s : Finset ℝ) (k f : ℝ → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) (hm : MonotoneOn f (↑s : Set ℝ))
    (hk : ∀ x ∈ s, 0 < f x → 0 ≤ tail s k x) :
    0 ≤ ∑ x ∈ s, k x * f x := by
  induction s using Finset.induction_on_min generalizing f with
  | empty => simp
  | insert a s ha ih =>
    have ha0 := hf a (mem_insert_self ..)
    have hass : a ∉ s := fun h => (lt_irrefl a) (ha a h)
    have hU (x : ℝ) (hx : x ∈ s) : x ∈ insert a s := mem_insert_of_mem hx
    have hfa (x : ℝ) (hx : x ∈ s) : f a ≤ f x :=
      hm (mem_insert_self ..) (hU x hx) (ha x hx).le
    have hfirst : 0 ≤ (k a + ∑ x ∈ s, k x) * f a := by
      rcases ha0.eq_or_lt with h | h
      · rw [← h, mul_zero]
      · apply mul_nonneg _ ha0
        have haut := hk a (mem_insert_self ..) h
        have he : (insert a s).filter (fun x => a ≤ x) = insert a s := by
          apply filter_eq_self.mpr
          intro x hx
          rcases mem_insert.mp hx with rfl | h'
          · exact le_rfl
          · exact (ha x h').le
        rwa [tail, he, sum_insert hass] at haut
    have hrest : 0 ≤ ∑ x ∈ s, k x * (f x - f a) := by
      apply ih (fun x => f x - f a)
      · exact fun x hx => sub_nonneg.mpr (hfa x hx)
      · intro x hx y hy hxy
        exact sub_le_sub_right (hm (hU x hx) (hU y hy) hxy) _
      · intro x hx hp
        have hp' : 0 < f x := lt_of_le_of_lt ha0 (sub_pos.mp hp)
        simpa [tail, filter_insert, not_le_of_gt (ha x hx)] using hk x (hU x hx) hp'
    calc
      0 ≤ (k a + ∑ x ∈ s, k x) * f a + ∑ x ∈ s, k x * (f x - f a) :=
        add_nonneg hfirst hrest
      _ = _ := by
        simp only [sum_insert hass, add_mul, mul_sub, sum_sub_distrib, ← sum_mul]
        exact add_add_sub_cancel ..

/-- An increasing step profile isolates the entire inclusive tail, including
any atom at the threshold. This works even between support points. -/
theorem tail_nonneg_of_pairings (s : Finset ℝ) (k : ℝ → ℝ)
    (h : ∀ d : ℝ → ℝ, d 0 = 0 → MonotoneOn d (Set.Ico 0 1) →
      0 ≤ ∑ η ∈ s, k η * d η) (τ : ℝ) (hτ : 0 < τ) :
    0 ≤ tail s k τ := by
  have hm : Monotone fun η : ℝ => if τ ≤ η then (1 : ℝ) else 0 := by
    intro x y hxy
    by_cases hx : τ ≤ x
    · simp [hx, hx.trans hxy]
    · simp only [ite_eq_right hx]
      split <;> simp
  simpa [tail, sum_filter] using
    h _ (by simp [hτ.not_ge]) (hm.monotoneOn (Set.Ico 0 1))

/-- The finite tail test is exact for the full cone of nondecreasing profiles
vanishing at zero. The converse uses step functions, so concerns this cone
alone. The mass at zero may be arbitrary. -/
theorem atomic_duality (s : Finset ℝ) (k : ℝ → ℝ)
    (hs : ∀ η ∈ s, η ∈ Set.Ico (0 : ℝ) 1) :
    (∀ τ ∈ s, 0 < τ → 0 ≤ tail s k τ) ↔
    (∀ d : ℝ → ℝ, d 0 = 0 → MonotoneOn d (Set.Ico 0 1) →
      0 ≤ ∑ η ∈ s, k η * d η) := by
  constructor
  · intro hk d hz hm
    refine sum_nonneg_of_tails s k d ?_ ?_ ?_
    · intro x hx
      calc
        0 = d 0 := hz.symm
        _ ≤ d x := hm ⟨le_rfl, zero_lt_one⟩ (hs x hx) (hs x hx).1
    · exact hm.mono (fun x hx => hs x hx)
    · intro x hx hp
      apply hk x hx
      exact lt_of_le_of_ne (hs x hx).1 (by
        intro h
        rw [← h, hz] at hp
        exact lt_irrefl _ hp)
  · exact fun h τ _ hτ => tail_nonneg_of_pairings s k h τ hτ

/-- Finite checks at positive support points imply all the tail tests in
the open interval. The threshold zero is excluded in both formulations. -/
theorem finite_tail_tests (s : Finset ℝ) (k : ℝ → ℝ)
    (hs : ∀ η ∈ s, η ∈ Set.Ico (0 : ℝ) 1) :
    (∀ τ ∈ s, 0 < τ → 0 ≤ tail s k τ) ↔
    (∀ τ ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ tail s k τ) := by
  constructor
  · intro h τ hτ
    exact tail_nonneg_of_pairings s k ((atomic_duality s k hs).mp h) τ hτ.1
  · exact fun h τ hτ ht => h τ ⟨ht, (hs τ hτ).2⟩

variable {I L : Type*} [Fintype I]

private theorem weighted_sum_comm {X : Type*} (lists : I → Finset L)
    (w : I → L → ℝ) (s : Finset X) (H : I → L → X → ℝ) :
    (∑ x ∈ s, ∑ i, ∑ l ∈ lists i, w i l * H i l x) =
    (∑ i, ∑ l ∈ lists i, w i l * ∑ x ∈ s, H i l x) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => (Finset.mul_sum ..).symm

/-- Finite atomic version of the nonnegative-tails argument in Theorem 4.

Each row of comparisons bounds the same deficit difference Eᵢ − Fᵢ.
The nonnegative normalized weights depend only on the row and comparison.
Each column has its own finite support, which may be the union of the
supports of all kernels in that column, with absent masses set to zero.
Only the combined column tails need to be nonnegative. -/
theorem weighted_rows {R : Type*} [Fintype R]
    (lists : I → Finset L) (s : R → Finset ℝ)
    (K : I → L → R → ℝ → ℝ) (w : I → L → ℝ)
    (E F : I → ℝ) (d : R → ℝ → ℝ)
    (hs : ∀ r, ∀ η ∈ s r, η ∈ Set.Ico (0 : ℝ) 1)
    (hd : ∀ r, d r 0 = 0)
    (hm : ∀ r, MonotoneOn (d r) (Set.Ico 0 1))
    (hw : ∀ i, ∀ l ∈ lists i, 0 ≤ w i l)
    (hwsum : ∀ i, ∑ l ∈ lists i, w i l = 1)
    (hrow : ∀ i, ∀ l ∈ lists i, (∑ r, ∑ η ∈ s r, K i l r η * d r η) ≤ E i - F i)
    (htails : ∀ r, ∀ τ ∈ s r, 0 < τ →
      0 ≤ ∑ i, ∑ l ∈ lists i, w i l * tail (s r) (K i l r) τ) :
    0 ≤ ∑ i, (E i - F i) := by
  let m (r : R) (η : ℝ) := ∑ i, ∑ l ∈ lists i, w i l * K i l r η
  have hmixed (r : R) : 0 ≤ ∑ η ∈ s r, m r η * d r η := by
    refine (atomic_duality (s r) (m r) (hs r)).mp ?_ (d r) (hd r) (hm r)
    intro τ hτ hpos
    simp only [tail, m]
    rw [weighted_sum_comm lists w ((s r).filter (τ ≤ ·)) (fun i l η => K i l r η)]
    exact htails r τ hτ hpos
  calc
    0 ≤ ∑ r, ∑ η ∈ s r, m r η * d r η := Finset.sum_nonneg fun r _ => hmixed r
    _ = ∑ r, ∑ i, ∑ l ∈ lists i, w i l * ∑ η ∈ s r, K i l r η * d r η := by
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [m, Finset.sum_mul, mul_assoc]
      exact weighted_sum_comm lists w (s r) (fun i l η => K i l r η * d r η)
    _ = ∑ i, ∑ l ∈ lists i, w i l * ∑ r, ∑ η ∈ s r, K i l r η * d r η :=
      weighted_sum_comm lists w univ (fun i l r => ∑ η ∈ s r, K i l r η * d r η)
    _ ≤ ∑ i, (E i - F i) := by
      refine Finset.sum_le_sum fun i _ => ?_
      calc
        _ ≤ ∑ l ∈ lists i, w i l * (E i - F i) :=
          Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_left (hrow i l hl) (hw i l hl)
        _ = E i - F i := by rw [← sum_mul, hwsum, one_mul]

end TIN.Tails
