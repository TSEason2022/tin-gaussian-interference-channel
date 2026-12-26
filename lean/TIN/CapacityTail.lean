import TIN.MeasureTails
import TIN.Model

/-!
# Theorem 4 from signed kernel tails to the TIN sum capacity

The two coordinates are indexed by transmitter, in the order 1, 2. A single
finite list of signed kernels at each receiver and a single choice of weights
work for every block length and every centered full-power block. The derivative
profiles may depend on the block. Their regularity and the individual entropy
comparisons are hypotheses. The weighted comparison follows from the
measure-theoretic tail criterion.

The channel and block entropies are those of Deficits, in nats. Padding, the
existence of code sequences satisfying the individual Fano bounds, and
achievability by Gaussian time sharing are explicit model hypotheses.
-/

namespace TIN.CapacityTail

open Deficits MeasureTails Set

noncomputable section

/-- Index 0 is transmitter 1. The disturbance deficit for each transmitter
is evaluated at the other receiver. -/
def gap (c : Channel) (n : ℕ) (e : Block) (i : Fin 2) : ℝ :=
  if i = 0 then E₁ c n e - F₁ c n e else E₂ c n e - F₂ c n e

theorem gap_sum (c : Channel) (n : ℕ) (e : Block) :
    ∑ i, gap c n e i = n * c.rate - e.sumI := by
  rw [Fin.sum_univ_two, sum_identity]
  simp [gap]

variable {b : ℝ} {L : Fin 2 → Type*} [∀ i, Fintype (L i)]

/-- The upper support bound is common to both columns. The weight of a
comparison is independent of the column and the threshold. -/
structure Feasible (K : (i : Fin 2) → L i → Fin 2 → Kernel b)
    (w : (i : Fin 2) → L i → ℝ) : Prop where
  cutoff : b ∈ Ico (0 : ℝ) 1
  nonneg : ∀ i l, 0 ≤ w i l
  total : ∀ i, ∑ l, w i l = 1
  tails : ∀ r, ∀ τ ∈ Ioo (0 : ℝ) 1, 0 ≤ ∑ i, ∑ l, w i l * (K i l r).tail τ

/-- On this block take one profile per input, common to all comparisons at
both receivers. In the paper these are the observation deficit derivatives.
Monotonicity and the value at zero imply nonnegativity on the whole interval. -/
def Comparisons (c : Channel) (n : ℕ) (e : Block)
    (K : (i : Fin 2) → L i → Fin 2 → Kernel b) : Prop :=
  ∃ f : Fin 2 → ℝ → ℝ,
    (∀ r, MonotoneOn (f r) (Ico 0 1)) ∧
    (∀ r, ContinuousOn (f r) (Ico 0 1)) ∧
    (∀ r, f r 0 = 0) ∧
    ∀ i l, (∑ r, (K i l r).pair (f r)) ≤ gap c n e i

variable {c : Channel} {C : ℝ} {n : ℕ} {e : Block}
  {K : (i : Fin 2) → L i → Fin 2 → Kernel b} {w : (i : Fin 2) → L i → ℝ}
  {admissible full : ℕ → Block → Prop} {rates : Set ℝ}

/-- The two column tests control the sum of the information quantities. -/
theorem block_bound (h : Feasible K w) (rows : Comparisons c n e K) :
    e.sumI ≤ n * c.rate := by
  obtain ⟨f, hm, hc, h0, hr⟩ := rows
  have hx := MeasureTails.nonnegative_tails h.cutoff (gap c n e) f K w
    hm hc h0 h.nonneg h.total hr h.tails
  rw [gap_sum, sub_nonneg] at hx
  exact hx

/-- Padding transfers the full-power bound to every admissible block. -/
theorem sum_bound (h : Feasible K w)
    (rows : ∀ n e, 0 < n → full n e → Comparisons c n e K)
    (pad : Padding c admissible full) :
    ∀ n e, 0 < n → admissible n e → e.sumI ≤ n * c.rate :=
  full_power_reduction c pad fun n e hn he => block_bound h (rows n e hn he)

/-- The converse uses the lower limit convention for achieved rates. -/
theorem capacity_le (h : Feasible K w)
    (rows : ∀ n e, 0 < n → full n e → Comparisons c n e K)
    (pad : Padding c admissible full)
    (codes : ∀ R ∈ rates, Supported admissible R) (capacity : IsLUB rates C) :
    C ≤ c.rate :=
  capacity.2 fun R hR => supported_bound c (sum_bound h rows pad) (codes R hR)

/-- Conditional Theorem 4. Time sharing with identical power allocations
gives the reverse bound. No scalar entropy comparison is required. -/
theorem capacity_eq (h : Feasible K w)
    (rows : ∀ n e, 0 < n → full n e → Comparisons c n e K)
    (pad : Padding c admissible full)
    (codes : ∀ R ∈ rates, Supported admissible R) (capacity : IsLUB rates C)
    (sharing : Model.Sharing c rates) : C = c.rate := by
  refine le_antisymm (capacity_le h rows pad codes capacity) (Model.upper capacity ?_)
  have ha := sharing (1/2) c.P₁ c.P₂ c.P₁ c.P₂ (by norm_num) (by norm_num)
    c.hp₁ c.hp₂ c.hp₁ c.hp₂ (by ring) (by ring)
  rw [← add_mul, add_sub_cancel, one_mul] at ha
  exact ha

/-- Specialization to Model.Inputs using only its padding, code, capacity
and sharing fields. -/
theorem inputs_capacity_eq (d : Model.Inputs c C) (h : Feasible K w)
    (rows : ∀ n e, 0 < n → d.full n e → Comparisons c n e K) :
    C = c.rate :=
  capacity_eq h rows d.pad d.codes d.capacity d.sharing

end

end TIN.CapacityTail
