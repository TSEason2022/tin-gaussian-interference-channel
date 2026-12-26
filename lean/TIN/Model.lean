import TIN.Projection
import TIN.Converse

/-!
# A conditional instance of Theorem 1 for an abstract sum-rate region

This module separates the exact missing inputs from the geometry. Give an
arbitrary sum-rate set for each channel, with a specified least upper bound.
Assume power padding, full-block entropy comparisons and codes satisfying
the Fano bounds, and approximation of time-shared Gaussian rates. These are
hypotheses on the model. They are not derived here for operational GIC codes.
Neither optimality nor either projected region is a model field.
-/

namespace TIN.Model

open Deficits TimeDivision Regions

noncomputable section

def channel {u v q t P Q : ℝ} (h : Compatible u v q t P Q) : Channel :=
  ⟨P,Q,q,t,h.hP₁.le,h.hP₂.le,h.hq₁,h.hq₂⟩

def Approached (rates : Set ℝ) (x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R ∈ rates, x - ε ≤ R

/-- Achievability at any two nonnegative power pairs preserving both budgets. -/
def Sharing (c : Channel) (rates : Set ℝ) : Prop :=
  ∀ a x y s t : ℝ, 0 < a → a < 1 → 0 ≤ x → 0 ≤ y → 0 ≤ s → 0 ≤ t →
    a*x + (1-a)*s = c.P₁ → a*y + (1-a)*t = c.P₂ →
    Approached rates (a*tinRate c.q₁ c.q₂ x y + (1-a)*tinRate c.q₁ c.q₂ s t)

structure Inputs (c : Channel) (C : ℝ) where
  admissible : ℕ → Block → Prop
  full : ℕ → Block → Prop
  rates : Set ℝ
  pad : Padding c admissible full
  facts : ∀ n e, 0 < n → full n e → Chord.BlockFacts c n e
  codes : ∀ R ∈ rates, Supported admissible R
  capacity : IsLUB rates C
  sharing : Sharing c rates

variable {c : Channel} {C : ℝ}

theorem upper {rates : Set ℝ} {x : ℝ} (h : IsLUB rates C) (ha : Approached rates x) :
    x ≤ C := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨R,hr,he⟩ := ha ε hε
  exact sub_le_iff_le_add.mp (he.trans (h.1 hr))

theorem Inputs.fullRate (d : Inputs c C) : Approached d.rates c.rate := by
  have h := d.sharing (1/2) c.P₁ c.P₂ c.P₁ c.P₂ (by norm_num) (by norm_num)
    c.hp₁ c.hp₂ c.hp₁ c.hp₂ (by ring) (by ring)
  rw [← add_mul, add_sub_cancel, one_mul] at h
  exact h

theorem Inputs.eq_of_uniform (d : Inputs c C) (hu : Chord.Uniform c) : C = c.rate :=
  Converse.uniform_capacity_eq hu d.pad d.facts d.capacity d.codes d.fullRate

theorem Inputs.strict_of_improvement (d : Inputs c C)
    (h : Support.Improvable c.q₁ c.q₂ c.P₁ c.P₂) : c.rate < C := by
  obtain ⟨a,x,y,s,t,ha,hb,hx,hy,hs,ht,hp,hq,hg⟩ := h
  have h' := upper d.capacity (d.sharing a x y s t ha hb hx hy hs ht hp hq)
  simp only [Support.twiceRate_eq] at hg
  change tinRate c.q₁ c.q₂ c.P₁ c.P₂ < C
  linarith only [hg, h']

abbrev Bound := ℝ → ℝ → ℝ → ℝ → ℝ

def Optimal (cap : Bound) : Property :=
  fun q t P Q => cap q t P Q = tinRate q t P Q

/-- All assumptions are local to the channels at this reduced pair. -/
def Family (cap : Bound) (u v : ℝ) : Prop :=
  ∀ ⦃q t P Q⦄ (h : Compatible u v q t P Q), Nonempty (Inputs (channel h) (cap q t P Q))

variable {cap : Bound} {u v : ℝ}

theorem bridges (d : Family cap u v) : Projection.Bridges (Optimal cap) u v where
  previous := by
    intro q t P Q h hw
    obtain ⟨b⟩ := d h
    exact b.eq_of_uniform (Chord.previous_uniform (c := channel h) h.hP₁ h.hP₂ hw)
  normalized := by
    intro q t P Q h hw
    obtain ⟨b⟩ := d h
    exact b.eq_of_uniform (Converse.test_uniform (c := channel h) h.hP₁ h.hP₂ hw)
  obstruction := by
    intro q t P Q h he hi
    obtain ⟨b⟩ := d h
    exact (b.strict_of_improvement hi).ne' he

theorem reduced_pair (hu : 0 ≤ u) (hv : 0 ≤ v) (d : Family cap u v) :
    (Every (Optimal cap) u v ↔ Disk u v) ∧ (SomeChannel (Optimal cap) u v ↔ Possible u v) :=
  Projection.classification hu hv (bridges d)

theorem theorem_one (hu : 0 < u) (hv : 0 < v) (d : Family cap u v) :
    (Every (Optimal cap) u v ↔ u^2 + v^2 ≤ 1) ∧
    (SomeChannel (Optimal cap) u v ↔ min u v < 1 ∨ max u v < Real.sqrt (Real.exp 1)) := by
  obtain ⟨h₁,h₂⟩ := reduced_pair hu.le hv.le d
  exact ⟨h₁,h₂.trans (possible_pos hu hv)⟩

theorem axis (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : u = 0 ∨ v = 0) (d : Family cap u v) :
    (Every (Optimal cap) u v ↔ max u v ≤ 1) ∧ (SomeChannel (Optimal cap) u v ↔ max u v ≤ 1) := by
  obtain ⟨h₁,h₂⟩ := reduced_pair hu hv d
  obtain ⟨hp,hd⟩ := axes hu hv hz
  exact ⟨h₁.trans hd, h₂.trans (hp.trans hd)⟩

end
end TIN.Model
