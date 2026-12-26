import TIN.PathCheck
import TIN.Scaling
import Mathlib.Algebra.BigOperators.Fin

/-!
# The two certified libraries as mixtures of real matrix paths

This module uses the same order of first occurrence as PathData. It
reads both ends of each edge, including the terminal vertex at index
66. The physical quadratic increment, lower levels, upper level and
normalized weights enter the tail formulas in Scaling directly.
No assumption on precomputed values of either tail is needed here.
-/

namespace TIN.Mixture

open TIN.PathData TIN.PathCheck

noncomputable section

/-- Decode an edge in the units of (57) and (58), without rounding its
off-diagonal increment. -/
def decodeEdge (C : Corner) (k : ℕ) (v w : Node) : Scaling.Edge where
  da := phys C w.a - phys C v.a
  db2 := (off C (k + 1) - off C k) ^ 2
  dc := phys C w.c - phys C v.c
  d₀ := phys C v.d
  d₁ := phys C w.d
  s₀ := phys C v.s
  s₁ := phys C w.s
  u₀ := phys C v.u
  u₁ := phys C w.u

/-- The first vertex supplies the two initial terms of (60). -/
def decodePath (C : Corner) (p : Path) : Scaling.Path 66 where
  a₀ := phys C (vertex C p.rows 0).a
  c₀ := phys C (vertex C p.rows 0).c
  edge k := decodeEdge C k.val (vertex C p.rows k.val) (vertex C p.rows (k.val + 1))

variable {C : Corner} {p : Path} {v w : Node} {k : ℕ}

/-- The path checker's two rational values are exactly the two weights
appearing in the decoded tail functions. -/
theorem edge_weights (h : ValidEdge C k v w) :
    (decodeEdge C k v w).W = weight C v w (wNum C v w) ∧
    (decodeEdge C k v w).K = weight C v w (kNum C v w) :=
  ⟨h.W.symm, h.K.symm⟩

private theorem bounds_of_vertex (h : ValidVertex C k v) :
    phys C v.c ≤ 1 ∧ phys C v.s ≤ 1 ∧ phys C v.u ≤ 1 := by
  have hc := (sub_nonneg.mp (Edges.psd_iff_minors.mp h.bounds.upper).2.1).trans h.second
  have hs := (sub_nonneg.mp (Edges.psd_iff_minors.mp h.bounds.lower).2.1).trans hc
  exact ⟨hc, hs, h.second⟩

theorem path_bounded (h : ValidPath C p) : (decodePath C p).Bounded := by
  refine ⟨(bounds_of_vertex (h.nodes 0 (by decide))).1, ?_⟩
  intro i
  have hv := bounds_of_vertex (h.nodes i.val i.isLt.le)
  have hw := bounds_of_vertex (h.nodes (i.val + 1) i.isLt)
  exact ⟨sub_pos.mpr (h.edges i.val i.isLt).strict,
    hv.2.1, hw.2.1, hv.2.2, hw.2.2⟩

/-- A constant level cannot contribute a nonzero atom at a positive
threshold. For the upper term either its level or its coefficient vanishes. -/
theorem edge_noAtoms (hh : 0 < unitDen C) (h : ValidEdge C k v w) :
    let e := decodeEdge C k v w
    (e.d₀ = e.d₁ → e.d₀ = 0) ∧ (e.s₀ = e.s₁ → e.s₀ = 0) ∧
    (e.u₀ = e.u₁ → e.u₀ = 0 ∨ e.K = 0) := by
  have inj : Function.Injective (phys C) := (show StrictMono (phys C) from
    fun _ _ ht => phys_strict hh ht).injective
  have hz : phys C 0 = 0 := by simp [phys]
  intro e
  refine ⟨fun he => ?_, fun he => ?_, fun he => ?_⟩
  · exact (congrArg (phys C) (h.ownAtom (inj he))).trans hz
  · exact (congrArg (phys C) (h.positiveAtom (inj he))).trans hz
  · rcases h.negativeAtom (inj he) with h0 | hK
    · exact Or.inl ((congrArg (phys C) h0).trans hz)
    · exact Or.inr ((edge_weights h).2.trans (by simp [weight, hK, hz]))

private theorem sum_by_index {n : ℕ} {ps : List Path} (h : ps.length = n)
    (f : Path → ℝ) :
    ∑ i : Fin n, f (ps.get (i.cast h.symm)) = (ps.map f).sum := by
  subst n
  rw [← List.sum_ofFn]
  change (List.ofFn (f ∘ ps.get)).sum = _
  rw [← List.map_ofFn, List.ofFn_get]

variable {total : ℕ} {ps : List Path}

/-- Reindex the normalized merged weights over exactly 15 paths. -/
def fromLibrary (h : PathCheck.Mixture C total ps) : Scaling.Mixture 15 66 where
  path i := decodePath C (ps.get (i.cast h.size.symm))
  weight i := coefficient total (ps.get (i.cast h.size.symm))
  nonneg i := (h.positive _ (ps.get_mem (i.cast h.size.symm))).le
  normalized := (sum_by_index h.size (coefficient total)).trans h.normalized

theorem bounded (h : PathCheck.Mixture C total ps) : (fromLibrary h).Bounded :=
  fun i => path_bounded (h.paths _ (ps.get_mem (i.cast h.size.symm)))

theorem positive (h : PathCheck.Mixture C total ps) (i : Fin 15) :
    0 < (fromLibrary h).weight i := h.positive _ (ps.get_mem (i.cast h.size.symm))

theorem noAtoms (h : PathCheck.Mixture C total ps) (hh : 0 < unitDen C) :
    ∀ i k, let e := ((fromLibrary h).path i).edge k
           (e.d₀ = e.d₁ → e.d₀ = 0) ∧ (e.s₀ = e.s₁ → e.s₀ = 0) ∧
           (e.u₀ = e.u₁ → e.u₀ = 0 ∨ e.K = 0) :=
  fun i k => edge_noAtoms hh ((h.paths _ (ps.get_mem (i.cast h.size.symm))).edges k.val k.isLt)

def m5813 : Scaling.Mixture 15 66 := fromLibrary mixture5813

theorem bounded5813 : m5813.Bounded := bounded mixture5813

theorem weights5813 : (∀ i, 0 < m5813.weight i) ∧ ∑ i, m5813.weight i = 1 :=
  ⟨positive mixture5813, m5813.normalized⟩

theorem noAtoms5813 :
    ∀ i k, let e := (m5813.path i).edge k
           (e.d₀ = e.d₁ → e.d₀ = 0) ∧ (e.s₀ = e.s₁ → e.s₀ = 0) ∧
           (e.u₀ = e.u₁ → e.u₀ = 0 ∨ e.K = 0) :=
  noAtoms mixture5813 (by decide +kernel)

def m3821 : Scaling.Mixture 15 66 := fromLibrary mixture3821

theorem bounded3821 : m3821.Bounded := bounded mixture3821

theorem weights3821 : (∀ i, 0 < m3821.weight i) ∧ ∑ i, m3821.weight i = 1 :=
  ⟨positive mixture3821, m3821.normalized⟩

theorem noAtoms3821 :
    ∀ i k, let e := (m3821.path i).edge k
           (e.d₀ = e.d₁ → e.d₀ = 0) ∧ (e.s₀ = e.s₁ → e.s₀ = 0) ∧
           (e.u₀ = e.u₁ → e.u₀ = 0 ∨ e.K = 0) :=
  noAtoms mixture3821 (by decide +kernel)

end

end TIN.Mixture
