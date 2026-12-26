import TIN.Knots
import TIN.CapacityTail
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Theorem 4. Finite linear tests for actual signed kernels

A list of signed coefficients multiplies Lebesgue measure restricted to
intervals and Dirac masses. The intervals may overlap and atoms may repeat.
The resulting kernel uses the same two measures as the tail integral
criterion. Its finite grid is built from the list before any weights are
chosen. At each knot the right trace omits the atom at that knot.
-/

namespace TIN.KernelLP

open MeasureTheory MeasureTails Knots Set Filter Topology
open scoped ENNReal

noncomputable section

/-- A bar has unit density, not unit mass. The coefficient of a point
is its mass. Endpoints are confined to the common compact interval. -/
inductive Piece (c : ℝ) where
  | bar (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ c)
  | point (t : ℝ) (ht : t ∈ Icc (0 : ℝ) c)

variable {c : ℝ}

def Piece.measure : Piece c → Measure ℝ
  | .bar u v _ _ _ => volume.restrict (Ico u v)
  | .point t _ => Measure.dirac t

def Piece.levels : Piece c → Finset ℝ
  | .bar u v _ _ _ => {u, v}
  | .point t _ => {t}

theorem Piece.finite (p : Piece c) : IsFiniteMeasure p.measure := by
  cases p with
  | bar u v _ _ _ =>
    exact isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
  | point t _ => exact inferInstanceAs (IsFiniteMeasure (Measure.dirac t))

theorem Piece.bound (p : Piece c) : ∀ᵐ y ∂p.measure, y ≤ c := by
  cases p with
  | bar u v _ _ hv =>
    exact (ae_restrict_mem measurableSet_Ico).mono fun _ hy => hy.2.le.trans hv
  | point t ht => simpa [Piece.measure] using ht.2

theorem Piece.levels_le (p : Piece c) : ∀ y ∈ p.levels, y ∈ Icc (0 : ℝ) c := by
  cases p with
  | bar u v hu huv hv =>
    simp only [Piece.levels, Finset.mem_insert, Finset.mem_singleton]
    rintro _ (rfl | rfl)
    · exact ⟨hu, huv.trans hv⟩
    · exact ⟨hu.trans huv, hv⟩
  | point t ht => simpa [Piece.levels] using ht

/-- A separate signed coefficient for each piece. -/
abbrev Data (c : ℝ) := List (ℝ × Piece c)

def levels : Data c → Finset ℝ
  | [] => ∅
  | (_, p) :: ps => p.levels ∪ levels ps

private def part (σ : ℝ) : Data c → Measure ℝ
  | [] => 0
  | (d, p) :: ps => ENNReal.ofReal (σ * d) • p.measure + part σ ps

private theorem part_finite (σ : ℝ) (ps : Data c) : IsFiniteMeasure (part σ ps) := by
  induction ps with
  | nil => exact inferInstanceAs (IsFiniteMeasure (0 : Measure ℝ))
  | cons e ps ih =>
    obtain ⟨d, p⟩ := e
    have hf := p.finite
    constructor
    rw [part, add_apply, smul_apply, smul_eq_mul]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (measure_lt_top p.measure _), measure_lt_top _ _⟩

private theorem part_bound (σ : ℝ) (ps : Data c) : ∀ᵐ y ∂part σ ps, y ≤ c := by
  induction ps with
  | nil => simp [part]
  | cons e ps ih =>
    obtain ⟨d, p⟩ := e
    rw [part, ae_add_measure_iff]
    exact ⟨Measure.ae_smul_measure p.bound _, ih⟩

/-- Positive and negative coefficients are accumulated separately.
No disjointness of the two measures is required. -/
def kernel (ps : Data c) : Kernel c where
  pos := part 1 ps
  neg := part (-1) ps
  pos_finite := part_finite _ _
  neg_finite := part_finite _ _
  pos_le := ae_restrict_of_ae (part_bound _ _)
  neg_le := ae_restrict_of_ae (part_bound _ _)

/-- The strict upper tail. -/
def trace (K : Kernel c) (x : ℝ) := K.pos.real (Ioo x 1) - K.neg.real (Ioo x 1)

private theorem part_cons (σ d : ℝ) (p : Piece c) (ps : Data c) (s : Set ℝ) :
    (part σ ((d, p) :: ps)).real s =
      (ENNReal.ofReal (σ * d)).toReal * p.measure.real s + (part σ ps).real s := by
  have h₁ := p.finite
  have h₂ := part_finite σ ps
  rw [part, measureReal_add_apply _ (measure_ne_top _ _)]
  · simp only [measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul]
  · rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

/-- This identity applies to inclusive tails, strict tails and singletons. -/
theorem mass_cons (d : ℝ) (p : Piece c) (ps : Data c) (s : Set ℝ) :
    (kernel ((d, p) :: ps)).pos.real s - (kernel ((d, p) :: ps)).neg.real s =
    d * p.measure.real s + ((kernel ps).pos.real s - (kernel ps).neg.real s) := by
  simp only [kernel, part_cons, one_mul, neg_one_mul, ENNReal.toReal_ofReal']
  rcases le_total 0 d with hd | hd
  · rw [max_eq_left hd, max_eq_right (neg_nonpos.mpr hd)]
    ring
  · rw [max_eq_right hd, max_eq_left (neg_nonneg.mpr hd)]
    ring

theorem bar_tail {u v : ℝ} (huv : u ≤ v) (hv : v < 1) (x : ℝ) :
    (volume.restrict (Ico u v)).real (Ico x 1) =
      max (v - x) 0 - max (u - x) 0 := by
  rw [measureReal_restrict_apply measurableSet_Ico, Ico_inter_Ico,
    inf_eq_right.mpr hv.le, Real.volume_real_Ico]
  rcases le_total x u with h | h
  · rw [sup_eq_right.mpr h, max_eq_left (sub_nonneg.mpr huv),
      max_eq_left (sub_nonneg.mpr (h.trans huv)), max_eq_left (sub_nonneg.mpr h)]
    ring
  · rw [sup_eq_left.mpr h, max_eq_right (sub_nonpos.mpr h), sub_zero]

theorem bar_trace {u v : ℝ} (huv : u ≤ v) (hv : v < 1) (x : ℝ) :
    (volume.restrict (Ico u v)).real (Ioo x 1) =
      max (v - x) 0 - max (u - x) 0 :=
  (measureReal_congr Ioo_ae_eq_Ico).trans (bar_tail huv hv x)

theorem point_tail {t : ℝ} (ht : t < 1) (x : ℝ) :
    (Measure.dirac t).real (Ico x 1) = if x ≤ t then 1 else 0 := by
  by_cases h : x ≤ t <;> simp [measureReal_def, indicator, ht, h]

theorem point_trace {t : ℝ} (ht : t < 1) (x : ℝ) :
    (Measure.dirac t).real (Ioo x 1) = if x < t then 1 else 0 := by
  by_cases h : x < t <;> simp [measureReal_def, indicator, ht, h]

variable {g : Grid}

theorem Piece.pieces (hc : c < 1) (p : Piece c) (hg : p.levels ⊆ g.knots) :
    Pieces g (fun x => p.measure.real (Ico x 1)) (fun x => p.measure.real (Ioo x 1)) := by
  cases p with
  | bar u v hu huv hv =>
    have hu' := hg (show u ∈ ({u,v} : Finset ℝ) by simp)
    have hv' := hg (show v ∈ ({u,v} : Finset ℝ) by simp)
    simp only [Piece.measure, bar_tail huv (hv.trans_lt hc), bar_trace huv (hv.trans_lt hc)]
    simpa only [one_mul] using Knots.uniform hu' hv' 1
  | point t ht =>
    simp only [Piece.measure, point_tail (ht.2.trans_lt hc), point_trace (ht.2.trans_lt hc)]
    exact Knots.atom (hg (show t ∈ ({t} : Finset ℝ) by simp)) 1

/-- The affine pieces follow from the two actual measures in the kernel. -/
theorem pieces (hc : c < 1) (ps : Data c) (hg : levels ps ⊆ g.knots) :
    Pieces g (kernel ps).tail (trace (kernel ps)) := by
  induction ps with
  | nil => intro a b _ x _ _; simp [Kernel.tail, trace, kernel, part]
  | cons e ps ih =>
    obtain ⟨d, p⟩ := e
    rw [levels, Finset.union_subset_iff] at hg
    intro a b hab x hax hxb
    have hp := p.pieces hc hg.1 hab hax hxb
    have hs := ih hg.2 hab hax hxb
    unfold Kernel.tail trace at *
    simp only [mass_cons]
    linarith only [hs, congrArg (d * ·) hp]

theorem levels_le (ps : Data c) : ∀ t ∈ levels ps, t ∈ Icc (0 : ℝ) c := by
  induction ps with
  | nil => simp [levels]
  | cons e ps ih =>
    obtain ⟨d, p⟩ := e
    intro t ht
    rcases Finset.mem_union.mp ht with h | h
    · exact p.levels_le _ h
    · exact ih _ h

/-- Crossing a knot removes precisely its signed atom. -/
theorem trace_gap (K : Kernel c) {x : ℝ} (hx : x < 1) :
    K.tail x - trace K x = K.pos.real {x} - K.neg.real {x} := by
  have hf := K.pos_finite
  have hn := K.neg_finite
  have hd : Disjoint (Ioo x 1) {x} := by simp
  rw [Kernel.tail, trace, ← Ioo_union_left hx, measureReal_union hd (measurableSet_singleton _),
    measureReal_union hd (measurableSet_singleton _)]
  ring

variable {L : Fin 2 → Type*} [∀ i, Fintype (L i)]

abbrev Family (c : ℝ) (L : Fin 2 → Type*) := (i : Fin 2) → L i → Fin 2 → Data c

def kernels (P : Family c L) (i : Fin 2) (l : L i) (r : Fin 2) := kernel (P i l r)

/-- One grid per transmitter, common to all comparisons at both receivers. -/
def grid (hc : c < 1) (P : Family c L) (r : Fin 2) : Grid where
  knots := insert 0 (insert 1 (Finset.univ.biUnion fun j : Sigma L =>
    levels (P j.1 j.2 r)))
  zero := Finset.mem_insert_self ..
  one := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
  bounds := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact ⟨le_rfl, zero_le_one⟩
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact ⟨zero_le_one, le_rfl⟩
    obtain ⟨j, _, h⟩ := Finset.mem_biUnion.mp ht
    have he := levels_le _ _ h
    exact ⟨he.1, he.2.trans hc.le⟩

variable (P : Family c L) (w : (i : Fin 2) → L i → ℝ)

def total (r : Fin 2) (x : ℝ) :=
  ∑ i, ∑ l, w i l * (kernels P i l r).tail x

def right (r : Fin 2) (x : ℝ) :=
  ∑ i, ∑ l, w i l * trace (kernels P i l r) x

theorem total_pieces (hc : c < 1) (r : Fin 2) :
    Pieces (grid hc P r) (total P w r) (right P w r) := by
  have hp (j : Sigma L) : levels (P j.1 j.2 r) ⊆ (grid hc P r).knots := by
    intro t ht
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, ht⟩))
  unfold total right kernels
  simpa only [Fintype.sum_sigma] using
    Knots.combine (g := grid hc P r) Finset.univ (fun j : Sigma L => w j.1 j.2)
      (fun j => (kernel (P j.1 j.2 r)).tail) (fun j => trace (kernel (P j.1 j.2 r)))
      (fun j _ => pieces hc _ (hp j))

/-- The strict sum is the actual limit of the inclusive sum from above. -/
theorem right_limit (hc : c < 1) (r : Fin 2) {t : ℝ}
    (ht : t ∈ (grid hc P r).knots) (ht' : t < 1) :
    Tendsto (total P w r) (𝓝[>] t) (𝓝 (right P w r t)) := by
  obtain ⟨b, hb⟩ := (grid hc P r).successor ht ht'
  let f := fun x : ℝ => ((b-x) * right P w r t + (x-t) * total P w r b) / (b-t)
  have hf : Continuous f := by unfold f; fun_prop
  have hf' : f t = right P w r t := by
    simp [f, mul_div_cancel_left₀ _ (sub_pos.mpr hb.lt).ne']
  rw [← hf']
  apply (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [Ioo_mem_nhdsGT hb.lt] with x hx
  exact (div_eq_iff (sub_pos.mpr hb.lt).ne').mpr
    ((total_pieces P w hc r hb hx.1 hx.2.le).symm.trans (mul_comm _ _))

/-- The finite inequalities. There is no inclusive test at zero, and
there is no test at one because the upper tail there is empty. -/
def Checks (hc : c < 1) : Prop :=
  ∀ r, 0 ≤ right P w r 0 ∧ ∀ t ∈ (grid hc P r).knots, t ∈ Ioo (0 : ℝ) 1 →
    0 ≤ total P w r t ∧ 0 ≤ right P w r t

theorem checks_iff (hc : c < 1) :
    Checks P w hc ↔ ∀ r, ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ total P w r t := by
  refine forall_congr' fun r => ?_
  rw [← (total_pieces P w hc r).tests_iff]
  constructor
  · rintro ⟨hz, h⟩
    constructor
    · intro t ht ht₀
      rcases ((grid hc P r).bounds t ht).2.eq_or_lt with rfl | ht₁
      · simp [total, Kernel.tail]
      · exact (h t ht ⟨ht₀, ht₁⟩).1
    · intro t ht ht₁
      rcases ((grid hc P r).bounds t ht).1.eq_or_lt with h₀ | ht₀
      · rwa [← h₀]
      · exact (h t ht ⟨ht₀, ht₁⟩).2
  · rintro ⟨h, h'⟩
    exact ⟨h' 0 (grid hc P r).zero zero_lt_one, fun t ht hti =>
      ⟨h t ht hti.1, h' t ht hti.2⟩⟩

/-- The linear program for a given list. Every constraint is a linear
inequality or equality in the same row weights for both columns. -/
theorem feasible_iff (hc : c ∈ Ico (0 : ℝ) 1) :
    CapacityTail.Feasible (kernels P) w ↔
      (∀ i l, 0 ≤ w i l) ∧ (∀ i, ∑ l, w i l = 1) ∧ Checks P w hc.2 := by
  rw [checks_iff]
  exact ⟨fun h => ⟨h.nonneg, h.total, h.tails⟩, fun h => ⟨hc, h.1, h.2.1, h.2.2⟩⟩

end

end TIN.KernelLP
