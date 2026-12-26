import TIN.GeneralMixture

/-!
# Finite linear tests for arbitrary physical path libraries

Each column is affine between consecutive clipped vertex levels.
At a constant comparison level the inclusive value retains its atom,
while the right limit removes it. The two finite systems share the
same two sets of weights. At symmetry the lists can be concatenated
and their weights halved, even when their path lengths differ.
-/

namespace TIN.PathLP

noncomputable section

open Set Filter Topology Scaling GeneralMixture Knots
open Interpolation (bar bar_pieces bar_eq clip clip_bounds ramp_clipped edgeLevels pathLevels)

variable {g : Grid} {u v : ℝ} {L M N : ℕ} {P q Q r : ℝ}

/-- Signed right trace of a comparison bar, with the full jump removed at an atom. -/
def rightBar (w u v x : ℝ) : ℝ :=
  if u = v then (if x < u then w else 0) else bar w u v x

private theorem atom_clip (hu : clip u ∈ g.knots) (w : ℝ) :
    Pieces g (fun x => if x ≤ u then w else 0) (fun x => if x < u then w else 0) := by
  intro a b hab x hax hxb
  have hx := (g.bounds a hab.left).1.trans_lt hax
  have hb := (g.bounds b hab.right).2
  have he := atom hu w hab hax hxb
  have hc {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) : t ≤ clip u ↔ t ≤ u := by
    simp [clip, le_max_iff, ht.not_ge, ht']
  have hr : a < clip u ↔ a < u := by
    simp [clip, lt_max_iff, (g.bounds a hab.left).1.not_gt, lt_min_iff, hab.lt.trans_le hb]
  simpa only [hc hx (hxb.trans hb), hc (hx.trans_le hxb) hb, hr] using he

theorem bar_trace (w : ℝ) (hu : clip u ∈ g.knots) (hv : clip v ∈ g.knots) :
    Pieces g (fun x => w * theta x u v) (rightBar w u v) := by
  by_cases h : u = v
  · subst v
    have he (x : ℝ) : w * theta x u u = if x ≤ u then w else 0 := by
      rcases le_or_gt x u with h|h
      · simp [theta,h]
      · simp [theta,h.not_ge,h]
    have ht : rightBar w u u = (fun x => if x < u then w else 0) := by
      funext x
      simp [rightBar]
    simp only [he,ht]
    exact atom_clip hu w
  intro a b hab x hax hxb
  have hx := (g.bounds a hab.left).1.trans_lt hax
  have ha : u = v → u = 0 ∨ w = 0 := fun huv => (h huv).elim
  dsimp only
  rw [rightBar, ite_eq_right h, ← bar_eq ha hx, ← bar_eq ha (hx.trans_le hxb)]
  exact bar_pieces w hu hv hab hax hxb

private theorem plus {T U S V : ℝ → ℝ} (h : Pieces g T U) (k : Pieces g S V) :
    Pieces g (fun x => T x + S x) (fun x => U x + V x) := by
  intro a b hab x hax hxb
  linarith only [h hab hax hxb, k hab hax hxb]

private theorem minus {T U S V : ℝ → ℝ} (h : Pieces g T U) (k : Pieces g S V) :
    Pieces g (fun x => T x - S x) (fun x => U x - V x) := by
  intro a b hab x hax hxb
  linarith only [h hab hax hxb, k hab hax hxb]

private theorem sum {ι : Type*} [Fintype ι] (T U : ι → ℝ → ℝ)
    (h : ∀ i, Pieces g (T i) (U i)) :
    Pieces g (fun x => ∑ i, T i x) (fun x => ∑ i, U i x) := by
  simpa only [one_mul] using Knots.combine Finset.univ (fun _ => 1) T U (fun i _ => h i)

def rightOwn (p : Path N) (x : ℝ) :=
  max (p.a₀ - x) 0 - max (1-x) 0 + ∑ i,
    rightBar (p.edge i).da (p.edge i).d₀ (p.edge i).d₁ x

def rightCross (p : Path N) (x : ℝ) :=
  max (p.c₀ - x) 0 + ∑ i,
    (rightBar (p.edge i).W (p.edge i).s₀ (p.edge i).s₁ x -
      rightBar (p.edge i).K (p.edge i).u₀ (p.edge i).u₁ x)

theorem path_traces (p : Path N) (hg : ∀ t ∈ pathLevels p, clip t ∈ g.knots) :
    Pieces g p.A (rightOwn p) ∧ Pieces g p.C (rightCross p) := by
  have ha := hg p.a₀ (Finset.mem_insert_self ..)
  have hc := hg p.c₀ (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
  have he (k : Fin N) (t : ℝ) (ht : t ∈ edgeLevels (p.edge k)) : clip t ∈ g.knots :=
    hg t (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, ht⟩)))
  constructor
  · exact plus (minus (ramp_clipped ha) (ramp g.one))
      (sum (fun i => (p.edge i).aTerm)
        (fun i => rightBar (p.edge i).da (p.edge i).d₀ (p.edge i).d₁) fun i =>
        bar_trace _ (he i _ (by simp [edgeLevels])) (he i _ (by simp [edgeLevels])))
  · exact plus (ramp_clipped hc) (sum (fun i => (p.edge i).cTerm)
      (fun i x => rightBar (p.edge i).W (p.edge i).s₀ (p.edge i).s₁ x -
        rightBar (p.edge i).K (p.edge i).u₀ (p.edge i).u₁ x) fun i =>
      minus (bar_trace _ (he i _ (by simp [edgeLevels])) (he i _ (by simp [edgeLevels])))
        (bar_trace _ (he i _ (by simp [edgeLevels])) (he i _ (by simp [edgeLevels]))))

/-- The interpolation formula determines the actual right limit at
every breakpoint below one. -/
theorem right_limit {T U : ℝ → ℝ} (h : Pieces g T U)
    {a : ℝ} (ha : a ∈ g.knots) (ha' : a < 1) :
    Tendsto T (𝓝[>] a) (𝓝 (U a)) := by
  obtain ⟨b,hab⟩ := g.successor ha ha'
  let f := fun x => ((b-x) * U a + (x-a) * T b)/(b-a)
  have hc : Continuous f := by unfold f; fun_prop
  have he : f a = U a := by
    simp only [f, sub_self, zero_mul, add_zero, mul_div_cancel_left₀ _ (sub_pos.mpr hab.lt).ne']
  have ht := tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi a) (hc.tendsto a)
  rw [he] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_mem_set.mpr (Ioo_mem_nhdsGT hab.lt)] with x hx
  unfold f
  rw [← h hab hx.1 hx.2.le, mul_div_cancel_left₀ _ (sub_pos.mpr hab.lt).ne']

section Pair

variable (m : Library P q Q r L) (w : Library Q r P q M)

def levels := Finset.univ.biUnion fun i => pathLevels (m.path i)

/-- The union of both receivers' clipped levels, including zero and one. -/
def grid : Grid where
  knots := insert 0 (insert 1 (((levels m) ∪ (levels w)).image clip))
  zero := Finset.mem_insert_self ..
  one := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
  bounds := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨le_rfl,zero_le_one⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨zero_le_one,le_rfl⟩
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hx
    exact clip_bounds t

def column (x : ℝ) := m.A x + w.C x

def rightColumn (x : ℝ) :=
  (∑ i, m.weight i * rightOwn (m.path i) x) +
  (∑ i, w.weight i * rightCross (w.path i) x)

theorem column_traces : Pieces (grid m w) (column m w) (rightColumn m w) := by
  have he (t : ℝ) (ht : t ∈ levels m ∪ levels w) : clip t ∈ (grid m w).knots :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ht))
  exact plus (Knots.combine Finset.univ m.weight (fun i => (m.path i).A)
    (fun i => rightOwn (m.path i)) (fun i _ =>
      (path_traces (m.path i) fun t ht => he t (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ht⟩))).1))
    (Knots.combine Finset.univ w.weight (fun i => (w.path i).C)
    (fun i => rightCross (w.path i)) (fun i _ =>
      (path_traces (w.path i) fun t ht => he t (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ht⟩))).2))

theorem column_right_limit {a : ℝ} (ha : a ∈ (grid m w).knots) (ha' : a < 1) :
    Tendsto (column m w) (𝓝[>] a) (𝓝 (rightColumn m w a)) :=
  right_limit (column_traces m w) ha ha'

theorem shared_grid : (grid m w).knots = (grid w m).knots := by
  simp only [grid, Finset.union_comm]

/-- Finite constraints at the positive knots and the right traces
below one. Both columns use the same two vectors of weights. -/
def Feasible :=
  Tests (grid m w) (column m w) (rightColumn m w) ∧
  Tests (grid w m) (column w m) (rightColumn w m)

theorem column_iff : Tests (grid m w) (column m w) (rightColumn m w) ↔
    ∀ x ∈ Ioc (0:ℝ) 1, 0 ≤ m.A x + w.C x :=
  ⟨fun ht _ hx => (column_traces m w).nonneg ht hx,
    fun h => (column_traces m w).tests_iff.mpr (fun x hx => h x ⟨hx.1,hx.2.le⟩)⟩

theorem feasible_iff : Feasible m w ↔ Test m w :=
  and_congr (column_iff m w) (column_iff w m)

/-- Operational TIN optimality from the finite linear tests. -/
theorem optimal (a b : Bool) (hP : 0 < P) (hq : 0 < q) (hQ : 0 < Q) (hr : 0 < r)
    (h : Feasible m w) :
    Operational.sumCapacity a b q r P Q = TimeDivision.tinRate q r P Q :=
  GeneralMixture.optimal a b hP hq hQ hr ((feasible_iff m w).mp h)

end Pair

section Symmetry

variable (m : Library P q P q L) (w : Library P q P q M)

/-- Concatenation keeps every path and assigns half its original weight.
Duplicate paths need not be identified. -/
def average : Library P q P q (L+M) where
  length := Fin.append m.length w.length
  vertex := Fin.append m.vertex w.vertex
  weight := fun i => Fin.append m.weight w.weight i / 2
  nonneg := by
    intro i
    apply div_nonneg _ (by norm_num)
    exact Fin.addCases (motive := fun j => 0 ≤ Fin.append m.weight w.weight j)
      (fun j => by simpa only [Fin.append_left] using m.nonneg j)
      (fun j => by simpa only [Fin.append_right] using w.nonneg j) i
  normalized := by
    rw [← Finset.sum_div, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, m.normalized, w.normalized]
    norm_num
  nodes := by
    intro i
    cases i using Fin.addCases with
    | left j => simpa only [Fin.append_left] using m.nodes j
    | right j => simpa only [Fin.append_right] using w.nodes j
  strict := by
    intro i
    cases i using Fin.addCases with
    | left j => simpa only [Fin.append_left] using m.strict j
    | right j => simpa only [Fin.append_right] using w.strict j
  diagonal := by
    intro i
    cases i using Fin.addCases with
    | left j => simpa only [Fin.append_left] using m.diagonal j
    | right j => simpa only [Fin.append_right] using w.diagonal j
  positive := by
    intro i
    cases i using Fin.addCases with
    | left j => simpa only [Fin.append_left] using m.positive j
    | right j => simpa only [Fin.append_right] using w.positive j
  terminal := by
    intro i
    cases i using Fin.addCases with
    | left j => simpa only [Fin.append_left] using m.terminal j
    | right j => simpa only [Fin.append_right] using w.terminal j
  ratio := by
    intro i
    cases i using Fin.addCases with
    | left j => simpa only [Fin.append_left] using m.ratio j
    | right j => simpa only [Fin.append_right] using w.ratio j
  rank_one := by
    intro i
    cases i using Fin.addCases with
    | left j => simpa only [Fin.append_left] using m.rank_one j
    | right j => simpa only [Fin.append_right] using w.rank_one j

private def firstTail (z : ℕ → PathIntegral.Vertex) (n : ℕ) (x : ℝ) : ℝ :=
  (GeneralPath.encode z n).A x

private def secondTail (z : ℕ → PathIntegral.Vertex) (n : ℕ) (x : ℝ) : ℝ :=
  (GeneralPath.encode z n).C x

theorem average_column (x : ℝ) :
    column (average m w) (average m w) x = (column m w x + column w m x)/2 := by
  unfold column Library.A Library.C
  simp only [Fin.sum_univ_add, Library.path, average, Fin.append_left, Fin.append_right,
    div_mul_eq_mul_div, ← Finset.sum_div, ← firstTail.eq_def, ← secondTail.eq_def]
  ring

theorem symmetric (h : Feasible m w) : Feasible (average m w) (average m w) := by
  have ht := (feasible_iff m w).mp h
  have hp (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) : 0 ≤ column (average m w) (average m w) x := by
    rw [average_column]
    exact div_nonneg (add_nonneg (ht.1 x hx) (ht.2 x hx)) (by norm_num)
  exact (feasible_iff _ _).mpr ⟨hp,hp⟩

/-- In a symmetric channel there is no loss in using a common library
and a single vector of weights at both receivers. -/
theorem symmetric_iff (P q : ℝ) :
    (∃ (L M : ℕ) (m : Library P q P q L) (w : Library P q P q M), Feasible m w) ↔
    ∃ (K : ℕ) (u : Library P q P q K), Tests (grid u u) (column u u) (rightColumn u u) := by
  constructor
  · rintro ⟨L,M,m,w,h⟩
    exact ⟨L+M, average m w, (symmetric m w h).1⟩
  · rintro ⟨K,u,h⟩
    exact ⟨K,K,u,u,h,h⟩

theorem symmetric_optimal (a b : Bool) (hP : 0 < P) (hq : 0 < q)
    (h : Tests (grid m m) (column m m) (rightColumn m m)) :
    Operational.sumCapacity a b q q P P = TimeDivision.tinRate q q P P :=
  optimal m m a b hP hq hP hq ⟨h,h⟩

end Symmetry

end
end TIN.PathLP
