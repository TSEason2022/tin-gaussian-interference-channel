import TIN.Mixture
import TIN.Corner

/-!
# Recovering the interpolation hypothesis from path geometry

The clipped path levels generate the partition explicitly. On the positive
axis each nonconstant bar is a difference of ramps. Constant bars either
have zero weight or lie at the origin. We remove them for interpolation,
including at the zero endpoint, and prove agreement on positive thresholds.
This module does not assume the values of any knot sums.
-/

namespace TIN.Interpolation

open TIN.Scaling TIN.Knots Finset

noncomputable section

variable {L N : ℕ} {g : Grid} {u v x w : ℝ}

/-- The three checks required of the bars of one edge. -/
def NoAtoms (e : Edge) : Prop :=
  (e.d₀ = e.d₁ → e.d₀ = 0) ∧ (e.s₀ = e.s₁ → e.s₀ = 0) ∧
    (e.u₀ = e.u₁ → e.u₀ = 0 ∨ e.K = 0)

/-- A bar with signed mass w, extended to its right limit at the origin.
The expression is zero for equal endpoints, as stated separately below. -/
def bar (w u v x : ℝ) : ℝ :=
  w / (max u v - min u v) * (max (max u v - x) 0 - max (min u v - x) 0)

theorem bar_constant (w u x : ℝ) : bar w u u x = 0 := by
  simp [bar]

/-- Values agree with the inclusive convention of (60) away from zero. -/
theorem bar_eq (h : u = v → u = 0 ∨ w = 0) (hx : 0 < x) :
    bar w u v x = w * theta x u v := by
  by_cases he : u = v
  · subst v
    rw [bar_constant]
    rcases h rfl with hz | hz
    · simp [theta, hz, hx.not_ge, hx]
    · simp [hz]
  have hlt : min u v < max u v := by
    rcases lt_or_gt_of_ne he with h | h
    · rw [min_eq_left h.le, max_eq_right h.le]
      exact h
    · rw [min_eq_right h.le, max_eq_left h.le]
      exact h
  have hd := (sub_pos.mpr hlt).ne'
  unfold bar theta
  split
  next hle =>
    rw [max_eq_left (sub_nonneg.mpr (hle.trans hlt.le)),
      max_eq_left (sub_nonneg.mpr hle), sub_sub_sub_cancel_right,
      div_mul_cancel₀ _ hd, mul_one]
  next hn =>
    split
    next hgt =>
      simp [max_eq_right (sub_nonpos.mpr hgt.le),
        max_eq_right (sub_nonpos.mpr (hlt.trans hgt).le)]
    next hle =>
      rw [max_eq_left (sub_nonneg.mpr (le_of_not_gt hle)),
        max_eq_right (sub_nonpos.mpr (lt_of_not_ge hn).le), sub_zero,
        div_mul_eq_mul_div, mul_div_assoc]

/-- Both zero and one are included even if every level is interior. -/
def clip (t : ℝ) : ℝ := max 0 (min t 1)

theorem clip_bounds (t : ℝ) : clip t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

/-- Endpoints outside the interval give an affine function on the whole grid. -/
theorem ramp_clipped (hu : clip u ∈ g.knots) :
    Pieces g (fun x => max (u - x) 0) (fun x => max (u - x) 0) := by
  rcases le_or_gt 0 u with hu₀ | hu₀
  · rcases le_or_gt u 1 with hu₁ | hu₁
    · rw [clip, min_eq_left hu₁, max_eq_right hu₀] at hu
      exact ramp hu
    intro a b hab x hax hxb
    have hbu := (g.bounds b hab.right).2.trans hu₁.le
    dsimp only
    rw [max_eq_left (sub_nonneg.mpr (hxb.trans hbu)),
      max_eq_left (sub_nonneg.mpr (hab.lt.le.trans hbu)), max_eq_left (sub_nonneg.mpr hbu)]
    ring
  · intro a b hab x hax hxb
    have hua := hu₀.le.trans (g.bounds a hab.left).1
    simp [max_eq_right (sub_nonpos.mpr (hua.trans hax.le)),
      max_eq_right (sub_nonpos.mpr hua), max_eq_right (sub_nonpos.mpr (hua.trans hab.lt.le))]

theorem bar_pieces (w : ℝ) (hu : clip u ∈ g.knots) (hv : clip v ∈ g.knots) :
    Pieces g (bar w u v) (bar w u v) := by
  have hlo : clip (min u v) ∈ g.knots := by
    rcases le_total u v with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  have hhi : clip (max u v) ∈ g.knots := by
    rcases le_total u v with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  intro a b hab x hax hxb
  unfold bar
  let d := w / (max u v - min u v)
  linarith only [congrArg (fun z => d * z) (ramp_clipped hlo hab hax hxb),
    congrArg (fun z => d * z) (ramp_clipped hhi hab hax hxb)]

/-- The finite endpoint lists before clipping. -/
def edgeLevels (e : Edge) : Finset ℝ :=
  {e.d₀, e.d₁, e.s₀, e.s₁, e.u₀, e.u₁}

def pathLevels (p : Path N) : Finset ℝ :=
  insert p.a₀ (insert p.c₀ (univ.biUnion fun k => edgeLevels (p.edge k)))

def levels (m : Mixture L N) : Finset ℝ :=
  univ.biUnion fun i => pathLevels (m.path i)

/-- Grid obtained directly from the path data. -/
def makeGrid (m : Mixture L N) : Grid where
  knots := insert 0 (insert 1 ((levels m).image clip))
  zero := mem_insert_self ..
  one := mem_insert_of_mem (mem_insert_self ..)
  bounds := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact ⟨le_rfl, zero_le_one⟩
    rcases mem_insert.mp hx with rfl | hx
    · exact ⟨zero_le_one, le_rfl⟩
    obtain ⟨t, _, rfl⟩ := mem_image.mp hx
    exact clip_bounds t

/-- A possibly finer grid is also admissible. -/
def Covers (g : Grid) (m : Mixture L N) : Prop :=
  ∀ t ∈ levels m, clip t ∈ g.knots

theorem makeGrid_covers (m : Mixture L N) : Covers (makeGrid m) m := by
  intro t ht
  exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ ht))

/-- Extend the two tails by the right limits of the individual bars. -/
def pathOwn (p : Path N) (x : ℝ) : ℝ :=
  max (p.a₀ - x) 0 - max (1 - x) 0 + ∑ k,
    bar (p.edge k).da (p.edge k).d₀ (p.edge k).d₁ x

def pathCross (p : Path N) (x : ℝ) : ℝ :=
  max (p.c₀ - x) 0 + ∑ k,
    (bar (p.edge k).W (p.edge k).s₀ (p.edge k).s₁ x -
      bar (p.edge k).K (p.edge k).u₀ (p.edge k).u₁ x)

def own (m : Mixture L N) (x : ℝ) : ℝ :=
  ∑ i, m.weight i * pathOwn (m.path i) x

def cross (m : Mixture L N) (x : ℝ) : ℝ :=
  ∑ i, m.weight i * pathCross (m.path i) x

theorem path_agrees (p : Path N) (h : ∀ k, NoAtoms (p.edge k)) (hx : 0 < x) :
    pathOwn p x = p.A x ∧ pathCross p x = p.C x := by
  unfold pathOwn pathCross Path.A Path.C
  constructor
  · refine congrArg₂ (· + ·) rfl ?_
    apply Finset.sum_congr rfl
    intro k _
    exact bar_eq (fun he => Or.inl ((h k).1 he)) hx
  · refine congrArg₂ (· + ·) rfl ?_
    apply Finset.sum_congr rfl
    intro k _
    exact congrArg₂ (· - ·) (bar_eq (fun he => Or.inl ((h k).2.1 he)) hx)
      (bar_eq (h k).2.2 hx)

variable {m : Mixture L N}

theorem agrees (h : ∀ i k, NoAtoms ((m.path i).edge k)) (hx : 0 < x) :
    own m x = m.A x ∧ cross m x = m.C x := by
  constructor
  · exact Finset.sum_congr rfl fun i _ =>
      congrArg (m.weight i * ·) (path_agrees _ (h i) hx).1
  · exact Finset.sum_congr rfl fun i _ =>
      congrArg (m.weight i * ·) (path_agrees _ (h i) hx).2

private theorem sum_pieces {I : Type*} [Fintype I] (F : I → ℝ → ℝ)
    (hp : ∀ i, Pieces g (F i) (F i)) :
    Pieces g (fun x => ∑ i, F i x) (fun x => ∑ i, F i x) := by
  simpa only [one_mul] using Knots.combine univ (fun _ => 1) F F (fun i _ => hp i)

private theorem add_pieces {F G : ℝ → ℝ} (hf : Pieces g F F) (hg : Pieces g G G) :
    Pieces g (fun x => F x + G x) (fun x => F x + G x) := by
  intro a b hab t hat htb
  linarith only [hf hab hat htb, hg hab hat htb]

private theorem sub_pieces {F G : ℝ → ℝ} (hf : Pieces g F F) (hg : Pieces g G G) :
    Pieces g (fun x => F x - G x) (fun x => F x - G x) := by
  intro a b hab t hat htb
  linarith only [hf hab hat htb, hg hab hat htb]

theorem path_pieces (p : Path N) (hg : ∀ t ∈ pathLevels p, clip t ∈ g.knots) :
    Pieces g (pathOwn p) (pathOwn p) ∧ Pieces g (pathCross p) (pathCross p) := by
  have ha := hg p.a₀ (mem_insert_self ..)
  have hc := hg p.c₀ (mem_insert_of_mem (mem_insert_self ..))
  have he (k : Fin N) (t : ℝ) (ht : t ∈ edgeLevels (p.edge k)) : clip t ∈ g.knots :=
    hg t (mem_insert_of_mem (mem_insert_of_mem (mem_biUnion.mpr ⟨k, mem_univ _, ht⟩)))
  constructor
  · exact add_pieces (sub_pieces (ramp_clipped ha) (ramp g.one))
      (sum_pieces (fun k => bar (p.edge k).da (p.edge k).d₀ (p.edge k).d₁) fun k =>
        bar_pieces _ (he k _ (by simp [edgeLevels])) (he k _ (by simp [edgeLevels])))
  · exact add_pieces (ramp_clipped hc)
      (sum_pieces (fun k t => bar (p.edge k).W (p.edge k).s₀ (p.edge k).s₁ t -
        bar (p.edge k).K (p.edge k).u₀ (p.edge k).u₁ t) fun k =>
        sub_pieces
          (bar_pieces _ (he k _ (by simp [edgeLevels])) (he k _ (by simp [edgeLevels])))
          (bar_pieces _ (he k _ (by simp [edgeLevels])) (he k _ (by simp [edgeLevels]))))

theorem pieces (hg : Covers g m) :
    Pieces g (own m) (own m) ∧ Pieces g (cross m) (cross m) := by
  have hp (i : Fin L) := path_pieces (m.path i)
    (fun t ht => hg t (mem_biUnion.mpr ⟨i, mem_univ _, ht⟩))
  exact ⟨Knots.combine univ m.weight (fun i => pathOwn (m.path i))
    (fun i => pathOwn (m.path i)) (fun i _ => (hp i).1),
    Knots.combine univ m.weight (fun i => pathCross (m.path i))
      (fun i => pathCross (m.path i)) (fun i _ => (hp i).2)⟩

theorem interpolation {m : Mixture 15 66} (hg : Covers g m)
    (h : ∀ i k, NoAtoms ((m.path i).edge k)) :
    Corner.Interpolation g (own m) (cross m) m :=
  ⟨(pieces (m := m) hg).1, (pieces (m := m) hg).2, fun _ hx _ => agrees (m := m) h hx⟩

set_option maxRecDepth 8192 in
theorem canonical {m : Mixture 15 66} (h : ∀ i k, NoAtoms ((m.path i).edge k)) :
    Corner.Interpolation (makeGrid m) (own m) (cross m) m :=
  interpolation (m := m) (g := makeGrid m) (makeGrid_covers m) h

open Filter Topology

/-- On the first grid cell a continuous affine extension determines the
actual right limit, even when the original tail has an atom at zero. -/
theorem right_limit {F T : ℝ → ℝ} (hp : Pieces g F F)
    (he : ∀ t, 0 < t → F t = T t) :
    Tendsto T (𝓝[>] (0 : ℝ)) (𝓝 (F 0)) := by
  obtain ⟨b, hab⟩ := g.successor g.zero zero_lt_one
  have hb : 0 < b := hab.lt
  let f := fun x => ((b - x) * F 0 + x * F b) * b⁻¹
  have hc : Continuous f :=
    (((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)).mul continuous_const
  have h0 : f 0 = F 0 := by
    dsimp [f]
    rw [sub_zero, zero_mul, add_zero, mul_comm b, mul_assoc,
      mul_inv_cancel₀ hb.ne', mul_one]
  have hlim : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (F 0)) :=
    h0 ▸ tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb)] with t ht ht'
  have hx : 0 < t := ht
  have hx' : t < b := ht'
  have hf := hp hab hx hx'.le
  rw [sub_zero, sub_zero] at hf
  unfold f
  rw [← hf, mul_comm b, mul_assoc, mul_inv_cancel₀ hb.ne', mul_one, he t hx]

/-- Both limits at zero used by the suffix test. -/
theorem right_limits (h : ∀ i k, NoAtoms ((m.path i).edge k)) :
    Tendsto m.A (𝓝[>] (0 : ℝ)) (𝓝 (own m 0)) ∧
    Tendsto m.C (𝓝[>] (0 : ℝ)) (𝓝 (cross m 0)) := by
  have hp := pieces (m := m) (g := makeGrid m) (makeGrid_covers m)
  exact ⟨right_limit hp.1 (fun _ hx => (agrees h hx).1),
    right_limit hp.2 (fun _ hx => (agrees h hx).2)⟩

theorem mem_grid : x ∈ (makeGrid m).knots ↔
    x = 0 ∨ x = 1 ∨ ∃ t ∈ levels m, clip t = x := by
  simp only [makeGrid, mem_insert, mem_image]

open TIN.Mixture TIN.KnotData TIN.RealKnots

/- The two exact decoded path libraries satisfy all the interpolation
conditions without hypotheses on the precomputed knot values. -/
set_option maxRecDepth 8192 in
theorem interpolation5813 :
    Corner.Interpolation (makeGrid m5813) (own m5813) (cross m5813) m5813 :=
  canonical (m := m5813) noAtoms5813

set_option maxRecDepth 8192 in
theorem interpolation3821 :
    Corner.Interpolation (makeGrid m3821) (own m3821) (cross m3821) m3821 :=
  canonical (m := m3821) noAtoms3821

/-- These two propositions concern only the remaining correspondence
between the aggregated integer tables and the actual tails at their knots. -/
def Samples5813 : Prop :=
  Samples (makeGrid m5813) (own m5813) (cross m5813)
    grid Corner.unit5813 rows5813 zeroA5813 zeroCp5813 zeroCm5813

def Samples3821 : Prop :=
  Samples (makeGrid m3821) (own m3821) (cross m3821)
    grid Corner.unit3821 rows3821 zeroA3821 zeroCp3821 zeroCm3821

/- The strict real margins follow from the finite sample bounds alone. -/
set_option maxRecDepth 8192 in
theorem margin5813 (hs : Samples5813) :
    0.000038 < sInf (cornerValues m5813.A m5813.C) :=
  Corner.margin_one (m := m5813) (g := makeGrid m5813)
    (A := own m5813) (C := cross m5813) hs interpolation5813

set_option maxRecDepth 8192 in
theorem margin3821 (hs : Samples3821) :
    0.000026 < sInf (cornerValues m3821.A m3821.C) :=
  Corner.margin_ten (m := m3821) (g := makeGrid m3821)
    (A := own m3821) (C := cross m3821) hs interpolation3821

variable {P₁ P₂ q₁ q₂ : ℝ}

/-- The same finite input suffices throughout the first box. -/
theorem transfer5813 (hs : Samples5813) (hb : Box 1 0.5813 P₁ P₂ q₁ q₂) :
    Transfer m5813 0.000038 1 0.5813 P₁ P₂ q₁ q₂ :=
  box_one (m := m5813) bounded5813 (margin5813 hs) hb

/-- The same finite input suffices throughout the second box. -/
theorem transfer3821 (hs : Samples3821) (hb : Box 10 0.3821 P₁ P₂ q₁ q₂) :
    Transfer m3821 0.000026 10 0.3821 P₁ P₂ q₁ q₂ :=
  box_ten (m := m3821) bounded3821 (margin3821 hs) hb

end

end TIN.Interpolation
