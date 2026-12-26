import TIN.Mixture
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Matrix path comparison by integration

The analytic inputs are a chain rule on the open matrix domain, monotonicity
of its gradient in Loewner order, the gradient on diagonal matrices,
continuity along regularization at boundary vertices, and continuity of the
two scalar derivative profiles on their physical domains. These inputs are
explicit hypotheses. The proof below derives the gradient bounds, integrates
them by the fundamental theorem of calculus, passes to the boundary, and
sums the resulting edge inequalities. No continuity of the matrix gradient
at singular vertices is required.
-/

namespace TIN.PathIntegral
open TIN.Edges Filter Set Topology MeasureTheory

noncomputable section

structure Vertex where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  s : ℝ
  U : ℝ

/-- A vertex satisfying (57), with L = 1/πᵢ. -/
structure Admissible (L : ℝ) (v : Vertex) : Prop where
  bounds : Bounds v.a v.b v.c v.d v.s L v.U
  first : v.a < L
  d : 0 ≤ v.d
  s : 0 ≤ v.s
  upper : v.U ≤ 1

def edge (v w : Vertex) (t : ℝ) : Vertex :=
  ⟨mix t v.a w.a, mix t v.b w.b, mix t v.c w.c,
    mix t v.d w.d, mix t v.s w.s, mix t v.U w.U⟩

structure Gradient where
  a : ℝ
  b : ℝ
  c : ℝ

def interior (L R a b c : ℝ) : Prop := PD a b c ∧ PD (L - a) (-b) (R - c)

def regular (G : ℝ → ℝ → ℝ → ℝ) (ε : ℝ) (v : Vertex) : ℝ :=
  G (mix ε v.a 1) ((1-ε) * v.b) (mix ε v.c 1)

/-- Primitive assumptions for a joint deficit G and its symmetric gradient D.
The scalar profiles φ and ψ represent fᵢ' and fⱼ', respectively. -/
structure Calculus (L R : ℝ) (G : ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ → Gradient)
    (φ ψ : ℝ → ℝ) : Prop where
  left : 1 < L
  right : 1 < R
  cont₁ : ContinuousOn φ (Ico 0 L)
  cont₂ : ContinuousOn ψ (Ico 0 R)
  chain : ∀ {a b c : ℝ → ℝ} {u da db dc : ℝ}, interior L R (a u) (b u) (c u) →
    HasDerivAt a da u → HasDerivAt b db u → HasDerivAt c dc u →
    let g := D (a u) (b u) (c u)
    HasDerivAt (fun t => G (a t) (b t) (c t)) (da * g.a + 2 * db * g.b + dc * g.c) u
  mono : ∀ {a b c a' b' c' : ℝ}, interior L R a b c → interior L R a' b' c' →
    PSD (a' - a) (b' - b) (c' - c) →
    let g := D a b c
    let g' := D a' b' c'
    PSD (g'.a - g.a) (g'.b - g.b) (g'.c - g.c)
  diagonal : ∀ {x y : ℝ}, x ∈ Ioo 0 L → y ∈ Ioo 0 R → D x 0 y = ⟨φ x, 0, ψ y⟩
  boundary : ∀ v : Vertex, PSD v.a v.b v.c → PD (L-v.a) (-v.b) (R-v.c) →
    Tendsto (fun ε => regular G ε v) (𝓝[>] 0) (𝓝 (G v.a v.b v.c))

variable {L R : ℝ} {G : ℝ → ℝ → ℝ → ℝ} {D : ℝ → ℝ → ℝ → Gradient}
  {φ ψ : ℝ → ℝ} {v w : Vertex} {ε u : ℝ}

private theorem mix_mem {x y : ℝ} (hx : x ∈ Ico 0 L) (hy : y ∈ Ico 0 L)
    (hu : u ∈ Icc (0 : ℝ) 1) : mix u x y ∈ Ico 0 L :=
  (convex_Ico (𝕜 := ℝ) 0 L) hx hy (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)

theorem Admissible.levels (h : Admissible L v) (hr : 1 < R) :
    v.d ∈ Ico 0 L ∧ v.s ∈ Ico 0 R ∧ v.U ∈ Ico 0 R := by
  obtain ⟨hd, hs, _⟩ := psd_iff_minors.mp h.bounds.lower
  have hc := (psd_iff_minors.mp h.bounds.upper).2.1
  have hsu := (sub_nonneg.mp hs).trans (sub_nonneg.mp hc)
  exact ⟨⟨h.d, (sub_nonneg.mp hd).trans_lt h.first⟩,
    ⟨h.s, hsu.trans_lt (h.upper.trans_lt hr)⟩, ⟨h.s.trans hsu, h.upper.trans_lt hr⟩⟩

theorem Admissible.psd (h : Admissible L v) : PSD v.a v.b v.c := by
  intro x y
  linarith only [h.bounds.lower x y, mul_nonneg h.d (sq_nonneg x), mul_nonneg h.s (sq_nonneg y)]

theorem Admissible.interpolate (hv : Admissible L v) (hw : Admissible L w)
    (hu : u ∈ Icc (0 : ℝ) 1) : Admissible L (edge v w u) := by
  have h0 := sub_nonneg.mpr hu.2
  have ha : mix u v.a w.a < L := by
    have hv' := (psd_iff_minors.mp hv.psd).1
    have hw' := (psd_iff_minors.mp hw.psd).1
    exact (mix_mem ⟨hv', hv.first⟩ ⟨hw', hw.first⟩ hu).2
  refine ⟨?_, ha, add_nonneg (mul_nonneg h0 hv.d) (mul_nonneg hu.1 hw.d),
    add_nonneg (mul_nonneg h0 hv.s) (mul_nonneg hu.1 hw.s), ?_⟩
  · have h := hv.bounds.interpolate hw.bounds hu.1 hu.2
    rwa [show mix u L L = L by unfold mix; ring] at h
  · change mix u v.U w.U ≤ 1
    unfold mix
    linarith only [mul_le_mul_of_nonneg_left hv.upper h0, mul_le_mul_of_nonneg_left hw.upper hu.1]

private theorem diagonal_pd {a c : ℝ} (ha : 0 < a) (hc : 0 < c) : PD a 0 c := by
  intro x y h
  rcases h with hx | hy
  · simpa using add_pos_of_pos_of_nonneg (mul_pos ha (sq_pos_of_ne_zero hx))
      (mul_nonneg hc.le (sq_nonneg y))
  · simpa using add_pos_of_nonneg_of_pos (mul_nonneg ha.le (sq_nonneg x))
      (mul_pos hc (sq_pos_of_ne_zero hy))

private theorem diagonal_interior {a c : ℝ} (ha : a ∈ Ioo 0 L) (hc : c ∈ Ioo 0 R) :
    interior L R a 0 c :=
  ⟨diagonal_pd ha.1 hc.1, by rw [neg_zero]; exact diagonal_pd (sub_pos.mpr ha.2) (sub_pos.mpr hc.2)⟩

/-- Loewner comparison against the lower and upper diagonals. -/
private theorem compare_gradient (h : Calculus L R G D φ ψ)
    {a b c d s T U : ℝ} (hb : Bounds a b c d s T U) (hd : 0 < d) (hs : 0 < s)
    (hT : T < L) (hU : U < R) :
    interior L R a b c ∧
    PSD ((D a b c).a - φ d) (D a b c).b ((D a b c).c - ψ s) ∧ (D a b c).c ≤ ψ U := by
  obtain ⟨hda, hsc, _⟩ := psd_iff_minors.mp hb.lower
  obtain ⟨hat, hcu, _⟩ := psd_iff_minors.mp hb.upper
  have hdt := (sub_nonneg.mp hda).trans (sub_nonneg.mp hat)
  have hsu := (sub_nonneg.mp hsc).trans (sub_nonneg.mp hcu)
  have hi : interior L R a b c := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      linarith only [hb.lower x y, diagonal_pd hd hs x y hxy]
    · intro x y hxy
      linarith only [hb.upper x y, diagonal_pd (sub_pos.mpr hT) (sub_pos.mpr hU) x y hxy]
  have hd' : d ∈ Ioo 0 L := ⟨hd, hdt.trans_lt hT⟩
  have hs' : s ∈ Ioo 0 R := ⟨hs, hsu.trans_lt hU⟩
  have hT' : T ∈ Ioo 0 L := ⟨hd.trans_le hdt, hT⟩
  have hU' : U ∈ Ioo 0 R := ⟨hs.trans_le hsu, hU⟩
  have lo := h.mono (diagonal_interior hd' hs') hi (by simpa using hb.lower)
  have up := h.mono hi (diagonal_interior hT' hU') (by simpa using hb.upper)
  simp only [h.diagonal hd' hs', sub_zero] at lo
  simp only [h.diagonal hT' hU'] at up
  exact ⟨hi, lo, sub_nonneg.mp (psd_iff_minors.mp up).2.1⟩

private theorem mix_deriv (x y u : ℝ) : HasDerivAt (fun t => mix t x y) (y-x) u := by
  have h := (((hasDerivAt_id' u).const_sub 1).mul_const x).add ((hasDerivAt_id' u).mul_const y)
  convert h using 1
  · rfl
  · ring

private theorem reg_deriv (x y ε u : ℝ) :
    HasDerivAt (fun t => mix ε (mix t x y) 1) ((1-ε) * (y-x)) u :=
  ((mix_deriv x y u).const_mul (1-ε)).add_const (ε * 1)

/-- The three coefficients of an edge applied to any three scalar values. -/
def combine (v w : Vertex) (p q r : ℝ) : ℝ :=
  let A := w.a - v.a
  let B := w.b - v.b
  let C := w.c - v.c
  A * p + W A B C * q - K A B C * r

def sample (φ : ℝ → ℝ) (x y ε u : ℝ) : ℝ := φ (mix ε (mix u x y) 1)

def integrand (φ ψ : ℝ → ℝ) (v w : Vertex) (ε u : ℝ) : ℝ :=
  (1-ε) * combine v w (sample φ v.d w.d ε u)
    (sample ψ v.s w.s ε u) (sample ψ v.U w.U ε u)

def slope (D : ℝ → ℝ → ℝ → Gradient) (v w : Vertex) (ε u : ℝ) : ℝ :=
  let z := edge v w u
  let g := D (mix ε z.a 1) ((1-ε)*z.b) (mix ε z.c 1)
  (1-ε) * ((w.a-v.a)*g.a + 2*(w.b-v.b)*g.b + (w.c-v.c)*g.c)

/-- The regularized chain rule and lower bound hold at every edge parameter,
including the endpoints of the interval of integration. -/
theorem derivative_bound (h : Calculus L R G D φ ψ)
    (hv : Admissible L v) (hw : Admissible L w) (ha : v.a < w.a)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun t => regular G ε (edge v w t)) (slope D v w ε u) u ∧
      integrand φ ψ v w ε u ≤ slope D v w ε u := by
  have hz := hv.interpolate hw hu
  obtain ⟨hd, hs, hb, ht, hr⟩ :=
    hz.bounds.regularize hz.d hz.s h.left h.right hz.upper hε.1 hε.2
  obtain ⟨hi, hlo, hup⟩ := compare_gradient h hb hd hs ht hr
  constructor
  · have hh := h.chain (a := fun t => mix ε (mix t v.a w.a) 1)
      (b := fun t => (1-ε) * mix t v.b w.b) (c := fun t => mix ε (mix t v.c w.c) 1)
      (u := u) hi (reg_deriv _ _ _ _) ((mix_deriv _ _ _).const_mul _) (reg_deriv _ _ _ _)
    convert hh using 1
    · rfl
    · unfold slope edge
      ring
  · exact mul_le_mul_of_nonneg_left
      (edge_trace_lower (b := w.b-v.b) (c := w.c-v.c) (sub_pos.mpr ha) hlo hup)
      (sub_nonneg.mpr hε.2.le)

private theorem sample_mem {x y : ℝ} (hL : 1 < L) (hx : x ∈ Ico 0 L) (hy : y ∈ Ico 0 L)
    (hε : ε ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    mix ε (mix u x y) 1 ∈ Ico 0 L :=
  mix_mem (mix_mem hx hy hu) ⟨zero_le_one, hL⟩ hε

private theorem sample_cont {x y : ℝ} (hL : 1 < L) (hf : ContinuousOn φ (Ico 0 L))
    (hx : x ∈ Ico 0 L) (hy : y ∈ Ico 0 L) (hε : ε ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (sample φ x y ε) (Icc (0 : ℝ) 1) := by
  apply hf.comp (f := fun u => mix ε (mix u x y) 1)
  · unfold mix
    fun_prop
  · exact fun _ hu => sample_mem hL hx hy hε hu

def average (φ : ℝ → ℝ) (x y : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, φ (mix t x y)

/-- Restricting both variables to the unit interval permits a direct compact
parameter argument even when the profile is undefined at its upper pole. -/
private theorem sample_limit {x y : ℝ} (hL : 1 < L) (hf : ContinuousOn φ (Ico 0 L))
    (hx : x ∈ Ico 0 L) (hy : y ∈ Ico 0 L) :
    Tendsto (fun ε => ∫ u in (0 : ℝ)..1, sample φ x y ε u) (𝓝[>] 0) (𝓝 (average φ x y)) := by
  let clip := fun t : ℝ => max 0 (min t 1)
  have hc (t : ℝ) : clip t ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have he {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : clip t = t :=
    (congrArg (max 0) (min_eq_left ht.2)).trans (max_eq_right ht.1)
  let F := fun ε u : ℝ => sample φ x y (clip ε) (clip u)
  have hcont : Continuous F.uncurry := by
    apply hf.comp_continuous (f := fun p : ℝ × ℝ => mix (clip p.1) (mix (clip p.2) x y) 1)
    · unfold clip mix
      fun_prop
    · exact fun p => sample_mem hL hx hy (hc p.1) (hc p.2)
  have ht := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hcont 0 1
  have hval (ε : ℝ) (hε : ε ∈ Icc (0 : ℝ) 1) :
      (∫ t in (0 : ℝ)..1, F ε t) = ∫ t in (0 : ℝ)..1, sample φ x y ε t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro t ht'
    simp only [F, he hε, he ht']
  have hzero : (∫ t in (0 : ℝ)..1, F 0 t) = average φ x y := by
    rw [hval 0 ⟨le_rfl, zero_le_one⟩]
    simp [sample, average, mix]
  rw [← hzero]
  refine (tendsto_nhdsWithin_of_tendsto_nhds (ht.tendsto 0)).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht'
  exact hval t ⟨ht'.1.le, ht'.2.le⟩

def cost (φ ψ : ℝ → ℝ) (v w : Vertex) : ℝ :=
  combine v w (average φ v.d w.d) (average ψ v.s w.s) (average ψ v.U w.U)

def costAt (φ ψ : ℝ → ℝ) (v w : Vertex) (ε : ℝ) : ℝ :=
  (1-ε) * combine v w (∫ u in (0 : ℝ)..1, sample φ v.d w.d ε u)
    (∫ u in (0 : ℝ)..1, sample ψ v.s w.s ε u)
    (∫ u in (0 : ℝ)..1, sample ψ v.U w.U ε u)

private theorem integrate {f g j : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hg : ContinuousOn g (Icc (0 : ℝ) 1))
    (hj : ContinuousOn j (Icc (0 : ℝ) 1)) (v w : Vertex) (ε : ℝ) :
    (∫ t in (0 : ℝ)..1, (1-ε) * combine v w (f t) (g t) (j t)) =
    (1-ε) * combine v w (∫ t in (0 : ℝ)..1, f t) (∫ t in (0 : ℝ)..1, g t)
      (∫ t in (0 : ℝ)..1, j t) := by
  rw [← uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hf hg hj
  have h₁ := (hf.intervalIntegrable (μ := volume)).const_mul (w.a - v.a)
  have h₂ := (hg.intervalIntegrable (μ := volume)).const_mul (W (w.a-v.a) (w.b-v.b) (w.c-v.c))
  have h₃ := (hj.intervalIntegrable (μ := volume)).const_mul (K (w.a-v.a) (w.b-v.b) (w.c-v.c))
  dsimp only [combine]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (h₁.add h₂) h₃,
    intervalIntegral.integral_add h₁ h₂, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- FTC in inequality form requires integrability only for the continuous
scalar lower bound. No independent integrability assumption on D is needed. -/
theorem regularized_edge (h : Calculus L R G D φ ψ)
    (hv : Admissible L v) (hw : Admissible L w) (ha : v.a < w.a)
    (hε : ε ∈ Ioo (0 : ℝ) 1) :
    costAt φ ψ v w ε ≤ regular G ε w - regular G ε v := by
  obtain ⟨hvd, hvs, hvu⟩ := hv.levels h.right
  obtain ⟨hwd, hws, hwu⟩ := hw.levels h.right
  have hε' : ε ∈ Icc (0 : ℝ) 1 := ⟨hε.1.le, hε.2.le⟩
  have hd := sample_cont h.left h.cont₁ hvd hwd hε'
  have hs := sample_cont h.right h.cont₂ hvs hws hε'
  have hu := sample_cont h.right h.cont₂ hvu hwu hε'
  have hint : ContinuousOn (integrand φ ψ v w ε) (Icc (0 : ℝ) 1) :=
    continuousOn_const.mul (((continuousOn_const.mul hd).add (continuousOn_const.mul hs)).sub
      (continuousOn_const.mul hu))
  have hder := fun {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) => derivative_bound h hv hw ha hε hu
  have hftc := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le
    (g := fun t => regular G ε (edge v w t)) (g' := slope D v w ε) zero_le_one
    (fun _ ht => (hder ht).1.continuousAt.continuousWithinAt)
    (fun _ ht => (hder ⟨ht.1.le, ht.2.le⟩).1.hasDerivWithinAt)
    hint.integrableOn_Icc (fun _ ht => (hder ⟨ht.1.le, ht.2.le⟩).2)
  have h0 : edge v w 0 = v := by simp [edge, mix]
  have h1 : edge v w 1 = w := by simp [edge, mix]
  rw [h0, h1] at hftc
  unfold costAt
  rw [← integrate hd hs hu v w ε]
  exact hftc

theorem cost_limit (h : Calculus L R G D φ ψ)
    (hv : Admissible L v) (hw : Admissible L w) :
    Tendsto (costAt φ ψ v w) (𝓝[>] 0) (𝓝 (cost φ ψ v w)) := by
  obtain ⟨hvd, hvs, hvu⟩ := hv.levels h.right
  obtain ⟨hwd, hws, hwu⟩ := hw.levels h.right
  have hd := sample_limit h.left h.cont₁ hvd hwd
  have hs := sample_limit h.right h.cont₂ hvs hws
  have hu := sample_limit h.right h.cont₂ hvu hwu
  have hε : Tendsto (fun ε : ℝ => 1-ε) (𝓝[>] 0) (𝓝 1) := by
    have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  have hc : Tendsto (fun ε =>
      combine v w (∫ t in (0 : ℝ)..1, sample φ v.d w.d ε t)
        (∫ t in (0 : ℝ)..1, sample ψ v.s w.s ε t)
        (∫ t in (0 : ℝ)..1, sample ψ v.U w.U ε t)) (𝓝[>] 0) (𝓝 (cost φ ψ v w)) :=
    ((tendsto_const_nhds.mul hd).add (tendsto_const_nhds.mul hs)).sub (tendsto_const_nhds.mul hu)
  unfold costAt
  simpa only [one_mul] using hε.mul hc

/-- Remove the regularization after integration. -/
theorem edge_bound (h : Calculus L R G D φ ψ)
    (hv : Admissible L v) (hw : Admissible L w) (ha : v.a < w.a) :
    cost φ ψ v w ≤ G w.a w.b w.c - G v.a v.b v.c := by
  have cont {z : Vertex} (hz : Admissible L z) :=
    h.boundary z hz.psd (hz.bounds.strict_upper hz.first (hz.upper.trans_lt h.right))
  apply le_of_tendsto_of_tendsto (cost_limit h hv hw) ((cont hw).sub (cont hv))
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
  exact regularized_edge h hv hw ha hε

/-- Sum the integrated edge estimates. Only the vertices numbered 0 through N
are constrained. A path can repeat a diagonal comparison level. -/
theorem telescope (h : Calculus L R G D φ ψ) (z : ℕ → Vertex) (N : ℕ)
    (hz : ∀ k ≤ N, Admissible L (z k)) (ha : ∀ k < N, (z k).a < (z (k+1)).a) :
    G (z 0).a (z 0).b (z 0).c + (∑ k ∈ Finset.range N, cost φ ψ (z k) (z (k+1))) ≤
      G (z N).a (z N).b (z N).c := by
  let H := fun k : ℕ => G (z k).a (z k).b (z k).c
  have hb : ∀ k ∈ Finset.range N, cost φ ψ (z k) (z (k+1)) ≤ H (k+1) - H k := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    exact edge_bound h (hz k hk'.le) (hz (k+1) hk') (ha k hk')
  have hsum := Finset.sum_le_sum hb
  rw [Finset.sum_range_sub H] at hsum
  exact le_sub_iff_add_le'.mp hsum

/-- The derivative at zero is taken from the right. -/
def profile (f : ℝ → ℝ) : ℝ → ℝ := derivWithin f (Ici 0)

/-- Proposition 4, conditional on the joint-deficit calculus, diagonal
separability and comparison of the terminal observation to E. -/
theorem proposition4 {f g : ℝ → ℝ} {E : ℝ}
    (h : Calculus L R G D (profile f) (profile g)) (z : ℕ → Vertex) (N : ℕ)
    (hz : ∀ k ≤ N, Admissible L (z k)) (ha : ∀ k < N, (z k).a < (z (k+1)).a)
    (hb : (z 0).b = 0)
    (hdiag : ∀ x ∈ Ico 0 L, ∀ y ∈ Ico 0 R, G x 0 y = f x + g y)
    (hfinal : G (z N).a (z N).b (z N).c ≤ E) :
    f (z 0).a + g (z 0).c +
      (∑ k ∈ Finset.range N, cost (profile f) (profile g) (z k) (z (k+1))) ≤ E := by
  have h0 := hz 0 (Nat.zero_le N)
  obtain ⟨h0a, h0c, _⟩ := psd_iff_minors.mp h0.psd
  have hc := sub_nonneg.mp (psd_iff_minors.mp h0.bounds.upper).2.1
  have hr := (hc.trans h0.upper).trans_lt h.right
  have hsum := (telescope h z N hz ha).trans hfinal
  rw [hb, hdiag _ ⟨h0a, h0.first⟩ _ ⟨h0c, hr⟩] at hsum
  exact hsum

/-! ## Application to the two checked libraries -/

open TIN.PathData TIN.PathCheck

/-- Decode the integer diagonal entries and exact square-root off-diagonal. -/
def decoded (C : Corner) (p : Path) (k : ℕ) : Vertex :=
  let n := vertex C p.rows k
  ⟨phys C n.a, off C k, phys C n.c, phys C n.d, phys C n.s, phys C n.u⟩

def payoff (f g : ℝ → ℝ) (z : ℕ → Vertex) : ℝ :=
  f (z 0).a + g (z 0).c +
    ∑ k ∈ Finset.range 66, cost (profile f) (profile g) (z k) (z (k+1))

def endpoint (G : ℝ → ℝ → ℝ → ℝ) (C : Corner) : ℝ :=
  G (phys C C.x) (Real.sqrt (phys C C.x * phys C C.y)) (phys C C.y)

variable {C : Corner} {p : Path} {f g : ℝ → ℝ}

/-- The geometry in this instance is supplied entirely by the integer
certificate. Both endpoints are derived from the decoding map. -/
theorem decoded_bound (hp : ValidPath C p)
    (h : Calculus (phys C C.L) R G D (profile f) (profile g))
    (hdiag : ∀ x ∈ Ico 0 (phys C C.L), ∀ y ∈ Ico 0 R, G x 0 y = f x + g y) :
    payoff f g (decoded C p) ≤ endpoint G C := by
  have hz (k : ℕ) (hk : k ≤ 66) : Admissible (phys C C.L) (decoded C p k) := by
    have hnode := hp.nodes k hk
    exact ⟨hnode.bounds, hnode.first, phys_nonneg _ _, phys_nonneg _ _, hnode.second⟩
  refine proposition4 h (decoded C p) 66 hz (fun k hk => (hp.edges k hk).strict) ?_ hdiag ?_
  · simp [decoded, off, Edges.offDiag]
  · have ho : off C 66 = Real.sqrt (phys C C.x * phys C C.y) := by
      norm_num [off, Edges.offDiag]
    simp only [decoded, hp.endpoint, terminal, ho, endpoint, le_refl]

/-- Congruence by diag(1,√κ) rescales the second coordinate of a vertex. -/
def scale (κ : ℝ) (v : Vertex) : Vertex :=
  ⟨v.a, Real.sqrt κ * v.b, κ * v.c, v.d, κ * v.s, κ * v.U⟩

theorem Admissible.scale {κ L' : ℝ} (hv : Admissible L v) (hκ : κ ∈ Icc (0 : ℝ) 1)
    (hL : L ≤ L') : Admissible L' (PathIntegral.scale κ v) :=
  ⟨hv.bounds.scale hκ.1 hL, hv.first.trans_le hL, hv.d, mul_nonneg hκ.1 hv.s,
    (mul_le_of_le_one_right hκ.1 hv.upper).trans hκ.2⟩

/-- The exact edge data also used in the signed tails. -/
def segment (v w : Vertex) : Scaling.Edge :=
  ⟨w.a-v.a, (w.b-v.b)^2, w.c-v.c, v.d, w.d, v.s, w.s, v.U, w.U⟩

theorem segment_scale {κ : ℝ} (hκ : 0 ≤ κ) (v w : Vertex) :
    segment (scale κ v) (scale κ w) = (segment v w).scale κ := by
  simp only [segment, scale, Scaling.Edge.scale, ← mul_sub, mul_pow, Real.sq_sqrt hκ]

def edgePayoff (f g : ℝ → ℝ) (e : Scaling.Edge) : ℝ :=
  e.da * average (profile f) e.d₀ e.d₁ +
    e.W * average (profile g) e.s₀ e.s₁ - e.K * average (profile g) e.u₀ e.u₁

def pathPayoff {N : ℕ} (f g : ℝ → ℝ) (q : Scaling.Path N) : ℝ :=
  f q.a₀ + g q.c₀ + ∑ k, edgePayoff f g (q.edge k)

private theorem cost_eq_edgePayoff (f g : ℝ → ℝ) (v w : Vertex) :
    cost (profile f) (profile g) v w = edgePayoff f g (segment v w) := by
  simp only [cost, combine, edgePayoff, segment, Scaling.Edge.W, Scaling.Edge.K, W, K]

private theorem scaled_payoff {κ : ℝ} (hκ : 0 ≤ κ) (p : Path) (C : Corner) (f g : ℝ → ℝ) :
    payoff f g (fun k => scale κ (decoded C p k)) =
      pathPayoff f g ((TIN.Mixture.decodePath C p).scale κ) := by
  unfold payoff pathPayoff
  rw [← Fin.sum_univ_eq_sum_range]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl ?_)
  intro i _
  rw [cost_eq_edgePayoff, segment_scale hκ]
  rfl

def scaledEndpoint (G : ℝ → ℝ → ℝ → ℝ) (C : Corner) (κ : ℝ) : ℝ :=
  G (phys C C.x) (Real.sqrt κ * Real.sqrt (phys C C.x * phys C C.y)) (κ * phys C C.y)

/-- The same inequality holds throughout the admissible range of the corner
rescaling. The actual receiver comparison can be applied to the right side. -/
theorem scaled_bound {κ : ℝ} (hp : ValidPath C p) (hκ : κ ∈ Icc (0 : ℝ) 1)
    (hL : phys C C.L ≤ L) (h : Calculus L R G D (profile f) (profile g))
    (hdiag : ∀ x ∈ Ico 0 L, ∀ y ∈ Ico 0 R, G x 0 y = f x + g y) :
    pathPayoff f g ((TIN.Mixture.decodePath C p).scale κ) ≤ scaledEndpoint G C κ := by
  rw [← scaled_payoff hκ.1]
  have hz (k : ℕ) (hk : k ≤ 66) : Admissible (phys C C.L) (decoded C p k) := by
    have hn := hp.nodes k hk
    exact ⟨hn.bounds, hn.first, phys_nonneg _ _, phys_nonneg _ _, hn.second⟩
  refine proposition4 h (fun k => scale κ (decoded C p k)) 66
    (fun k hk => (hz k hk).scale hκ hL) (fun k hk => (hp.edges k hk).strict) ?_ hdiag ?_
  · simp [scale, decoded, off, Edges.offDiag]
  · have ho : off C 66 = Real.sqrt (phys C C.x * phys C C.y) := by
      norm_num [off, Edges.offDiag]
    simp only [scale, decoded, hp.endpoint, terminal, ho, scaledEndpoint, le_refl]

def mixturePayoff {M N : ℕ} (f g : ℝ → ℝ) (m : Scaling.Mixture M N) : ℝ :=
  ∑ i, m.weight i * pathPayoff f g (m.path i)

/-- Specializes with mixture5813 or mixture3821 to the same real path
mixtures used by the certified tail formulas. -/
theorem mixture_bound {κ : ℝ} {total : ℕ} {ps : List Path} (hm : PathCheck.Mixture C total ps)
    (hκ : κ ∈ Icc (0 : ℝ) 1) (hL : phys C C.L ≤ L)
    (h : Calculus L R G D (profile f) (profile g))
    (hdiag : ∀ x ∈ Ico 0 L, ∀ y ∈ Ico 0 R, G x 0 y = f x + g y) :
    mixturePayoff f g ((TIN.Mixture.fromLibrary hm).scale κ) ≤ scaledEndpoint G C κ := by
  let m := (TIN.Mixture.fromLibrary hm).scale κ
  have hp (i : Fin 15) : pathPayoff f g (m.path i) ≤ scaledEndpoint G C κ :=
    scaled_bound (hm.paths _ (ps.get_mem (i.cast hm.size.symm))) hκ hL h hdiag
  calc
    _ ≤ ∑ i, m.weight i * scaledEndpoint G C κ :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hp i) (m.nonneg i)
    _ = _ := by rw [← Finset.sum_mul, m.normalized, one_mul]

end
end TIN.PathIntegral
