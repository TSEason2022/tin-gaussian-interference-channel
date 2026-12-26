import TIN.MatrixBoxes
import TIN.GeneralCurve
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Passage from finite priors to general matrix paths

A convex profile converges in slope at each differentiability point of
its limit. At zero all the normalized slopes vanish. This includes
constant comparison levels, which carry the full mass of an edge.
-/

namespace TIN.GeneralPath

noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open TIN.PathIntegral TIN.Profiles

variable {F G : Curve} {f g : ℕ → Curve} {a b x L R : ℝ}

def Converges (f : ℕ → Curve) (F : Curve) : Prop :=
  ∀ x ∈ Ico (0 : ℝ) 1, Tendsto (fun i => (f i).D x) atTop (𝓝 (F.D x))

private theorem secant (F : Curve) (ha : 0 ≤ a) (hab : a < b) (hb : b < 1) :
    F.slope a ≤ slope F.D a b ∧ slope F.D a b ≤ F.slope b := by
  have hsub : Icc a b ⊆ Ico (0 : ℝ) 1 := fun _ ht => ⟨ha.trans ht.1, ht.2.trans_lt hb⟩
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope F.D F.slope hab (F.cont.mono hsub)
    (fun t ht => F.deriv t ⟨ha.trans_lt ht.1, ht.2.trans hb⟩)
  have h := hsub (Ioo_subset_Icc_self hc)
  rw [slope_def_field, ← he]
  exact ⟨F.mono (hsub (left_mem_Icc.mpr hab.le)) h hc.1.le,
    F.mono h (hsub (right_mem_Icc.mpr hab.le)) hc.2.le⟩

private theorem secant_limit (hf : Converges f F) (ha : a ∈ Ico 0 1) (hb : b ∈ Ico 0 1) :
    Tendsto (fun i => slope (f i).D a b) atTop (𝓝 (slope F.D a b)) := by
  simp only [slope_def_field]
  exact ((hf b hb).sub (hf a ha)).div_const _

theorem slope_limit (hf : Converges f F) (hx : x ∈ Ico 0 1) :
    Tendsto (fun i => (f i).slope x) atTop (𝓝 (F.slope x)) := by
  rcases hx.1.eq_or_lt with h|h
  · simp [← h, Curve.slope_zero]
  obtain ⟨hl,hr⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp (F.deriv x ⟨h,hx.2⟩)
  refine tendsto_order.mpr ⟨fun l hlt => ?_, fun r hgt => ?_⟩
  · obtain ⟨a,ha,he⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT h)).and
      (hl.eventually_const_lt hlt)).exists
    rw [slope_comm] at he
    have hs := secant_limit hf (show a ∈ Ico 0 1 from ⟨ha.1.le,ha.2.trans hx.2⟩) hx
    filter_upwards [hs.eventually_const_lt he] with i hi
    exact hi.trans_le (secant (f i) ha.1.le ha.2 hx.2).2
  · obtain ⟨b,hb,he⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hx.2)).and
      (hr.eventually_lt_const hgt)).exists
    have hs := secant_limit hf hx (show b ∈ Ico 0 1 from ⟨hx.1.trans hb.1.le,hb.2⟩)
    filter_upwards [hs.eventually_lt_const he] with i hi
    exact (secant (f i) hx.1 hb.1 hb.2).1.trans_lt hi

private theorem bar_limit (hf : Converges f F) (ha : a ∈ Ico 0 1) (hb : b ∈ Ico 0 1) :
    Tendsto (fun i => Profiles.average (f i).slope a b) atTop
      (𝓝 (Profiles.average F.slope a b)) := by
  let c := max a b
  have hc : c ∈ Ico (0 : ℝ) 1 := ⟨ha.1.trans (le_max_left _ _), max_lt ha.2 hb.2⟩
  have hm (t : ℝ) (ht : t ∈ uIoc (0:ℝ) 1) : level a b t ∈ Icc 0 c := by
    rw [uIoc_of_le zero_le_one] at ht
    exact level_mem ⟨ha.1, le_max_left _ _⟩ ⟨hb.1, le_max_right _ _⟩ ⟨ht.1.le,ht.2⟩
  let B := F.slope c + 1
  have he : ∀ᶠ i in atTop, (f i).slope c < B :=
    (slope_limit hf hc).eventually_lt_const (lt_add_one _)
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B)
    ?_ ?_ intervalIntegrable_const ?_
  · refine Eventually.of_forall fun i => ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
    exact (f i).slope_cont.comp (f := level a b) (by unfold level; fun_prop)
      (fun t ht => Icc_subset_Ico_right hc.2 (hm t ht))
  · filter_upwards [he] with i hi
    refine ae_of_all _ fun t ht => ?_
    have h := hm t ht
    have h' := Icc_subset_Ico_right hc.2 h
    have hlow := (f i).mono (show (0:ℝ) ∈ Ico 0 1 from ⟨le_rfl,zero_lt_one⟩) h' h.1
    rw [Curve.slope_zero] at hlow
    rw [Real.norm_of_nonneg hlow]
    exact ((f i).mono h' hc h.2).trans hi.le
  · exact ae_of_all _ fun t ht => slope_limit hf (Icc_subset_Ico_right hc.2 (hm t ht))

private theorem scale_mem (hL : 0 < L) (ha : a ∈ Ico 0 (1/L)) : L*a ∈ Ico 0 1 :=
  ⟨mul_nonneg hL.le ha.1, by rw [mul_comm]; exact (lt_div_iff₀ hL).mp ha.2⟩

theorem average_limit (hf : Converges f F) (hL : 0 < L) (ha : a ∈ Ico 0 (1/L))
    (hb : b ∈ Ico 0 (1/L)) :
    Tendsto (fun i => PathIntegral.average (profile ((f i).normalized L)) a b) atTop
      (𝓝 (PathIntegral.average (profile (F.normalized L)) a b)) := by
  have hu := scale_mem hL ha
  have hv := scale_mem hL hb
  have he (G : Curve) : PathIntegral.average (profile (G.normalized L)) a b =
      L * Profiles.average G.slope (L*a) (L*b) := by
    rw [← G.average_eq (max_lt hu.2 hv.2) hL ⟨hu.1,le_max_left _ _⟩ ⟨hv.1,le_max_right _ _⟩]
    exact average_scale G.slope L a b
  simp_rw [he]
  exact (bar_limit hf hu hv).const_mul L

def bound (F G : Curve) (L R : ℝ) (z : ℕ → Vertex) (N : ℕ) : ℝ :=
  let p := F.normalized L
  let q := G.normalized R
  p (z 0).a + q (z 0).c +
    ∑ k ∈ Finset.range N, cost (profile p) (profile q) (z k) (z (k+1))

theorem bound_limit (hf : Converges f F) (hg : Converges g G)
    (hL : 0 < L) (hR : 0 < R) (hR' : 1 < 1/R)
    (z : ℕ → Vertex) (N : ℕ) (hz : ∀ k ≤ N, Admissible (1/L) (z k)) :
    Tendsto (fun i => bound (f i) (g i) L R z N) atTop (𝓝 (bound F G L R z N)) := by
  have h0 := hz 0 (Nat.zero_le N)
  obtain ⟨h0a,h0c,_⟩ := Edges.psd_iff_minors.mp h0.psd
  have hc := sub_nonneg.mp (Edges.psd_iff_minors.mp h0.bounds.upper).2.1
  have ha := hf _ (scale_mem hL ⟨h0a,h0.first⟩)
  have hb := hg _ (scale_mem hR ⟨h0c,(hc.trans h0.upper).trans_lt hR'⟩)
  refine (ha.add hb).add (tendsto_finsetSum _ ?_)
  intro k hk
  have hk' := Finset.mem_range.mp hk
  obtain ⟨hd,hs,hu⟩ := (hz k hk'.le).levels hR'
  obtain ⟨hd',hs',hu'⟩ := (hz (k+1) hk').levels hR'
  exact (((average_limit hf hL hd hd').const_mul _).add
    ((average_limit hg hR hs hs').const_mul _)).sub ((average_limit hg hR hu hu').const_mul _)

open EntropyKL PhysicalCode KernelDPI FullQuantize

variable {n : ℕ} {P Q : ℝ} {μ ν : Measure (Space n)} [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure μ] in
private theorem conv_map {x y : Space n → Space n} (hx : Measurable x) (hy : Measurable y)
    (s : ℝ) : μ.map x ∗ noisy s (ν.map y) =
      (μ.prod ν).map (fun p => x p.1 + s • y p.2) ∗ stdGaussian (Space n) := by
  rw [noisy, Measure.map_map (by fun_prop) hy, ← Measure.conv_assoc]
  congr 1
  unfold Measure.conv
  rw [Measure.map_prod_map μ ν hx ((measurable_const_smul s).comp hy),
    Measure.map_map (by fun_prop) (hx.prodMap ((measurable_const_smul s).comp hy))]
  rfl

theorem output_limit (u : Family μ P) (v : Family ν Q) (s : ℝ) :
    Tendsto (fun i => entropy (μ.map (u.A i) ∗ noisy s (ν.map (v.A i)))) atTop
      (𝓝 (entropy (μ ∗ noisy s ν))) := by
  have he (i : ℕ) := conv_map (μ := μ) (ν := ν) (u.meas i) (v.meas i) s
  have hb := conv_map (μ := μ) (ν := ν) measurable_id measurable_id s
  simp only [Measure.map_id, id_eq] at hb
  simp_rw [he, hb]
  refine SmoothContinuity.entropy_tendsto ?_ (by fun_prop) ?_ ?_ (u.pair_mse v s)
  · exact fun i => ((u.meas i).comp measurable_fst).add
      (((v.meas i).comp measurable_snd).const_smul s)
  · exact fun i => ((u.lp i).comp_measurePreserving measurePreserving_fst).add
      (((v.lp i).comp_measurePreserving measurePreserving_snd).const_smul s)
  · exact (u.base_lp.comp_measurePreserving measurePreserving_fst).add
      ((v.base_lp.comp_measurePreserving measurePreserving_snd).const_smul s)

open Scaling

variable {q₀ r gain : ℝ}

/-- For any choice of the physical curves, the finite-support matrix
inequality passes through quantization without changing the geometry. -/
theorem of_curves (hn : 0 < n) (hP : 0 < P) (hr₁ : 0 < q₀) (hQ : 0 < Q)
    (hr : 0 < r) (hgain : gain^2 = r)
    (hx : Centered μ P) (hy : Centered ν Q)
    (hF : F.D = ScalarNormalize.value μ P) (hG : G.D = ScalarNormalize.value ν Q)
    (z : ℕ → Vertex) (N : ℕ)
    (hz : ∀ k ≤ N, Admissible (1/fraction (q₀*P)) (z k))
    (ha : ∀ k < N, (z k).a < (z (k+1)).a) (hb : (z 0).b = 0)
    (ht1 : 0 < (z N).a) (ht2 : (z N).a ≤ 1/(fraction (q₀*P) + rho P q₀ Q r))
    (htc : (z N).c = rho P q₀ Q r*(z N).a) (htb : (z N).b = Real.sqrt ((z N).a*(z N).c)) :
    bound F G (fraction (q₀*P)) (fraction (r*Q)) z N ≤
      entropy (stdGaussian (Space n)) - Deficits.h n (entropy (μ ∗ noisy gain ν)) (P+(1+r*Q)) := by
  obtain ⟨u⟩ := exists_family hx
  obtain ⟨v⟩ := exists_family hy
  have hfinite (i : ℕ) : ∃ f g : Curve,
      (∀ η ∈ Ico 0 1, f.D η = ScalarNormalize.value (μ.map (u.A i)) P η) ∧
      (∀ η ∈ Ico 0 1, g.D η = ScalarNormalize.value (ν.map (v.A i)) Q η) ∧
      bound f g (fraction (q₀*P)) (fraction (r*Q)) z N ≤
        entropy (stdGaussian (Space n)) -
          Deficits.h n (entropy (μ.map (u.A i) ∗ noisy gain (ν.map (v.A i)))) (P+(1+r*Q)) := by
    obtain ⟨m,hm,p,X,hp,h1,ex⟩ := u.atoms i
    obtain ⟨k,hk,q,Y,hq,h2,ey⟩ := v.atoms i
    let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
    let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
    rw [ex, ey]
    exact MatrixBoxes.finite_path hp h1 hq h2 X Y hn hP hr₁ hQ hr hgain
      (ex ▸ u.centered i) (ey ▸ v.centered i) z N hz ha hb ht1 ht2 htc htb
  choose f g hf hg hbound using hfinite
  have hu : Converges f F := by
    intro η hη
    simp_rw [fun i => hf i η hη, hF]
    exact GeneralCurve.value_limit u η
  have hv : Converges g G := by
    intro η hη
    simp_rw [fun i => hg i η hη, hG]
    exact GeneralCurve.value_limit v η
  have hL : 0 < fraction (q₀*P) := by unfold fraction; positivity
  have hR : 0 < fraction (r*Q) := by unfold fraction; positivity
  have hR' : 1 < 1 / fraction (r*Q) := by
    rw [lt_div_iff₀ hR, one_mul, fraction, div_lt_iff₀ (by positivity), one_mul]
    linarith
  exact le_of_tendsto_of_tendsto' (bound_limit hu hv hL hR hR' z N hz)
    (((output_limit u v gain).sub_const _).const_sub _) hbound

/-- Proposition 4 for arbitrary independent centered inputs at exact
positive powers. Every term is evaluated on an actual Gaussian-smoothed
law. Constant comparison levels and either interference sign are included. -/
theorem proposition4 (hn : 0 < n) (hP : 0 < P) (hr₁ : 0 < q₀) (hQ : 0 < Q)
    (hr : 0 < r) (hgain : gain^2 = r)
    (hx : Centered μ P) (hy : Centered ν Q)
    (z : ℕ → Vertex) (N : ℕ)
    (hz : ∀ k ≤ N, Admissible (1/fraction (q₀*P)) (z k))
    (ha : ∀ k < N, (z k).a < (z (k+1)).a) (hb : (z 0).b = 0)
    (ht1 : 0 < (z N).a) (ht2 : (z N).a ≤ 1/(fraction (q₀*P) + rho P q₀ Q r))
    (htc : (z N).c = rho P q₀ Q r*(z N).a) (htb : (z N).b = Real.sqrt ((z N).a*(z N).c)) :
    let p := fun t => ScalarNormalize.value μ P (fraction (q₀*P)*t)
    let q := fun t => ScalarNormalize.value ν Q (fraction (r*Q)*t)
    p (z 0).a + q (z 0).c +
      (∑ k ∈ Finset.range N, cost (profile p) (profile q) (z k) (z (k+1))) ≤
      entropy (stdGaussian (Space n)) - Deficits.h n (entropy (μ ∗ noisy gain ν)) (P+(1+r*Q)) :=
  of_curves (F := GeneralCurve.curve hn hP hx) (G := GeneralCurve.curve hn hQ hy)
    hn hP hr₁ hQ hr hgain hx hy rfl rfl z N hz ha hb ht1 ht2 htc htb

/-- The path data used by the tail integrals retain the actual squared
off-diagonal increments. Uniform spacing is unnecessary for this reduction. -/
def encode (z : ℕ → Vertex) (N : ℕ) : Scaling.Path N :=
  ⟨(z 0).a, (z 0).c, fun i => segment (z i) (z (i.val+1))⟩

section Encode

variable {z : ℕ → Vertex} {N : ℕ} {c : ℝ}

theorem pathPayoff_encode (F G : Curve) (L R : ℝ) (z : ℕ → Vertex) (N : ℕ) :
    pathPayoff (F.normalized L) (G.normalized R) (encode z N) = bound F G L R z N := by
  dsimp only [pathPayoff, bound]
  rw [← Fin.sum_univ_eq_sum_range]
  rfl

private theorem cross_levels {v : Vertex} (hv : Admissible L v) :
    v.c ∈ Icc (0:ℝ) 1 ∧ v.s ∈ Icc (0:ℝ) 1 ∧ v.U ∈ Icc (0:ℝ) 1 := by
  have hc := (Edges.psd_iff_minors.mp hv.psd).2.1
  have hs := sub_nonneg.mp (Edges.psd_iff_minors.mp hv.bounds.lower).2.1
  have hu := sub_nonneg.mp (Edges.psd_iff_minors.mp hv.bounds.upper).2.1
  exact ⟨⟨hc,hu.trans hv.upper⟩,⟨hv.s,hs.trans (hu.trans hv.upper)⟩,⟨hc.trans hu,hv.upper⟩⟩

theorem bounded_encode (hz : ∀ k ≤ N, Admissible L (z k))
    (ha : ∀ k < N, (z k).a < (z (k+1)).a) : (encode z N).Bounded := by
  refine ⟨(cross_levels (hz 0 (Nat.zero_le N))).1.2, fun i => ?_⟩
  have hi := cross_levels (hz i i.isLt.le)
  have hj := cross_levels (hz (i+1) i.isLt)
  exact ⟨sub_pos.mpr (ha i i.isLt),hi.2.1.2,hj.2.1.2,hi.2.2.2,hj.2.2.2⟩

theorem own_encode (hz : ∀ k ≤ N, Admissible (1/L) (z k))
    (ha : ∀ k < N, (z k).a < (z (k+1)).a)
    (hL : 0 < L) (hmax : L * (z N).a ≤ c) : OwnRange (encode z N) L c := by
  have hmono {k j : ℕ} (hkj : k ≤ j) (hj : j ≤ N) : (z k).a ≤ (z j).a := by
    induction j, hkj using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (Nat.le_of_succ_le hj)).trans (ha j hj).le
  have hd (k : ℕ) (hk : k ≤ N) : L * (z k).d ∈ Icc 0 c := by
    have hub := sub_nonneg.mp (Edges.psd_iff_minors.mp (hz k hk).bounds.lower).1
    exact ⟨mul_nonneg hL.le (hz k hk).d,
      (mul_le_mul_of_nonneg_left (hub.trans (hmono hk le_rfl)) hL.le).trans hmax⟩
  have h0 := (Edges.psd_iff_minors.mp (hz 0 (Nat.zero_le N)).psd).1
  exact ⟨⟨mul_nonneg hL.le h0,
    (mul_le_mul_of_nonneg_left (hmono (Nat.zero_le N) le_rfl) hL.le).trans hmax⟩,
    fun i => ⟨hd i i.isLt.le, hd (i+1) i.isLt⟩⟩

theorem cross_encode (hz : ∀ k ≤ N, Admissible L (z k))
    (hR : 0 < R) (hmax : R ≤ c) : CrossRange (encode z N) R c := by
  have h {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : R*x ∈ Icc 0 c :=
    ⟨mul_nonneg hR.le hx.1, (mul_le_of_le_one_right hR.le hx.2).trans hmax⟩
  refine ⟨h (cross_levels (hz 0 (Nat.zero_le N))).1, fun i => ?_⟩
  have hi := cross_levels (hz i i.isLt.le)
  have hj := cross_levels (hz (i+1) i.isLt)
  exact ⟨h hi.2.1,h hj.2.1,h hi.2.2,h hj.2.2⟩

theorem pathBound_encode (F G : Curve) (hz : ∀ k ≤ N, Admissible (1/L) (z k))
    (ha : ∀ k < N, (z k).a < (z (k+1)).a)
    (hL : 0 < L) (hR : 0 < R) (hr : R < 1) :
    pathBound F G L R (encode z N) = bound F G L R z N := by
  have hend := (scale_mem hL
    (show (z N).a ∈ Ico 0 (1/L) from
      ⟨(Edges.psd_iff_minors.mp (hz N le_rfl).psd).1, (hz N le_rfl).first⟩)).2
  rw [pathBound_eq_payoff F G (max_lt hend hr) hL hR _
    (own_encode hz ha hL (le_max_left _ _)) (cross_encode hz hR (le_max_right _ _)),
    pathPayoff_encode]

end Encode

end
end TIN.GeneralPath
