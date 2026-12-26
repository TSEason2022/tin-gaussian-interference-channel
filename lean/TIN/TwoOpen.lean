import TIN.Cost

/-!
# Stability of strict two-level witnesses

Hold the auxiliary variance and second coefficient fixed. The first
coefficient is recalculated at the perturbed channel. Joint continuity
of both margins in the signal power and squared gain then gives the
fixed-power and fixed-gain improvements of Proposition 3.
-/

namespace TIN.TwoOpen

open Filter TwoLevels
open scoped Topology

private theorem continuous_M {X : Type*} [TopologicalSpace X] {x : X} {m v : X → ℝ}
    (cm : ContinuousAt m x) (cv : ContinuousAt v x) (hm : 0 < m x) (hv : 0 < v x) :
    ContinuousAt (fun y => M (m y) (v y)) x :=
  ((cm.add cv).mul ((continuousAt_const.add (cm.div cv hv.ne')).log
    (add_pos zero_lt_one (div_pos hm hv)).ne')).sub cm

private theorem continuous_margin {X : Type*} [TopologicalSpace X] {x : X}
    {m q L : X → ℝ} {s θ : ℝ}
    (cm : ContinuousAt m x) (cq : ContinuousAt q x) (cL : ContinuousAt L x)
    (hm : 0 < m x) (hq : 0 < q x) (hL : 0 < L x) (hs : 0 < s) (hθ : 0 < θ) :
    ContinuousAt (fun y => margin (m y) (q y) s θ (L y)) x := by
  have cs := cm.add (continuousAt_const (y := s))
  have hv := mul_pos hq (add_pos hm hs)
  have c₁ := continuous_M cm (cq.mul cs) hm hv
  have c₂ := continuous_M cm ((cq.add cL).mul cs) hm (mul_pos (add_pos hq hL) (add_pos hm hs))
  have c₃ := continuous_M cm continuousAt_const hm hθ
  exact ((c₁.sub c₂).sub c₃).div (cm.add (cq.mul cs)) (add_pos hm hv).ne'

/-- Both strict margins persist under every sufficiently small continuous
perturbation of m and q. The pair (s,L) itself does not vary. -/
theorem stable {X : Type*} [TopologicalSpace X] {x : X} {m q : X → ℝ}
    (cm : ContinuousAt m x) (cq : ContinuousAt q x) (hm : 0 < m x) (hq : 0 < q x)
    {s L : ℝ} (hs : 1 ≤ s) (hτ : q x * (m x + s) < 1) (hL : 0 < L) (hL' : L < 1)
    (h₁ : 0 < margin (m x) (q x) s 1 (first (ratio (m x) (q x)) L))
    (h₂ : 0 < margin (m x) (q x) s s L) :
    ∀ᶠ y in 𝓝 x, q y * (m y + s) < 1 ∧
      0 < margin (m y) (q y) s 1 (first (ratio (m y) (q y)) L) ∧
      0 < margin (m y) (q y) s s L := by
  have hs' := zero_lt_one.trans_le hs
  have cb := (continuousAt_const (y := (1:ℝ))).add cm
  have cr : ContinuousAt (fun y => ratio (m y) (q y)) x :=
    cb.div (cm.add (cq.mul cb)) (add_pos hm (mul_pos hq (add_pos zero_lt_one hm))).ne'
  have cf : ContinuousAt (fun y => first (ratio (m y) (q y)) L) x :=
    (cr.sub continuousAt_const).mul continuousAt_const
  have hf : 0 < first (ratio (m x) (q x)) L :=
    mul_pos (sub_pos.mpr (ratio_gt_one hm hq hs hτ)) (sub_pos.mpr hL')
  have c₁ := continuous_margin cm cq cf hm hq hf hs' zero_lt_one
  have c₂ := continuous_margin cm cq (continuousAt_const (y := L)) hm hq hL hs' hs'
  have cτ : ContinuousAt (fun y => q y * (m y+s)) x := cq.mul (cm.add continuousAt_const)
  exact (cτ.eventually_lt_const hτ).and
    ((c₁.eventually_const_lt h₁).and (c₂.eventually_const_lt h₂))

private theorem beyond {a : ℝ} {g P : ℝ → ℝ}
    (cg : ContinuousAt g a) (cp : ContinuousAt P a) (hg : 0 < g a) (hP : 0 < P a)
    (h : ∃ s L : ℝ, 1 ≤ s ∧ g a^2*(g a^2*P a+s) < 1 ∧ 0 < L ∧ L < 1 ∧
      0 < margin (g a^2*P a) (g a^2) s 1 (first (ratio (g a^2*P a) (g a^2)) L) ∧
      0 < margin (g a^2*P a) (g a^2) s s L) :
    ∃ y, a < y ∧ P y ∈ Cost.powers (g y) := by
  obtain ⟨s,L,hs,hτ,hL,hL',h₁,h₂⟩ := h
  have hq := sq_pos_of_pos hg
  have ht := stable ((cg.pow 2).mul cp) (cg.pow 2) (mul_pos hq hP) hq hs hτ hL hL' h₁ h₂
  have hv : ∀ᶠ y in 𝓝[>] a, a < y ∧ P y ∈ Cost.powers (g y) := by
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds ht,
      eventually_nhdsWithin_of_eventually_nhds (cp.eventually_const_lt hP)] with y hy hy' hp'
    exact ⟨hy, s, L, hp', hs, hy'.1, hL, hL', hy'.2.1.le, hy'.2.2.le⟩
  exact hv.exists

/-- At fixed gain the power can be increased. -/
theorem power {g P : ℝ} (hg : 0 < g) (hP : 0 < P)
    (hs : ∃ s L : ℝ, 1 ≤ s ∧ g^2*(g^2*P+s) < 1 ∧ 0 < L ∧ L < 1 ∧
      0 < margin (g^2*P) (g^2) s 1 (first (ratio (g^2*P) (g^2)) L) ∧
      0 < margin (g^2*P) (g^2) s s L) :
    ∃ Q, P < Q ∧ Q ∈ Cost.powers g :=
  beyond (a := P) (g := fun _ => g) (P := id) continuousAt_const continuousAt_id hg hP hs

/-- At fixed power the gain can be increased. -/
theorem gain {g P : ℝ} (hg : 0 < g) (hP : 0 < P)
    (hs : ∃ s L : ℝ, 1 ≤ s ∧ g^2*(g^2*P+s) < 1 ∧ 0 < L ∧ L < 1 ∧
      0 < margin (g^2*P) (g^2) s 1 (first (ratio (g^2*P) (g^2)) L) ∧
      0 < margin (g^2*P) (g^2) s s L) :
    ∃ h, g < h ∧ P ∈ Cost.powers h :=
  beyond (a := g) (g := id) (P := fun _ => P) continuousAt_id continuousAt_const hg hP hs

end TIN.TwoOpen
