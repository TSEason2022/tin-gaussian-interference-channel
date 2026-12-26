import TIN.Cost
import TIN.FixedPower

/-!
# The two-level gain threshold at fixed positive power

A feasible positive gain u bounds the noise level of every competitor
g ≥ u by 1/u². On this compact box the two margins are continuous after
relaxing the cutoff and coefficient inequalities. Strict positivity of M
excludes all three added faces. The one-level logarithmic crossing supplies
an initial feasible gain for every positive power.
-/

namespace TIN.TwoGainCompact
noncomputable section

open Set TwoLevels

/-- Positive magnitudes of the cross gain certified at power P. -/
def gains (P : ℝ) := {g : ℝ | 0 < g ∧ P ∈ Cost.powers g}

def gTwo (P : ℝ) := sSup (gains P)

private abbrev Triple := ℝ × ℝ × ℝ
private def box (u : ℝ) : Set Triple :=
  Icc u 1 ×ˢ (Icc 1 (1/u^2) ×ˢ Icc 0 1)
private def power (P : ℝ) (z : Triple) := z.1^2 * P
private def noise (P : ℝ) (z : Triple) := z.1^2 * (power P z + z.2.1)
private def coeff (P : ℝ) (z : Triple) := first (ratio (power P z) (z.1^2)) z.2.2
private def trial (P u : ℝ) : Set Triple :=
  {z | z ∈ box u ∧ noise P z ≤ 1}
private def relaxed (P u : ℝ) : Set Triple :=
  {z | (z ∈ trial P u ∧ 0 ≤ margin (power P z) (z.1^2) z.2.1 1 (coeff P z)) ∧
    0 ≤ margin (power P z) (z.1^2) z.2.1 z.2.1 z.2.2}

variable {g u P : ℝ} {z : Triple}

private theorem basic (hP : 0 < P) (hu : 0 < u) (hz : z ∈ trial P u) :
    0 < power P z ∧ 0 < z.2.1 ∧ 0 ≤ coeff P z := by
  have hq := sq_pos_of_pos (hu.trans_le hz.1.1.1)
  have hm : 0 < power P z := mul_pos hq hP
  have hs := hz.1.2.1.1
  have ht : z.1^2 * (power P z + z.2.1) ≤ 1 := hz.2
  have hx : 1 ≤ ratio (power P z) (z.1^2) := by
    rw [ratio, le_div_iff₀ (add_pos hm (mul_pos hq (add_pos zero_lt_one hm)))]
    linarith only [ht, mul_le_mul_of_nonneg_left hs hq.le]
  exact ⟨hm, zero_lt_one.trans_le hs, mul_nonneg (sub_nonneg.mpr hx)
    (sub_nonneg.mpr hz.1.2.2.2)⟩

private theorem compact (hP : 0 < P) (hu : 0 < u) : IsCompact (relaxed P u) := by
  have hc : IsCompact (box u) := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have ht : IsClosed (trial P u) :=
    hc.isClosed.isClosed_le (f := noise P) (by unfold noise power; fun_prop) continuousOn_const
  have hm (z : Triple) (hz : z ∈ trial P u) := (basic hP hu hz).1
  have hs (z : Triple) (hz : z ∈ trial P u) := (basic hP hu hz).2.1
  have hq (z : Triple) (hz : z ∈ trial P u) := sq_pos_of_pos (hu.trans_le hz.1.1.1)
  have cm : ContinuousOn (power P) (trial P u) := by unfold power; fun_prop
  have cs : ContinuousOn (fun z : Triple => z.2.1) (trial P u) := by fun_prop
  have cL : ContinuousOn (fun z : Triple => z.2.2) (trial P u) := by fun_prop
  have cq : ContinuousOn (fun z : Triple => z.1^2) (trial P u) := by fun_prop
  have cb := (continuousOn_const (c := (1:ℝ))).add cm
  have cr : ContinuousOn (fun z => ratio (power P z) (z.1^2)) (trial P u) :=
    cb.div (cm.add (cq.mul cb)) fun z hz =>
      (add_pos (hm z hz) (mul_pos (hq z hz) (add_pos zero_lt_one (hm z hz)))).ne'
  have cf : ContinuousOn (coeff P) (trial P u) :=
    (cr.sub continuousOn_const).mul (continuousOn_const.sub cL)
  have cM {f : Triple → ℝ} (h : ContinuousOn f (trial P u))
      (hp : ∀ z ∈ trial P u, 0 < f z) :
      ContinuousOn (fun z => M (power P z) (f z)) (trial P u) :=
    ((cm.add h).mul ((continuousOn_const.add
      (cm.div h fun z hz => (hp z hz).ne')).log fun z hz =>
        (add_pos zero_lt_one (div_pos (hm z hz) (hp z hz))).ne')).sub cm
  have cn : ContinuousOn (noise P) (trial P u) := cq.mul (cm.add cs)
  have hn : ∀ z ∈ trial P u, 0 < noise P z :=
    fun z hz => mul_pos (hq z hz) (add_pos (hm z hz) (hs z hz))
  have cδ {L θ : Triple → ℝ} (cl : ContinuousOn L (trial P u)) (ct : ContinuousOn θ (trial P u))
      (hl : ∀ z ∈ trial P u, 0 ≤ L z) (hθ : ∀ z ∈ trial P u, 0 < θ z) :
      ContinuousOn (fun z => margin (power P z) (z.1^2) z.2.1 (θ z) (L z)) (trial P u) := by
    have cv := cM ((cq.add cl).mul (cm.add cs)) (fun z hz =>
      mul_pos (add_pos_of_pos_of_nonneg (hq z hz) (hl z hz)) (add_pos (hm z hz) (hs z hz)))
    exact (((cM cn hn).sub cv).sub (cM ct hθ)).div (cm.add cn)
      fun z hz => (add_pos (hm z hz) (hn z hz)).ne'
  have c₁ := cδ cf (continuousOn_const (c := (1:ℝ)))
    (fun _ hz => (basic hP hu hz).2.2) (fun _ _ => zero_lt_one)
  have c₂ := cδ cL cs (fun _ hz => hz.1.2.2.1) hs
  exact hc.of_isClosed_subset
    ((ht.isClosed_le (continuousOn_const (c := (0:ℝ))) c₁).isClosed_le
      continuousOn_const (c₂.mono fun _ hz => hz.1)) (fun _ hz => hz.1.1.1)

private theorem feasible (hP : 0 < P) (hu : 0 < u) (hz : z ∈ relaxed P u) :
    z.1 ∈ gains P := by
  obtain ⟨⟨ht,h₁⟩,h₂⟩ := hz
  obtain ⟨hm,hs,hf⟩ := basic hP hu ht
  have hg := hu.trans_le ht.1.1.1
  have hq := sq_pos_of_pos hg
  have hn : 0 < power P z + z.1^2 * (power P z + z.2.1) :=
    add_pos hm (mul_pos hq (add_pos hm hs))
  have hL : 0 < z.2.2 := lt_of_le_of_ne ht.1.2.2.1 fun he => by
    rw [← he, margin, add_zero, sub_self, zero_sub] at h₂
    exact (div_neg_of_neg_of_pos (neg_neg_of_pos (M_pos hm hs)) hn).not_ge h₂
  have hL' : z.2.2 < 1 := lt_of_le_of_ne ht.1.2.2.2 fun he => by
    have hc : coeff P z = 0 := by simp [coeff, first, he]
    rw [hc, margin, add_zero, sub_self, zero_sub] at h₁
    exact (div_neg_of_neg_of_pos (neg_neg_of_pos (M_pos hm zero_lt_one)) hn).not_ge h₁
  have hτ : noise P z < 1 := lt_of_le_of_ne ht.2 fun he => by
    change z.1^2 * (power P z + z.2.1) = 1 at he
    rw [margin, he, le_div_iff₀ (add_pos hm zero_lt_one), zero_mul] at h₁
    linarith only [h₁, M_pos hm (mul_pos (add_pos_of_pos_of_nonneg hq hf) (add_pos hm hs))]
  exact ⟨hg, _, _, hP, ht.1.2.1.1, hτ, hL, hL', h₁, h₂⟩

private theorem embed (hu : 0 < u) (h : u ≤ g) (hg : g ∈ gains P) :
    ∃ z ∈ relaxed P u, z.1 = g := by
  obtain ⟨hg,s,L,hP,hs,hτ,hL,hL',h₁,h₂⟩ := hg
  have hq := sq_pos_of_pos hg
  have hs0 := zero_le_one.trans hs
  have hb : g^2 * s < 1 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (mul_pos hq hP).le) hq.le).trans_lt hτ
  have hg' : g ≤ 1 := by nlinarith only [hb, mul_le_mul_of_nonneg_left hs hq.le, sq_nonneg (g-1)]
  have hs' : s ≤ 1/u^2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hu), mul_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.le h 2) hs0).trans hb.le
  exact ⟨(g,s,L), ⟨⟨⟨⟨⟨h,hg'⟩, ⟨hs,hs'⟩, hL.le,hL'.le⟩,hτ.le⟩,h₁⟩,h₂⟩,rfl⟩

theorem attained (hP : 0 < P) (hne : (gains P).Nonempty) :
    IsGreatest (gains P) (gTwo P) := by
  obtain ⟨u, hu⟩ := hne
  obtain ⟨z,hz,he⟩ := embed hu.1 le_rfl hu
  obtain ⟨w,hw,hmax⟩ := (compact hP hu.1).exists_isMaxOn ⟨z,hz⟩ continuous_fst.continuousOn
  have hm := feasible hP hu.1 hw
  have hub : w.1 ∈ upperBounds (gains P) := by
    intro g hg
    rcases le_total g u with h | h
    · exact h.trans (he ▸ (show z.1 ≤ w.1 from hmax hz))
    obtain ⟨y, hy, hyg⟩ := embed hu.1 h hg
    exact hyg.symm.trans_le (hmax hy)
  have heq : gTwo P = w.1 := le_antisymm (csSup_le ⟨u,hu⟩ hub) (le_csSup ⟨_,hub⟩ hm)
  rw [heq]
  exact ⟨hm,hub⟩

/-- The positive logarithmic crossing is feasible with s = 1. -/
theorem nonempty (hP : 0 < P) : (gains P).Nonempty := by
  obtain ⟨_,h,_⟩ := FixedPower.logarithmic_squared hP
  have hg := h.gain.pos
  obtain ⟨ht,L,ha⟩ := (one_level_log hP (sq_pos_of_pos hg)).mpr
    ((Logarithmic.F_iff_logarithmic hP _).mp h.gain.zero.ge)
  rw [add_comm 1] at ht
  exact ⟨_, hg, 1, L, hP, le_rfl, ht, ha⟩

/-- At each positive power the supremum passes the original strict test. -/
theorem greatest (hP : 0 < P) : IsGreatest (gains P) (gTwo P) :=
  attained hP (nonempty hP)

end
end TIN.TwoGainCompact
