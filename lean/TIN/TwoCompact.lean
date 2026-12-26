import TIN.Cost

/-!
# Attainment of the two-level power threshold at a fixed positive gain

Starting at any feasible positive power u avoids the singular zero-power
limit. Relaxing the strict cutoff and the two strict coefficient bounds
then gives a compact set of triples (P,s,L). Positivity of M rules out
all three added faces. Thus the maximum in the relaxed set is feasible.
-/

namespace TIN.TwoCompact
noncomputable section

open Set TwoLevels Cost

private abbrev Triple := ℝ × ℝ × ℝ
private def box (g u : ℝ) : Set Triple :=
  Icc u (1/(g^2*g^2)) ×ˢ (Icc 1 (1/g^2) ×ˢ Icc 0 1)
private def power (g : ℝ) (z : Triple) := g^2 * z.1
private def noise (g : ℝ) (z : Triple) := g^2 * (power g z + z.2.1)
private def coeff (g : ℝ) (z : Triple) := first (ratio (power g z) (g^2)) z.2.2
private def trial (g u : ℝ) : Set Triple :=
  {z | z ∈ box g u ∧ noise g z ≤ 1}
private def relaxed (g u : ℝ) : Set Triple :=
  {z | (z ∈ trial g u ∧ 0 ≤ margin (power g z) (g^2) z.2.1 1 (coeff g z)) ∧
    0 ≤ margin (power g z) (g^2) z.2.1 z.2.1 z.2.2}

variable {g u P : ℝ} {z : Triple}

private theorem basic (hg : 0 < g) (hu : 0 < u) (hz : z ∈ trial g u) :
    0 < power g z ∧ 0 < z.2.1 ∧ 0 ≤ coeff g z := by
  have hq := sq_pos_of_pos hg
  have hm : 0 < power g z := mul_pos hq (hu.trans_le hz.1.1.1)
  have hs := hz.1.2.1.1
  have ht : g^2 * (power g z + z.2.1) ≤ 1 := hz.2
  have hx : 1 ≤ ratio (power g z) (g^2) := by
    rw [ratio, le_div_iff₀ (add_pos hm (mul_pos hq (add_pos zero_lt_one hm)))]
    linarith only [ht, mul_le_mul_of_nonneg_left hs hq.le]
  exact ⟨hm, zero_lt_one.trans_le hs, mul_nonneg (sub_nonneg.mpr hx)
    (sub_nonneg.mpr hz.1.2.2.2)⟩

private theorem compact (hg : 0 < g) (hu : 0 < u) : IsCompact (relaxed g u) := by
  have hq := sq_pos_of_pos hg
  have hc : IsCompact (box g u) := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have ht : IsClosed (trial g u) :=
    hc.isClosed.isClosed_le (f := noise g) (by unfold noise power; fun_prop) continuousOn_const
  have hm (z : Triple) (hz : z ∈ trial g u) := (basic hg hu hz).1
  have hs (z : Triple) (hz : z ∈ trial g u) := (basic hg hu hz).2.1
  have cm : ContinuousOn (power g) (trial g u) := by unfold power; fun_prop
  have cs : ContinuousOn (fun z : Triple => z.2.1) (trial g u) := by fun_prop
  have cL : ContinuousOn (fun z : Triple => z.2.2) (trial g u) := by fun_prop
  have cq : ContinuousOn (fun _ : Triple => g^2) (trial g u) := continuousOn_const
  have cb := (continuousOn_const (c := (1:ℝ))).add cm
  have cr : ContinuousOn (fun z => ratio (power g z) (g^2)) (trial g u) :=
    cb.div (cm.add (cq.mul cb)) fun z hz =>
      (add_pos (hm z hz) (mul_pos hq (add_pos zero_lt_one (hm z hz)))).ne'
  have cf : ContinuousOn (coeff g) (trial g u) :=
    (cr.sub continuousOn_const).mul (continuousOn_const.sub cL)
  have cM {f : Triple → ℝ} (h : ContinuousOn f (trial g u))
      (hp : ∀ z ∈ trial g u, 0 < f z) :
      ContinuousOn (fun z => M (power g z) (f z)) (trial g u) :=
    ((cm.add h).mul ((continuousOn_const.add
      (cm.div h fun z hz => (hp z hz).ne')).log fun z hz =>
        (add_pos zero_lt_one (div_pos (hm z hz) (hp z hz))).ne')).sub cm
  have cn : ContinuousOn (noise g) (trial g u) := cq.mul (cm.add cs)
  have hn : ∀ z ∈ trial g u, 0 < noise g z :=
    fun z hz => mul_pos hq (add_pos (hm z hz) (hs z hz))
  have cδ {L θ : Triple → ℝ} (cl : ContinuousOn L (trial g u)) (ct : ContinuousOn θ (trial g u))
      (hl : ∀ z ∈ trial g u, 0 ≤ L z) (hθ : ∀ z ∈ trial g u, 0 < θ z) :
      ContinuousOn (fun z => margin (power g z) (g^2) z.2.1 (θ z) (L z)) (trial g u) := by
    have cv := cM ((cq.add cl).mul (cm.add cs)) (fun z hz =>
      mul_pos (add_pos_of_pos_of_nonneg hq (hl z hz)) (add_pos (hm z hz) (hs z hz)))
    exact (((cM cn hn).sub cv).sub (cM ct hθ)).div (cm.add cn)
      fun z hz => (add_pos (hm z hz) (hn z hz)).ne'
  have c₁ := cδ cf (continuousOn_const (c := (1:ℝ)))
    (fun _ hz => (basic hg hu hz).2.2) (fun _ _ => zero_lt_one)
  have c₂ := cδ cL cs (fun _ hz => hz.1.2.2.1) hs
  exact hc.of_isClosed_subset
    ((ht.isClosed_le (continuousOn_const (c := (0:ℝ))) c₁).isClosed_le
      continuousOn_const (c₂.mono fun _ hz => hz.1)) (fun _ hz => hz.1.1.1)

private theorem feasible (hg : 0 < g) (hu : 0 < u) (hz : z ∈ relaxed g u) :
    z.1 ∈ powers g := by
  obtain ⟨⟨ht,h₁⟩,h₂⟩ := hz
  obtain ⟨hm,hs,hf⟩ := basic hg hu ht
  have hq := sq_pos_of_pos hg
  have hn : 0 < power g z + g^2 * (power g z + z.2.1) :=
    add_pos hm (mul_pos hq (add_pos hm hs))
  have hL : 0 < z.2.2 := lt_of_le_of_ne ht.1.2.2.1 fun he => by
    rw [← he, margin, add_zero, sub_self, zero_sub] at h₂
    exact (div_neg_of_neg_of_pos (neg_neg_of_pos (M_pos hm hs)) hn).not_ge h₂
  have hL' : z.2.2 < 1 := lt_of_le_of_ne ht.1.2.2.2 fun he => by
    have hc : coeff g z = 0 := by simp [coeff, first, he]
    rw [hc, margin, add_zero, sub_self, zero_sub] at h₁
    exact (div_neg_of_neg_of_pos (neg_neg_of_pos (M_pos hm zero_lt_one)) hn).not_ge h₁
  have hτ : noise g z < 1 := lt_of_le_of_ne ht.2 fun he => by
    change g^2 * (power g z + z.2.1) = 1 at he
    rw [margin, he, le_div_iff₀ (add_pos hm zero_lt_one), zero_mul] at h₁
    linarith only [h₁, M_pos hm (mul_pos (add_pos_of_pos_of_nonneg hq hf) (add_pos hm hs))]
  exact ⟨_, _, hu.trans_le ht.1.1.1, ht.1.2.1.1, hτ, hL, hL', h₁, h₂⟩

private theorem embed (hg : 0 < g) (hu : u ≤ P) (hP : P ∈ powers g) :
    ∃ z ∈ relaxed g u, z.1 = P := by
  obtain ⟨s,L,hP,hs,hτ,hL,hL',h₁,h₂⟩ := hP
  have hq := sq_pos_of_pos hg
  have hp : P ≤ 1/(g^2*g^2) := by
    rw [le_div_iff₀ (mul_pos hq hq), mul_comm, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (zero_le_one.trans hs)) hq.le).trans hτ.le
  have hs' : s ≤ 1/g^2 := by
    rw [le_div_iff₀ hq, mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (mul_pos hq hP).le) hq.le).trans hτ.le
  exact ⟨(P,s,L), ⟨⟨⟨⟨⟨hu,hp⟩, ⟨hs,hs'⟩, hL.le,hL'.le⟩,hτ.le⟩,h₁⟩,h₂⟩,rfl⟩

/-- At every positive gain with a nonempty feasible set, the supremum
of the certified powers passes the original strict two-level test. -/
theorem attained (hg : 0 < g) (hne : (Cost.powers g).Nonempty) :
    Cost.P_two g ∈ Cost.powers g := by
  obtain ⟨u, hu⟩ := hne
  have hu' : 0 < u := by obtain ⟨_,_,h⟩ := hu; exact h.1
  obtain ⟨z,hz,he⟩ := embed hg le_rfl hu
  obtain ⟨w,hw,hmax⟩ := (compact hg hu').exists_isMaxOn ⟨z,hz⟩ continuous_fst.continuousOn
  have hm := feasible hg hu' hw
  have hub : w.1 ∈ upperBounds (powers g) := by
    intro P hP
    rcases le_total P u with h | h
    · exact h.trans (he ▸ (show z.1 ≤ w.1 from hmax hz))
    obtain ⟨y, hy, hyP⟩ := embed hg h hP
    exact hyP.symm.trans_le (hmax hy)
  have heq : Cost.P_two g = w.1 := le_antisymm (csSup_le ⟨u,hu⟩ hub) (le_csSup ⟨_,hub⟩ hm)
  exact heq.symm ▸ hm

end
end TIN.TwoCompact
