import TIN.MatrixBoxes
import TIN.Separation

/-!
# Open separation from the two-level test

The same tangent excludes all choices of the levels in a neighborhood of
each marked point. The lower-left part of that neighborhood lies inside
the asymmetric box certified by the path mixture. We give a common positive
side length for the two resulting half-open rectangles.
-/

namespace TIN.Rectangles

open Filter Transition Tangent TwoLevels Scaling Operational
open scoped Topology

noncomputable section

section Continuity

variable {α : Type*} {l : Filter α} {m t v : α → ℝ} {m₀ t₀ v₀ x : ℝ}

private theorem log_limit (hm : Tendsto m l (𝓝 m₀)) (hv : Tendsto v l (𝓝 v₀))
    (hm₀ : 0 < m₀) (hv₀ : 0 < v₀) :
    Tendsto (fun z => Real.log (1 + m z / v z)) l (𝓝 (Real.log (1 + m₀ / v₀))) :=
  (tendsto_const_nhds.add (hm.div hv hv₀.ne')).log (by positivity)

private theorem M_limit (hm : Tendsto m l (𝓝 m₀)) (hv : Tendsto v l (𝓝 v₀))
    (hm₀ : 0 < m₀) (hv₀ : 0 < v₀) :
    Tendsto (fun z => M (m z) (v z)) l (𝓝 (M m₀ v₀)) :=
  ((hm.add hv).mul (log_limit hm hv hm₀ hv₀)).sub hm

private theorem slope_limit (hm : Tendsto m l (𝓝 m₀)) (hv : Tendsto v l (𝓝 v₀))
    (hm₀ : 0 < m₀) (hv₀ : 0 < v₀) :
    Tendsto (fun z => M' (m z) (v z)) l (𝓝 (M' m₀ v₀)) :=
  (log_limit hm hv hm₀ hv₀).sub (hm.div hv hv₀.ne')

/-- All three strict inequalities refer to a *fixed* tangency point.
Persistence therefore does not require a continuous choice of optimizer. -/
theorem strict_near (hm : Tendsto m l (𝓝 m₀)) (ht : Tendsto t l (𝓝 t₀))
    (hm₀ : 0 < m₀) (ht₀ : 0 < t₀) (htu : t₀ < 1) (hx : 0 < x)
    (hi : x < inflection m₀ t₀) (hd : Gamma' m₀ t₀ x < 0)
    (hl : Gamma m₀ t₀ x + (1-x)*Gamma' m₀ t₀ x < 0) :
    ∀ᶠ z in l, x < inflection (m z) (t z) ∧ Gamma' (m z) (t z) x < 0 ∧
      Gamma (m z) (t z) x + (1-x)*Gamma' (m z) (t z) x < 0 := by
  have hb := tendsto_const_nhds (f := l) (x := (1:ℝ)) |>.add hm
  have hb₀ := add_pos one_pos hm₀
  have hi' : Tendsto (fun z => inflection (m z) (t z)) l (𝓝 (inflection m₀ t₀)) := by
    have hden : 0 < (1+m₀)^2 - t₀ := by nlinarith [sq_nonneg m₀]
    exact ((hm.mul (hb.add tendsto_const_nhds)).mul (hb.add ht)).div
      ((hb.pow 2).sub ht) hden.ne'
  have ha : Tendsto (fun z => a (m z) x) l (𝓝 (a m₀ x)) :=
    (hm.add tendsto_const_nhds).div hb hb₀.ne'
  have ha₀ := a_pos hm₀ hx
  have hs := ht.mul ha
  have hs₀ := mul_pos ht₀ ha₀
  have hdiff := (tendsto_const_nhds (f := l) (x := (1:ℝ))).sub ht
  have hratio := hdiff.div hb hb₀.ne'
  have hd' : Tendsto (fun z => Gamma' (m z) (t z) x) l (𝓝 (Gamma' m₀ t₀ x)) :=
    (((ht.mul (slope_limit hm hs hm₀ hs₀)).sub (slope_limit hm ha hm₀ ha₀)).sub
      (hdiff.mul (slope_limit hm tendsto_const_nhds hm₀ hx))).div hb hb₀.ne'
  have hG : Tendsto (fun z => Gamma (m z) (t z) x) l (𝓝 (Gamma m₀ t₀ x)) :=
    (((M_limit hm hs hm₀ hs₀).sub (M_limit hm ha hm₀ ha₀)).sub
      ((tendsto_const_nhds.sub hratio).mul (M_limit hm tendsto_const_nhds hm₀ one_pos))).sub
        (hratio.mul (M_limit hm tendsto_const_nhds hm₀ hx))
  exact (hi'.eventually_const_lt hi).and ((hd'.eventually_lt_const hd).and
    ((hG.add (hd'.const_mul (1-x))).eventually_lt_const hl))

end Continuity

variable {P₀ g₀ x P g ε δ : ℝ}

/-- Strict tangent data exclude every second level throughout a full
neighborhood in power and gain, before any restriction to a box. -/
theorem exclusion_near (hP : 0 < P₀) (hg : 0 < g₀) (hx : 1 ≤ x)
    (h : let m := g₀^2 * P₀
         let t := g₀^2 * (1+m)
         t < 1 ∧ x < inflection m t ∧ Gamma' m t x < 0 ∧ Gamma m t x + (1-x)*Gamma' m t x < 0) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (P₀,g₀), 0 < z.1 ∧ 0 < z.2 ∧
      ¬ ∃ s L₂, 1 ≤ s ∧ admissible (z.2^2 * z.1) (z.2^2) s L₂ := by
  let m := fun z : ℝ × ℝ => z.2^2 * z.1
  let t := fun z : ℝ × ℝ => z.2^2 * (1+m z)
  have hpow : Tendsto Prod.fst (𝓝 (P₀,g₀)) (𝓝 P₀) := continuous_fst.continuousAt
  have hgain : Tendsto Prod.snd (𝓝 (P₀,g₀)) (𝓝 g₀) := continuous_snd.continuousAt
  have hm : Tendsto m (𝓝 (P₀,g₀)) (𝓝 (g₀^2 * P₀)) := (hgain.pow 2).mul hpow
  have ht : Tendsto t (𝓝 (P₀,g₀)) (𝓝 (g₀^2*(1+g₀^2 * P₀))) :=
    (hgain.pow 2).mul (tendsto_const_nhds.add hm)
  obtain ⟨htu, hi, hd, hl⟩ := h
  have hs := strict_near hm ht (by positivity) (by positivity) htu
    (zero_lt_one.trans_le hx) hi hd hl
  filter_upwards [hpow.eventually_const_lt hP, hgain.eventually_const_lt hg,
    ht.eventually_lt_const htu, hs] with z hp hg' ht' h'
  have hm' : 0 < m z := mul_pos (pow_pos hg' 2) hp
  have hb := add_pos one_pos hm'
  have he := tangent_no_admissible hm' (mul_pos (pow_pos hg' 2) hb)
    ht' hx h'.1 h'.2.1 h'.2.2
  rw [mul_div_cancel_right₀ _ hb.ne'] at he
  exact ⟨hp, hg', he⟩

theorem symmetric_box (hp : 0 < P) (hg : 0 < g) (hp' : P ≤ P₀) (hg' : g ≤ g₀) :
    Box P₀ g₀ P P (g^2) (g^2) := by
  have hq := pow_le_pow_left₀ hg.le hg' 2
  have hm : g^2 * P ≤ P₀ * g₀^2 := by
    rw [mul_comm P₀]
    exact mul_le_mul hq hp' hp.le (sq_nonneg _)
  have hr : rho P (g^2) P (g^2) ≤ g₀^2 := by
    rw [rho, mul_div_cancel_right₀ _ (by positivity)]
    exact hq
  exact ⟨hp, hp, sq_nonneg _, sq_nonneg _, hm, hm, hr, hr⟩

/-- Membership in the certified mixture box, operational equality for
all channel signs, and failure of every two-level choice. -/
def Rectangle (P₀ g₀ ε : ℝ) : Prop :=
  ∀ P g : ℝ, P₀-ε < P → P ≤ P₀ → g₀-ε < g → g ≤ g₀ →
    0 < P ∧ 0 < g ∧ Box P₀ g₀ P P (g^2) (g^2) ∧
    (∀ a b : Bool, sumCapacity a b (g^2) (g^2) P P = TimeDivision.tinRate (g^2) (g^2) P P) ∧
    ¬ ∃ s L₂, 1 ≤ s ∧ admissible (g^2 * P) (g^2) s L₂

theorem Rectangle.shrink (h : Rectangle P₀ g₀ ε) (hd : δ ≤ ε) :
    Rectangle P₀ g₀ δ :=
  fun P g hP hP' hg hg' => h P g ((sub_le_sub_left hd P₀).trans_lt hP) hP'
    ((sub_le_sub_left hd g₀).trans_lt hg) hg'

private theorem rectangle_of_near
    (h : ∀ᶠ z : ℝ × ℝ in 𝓝 (P₀,g₀), 0 < z.1 ∧ 0 < z.2 ∧
      ¬ ∃ s L₂, 1 ≤ s ∧ admissible (z.2^2 * z.1) (z.2^2) s L₂)
    (hc : ∀ {P g : ℝ} (a b : Bool), Box P₀ g₀ P P (g^2) (g^2) →
      sumCapacity a b (g^2) (g^2) P P = TimeDivision.tinRate (g^2) (g^2) P P) :
    ∃ ε > 0, Rectangle P₀ g₀ ε := by
  obtain ⟨ε, he, hn⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨ε, he, ?_⟩
  intro P g hp hp' hg hg'
  have hd : dist (P,g) (P₀,g₀) < ε := by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨abs_lt.mpr (by constructor <;> linarith only [hp, hp', he]),
      abs_lt.mpr (by constructor <;> linarith only [hg, hg', he])⟩
  obtain ⟨hp₀, hg₀, hno⟩ := hn hd
  have hb := symmetric_box hp₀ hg₀ hp' hg'
  exact ⟨hp₀, hg₀, hb, fun a b => hc a b hb, hno⟩

/-- At the first corner, the tangent point is the initial level 1. -/
theorem one : ∃ ε > 0, Rectangle 1 0.5813 ε := by
  refine rectangle_of_near (exclusion_near (x := 1) (by norm_num) (by norm_num) le_rfl ?_)
    (fun a b => MatrixBoxes.corollary_one a b)
  obtain ⟨hi, hd, hl⟩ := Separation.one_bounds
  rw [show (0.5813:ℝ) = 5813/10000 by norm_num]
  exact ⟨by norm_num, hi, hd.trans (by norm_num), hl.trans (by norm_num)⟩

/-- At the second corner, tangency at 3/2 gives strict separation. -/
theorem ten : ∃ ε > 0, Rectangle 10 0.3821 ε := by
  refine rectangle_of_near (exclusion_near (x := 3/2) (by norm_num) (by norm_num)
    (by norm_num) ?_) (fun a b => MatrixBoxes.corollary_ten a b)
  obtain ⟨hi, hd, hl⟩ := Separation.ten_bounds
  rw [show (0.3821:ℝ) = 3821/10000 by norm_num]
  exact ⟨by norm_num, hi, hd.trans (by norm_num), hl.trans (by norm_num)⟩

/-- Second assertion of Corollary 1. The minimum of the two local radii
works for both half-open rectangles and both choices of each channel sign. -/
theorem rectangles : ∃ ε > 0, Rectangle 1 0.5813 ε ∧ Rectangle 10 0.3821 ε := by
  obtain ⟨u, hu, h₁⟩ := one
  obtain ⟨v, hv, h₂⟩ := ten
  exact ⟨min u v, lt_min hu hv, h₁.shrink (min_le_left _ _), h₂.shrink (min_le_right _ _)⟩

end
end TIN.Rectangles
