import TIN.Cost
import TIN.CostMono
import TIN.Rescale
import TIN.Weights

/-!
# Localization of near-optimal two-level comparisons

The sole asymptotic input is the uniform expansion on bounded boxes.
First move a putative power above d = 2 back to that face, relaxing the
noise level to one. Next truncate both auxiliary parameters at a common
bound. The first margin is nonnegative after either relaxation, whereas
the expansion rules out each outer face of the box.
-/

namespace TIN.Cost
noncomputable section

open Filter TwoLevels
open scoped Topology

variable {m n q a b L K : ℝ}

private theorem phi_div_le (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    Logarithmic.phi a / a ≤ Logarithmic.phi b / b := by
  have hb0 := ha.trans_le hab
  have h := Weights.phi_scale hb0 hb (div_pos ha hb0) ((div_le_one hb0).mpr hab)
  rw [div_mul_cancel₀ _ hb0.ne'] at h
  change Weights.phi a / a ≤ Weights.phi b / b
  rw [div_le_iff₀ ha]
  exact h.trans_eq (by ring)

private theorem integrable (hq : 0 < q) (ha : 0 < a) (hL : 0 < L) :
    IntervalIntegrable (Rescale.kernel q a L) MeasureTheory.volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  unfold Rescale.kernel
  refine ContinuousOn.div (f := fun v : ℝ => (1-v)*L) (g := fun v => (q+a*v)*(q+L+a*v))
    (by fun_prop) (by fun_prop) ?_
  intro v hv
  have hv0 := hv.1
  dsimp
  positivity

private theorem integral_le (hq : 0 < q) (ha : 0 < a) (hab : a ≤ b)
    (hL : 0 < L) (hLK : L ≤ K) :
    (∫ v : ℝ in 0..1, Rescale.kernel q b L v) ≤ ∫ v : ℝ in 0..1, Rescale.kernel q a K v := by
  have hb := ha.trans_le hab
  have hK := hL.trans_le hLK
  apply intervalIntegral.integral_mono_on zero_le_one (integrable hq hb hL) (integrable hq ha hK)
  intro x hx
  have hx0 := hx.1
  let w := q+a*x
  have hw : 0 < w := by unfold w; positivity
  have hfrac : L / (w*(w+L)) ≤ K / (w*(w+K)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_nonneg (sq_nonneg w) (sub_nonneg.mpr hLK)]
  have h' : L / ((q+b*x)*(q+b*x+L)) ≤ L / (w*(w+L)) := by
    unfold w
    gcongr
  have h := mul_le_mul_of_nonneg_left (h'.trans hfrac) (sub_nonneg.mpr hx.2)
  simpa only [w, Rescale.kernel, ← mul_div_assoc, add_right_comm q L, add_right_comm q K] using h

/-- At noise level one and fixed squared cross gain, the sign of the first
margin is preserved when reducing interference power, for fixed L₂.
No positivity hypothesis on the second margin is required. -/
theorem first_at_one_down (hn : 0 < n) (hnm : n ≤ m) (hq : 0 < q)
    (hτ : q*(m+1) < 1) (hL : L < 1)
    (h : 0 ≤ margin m q 1 1 (first (ratio m q) L)) :
    0 ≤ margin n q 1 1 (first (ratio n q) L) := by
  have hm := hn.trans_le hnm
  have hp : n/(n+1) ≤ m/(m+1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hnm]
  have hx : ratio m q ≤ ratio n q := by
    rw [ratio, ratio, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hnm]
  have hpos : 0 < first (ratio m q) L :=
    mul_pos (sub_pos.mpr (ratio_gt_one hm hq le_rfl hτ)) (sub_pos.mpr hL)
  have hle : first (ratio m q) L ≤ first (ratio n q) L :=
    mul_le_mul_of_nonneg_right (sub_le_sub_right hx 1) (sub_nonneg.mpr hL.le)
  have hn' : 0 < n/(n+1) := by positivity
  have hb := phi_div_le hn' hp (by rw [div_lt_one (by positivity)]; linarith)
  have hi := integral_le hq hn' hp hpos hle
  have hh := div_nonneg (mul_nonneg (show 0 ≤ m+q*(m+1) by positivity) h)
    (show 0 ≤ m*(m/(m+1)) by positivity)
  rw [Rescale.rescale hm hq zero_lt_one zero_lt_one hpos] at hh
  have hh' := hh.trans (sub_le_sub hi hb)
  rw [← Rescale.rescale hn hq zero_lt_one zero_lt_one (hpos.trans_le hle),
    le_div_iff₀ (mul_pos hn hn'), zero_mul] at hh'
  exact nonneg_of_mul_nonneg_right hh' (by positivity)

variable {g P s : ℝ}

/-- Only this fixed collection of small-g conditions is used when
truncating the parameters. -/
private theorem eventually_ready :
    ∀ᶠ g : ℝ in 𝓝[>] 0, 0 < g ∧ 0 < r g ∧ 0 < h g ∧
      r g < C ∧ 0 < trial g 2 := by
  have hg : Tendsto (fun g : ℝ => g) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hl : Tendsto (fun g => g * Λ g) (𝓝[>] 0) (𝓝 0) := by
    simpa [Λ, one_div, Real.log_inv, mul_comm] using
      (tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one).neg
  have hr : Tendsto r (𝓝[>] 0) (𝓝 0) := by simpa using! hl.sqrt
  have hc : Tendsto center (𝓝[>] 0) (𝓝 C) := by
    change Tendsto (fun g => C - g * (Λ g + 3/2)) _ _
    simpa [mul_add] using
      (tendsto_const_nhds (x := C)).sub (hl.add (hg.mul_const (3/2)))
  filter_upwards [eventually_mem_nhdsWithin, hg.eventually_lt_const zero_lt_one,
    hr.eventually_lt_const C_pos, hc.eventually_const_lt C_pos] with g hg₀ hg₁ hr₁ hc₀
  change 0 < g at hg₀
  have hl₀ : 0 < Λ g := Real.log_pos ((one_lt_div hg₀).mpr hg₁)
  have hr₀ : 0 < r g := Real.sqrt_pos_of_pos (mul_pos hg₀ hl₀)
  have hh := mul_pos hg₀ hr₀
  refine ⟨hg₀, hr₀, hh, hr₁, ?_⟩
  exact div_pos (add_pos hc₀ (mul_pos (by norm_num) hh)) (pow_pos hg₀ 3)

/-- A first margin with nonnegative sign cannot lie on any of the three
outer faces of the bounded box. -/
private theorem inside_box (he : UniformExpansion) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ P s L : ℝ, Domain g P s L →
      -2 ≤ d g P → d g P ≤ 2 → u g s ≤ 8 → v g L ≤ 8 →
      0 ≤ margin (g^2*P) (g^2) s 1 (first (ratio (g^2*P) (g^2)) L) →
      d g P < 2 ∧ u g s < 8 ∧ v g L < 8 := by
  obtain ⟨e, he₀, heq⟩ := he 8 (by norm_num)
  filter_upwards [eventually_ready, heq, he₀.eventually_lt_const zero_lt_one]
    with g ⟨_, hr, hh, _, _⟩ hE hε P s L ht hd₀ hd₁ hu hv hm
  have hF : 0 ≤ F g P s L :=
    div_nonneg (mul_nonneg C_pos.le hm) (by positivity)
  have hu₀ : 0 ≤ u g s :=
    div_nonneg (mul_nonneg (zero_le_one.trans ht.2.1) hr.le) C_pos.le
  have hv₀ : 0 ≤ v g L := mul_nonneg C_pos.le (div_nonneg ht.2.2.2.1.le hh.le)
  have hd : |d g P| ≤ 8 := abs_le.mpr ⟨by linarith only [hd₀], by linarith only [hd₁]⟩
  have h := (abs_le.mp (hE _ _ _ ht hd hu hv).1).2.trans_lt hε
  exact ⟨by linarith only [hF,h,hu₀,hv₀], by linarith only [hF,h,hd₀,hv₀],
    by linarith only [hF,h,hd₀,hu₀]⟩

/-- At small gains the rescaled power and both comparison parameters all
lie in a common bounded box for every feasible choice with d ≥ −2. -/
theorem localized_of_uniform (he : UniformExpansion) : Localized := by
  refine ⟨8, by norm_num, ?_⟩
  filter_upwards [eventually_ready, inside_box he] with g ⟨hg,hr,hh,hrC,ht⟩
    hbox P s L hfeas hd
  obtain ⟨hP,hs,hτ,hL,hL₁,hmargin,_⟩ := hfeas
  have hq := pow_pos hg 2
  have hm := mul_pos hq hP
  have hC := C_pos
  let A := 8*C/r g
  let B := 8/C*h g
  have hA : 1 ≤ A := (one_le_div hr).mpr (by linarith only [hrC, hC])
  have hB : 0 < B := by unfold B; positivity
  have hua : u g A = 8 := by unfold u A; field_simp
  have hvb : v g B = 8 := by unfold v B; field_simp
  have hu_mono : Monotone (u g) := by
    intro x y hxy
    unfold u
    gcongr
  have hv_mono : Monotone (v g) := by
    intro x y hxy
    unfold v
    gcongr
  let L' := min L B
  have hL' : 0 < L' := lt_min hL hB
  have hL'L : L' ≤ L := min_le_left _ _
  have hL'₁ := hL'L.trans_lt hL₁
  have hv : v g L' ≤ 8 := (hv_mono (min_le_right L B)).trans_eq hvb
  have hfirst {w : ℝ} (hw : 1 ≤ w) (hws : w ≤ s) :=
    CostMono.relax hm hq hw hws hτ hL'.le hL'L hL₁ hmargin
  have hcut {w : ℝ} (hws : w ≤ s) : g^2 * (g^2 * P + w) < 1 :=
    (mul_le_mul_of_nonneg_left (add_le_add_right hws _) hq.le).trans_lt hτ
  have hd' : d g P ≤ 2 := by
    by_contra! hlarge
    let P' := trial g 2
    have hPP : P' ≤ P := by
      rw [d, lt_div_iff₀ hh] at hlarge
      unfold P' trial
      rw [div_le_iff₀ (pow_pos hg 3), mul_comm P]
      linarith only [hlarge]
    have hEq : d g P' = 2 := by
      unfold P' d trial
      rw [mul_div_cancel₀ _ (pow_pos hg 3).ne', add_sub_cancel_left,
        mul_div_cancel_right₀ _ hh.ne']
    have hmn := mul_le_mul_of_nonneg_left hPP hq.le
    have hτ' := hcut hs
    have hdom : Domain g P' 1 L' :=
      ⟨ht, le_rfl, (mul_le_mul_of_nonneg_left (add_le_add_left hmn 1) hq.le).trans_lt hτ',
       hL',hL'₁⟩
    have hf := first_at_one_down (mul_pos hq ht) hmn hq hτ' hL'₁ (hfirst le_rfl hs)
    have hf' := hbox _ _ _ hdom (by rw [hEq]; norm_num) hEq.le
      ((hu_mono hA).trans_eq hua) hv hf
    exact hf'.1.ne hEq
  let s' := min s A
  have hs' : 1 ≤ s' := le_min hs hA
  have hss : s' ≤ s := min_le_left _ _
  have hu : u g s' ≤ 8 := (hu_mono (min_le_right s A)).trans_eq hua
  have hdom : Domain g P s' L' := ⟨hP,hs',hcut hss,hL',hL'₁⟩
  obtain ⟨_,hu',hv'⟩ := hbox _ _ _ hdom hd hd' hu hv (hfirst hs' hss)
  have hsA : s ≤ A := le_of_not_gt fun h => hu'.ne (by
    rw [show s' = A from min_eq_right h.le, hua])
  have hLB : L ≤ B := le_of_not_gt fun h => hv'.ne (by
    rw [show L' = B from min_eq_right h.le, hvb])
  exact ⟨abs_le.mpr ⟨by linarith only [hd], by linarith only [hd']⟩,
    (hu_mono hsA).trans_eq hua, (hv_mono hLB).trans_eq hvb⟩

end
end TIN.Cost

