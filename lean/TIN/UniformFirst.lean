import TIN.CostFirst

/-!
# Uniform expansion of the first comparison

Fix a compact interval in the positive c-axis. After extraction of a
subsequence the three parameters c, a, b have finite limits and the
limit of c is positive. We use the same cancellation as in CostFirst,
keeping the full dependence on c in both the leading term and the
coefficient of a. The proof allows the relaxed endpoint b = 0 throughout.
-/

namespace TIN.Cost

open Filter Real TwoLevels
open scoped Topology
noncomputable section

namespace FirstExpansion

variable {g c a b : ℕ → ℝ} {d α β : ℝ}

/-- A normalized logarithmic increment has the same limit as the
normalized linear increment at one. -/
private theorem log_ratio {x w : ℕ → ℝ} {l : ℝ} (hx : Tendsto x atTop (𝓝 1))
    (hw : ∀ᶠ i in atTop, 0 < w i)
    (he : Tendsto (fun i => (x i - 1) / w i) atTop (𝓝 l)) :
    Tendsto (fun i => Real.log (x i) / w i) atTop (𝓝 l) := by
  have hlo := he.div hx one_ne_zero
  rw [div_one] at hlo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo he ?_ ?_
  · filter_upwards [hx.eventually_const_lt zero_lt_one, hw] with i hi hwi
    rw [Pi.div_apply, div_right_comm, sub_div, div_self hi.ne', one_div]
    exact div_le_div_of_nonneg_right (Real.one_sub_inv_le_log_of_pos hi) hwi.le
  · filter_upwards [hx.eventually_const_lt zero_lt_one, hw] with i hi hwi
    exact div_le_div_of_nonneg_right (Real.log_le_sub_one_of_pos hi) hwi.le

private theorem z_linear {g c b : ℝ} (hg : 0 < g) (hr : 0 < r g) (hc : 0 < c) :
    (Z g c (b*h g) - 1) / h g =
      c*g*b + (1-b*h g)*(g/r g)*(((c*g-1)*(c+g)-c)/(c+g^2*(c+g))) - b := by
  rw [Z, first, ratio, h]
  field_simp
  ring

private theorem z_limits (hg : Tendsto g atTop (𝓝[>] 0)) (hd : 0 < d)
    (hc : Tendsto c atTop (𝓝 d)) (hb : Tendsto b atTop (𝓝 β)) :
    let z := fun i => Z (g i) (c i) (b i * h (g i))
    Tendsto z atTop (𝓝 1) ∧
    Tendsto (fun i => (z i - 1)/h (g i)) atTop (𝓝 (-β)) ∧
    Tendsto (fun i => Real.log (z i)/h (g i)) atTop (𝓝 (-β)) := by
  intro z
  have hg0 := (tendsto_nhdsWithin_iff.mp hg).1
  obtain ⟨hr, _, _, hgr, hp⟩ := scale_limits hg
  have hh := hg0.mul hr
  rw [zero_mul] at hh
  have hcg := hc.mul hg0
  rw [mul_zero] at hcg
  have hfrac := (((hcg.sub_const 1).mul (hc.add hg0)).sub hc).div
    (hc.add ((hg0.pow 2).mul (hc.add hg0))) (by simpa using hd.ne')
  have he : Tendsto (fun i => (z i - 1)/h (g i)) atTop (𝓝 (-β)) := by
    have hlim := ((hcg.mul hb).add ((((tendsto_const_nhds (x := (1:ℝ))).sub
      (hb.mul hh)).mul hgr).mul hfrac)).sub hb
    simp only [mul_zero, zero_mul, add_zero, zero_sub] at hlim
    refine hlim.congr' ?_
    filter_upwards [hp,hc.eventually_const_lt hd] with i hi hi'
    exact (z_linear hi.1 hi.2.1 hi').symm
  have hhpos : ∀ᶠ i in atTop, 0 < h (g i) := hp.mono fun _ hi => mul_pos hi.1 hi.2.1
  have hz : Tendsto z atTop (𝓝 1) := by
    have ht := (he.mul hh).add_const 1
    rw [mul_zero, zero_add] at ht
    refine ht.congr' ?_
    filter_upwards [hhpos] with i hi
    change (z i - 1) / h (g i) * h (g i) + 1 = z i
    rw [div_mul_cancel₀ _ hi.ne', sub_add_cancel]
  exact ⟨hz, he, log_ratio hz hhpos he⟩

private def base (g c : ℝ) := 1 - 2*Real.log c - 2*g/c*(Real.log (c/g)+1)

private def tau (g c a : ℝ) := g*(c + g/r g*a)

private def variance (g c a z : ℝ) := z*(1 + g/r g*a/c)

/-- The contribution of the small variance and the correction caused by
the denominator m + τ vanish at the required scale. -/
private theorem tau_limits (hg : Tendsto g atTop (𝓝[>] 0)) (hd : 0 < d)
    (hc : Tendsto c atTop (𝓝 d)) (ha : Tendsto a atTop (𝓝 α)) :
    let t := fun i => tau (g i) (c i) (a i)
    Tendsto t atTop (𝓝 0) ∧
    Tendsto (fun i => t i*(Real.log (c i/g i) - Real.log (t i) + 1 - base (g i) (c i)) /
      r (g i)) atTop (𝓝 0) := by
  intro t
  have hg0 := (tendsto_nhdsWithin_iff.mp hg).1
  obtain ⟨hr, _, _, hgr, hp⟩ := scale_limits hg
  have hca := hc.add (hgr.mul ha)
  rw [zero_mul,add_zero] at hca
  have ht := hg0.mul hca
  rw [zero_mul] at ht
  refine ⟨ht, ?_⟩
  have hlog := hc.log hd.ne'
  have hb : Tendsto (fun i => base (g i) (c i)) atTop (𝓝 (1-2*Real.log d)) := by
    have h0 := ((hg0.mul (hlog.add_const 1)).add ((hr.pow 2))).const_mul 2
    have hlim := ((tendsto_const_nhds (x := (1:ℝ))).sub (hlog.const_mul 2)).sub
      (h0.div hc hd.ne')
    simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero, mul_zero, zero_div, sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [hc.eventually_const_lt hd, hp] with i hci hi
    simp only [Pi.div_apply, base, Real.log_div hci.ne' hi.1.ne', hi.2.2, Λ, one_div, Real.log_inv]
    ring
  have hmain := hgr.mul (((hlog.sub (hca.log hd.ne')).add_const 1).sub hb)
  have hlim := hca.mul (hmain.add (hr.const_mul 2))
  simp only [zero_mul, mul_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hc.eventually_const_lt hd, hca.eventually_const_lt hd, hp] with i hci hti hi
  have hgp := hi.1
  have hrp := hi.2.1
  unfold t tau
  rw [Real.log_div hci.ne' hgp.ne', Real.log_mul hgp.ne' hti.ne']
  have he := hi.2.2
  rw [Λ, one_div, Real.log_inv] at he
  field_simp
  rw [he]
  ring

private theorem variance_limits {z : ℕ → ℝ}
    (hg : Tendsto g atTop (𝓝[>] 0)) (hd : 0 < d)
    (hc : Tendsto c atTop (𝓝 d)) (ha : Tendsto a atTop (𝓝 α))
    (hz : Tendsto z atTop (𝓝 1))
    (hz' : Tendsto (fun i => (z i - 1)/h (g i)) atTop (𝓝 (-β))) :
    let V := fun i => variance (g i) (c i) (a i) (z i)
    Tendsto V atTop (𝓝 1) ∧
    Tendsto (fun i => (V i*Real.log (V i) - (V i - 1)*(Real.log (c i/g i)+1)) /
      r (g i)) atTop (𝓝 (-(α/d))) := by
  intro V
  have hg0 := (tendsto_nhdsWithin_iff.mp hg).1
  obtain ⟨hr, _, hgr2, hgr, hp⟩ := scale_limits hg
  have hv : Tendsto V atTop (𝓝 1) := by
    simpa only [V, variance, Pi.div_apply, zero_mul, zero_div, add_zero, mul_one] using
      hz.mul ((tendsto_const_nhds (x := (1:ℝ))).add ((hgr.mul ha).div hc hd.ne'))
  refine ⟨hv, ?_⟩
  have hza := (hz.mul ha).div hc hd.ne'
  have hv' : Tendsto (fun i => (V i - 1) / r (g i)) atTop (𝓝 0) := by
    have hlim := (hz'.mul hg0).add (hgr2.mul hza)
    rw [mul_zero, zero_mul, zero_add] at hlim
    refine hlim.congr' ?_
    filter_upwards [hc.eventually_const_lt hd,hp] with i hi hip
    have hgp := hip.1
    have hrp := hip.2.1
    simp only [Pi.div_apply, V, variance, h]
    field_simp
    ring
  have hl : Tendsto (fun i => (V i - 1)*Λ (g i)/r (g i)) atTop (𝓝 (α/d)) := by
    have hlim := (hz'.mul (hr.pow 2)).add hza
    rw [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add, one_mul] at hlim
    refine hlim.congr' ?_
    filter_upwards [hc.eventually_const_lt hd,hp] with i hi hip
    have hgp := hip.1
    have hrp := hip.2.1
    simp only [Pi.div_apply, V, variance, h]
    rw [show Λ (g i) = r (g i)^2/g i from (eq_div_iff hgp.ne').mpr
      (by rw [hip.2.2, mul_comm])]
    field_simp
    ring
  have hlog := log_ratio hv (hp.mono fun _ hi => hi.2.1) hv'
  have hlim := ((hv.mul hlog).sub (hv'.mul ((hc.log hd.ne').add_const 1))).sub hl
  rw [mul_zero, zero_mul, sub_zero, zero_sub] at hlim
  refine hlim.congr' ?_
  filter_upwards [hc.eventually_const_lt hd,hp] with i hi hip
  rw [Real.log_div hi.ne' hip.1.ne', Λ, one_div, Real.log_inv]
  ring

private theorem er_limit {t : ℕ → ℝ} {t₀ : ℝ}
    (hg : Tendsto g atTop (𝓝[>] 0)) (hd : 0 < d)
    (hc : Tendsto c atTop (𝓝 d)) (ht : Tendsto t atTop (𝓝 t₀))
    (htp : ∀ᶠ i in atTop, 0 < t i) :
    Tendsto (fun i => CostM.er (c i/g i) (t i)/r (g i)) atTop (𝓝 0) := by
  obtain ⟨_, _, _, hgr, hp⟩ := scale_limits hg
  have upper := ((ht.pow 2).div hc hd.ne').mul hgr
  rw [mul_zero] at upper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper ?_ ?_
  · filter_upwards [hc.eventually_const_lt hd, hp, htp] with i hi hip ti
    exact div_nonneg (CostM.er_pos (div_pos hi hip.1) ti).le hip.2.1.le
  · filter_upwards [hc.eventually_const_lt hd, hp, htp] with i hi hip ti
    refine le_trans (div_le_div_of_nonneg_right
      (le_trans (le_abs_self _) (CostM.er_le (div_pos hi hip.1) ti)) hip.2.1.le) ?_
    apply le_of_eq
    simp only [Pi.div_apply, div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring

/-- Splitting the numerator before estimating any of its terms keeps the
cancellation between the two large logarithms exact. -/
private theorem split {g c a b : ℝ}
    (hg : 0 < g) (hr : 0 < r g) (hc : 0 < c) (ha : 0 < a)
    (hz : 0 < Z g c (b*h g)) :
    let m := c/g
    let t := tau g c a
    let z := Z g c (b*h g)
    let V := variance g c a z
    (c * (Real.log z/h g) +
      t*(Real.log m - Real.log t + 1 - base g c)/r g +
      (V*Real.log V - (V-1)*(Real.log m+1))/r g +
      (CostM.er m t/r g - CostM.er m V/r g - CostM.er m 1/r g)) / (c+g*t) =
    (margin m (g^2) (a/r g) 1 (first (ratio m (g^2)) (b*h g)) - base g c)/h g := by
  intro m t z V
  have hm : 0 < m := div_pos hc hg
  have ht : 0 < t := by unfold t tau; positivity
  have hv : 0 < V := by unfold V variance z; positivity
  have ht' : g^2 * (m + a/r g) = t := by unfold m t tau; field_simp
  have hv' : (g^2 + first (ratio m (g^2)) (b*h g))*(m+a/r g) = V := by
    unfold m V variance z Z
    generalize first _ _ = y
    field_simp
  have hlog : Real.log V = Real.log z + Real.log t - (Real.log c + Real.log g) := by
    rw [show V = z*t/(c*g) by unfold V variance t tau; field_simp,
      Real.log_div (mul_pos hz ht).ne' (mul_pos hc hg).ne',
      Real.log_mul hz.ne' ht.ne', Real.log_mul hc.ne' hg.ne']
  rw [margin, ht', hv', CostM.expand hm ht, CostM.expand hm hv, CostM.expand hm zero_lt_one,
    show m+t = (c+g*t)/g by unfold m; field_simp, base, hlog, Real.log_one,
    show Real.log m = Real.log c - Real.log g from Real.log_div hc.ne' hg.ne']
  unfold m h
  field_simp
  ring

private theorem sequence (hg : Tendsto g atTop (𝓝[>] 0)) (hd : 0 < d)
    (hc : Tendsto c atTop (𝓝 d)) (ha : Tendsto a atTop (𝓝 α))
    (hb : Tendsto b atTop (𝓝 β)) (hap : ∀ᶠ i in atTop, 0 < a i) :
    Tendsto (fun i => (margin (c i/g i) (g i^2) (a i/r (g i)) 1
      (first (ratio (c i/g i) (g i^2)) (b i*h (g i))) -
      (base (g i) (c i) - h (g i)*(b i+a i/c i^2))) / h (g i)) atTop (𝓝 0) := by
  let t := fun i => tau (g i) (c i) (a i)
  have hg0 := (tendsto_nhdsWithin_iff.mp hg).1
  obtain ⟨_, _, _, _, hp⟩ := scale_limits hg
  obtain ⟨hz, hz', hzlog⟩ := z_limits hg hd hc hb
  obtain ⟨ht, ht'⟩ := tau_limits hg hd hc ha
  obtain ⟨hv, hv'⟩ := variance_limits hg hd hc ha hz hz'
  have htp : ∀ᶠ i in atTop, 0 < t i := by
    filter_upwards [hp, hap, hc.eventually_const_lt hd] with i hi hi' hi''
    exact mul_pos hi.1 (add_pos hi'' (mul_pos (div_pos hi.1 hi.2.1) hi'))
  have het := er_limit hg hd hc ht htp
  have hev := er_limit hg hd hc hv (hv.eventually_const_lt zero_lt_one)
  have he1 := er_limit hg hd hc (tendsto_const_nhds (x := (1:ℝ)))
    (Eventually.of_forall fun _ => zero_lt_one)
  have hnum := (((hc.mul hzlog).add ht').add hv').add ((het.sub hev).sub he1)
  have hden := hc.add (hg0.mul ht)
  rw [zero_mul,add_zero] at hden
  have hlim := (hnum.div hden hd.ne').add (hb.add (ha.div (hc.pow 2) (pow_ne_zero _ hd.ne')))
  rw [show (d*(-β)+0+ -(α/d)+(0-0-0))/d + (β+α/d^2) = 0 by field_simp; ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [hp, hap, hc.eventually_const_lt hd, hz.eventually_const_lt zero_lt_one]
    with i hi hi' hi'' hzi
  simp only [Pi.div_apply]
  rw [split hi.1 hi.2.1 hi'' hi' hzi]
  have hh : 0 < h (g i) := mul_pos hi.1 hi.2.1
  rw [sub_sub_eq_add_sub, add_sub_right_comm, add_div, mul_div_cancel_left₀ _ hh.ne']

end FirstExpansion

/-- Equation (d1), uniformly on an arbitrary compact positive interval
of c and the full closed boxes for both rescaled parameters. -/
theorem uniform_first {cMin cMax K ε : ℝ} (hc : 0 < cMin) (_hK : 0 < K) (he : 0 < ε) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ c a b : ℝ, cMin ≤ c → c ≤ cMax → r g ≤ a → a ≤ K →
      0 ≤ b → b ≤ K →
      |(margin (c/g) (g^2) (a/r g) 1 (first (ratio (c/g) (g^2)) (b*h g)) -
        (1 - 2*Real.log c - 2*g/c*(Real.log (c/g)+1) - h g*(b+a/c^2))) / h g| < ε := by
  by_contra hbad
  obtain ⟨g, hg, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp hbad)
  push Not at hbad
  choose c a b hlo hup hra ha hb hb' hfail using hbad
  have hbox (i : ℕ) : (c i, a i, b i) ∈ Set.Icc cMin cMax ×ˢ
      (Set.Icc 0 K ×ˢ Set.Icc 0 K) :=
    ⟨⟨hlo i, hup i⟩, ⟨(Real.sqrt_nonneg _).trans (hra i), ha i⟩, hb i, hb' i⟩
  obtain ⟨x, hx, φ, hφ, hlim⟩ :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).tendsto_subseq
      (x := fun i => (c i,a i,b i)) hbox
  have hg' := hg.comp hφ.tendsto_atTop
  have hap : ∀ᶠ i in atTop, 0 < a (φ i) := by
    filter_upwards [hg'.eventually scale_pos_sq] with i hi
    exact hi.2.2.1.trans_le (hra (φ i))
  have hs := FirstExpansion.sequence hg' (hc.trans_le hx.1.1) hlim.fst_nhds
    hlim.snd_nhds.fst_nhds hlim.snd_nhds.snd_nhds hap
  obtain ⟨i, hi⟩ := (hs.abs.eventually_lt_const (by simpa using he : |(0:ℝ)| < ε)).exists
  exact (hfail (φ i)).not_gt hi

/-- Sequence form of the uniform bound. The three bounded parameters may
oscillate independently within the indicated intervals. -/
theorem first_log_limit {cMin cMax K : ℝ} (hc : 0 < cMin) (hK : 0 < K)
    {g c a b : ℕ → ℝ} (hg : Tendsto g atTop (𝓝[>] 0))
    (hb : ∀ᶠ i in atTop, cMin ≤ c i ∧ c i ≤ cMax ∧
      r (g i) ≤ a i ∧ a i ≤ K ∧ 0 ≤ b i ∧ b i ≤ K) :
    Tendsto (fun i => (margin (c i/g i) (g i^2) (a i/r (g i)) 1
      (first (ratio (c i/g i) (g i^2)) (b i*h (g i))) -
      (1 - 2*Real.log (c i) - 2*g i/c i*(Real.log (c i/g i)+1) -
       h (g i)*(b i+a i/c i^2))) / h (g i)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [hb, hg.eventually (uniform_first (cMax := cMax) hc hK he)]
    with i ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ hi
  rw [Real.dist_eq, sub_zero]
  exact hi _ _ _ h₁ h₂ h₃ h₄ h₅ h₆

end

end TIN.Cost
