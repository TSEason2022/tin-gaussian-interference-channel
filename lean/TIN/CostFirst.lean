import TIN.CostBase
import TIN.CostM
import TIN.CostScale
import TIN.CostZ

/-!
# First margin near the two-level power threshold

These estimates are sequential and require boundedness of the three
rescaled parameters, without any convergence assumption on them.
We work directly with the three terms M, retaining the cancellation
log(V/τ) = log z - log(cg). Here z = m(q+L₁), V = (q+L₁)(m+s)
and τ = q(m+s). This cancels the potentially large effect of s on
the leading logarithms before any asymptotic estimates are made.
-/

namespace TIN.Cost

open Filter Real TwoLevels Asymptotics
open scoped Topology
noncomputable section

local notation "𝓑" => (fun _ : ℕ => (1 : ℝ))

variable {g c z s L : ℕ → ℝ}

private theorem bounded_mul_zero {x y : ℕ → ℝ} (hx : x =O[atTop] 𝓑)
    (hy : Tendsto y atTop (𝓝 0)) : Tendsto (fun i => x i * y i) atTop (𝓝 0) := by
  have h : (fun i => x i * y i) =O[atTop] y := by
    simpa only [one_mul] using hx.mul (isBigO_refl y atTop)
  exact h.trans_tendsto hy

private theorem log_small {x w : ℕ → ℝ} (hx : Tendsto x atTop (𝓝 1))
    (hw : ∀ᶠ i in atTop, 0 < w i)
    (h : Tendsto (fun i => (x i - 1) / w i) atTop (𝓝 0)) :
    Tendsto (fun i => Real.log (x i) / w i) atTop (𝓝 0) := by
  have hl := h.div hx one_ne_zero
  rw [zero_div] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl h ?_ ?_
  · filter_upwards [hx.eventually_const_lt zero_lt_one, hw] with i hi hiw
    have hlog := Real.one_sub_inv_le_log_of_pos hi
    rw [Pi.div_apply, div_right_comm, sub_div, div_self hi.ne', one_div]
    exact div_le_div_of_nonneg_right hlog hiw.le
  · filter_upwards [hx.eventually_const_lt zero_lt_one, hw] with i hi hiw
    exact div_le_div_of_nonneg_right (Real.log_le_sub_one_of_pos hi) hiw.le

private theorem tau_limit
    (hg : Tendsto g atTop (𝓝 0))
    (hr : Tendsto (fun i => r (g i)) atTop (𝓝 0))
    (hg1 : Tendsto (fun i => g i / r (g i)) atTop (𝓝 0))
    (hp : ∀ᶠ i in atTop, 0 < g i ∧ 0 < r (g i) ∧ r (g i)^2 = g i * Λ (g i))
    (hc : Tendsto c atTop (𝓝 C))
    (hs : (fun i => s i * r (g i)) =O[atTop] 𝓑) :
    let τ := fun i => g i * (c i + g i*s i)
    Tendsto τ atTop (𝓝 0) ∧
      Tendsto (fun i => τ i*(Real.log (c i/g i) - Real.log (τ i) + 1)/r (g i)) atTop (𝓝 0) := by
  have hs0 : Tendsto (fun i => g i*s i) atTop (𝓝 0) := by
    refine (bounded_mul_zero hs hg1).congr' ?_
    filter_upwards [hp] with i hi
    have hrp := hi.2.1
    field_simp
  have ht := hc.add hs0
  rw [add_zero] at ht
  have htau := hg.mul ht
  rw [zero_mul] at htau
  refine ⟨htau,?_⟩
  have hmain := hg1.mul (((hc.log C_pos.ne').sub (ht.log C_pos.ne')).add
    (tendsto_const_nhds (x := 1)))
  have hlim := ht.mul (hmain.add (hr.const_mul 2))
  simp only [zero_mul, mul_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hc.eventually_const_lt C_pos, ht.eventually_const_lt C_pos, hp] with i hc' ht' hi
  have hgp := hi.1
  have hrp := hi.2.1
  rw [Real.log_div hc'.ne' hgp.ne', Real.log_mul hgp.ne' ht'.ne']
  have he := hi.2.2
  rw [Λ, one_div, Real.log_inv] at he
  field_simp
  linarith only [he]

private theorem V_limit
    (hg : Tendsto g atTop (𝓝 0))
    (hr : Tendsto (fun i => r (g i)) atTop (𝓝 0))
    (hg2 : Tendsto (fun i => g i / r (g i)^2) atTop (𝓝 0))
    (hp : ∀ᶠ i in atTop, 0 < g i ∧ 0 < r (g i) ∧ r (g i)^2 = g i * Λ (g i))
    (hc : Tendsto c atTop (𝓝 C))
    (hs : (fun i => s i * r (g i)) =O[atTop] 𝓑)
    (hz : Tendsto z atTop (𝓝 1))
    (hz' : (fun i => (z i - 1) / h (g i)) =O[atTop] 𝓑) :
    let V := fun i => z i*(1 + g i*s i/c i)
    Tendsto V atTop (𝓝 1) ∧
      Tendsto (fun i => V i*Real.log (V i)/r (g i) + u (g i) (s i) -
        (V i - 1)*(Real.log (c i/g i) + 1)/r (g i)) atTop (𝓝 0) := by
  let V := fun i => z i*(1 + g i*s i/c i)
  have hzc := hz.div hc C_pos.ne'
  change Tendsto (fun i => z i / c i) atTop (𝓝 (1/C)) at hzc
  have ha : Tendsto (fun i => (V i - 1) / r (g i)) atTop (𝓝 0) := by
    have h0 := (bounded_mul_zero hz' hg).add ((bounded_mul_zero hs hg2).mul hzc)
    rw [zero_mul, add_zero] at h0
    refine h0.congr' ?_
    filter_upwards [hc.eventually_const_lt C_pos,hp] with i hi hip
    have hgp := hip.1
    have hrp := hip.2.1
    unfold V h
    field_simp
    ring
  have hv : Tendsto V atTop (𝓝 1) := by
    have h0 := (ha.mul hr).add (tendsto_const_nhds (x := 1))
    rw [zero_mul, zero_add] at h0
    refine h0.congr' ?_
    filter_upwards [hp] with i hi
    rw [div_mul_cancel₀ _ hi.2.1.ne', sub_add_cancel]
  refine ⟨hv,?_⟩
  have hb : Tendsto (fun i => (V i - 1)*Λ (g i) / r (g i) - u (g i) (s i))
      atTop (𝓝 0) := by
    have h1 := hzc.sub (tendsto_const_nhds (x := 1/C))
    rw [sub_self] at h1
    have h2 := hr.pow 2
    rw [zero_pow (by decide : 2 ≠ 0)] at h2
    have h0 := (bounded_mul_zero hz' h2).add (bounded_mul_zero hs h1)
    rw [add_zero] at h0
    refine h0.congr' ?_
    filter_upwards [hc.eventually_const_lt C_pos,hp] with i hi hip
    have hgp := hip.1
    have hrp := hip.2.1
    have hCp := C_pos
    unfold V h u
    rw [show Λ (g i) = r (g i)^2/g i from (eq_div_iff hgp.ne').mpr
      (by rw [hip.2.2, mul_comm])]
    field_simp
    ring
  have hl := log_small hv (hp.mono fun _ h => h.2.1) ha
  have hlim := ((hv.mul hl).sub hb).sub
    (ha.mul ((hc.log C_pos.ne').add (tendsto_const_nhds (x := 1))))
  simp only [zero_mul, mul_zero, sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hc.eventually_const_lt C_pos,hp] with i hi hip
  change V i * _ - _ - _ = V i * Real.log (V i) / r (g i) + _ - (V i - 1)*_ / _
  rw [Real.log_div hi.ne' hip.1.ne', Λ, one_div, Real.log_inv]
  ring


/-- Remainder in the large-m expression for M, in units of r. -/
private def errorM (m t ρ : ℝ) := (M m t -
    (m*(Real.log m - Real.log t - 1) + t*(Real.log m - Real.log t + 1))) / ρ

private def raw (m τ V ρ : ℝ) := (M m τ - M m V - M m 1) / (2*ρ)

private theorem split_raw {g c z s L P : ℝ}
    (hg : 0 < g) (hc : 0 < c) (hz : 0 < z) (hs : 0 < s) (hr : 0 < r g) :
    let m := c / g
    let τ := g * (c + g*s)
    let V := z*(1 + g*s/c)
    (c*(1 - 2*Real.log c) - 2*g*(Real.log m + 1))/(2*h g) + d g P +
      ((c*((Real.log z + L)/h g) + L/h g*(C-c)) +
       τ*(Real.log m - Real.log τ + 1)/r g +
       (V*Real.log V/r g + u g s - (V-1)*(Real.log m + 1)/r g) +
       (errorM m τ (r g) - errorM m V (r g) - errorM m 1 (r g))) / 2 =
      raw m τ V (r g) + d g P + (u g s + v g L) / 2 := by
  intro m τ V
  have hτ : 0 < τ := by unfold τ; positivity
  have he : V = z*τ/(c*g) := by unfold V τ; field_simp
  have hlog : Real.log V = Real.log z + Real.log τ - (Real.log c + Real.log g) := by
    rw [he, Real.log_div (by positivity) (by positivity), Real.log_mul hz.ne' hτ.ne',
      Real.log_mul hc.ne' hg.ne']
  unfold raw errorM v h
  rw [hlog, Real.log_one, show Real.log m = Real.log c - Real.log g from
    Real.log_div hc.ne' hg.ne']
  unfold m
  field_simp
  ring

private theorem F_factor {g P s L : ℝ} (hg : 0 < g) (hP : 0 < P) (hs : 0 < s) (hr : 0 < r g) :
    let c := g^3 * P
    let z := Z g c L
    let τ := g * (c + g*s)
    let V := z*(1 + g*s/c)
    F g P s L = C / (c + g*τ) * raw (c/g) τ V (r g) := by
  intro c z τ V
  have hc : 0 < c := by unfold c; positivity
  have hm : g^2 * P = c/g := by unfold c; field_simp
  have ht : g^2 * (c/g+s) = τ := by unfold τ; field_simp
  have hv : (g^2 + first (ratio (c/g) (g^2)) L) * (c/g+s) = V := by
    unfold V z Z
    generalize first _ _ = a
    field_simp
  unfold F
  dsimp only
  rw [hm, margin, ht, hv, show c/g+τ = (c+g*τ)/g by field_simp]
  unfold raw h
  have hτ : 0 < τ := by unfold τ; positivity
  field_simp


private theorem raw_limit {P : ℕ → ℝ} {K : ℝ}
    (hg : Tendsto g atTop (𝓝[>] 0))
    (hb : ∀ᶠ i in atTop, |d (g i) (P i)| ≤ K)
    (hs : (fun i => s i * r (g i)) =O[atTop] 𝓑)
    (hsp : ∀ᶠ i in atTop, 0 < s i)
    (hL : (fun i => L i / h (g i)) =O[atTop] 𝓑) :
    let c := fun i => g i^3*P i
    let z := fun i => Z (g i) (c i) (L i)
    let τ := fun i => g i * (c i + g i*s i)
    let V := fun i => z i*(1 + g i*s i/c i)
    Tendsto τ atTop (𝓝 0) ∧
      Tendsto (fun i => raw (c i/g i) (τ i) (V i) (r (g i)) + d (g i) (P i) +
        (u (g i) (s i) + v (g i) (L i))/2) atTop (𝓝 0) := by
  intro c z τ V
  have hc : Tendsto c atTop (𝓝 C) := c_limit hg hb
  have hg0 := tendsto_nhdsWithin_iff.mp hg |>.1
  obtain ⟨hr, _, hg2, hg1, hp⟩ := scale_limits hg
  obtain ⟨hz, hz', hz0⟩ := Z_limit hg hr hg1 (hp.mono fun _ hi => hi.2.1) hc hL
  obtain ⟨ht, ht0⟩ := tau_limit hg0 hr hg1 hp hc hs
  obtain ⟨hv, hv0⟩ := V_limit hg0 hr hg2 hp hc hs hz hz'
  refine ⟨ht, ?_⟩
  have hτp : ∀ᶠ i in atTop, 0 < τ i := by
    filter_upwards [hp,hsp,hc.eventually_const_lt C_pos] with i hi hi' hc'
    have hgp := hi.1
    unfold τ
    positivity
  have hmt := M_limit hg hg1 hc ht hτp
  have hmv := M_limit hg hg1 hc hv (hv.eventually_const_lt zero_lt_one)
  have hm1 := M_limit hg hg1 hc (tendsto_const_nhds (x := (1:ℝ)))
    (Eventually.of_forall fun _ => zero_lt_one)
  have he := (hmt.sub hmv).sub hm1
  have hec := (tendsto_const_nhds (x := C)).sub hc
  rw [sub_self] at hec
  have hez := (hc.mul hz0).add (bounded_mul_zero hL hec)
  have hb0 := base_limit hg hb
  have hall := hb0.add ((((hez.add ht0).add hv0).add he).div_const 2)
  simp only [mul_zero, add_zero, sub_zero, zero_div] at hall
  refine hall.congr' ?_
  filter_upwards [hp,hsp,hc.eventually_const_lt C_pos,hz.eventually_const_lt zero_lt_one]
    with i hi hi' hc' hz'
  exact split_raw (L := L i) (P := P i) hi.1 hc' hz' hi' hi.2.1

/-- The first local expansion in Appendix C, in the units of the
optimization problem. The bounded parameters may oscillate independently. -/
theorem first_sequence (K : ℝ) (_hK : 0 < K) (g P s L : ℕ → ℝ)
    (hg : Tendsto g atTop (𝓝[>] 0))
    (hb : ∀ᶠ n in atTop, Domain (g n) (P n) (s n) (L n) ∧ |d (g n) (P n)| ≤ K ∧
      u (g n) (s n) ≤ K ∧ v (g n) (L n) ≤ K) :
    Tendsto (fun n => F (g n) (P n) (s n) (L n) + d (g n) (P n) +
      (u (g n) (s n) + v (g n) (L n)) / 2) atTop (𝓝 0) := by
  let c := fun i => g i^3*P i
  let z := fun i => Z (g i) (c i) (L i)
  let τ := fun i => g i * (c i + g i*s i)
  let V := fun i => z i*(1 + g i*s i/c i)
  obtain ⟨_, _, _, _, hp⟩ := scale_limits hg
  have hsp : ∀ᶠ i in atTop, 0 < s i :=
    hb.mono fun _ hi => zero_lt_one.trans_le hi.1.2.1
  have hs : (fun i => s i * r (g i)) =O[atTop] 𝓑 := by
    apply IsBigO.of_bound (K*C)
    filter_upwards [hsp,hp,hb] with i si hi hi'
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos si hi.2.1), norm_one, mul_one]
    exact (div_le_iff₀ C_pos).mp hi'.2.2.1
  have hL : (fun i => L i / h (g i)) =O[atTop] 𝓑 := by
    apply IsBigO.of_bound (K/C)
    filter_upwards [hp,hb] with i hi hi'
    have hhp : 0 < h (g i) := mul_pos hi.1 hi.2.1
    rw [Real.norm_eq_abs, abs_of_pos (div_pos hi'.1.2.2.2.1 hhp), norm_one, mul_one,
      le_div_iff₀ C_pos, mul_comm]
    exact hi'.2.2.2
  have hd := hb.mono fun _ hi => hi.2.1
  have hc := c_limit hg hd
  obtain ⟨ht, hh⟩ := raw_limit hg hd hs hsp hL
  have hq := hc.add ((tendsto_nhdsWithin_iff.mp hg).1.mul ht)
  rw [zero_mul, add_zero] at hq
  have hf := (tendsto_const_nhds (x := C)).div hq C_pos.ne'
  rw [div_self C_pos.ne'] at hf
  have hb' : (fun i => d (g i) (P i) + (u (g i) (s i) + v (g i) (L i))/2) =O[atTop] 𝓑 := by
    apply IsBigO.of_bound (2*K)
    filter_upwards [hsp,hp,hb] with i si hi hi'
    have hu : 0 < u (g i) (s i) := div_pos (mul_pos si hi.2.1) C_pos
    have hv : 0 < v (g i) (L i) :=
      mul_pos C_pos (div_pos hi'.1.2.2.2.1 (mul_pos hi.1 hi.2.1))
    rw [Real.norm_eq_abs, norm_one, mul_one]
    obtain ⟨lo,up⟩ := abs_le.mp hi'.2.1
    exact abs_le.mpr (by constructor <;> linarith only [hu,hv,lo,up,hi'.2.2.1,hi'.2.2.2])
  have hdelta := (tendsto_const_nhds (x := (1:ℝ))).sub hf
  rw [sub_self] at hdelta
  have hlim := (hf.mul hh).add (bounded_mul_zero hb' hdelta)
  rw [mul_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hp,hsp,hb] with i hi si hi'
  rw [F_factor hi.1 hi'.1.1 si hi.2.1]
  simp only [Pi.div_apply]
  ring

end
end TIN.Cost
