import TIN.CostScale

/-!
# Uniform expansion of the second logarithmic margin

We work before exponentiation, with c in an arbitrary compact interval
of positive reals. The exact residual uses (y − x) log y and (w − x) log w.
For all sufficiently small g we have 0 < x ≤ z ≤ 1 for z = y or w,
so z log z ≤ (z − x) log z ≤ 0. At the relaxed endpoint b = 0,
y = x and the first term vanishes.
-/

namespace TIN.Cost

open Filter Real TwoLevels
open scoped Topology
noncomputable section

private def smoothLog (z : ℝ) : ℝ := (1 + z) * Real.log (1 + z)

private def secondResidual (x y w : ℝ) : ℝ :=
  (smoothLog x - smoothLog y - smoothLog w + (y-x) * Real.log y +
    (w-x) * Real.log w - x) / (1 + x)

private theorem scale_M {m z : ℝ} (hm : 0 < m) (hz : 0 < z) :
    M m (m*z) = m * (smoothLog z - (1 + z) * Real.log z - 1) := by
  have he : 1 + m / (m*z) = (1+z) / z := by field_simp; ring
  rw [M, he, Real.log_div (by positivity) hz.ne', smoothLog]
  ring

private theorem exact_residual {m x y w : ℝ}
    (hm : 0 < m) (hx : 0 < x) (hy : 0 < y) (hw : 0 < w) :
    (M m (m*x) - M m (m*y) - M m (m*w)) / (m + m*x) -
      (1 + Real.log (y*w/x)) = secondResidual x y w := by
  rw [scale_M hm hx, scale_M hm hy, scale_M hm hw,
    Real.log_div (by positivity) hx.ne', Real.log_mul hy.ne' hw.ne', secondResidual]
  field_simp
  ring

private theorem margin_residual {m q s L : ℝ} (hm : 0 < m) (hq : 0 < q)
    (hs : 0 < s) (hL : 0 ≤ L) :
    let w := s / m
    let x := q * (1 + w)
    let y := (q + L) * (1 + w)
    margin m q s s L - (1 + Real.log ((q+L)*s/(q*m))) = secondResidual x y w := by
  intro w x y
  have hw : 0 < w := div_pos hs hm
  have hx : 0 < x := mul_pos hq (add_pos zero_lt_one hw)
  have hy : 0 < y := mul_pos (add_pos_of_pos_of_nonneg hq hL) (add_pos zero_lt_one hw)
  have hw' : m*w = s := mul_div_cancel₀ _ hm.ne'
  have hx' : m*x = q*(m+s) := by
    unfold x
    rw [mul_left_comm, mul_add m, mul_one, hw']
  have hy' : m*y = (q+L)*(m+s) := by
    unfold y
    rw [mul_left_comm, mul_add m, mul_one, hw']
  have he : y*w/x = (q+L)*s/(q*m) := by
    unfold x y w
    field_simp
  have h := exact_residual hm hx hy hw
  rw [hx', hy', hw', he] at h
  exact h

private theorem diff_log_limit {x z : ℕ → ℝ} (hz : Tendsto z atTop (𝓝 0))
    (hb : ∀ᶠ i in atTop, 0 < x i ∧ x i ≤ z i) :
    Tendsto (fun i => (z i - x i) * Real.log (z i)) atTop (𝓝 0) := by
  have hz' : Tendsto z atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hz, hb.mono fun _ h => h.1.trans_le h.2⟩
  have ht : Tendsto (fun i => z i * Real.log (z i)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_one, mul_comm] using
      (tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one).comp hz'
  have h : ∀ᶠ i in atTop, Real.log (z i) ≤ 0 := by
    filter_upwards [hb, hz.eventually_lt_const zero_lt_one] with i hi hl
    exact Real.log_nonpos (hi.1.le.trans hi.2) hl.le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ ?_
  · filter_upwards [hb,h] with i hi hl
    exact mul_le_mul_of_nonpos_right (sub_le_self _ hi.1.le) hl
  · filter_upwards [hb,h] with i hi hl
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hi.2) hl

private theorem smoothLog_limit {z : ℕ → ℝ} (hz : Tendsto z atTop (𝓝 0)) :
    Tendsto (fun i => smoothLog (z i)) atTop (𝓝 0) := by
  have ht := (tendsto_const_nhds (x := (1:ℝ))).add hz
  rw [add_zero] at ht
  simpa [smoothLog] using! ht.mul (ht.log one_ne_zero)

private theorem residual_limit {x y w : ℕ → ℝ}
    (hx : Tendsto x atTop (𝓝 0)) (hy : Tendsto y atTop (𝓝 0)) (hw : Tendsto w atTop (𝓝 0))
    (hb : ∀ᶠ i in atTop, 0 < x i ∧ x i ≤ y i ∧ x i ≤ w i) :
    Tendsto (fun i => secondResidual (x i) (y i) (w i)) atTop (𝓝 0) := by
  have hylog := diff_log_limit hy (hb.mono fun _ h => ⟨h.1, h.2.1⟩)
  have hwlog := diff_log_limit hw (hb.mono fun _ h => ⟨h.1, h.2.2⟩)
  have ht := ((smoothLog_limit hx).sub (smoothLog_limit hy)).sub (smoothLog_limit hw)
  simpa [secondResidual] using! (((ht.add hylog).add hwlog).sub hx).div
    ((tendsto_const_nhds (x := (1:ℝ))).add hx) (by simp)

/-- Exact algebra in the appendix variables. The g² term in q + L
becomes g/r, which equals √(g/Λ) and remains in the logarithm. -/
private theorem scaled_residual {g c a b : ℝ}
    (hg : 0 < g) (hl : 0 < Λ g) (hr : 0 < r g) (hr₂ : r g ^ 2 = g * Λ g)
    (hc : 0 < c) (ha : r g ≤ a) (hb : 0 ≤ b) (ht : g*c + g^2 ≤ 1) :
    let w := (a / r g) / (c / g)
    let x := g^2 * (1+w)
    let y := (g^2 + b*h g) * (1+w)
    0 < x ∧ x ≤ y ∧ x ≤ w ∧
    margin (c/g) (g^2) (a/r g) (a/r g) (b*h g) -
      (1 + Real.log (a*(b+Real.sqrt (g/Λ g))/c)) = secondResidual x y w := by
  intro w x y
  have hm := div_pos hc hg
  have hs : 1 ≤ a/r g := (one_le_div hr).mpr ha
  have hs' := zero_lt_one.trans_le hs
  have hw : 0 < w := div_pos hs' hm
  have hL : 0 ≤ b*h g := mul_nonneg hb (mul_pos hg hr).le
  have ht' : g*c ≤ 1 - g^2 := by linarith only [ht]
  have hu := (le_mul_of_one_le_right (by positivity : 0 ≤ g*c) hs).trans
    (mul_le_mul_of_nonneg_right ht' hs'.le)
  refine ⟨mul_pos (pow_pos hg 2) (add_pos zero_lt_one hw),
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hL) (by positivity), ?_, ?_⟩
  · apply (le_div_iff₀ hm).mpr
    unfold x w
    rw [mul_assoc, add_mul, one_mul, div_mul_cancel₀ _ hm.ne', mul_add,
      show g^2 * (c/g) = g*c by field_simp]
    linarith only [hu]
  · have hroot : Real.sqrt (g/Λ g) = g/r g := by
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), div_pow, hr₂]
      field_simp
    have he : (g^2 + b*h g)*(a/r g)/(g^2*(c/g)) = a*(b+Real.sqrt (g/Λ g))/c := by
      rw [hroot, h]
      field_simp
      ring
    rw [← he]
    exact margin_residual hm (pow_pos hg 2) hs' hL

private theorem bounded_times_small {x z : ℕ → ℝ} {B : ℝ}
    (hz : Tendsto z atTop (𝓝 0))
    (hb : ∀ᶠ i in atTop, 0 ≤ z i ∧ 0 ≤ x i ∧ x i ≤ B) :
    Tendsto (fun i => x i * z i) atTop (𝓝 0) := by
  have hu := hz.const_mul B
  rw [mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · exact hb.mono fun _ h => mul_nonneg h.2.1 h.1
  · exact hb.mono fun _ h => mul_le_mul_of_nonneg_right h.2.2 h.1

/-- Sequential version. None of c, a and b needs a limit. -/
theorem second_log_limit {cMin cMax K : ℝ} (hc : 0 < cMin) (hK : 0 < K)
    {g c a b : ℕ → ℝ} (hg : Tendsto g atTop (𝓝[>] 0))
    (hb : ∀ᶠ i in atTop, cMin ≤ c i ∧ c i ≤ cMax ∧
      r (g i) ≤ a i ∧ a i ≤ K ∧ 0 ≤ b i ∧ b i ≤ K) :
    Tendsto (fun i => margin (c i/g i) (g i^2) (a i/r (g i)) (a i/r (g i)) (b i*h (g i)) -
      (1 + Real.log (a i*(b i+Real.sqrt (g i/Λ (g i)))/c i))) atTop (𝓝 0) := by
  have hg₀ := hg.mono_right nhdsWithin_le_nhds
  obtain ⟨hr, _, _, hgr, _⟩ := scale_limits hg
  have hp := hg.eventually scale_pos_sq
  let w := fun i => (a i/r (g i)) / (c i/g i)
  let x := fun i => g i^2 * (1+w i)
  let y := fun i => (g i^2+b i*h (g i)) * (1+w i)
  have hw : Tendsto w atTop (𝓝 0) := by
    have ht := bounded_times_small (x := fun i => a i / c i) (B := K / cMin) hgr (by
      filter_upwards [hp,hb] with i ⟨hg',_,hr',_⟩ ⟨hci,_,hai,hak,_⟩
      have ha := hr'.le.trans hai
      exact ⟨(div_pos hg' hr').le, div_nonneg ha (hc.le.trans hci),
        div_le_div₀ hK.le hak hc hci⟩)
    refine ht.congr' ?_
    filter_upwards [hp,hb] with i ⟨hg',_,hr',_⟩ hi
    have hci := hc.trans_le hi.1
    unfold w
    field_simp
  have hL : Tendsto (fun i => b i*h (g i)) atTop (𝓝 0) := by
    have hh := hg₀.mul hr
    rw [mul_zero] at hh
    refine bounded_times_small (B := K) hh ?_
    filter_upwards [hp,hb] with i ⟨hg',_,hr',_⟩ hi
    exact ⟨(mul_pos hg' hr').le, hi.2.2.2.2⟩
  have hw' := (tendsto_const_nhds (x := (1:ℝ))).add hw
  have hx : Tendsto x atTop (𝓝 0) := by simpa using! (hg₀.pow 2).mul hw'
  have hy : Tendsto y atTop (𝓝 0) := by simpa using! ((hg₀.pow 2).add hL).mul hw'
  have ht := (hg₀.mul_const cMax).add (hg₀.pow 2)
  norm_num at ht
  have hbox : ∀ᶠ i in atTop, 0 < x i ∧ x i ≤ y i ∧ x i ≤ w i ∧
      margin (c i/g i) (g i^2) (a i/r (g i)) (a i/r (g i)) (b i*h (g i)) -
      (1 + Real.log (a i*(b i+Real.sqrt (g i/Λ (g i)))/c i)) =
        secondResidual (x i) (y i) (w i) := by
    filter_upwards [hp,hb,ht.eventually_lt_const zero_lt_one] with i
      ⟨hg',hl',hr',hr₂⟩ ⟨hci,hcx,hai,_,hbi,_⟩ hti
    exact scaled_residual hg' hl' hr' hr₂ (hc.trans_le hci) hai hbi
      ((add_le_add (mul_le_mul_of_nonneg_left hcx hg'.le) le_rfl).trans hti.le)
  exact (residual_limit hx hy hw (hbox.mono fun _ hi =>
    ⟨hi.1, hi.2.1, hi.2.2.1⟩)).congr' (hbox.mono fun _ hi => hi.2.2.2.symm)

/-- Uniform o(1) error in the second margin, including b = 0 and s = 1.
Here s = a/r and the second coefficient is b h. -/
theorem uniform_second {cMin cMax K ε : ℝ} (hc : 0 < cMin) (hK : 0 < K) (he : 0 < ε) :
    ∀ᶠ g in 𝓝[>] 0, ∀ c a b : ℝ, cMin ≤ c → c ≤ cMax →
      r g ≤ a → a ≤ K → 0 ≤ b → b ≤ K →
      |margin (c/g) (g^2) (a/r g) (a/r g) (b*h g) -
        (1 + Real.log (a*(b+Real.sqrt (g/Λ g))/c))| < ε := by
  by_contra hf
  obtain ⟨g, hg, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp hf)
  push Not at hbad
  choose c a b h₁ h₂ h₃ h₄ h₅ h₆ hε using hbad
  have ht := (second_log_limit (cMax := cMax) (c := c) (a := a) (b := b) hc hK hg
    (Eventually.of_forall fun i => ⟨h₁ i, h₂ i, h₃ i, h₄ i, h₅ i, h₆ i⟩)).abs
  rw [abs_zero] at ht
  obtain ⟨i, hi⟩ := (ht.eventually_lt_const he).exists
  exact (hε i).not_gt hi

end

end TIN.Cost
