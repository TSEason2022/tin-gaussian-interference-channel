import TIN.CostBase
import TIN.CostScale

/-!
# The second comparison at small cross gains

Use the exact expansion of M at the three noise-to-signal ratios a, b and w.
The physical domain gives a ≤ b and a ≤ w. Consequently the errors a log b
and a log w vanish as well, even when the scaled coefficients tend to zero.
Exponentiating restores the small product without dividing by either coefficient.
-/

namespace TIN.Cost

open Filter Real TwoLevels
open scoped Topology
noncomputable section

private def remM (x : ℝ) := (1 + x) * Real.log (1 + x) - x * Real.log x

private def correction (a b w : ℝ) : ℝ :=
  (1 + remM a - remM b - remM w -
    (a * Real.log b + a * Real.log w - a * Real.log a)) / (1 + a)

private theorem M_ratio {m x : ℝ} (hm : 0 < m) (hx : 0 < x) :
    M m (m * x) = m * (remM x - Real.log x - 1) := by
  have he : 1 + m / (m * x) = (1 + x) / x := by field_simp; ring
  rw [M, he, Real.log_div (by positivity) hx.ne', remM]
  ring

private theorem scaled_margin {m a b w : ℝ}
    (hm : 0 < m) (ha : 0 < a) (hb : 0 < b) (hw : 0 < w) :
    (M m (m*a) - M m (m*b) - M m (m*w)) / (m + m*a) =
      Real.log (b*w/a) + correction a b w := by
  rw [M_ratio hm ha, M_ratio hm hb, M_ratio hm hw,
    Real.log_div (by positivity) ha.ne', Real.log_mul hb.ne' hw.ne', correction]
  field_simp
  ring

private theorem zero_mul_bounded {x y : ℕ → ℝ} {K : ℝ}
    (hx : Tendsto x atTop (𝓝 0)) (hy : ∀ᶠ i in atTop, |y i| ≤ K) :
    Tendsto (fun i => x i * y i) atTop (𝓝 0) := by
  have hup : Tendsto (fun i => |x i| * K) atTop (𝓝 0) := by simpa using hx.abs.mul_const K
  have hbound : ∀ᶠ i in atTop, |x i * y i| ≤ |x i| * K := by
    filter_upwards [hy] with i hi
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hi (abs_nonneg _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hup.neg) hup
    (hbound.mono fun _ h => (abs_le.mp h).1) (hbound.mono fun _ h => (abs_le.mp h).2)

private theorem cross_log {x y : ℕ → ℝ} (hy : Tendsto y atTop (𝓝 0))
    (hxy : ∀ᶠ i in atTop, 0 < x i ∧ x i ≤ y i) :
    Tendsto (fun i => x i * Real.log (y i)) atTop (𝓝 0) := by
  have hy' : Tendsto y atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hy, hxy.mono fun _ h => h.1.trans_le h.2⟩
  have ht : Tendsto (fun i => Real.log (y i) * y i) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one).comp hy'
  have hb : ∀ᶠ i in atTop, |x i / y i| ≤ 1 := by
    filter_upwards [hxy] with i ⟨hx,h⟩
    have hyi := hx.trans_le h
    rw [abs_of_pos (div_pos hx hyi)]
    exact (div_le_one hyi).mpr h
  refine (zero_mul_bounded ht hb).congr' ?_
  filter_upwards [hxy] with i ⟨hx,h⟩
  rw [mul_assoc, mul_div_cancel₀ _ (hx.trans_le h).ne', mul_comm]

private theorem remM_zero {x : ℕ → ℝ} (hx : Tendsto x atTop (𝓝 0))
    (hp : ∀ᶠ i in atTop, 0 < x i) :
    Tendsto (fun i => remM (x i)) atTop (𝓝 0) := by
  have hx' := (tendsto_const_nhds (x := (1:ℝ))).add hx
  rw [add_zero] at hx'
  have hlog := cross_log hx (hp.mono fun _ h => ⟨h, le_rfl⟩)
  simpa [remM] using (hx'.mul (hx'.log one_ne_zero)).sub hlog

private theorem correction_one {a b w : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0)) (hw : Tendsto w atTop (𝓝 0))
    (h : ∀ᶠ i in atTop, 0 < a i ∧ a i ≤ b i ∧ a i ≤ w i) :
    Tendsto (fun i => correction (a i) (b i) (w i)) atTop (𝓝 1) := by
  have hc := tendsto_const_nhds (f := atTop (α := ℕ)) (x := (1:ℝ))
  have ea := remM_zero ha (h.mono fun _ h => h.1)
  have eb := remM_zero hb (h.mono fun _ h => h.1.trans_le h.2.1)
  have ew := remM_zero hw (h.mono fun _ h => h.1.trans_le h.2.2)
  have la := cross_log ha (h.mono fun _ h => ⟨h.1, le_rfl⟩)
  have lb := cross_log hb (h.mono fun _ h => ⟨h.1, h.2.1⟩)
  have lw := cross_log hw (h.mono fun _ h => ⟨h.1, h.2.2⟩)
  simpa [correction] using!
    ((((hc.add ea).sub eb).sub ew).sub ((lb.add lw).sub la)).div (hc.add ha) (by simp)

private theorem margin_form {m q s L : ℝ} (hm : 0 < m) (hq : 0 < q)
    (hs : 0 < s) (hL : 0 < L) :
    let w := s / m
    let a := q * (1 + w)
    let b := (q + L) * (1 + w)
    margin m q s s L = Real.log ((q + L) * s / (q * m)) + correction a b w := by
  intro w a b
  have hw : 0 < w := div_pos hs hm
  have ha : 0 < a := mul_pos hq (add_pos zero_lt_one hw)
  have hb : 0 < b := mul_pos (add_pos hq hL) (add_pos zero_lt_one hw)
  have hw' : m * w = s := mul_div_cancel₀ _ hm.ne'
  have ha' : m * a = q * (m + s) := by
    unfold a
    rw [mul_left_comm, mul_add m, mul_one, hw']
  have hb' : m * b = (q + L) * (m + s) := by
    unfold b
    rw [mul_left_comm, mul_add m, mul_one, hw']
  have he : b * w / a = (q + L) * s / (q * m) := by
    unfold b a w
    field_simp
  have h := scaled_margin hm ha hb hw
  rw [ha', hb', hw', he] at h
  exact h

private theorem G_form {g P s L : ℝ} (hg : 0 < g) (hr : 0 < r g) (hd : Domain g P s L) :
    let w := s / (g ^ 2 * P)
    let a := g ^ 2 * (1 + w)
    let b := (g ^ 2 + L) * (1 + w)
    G g P s L = (u g s * v g L + g*s) * (k ^ 2 * Real.exp (correction a b w) / (g ^ 3 * P)) := by
  intro w a b
  obtain ⟨hP,hs,_,hL,_⟩ := hd
  have hs0 := zero_lt_one.trans_le hs
  have hC := C_pos
  have hq := pow_pos hg 2
  have hm := mul_pos hq hP
  rw [G, margin_form hm hq hs0 hL, Real.exp_add, Real.exp_log (by positivity)]
  have hy : (g ^ 2 + L) * s / (g ^ 2 * (g ^ 2 * P)) =
      (u g s * v g L + g*s) / (g ^ 3 * P) := by
    unfold u v h
    field_simp
    ring
  rw [hy]
  change k ^ 2 * (_ * Real.exp (correction a b w)) = _
  ring

private theorem abc_domain {g P s L : ℝ} (hg : 0 < g) (hd : Domain g P s L) :
    let w := s / (g ^ 2 * P)
    let a := g ^ 2 * (1 + w)
    let b := (g ^ 2 + L) * (1 + w)
    0 < a ∧ a ≤ b ∧ a ≤ w := by
  intro w a b
  obtain ⟨hP,hs,hτ,hL,_⟩ := hd
  have hs0 := zero_lt_one.trans_le hs
  have hm := mul_pos (pow_pos hg 2) hP
  have hw : 0 < w := div_pos hs0 hm
  have hh := add_pos zero_lt_one hw
  refine ⟨mul_pos (pow_pos hg 2) hh, mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right hL.le) hh.le, (le_div_iff₀ hm).mpr ?_⟩
  unfold a w
  rw [mul_assoc, add_mul, one_mul, div_mul_cancel₀ _ hm.ne']
  exact hτ.le.trans hs

/-- At bounded scaled inputs only c → C, r → 0 and g/r → 0 are needed. -/
private theorem second_core {K : ℝ} (hK : 0 < K) {g P s L : ℕ → ℝ}
    (hg : Tendsto g atTop (𝓝 0))
    (hc : Tendsto (fun i => g i ^ 3 * P i) atTop (𝓝 C))
    (hr : Tendsto (fun i => r (g i)) atTop (𝓝 0))
    (hgr : Tendsto (fun i => g i / r (g i)) atTop (𝓝 0))
    (hb : ∀ᶠ i in atTop, 0 < g i ∧ 0 < r (g i) ∧ Domain (g i) (P i) (s i) (L i) ∧
      u (g i) (s i) ≤ K ∧ v (g i) (L i) ≤ K) :
    Tendsto (fun i => G (g i) (P i) (s i) (L i) - u (g i) (s i) * v (g i) (L i))
      atTop (𝓝 0) := by
  have hC := C_pos
  have hu : ∀ᶠ i in atTop, |u (g i) (s i)| ≤ K ∧ |v (g i) (L i)| ≤ K := by
    filter_upwards [hb] with i ⟨hgi,hri,hd,hu,hv⟩
    have hs := zero_lt_one.trans_le hd.2.1
    have hL := hd.2.2.2.1
    rw [abs_of_pos (show 0 < u (g i) (s i) by unfold u; positivity),
      abs_of_pos (show 0 < v (g i) (L i) by unfold v h; positivity)]
    exact ⟨hu,hv⟩
  have hgs : Tendsto (fun i => g i * s i) atTop (𝓝 0) := by
    have ht := (zero_mul_bounded hgr (hu.mono fun _ h => h.1)).mul_const C
    rw [zero_mul] at ht
    refine ht.congr' ?_
    filter_upwards [hb] with i ⟨_,hri,_⟩
    unfold u
    field_simp
  have hL : Tendsto L atTop (𝓝 0) := by
    have ht := ((hg.mul hr).div_const C)
    rw [mul_zero, zero_div] at ht
    refine (zero_mul_bounded ht (hu.mono fun _ h => h.2)).congr' ?_
    filter_upwards [hb] with i ⟨hgi,hri,_⟩
    unfold v h
    field_simp
  let w := fun i => s i / (g i ^ 2 * P i)
  let a := fun i => g i ^ 2 * (1 + w i)
  let b := fun i => (g i ^ 2 + L i) * (1 + w i)
  have hw : Tendsto w atTop (𝓝 0) := by
    have ht := hgs.div hc hC.ne'
    rw [zero_div] at ht
    refine ht.congr' ?_
    filter_upwards [hb] with i ⟨hgi,_,hd,_⟩
    have hp := hd.1
    rw [Pi.div_apply]
    unfold w
    field_simp
  have hw' := (tendsto_const_nhds (x := (1:ℝ))).add hw
  have ha : Tendsto a atTop (𝓝 0) := by simpa using! (hg.pow 2).mul hw'
  have hbt : Tendsto b atTop (𝓝 0) := by simpa using! ((hg.pow 2).add hL).mul hw'
  have hrm := correction_one ha hbt hw
    (hb.mono fun i h => abc_domain h.1 h.2.2.1)
  let factor := fun i => k ^ 2 * Real.exp (correction (a i) (b i) (w i)) / (g i ^ 3 * P i)
  have hf : Tendsto factor atTop (𝓝 1) := by
    have ht := (((Real.continuous_exp.tendsto 1).comp hrm).const_mul (k ^ 2)).div hc hC.ne'
    have he : k ^ 2 * Real.exp 1 / C = 1 := by
      rw [k_sq, div_mul_cancel₀ _ (Real.exp_pos _).ne', div_self hC.ne']
    rw [he] at ht
    exact ht
  have huv : ∀ᶠ i in atTop, |u (g i) (s i) * v (g i) (L i)| ≤ K * K := by
    filter_upwards [hu] with i h
    rw [abs_mul]
    exact mul_le_mul h.1 h.2 (abs_nonneg _) hK.le
  have herr := hf.sub (tendsto_const_nhds (x := (1:ℝ)))
  rw [sub_self] at herr
  have ht := (zero_mul_bounded herr huv).add (hgs.mul hf)
  rw [zero_mul, add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hb] with i ⟨hgi,hri,hd,_⟩
  rw [G_form hgi hri hd]
  change (factor i - 1) * _ + _ * factor i = (_ + _) * factor i - _
  ring

/-- The second transformed margin converges to the product of the two
scaled parameters in absolute error on sequences in bounded scaled boxes.
Neither factor needs to have a limit or to be bounded away from zero. -/
theorem second_expansion (K : ℝ) (hK : 0 < K) (g P s L : ℕ → ℝ)
    (hg : Tendsto g atTop (𝓝[>] 0))
    (hb : ∀ᶠ n in atTop, Domain (g n) (P n) (s n) (L n) ∧
      |d (g n) (P n)| ≤ K ∧ u (g n) (s n) ≤ K ∧ v (g n) (L n) ≤ K) :
    Tendsto (fun n => G (g n) (P n) (s n) (L n) -
      u (g n) (s n) * v (g n) (L n)) atTop (𝓝 0) := by
  obtain ⟨hr, _, _, hgr, hp⟩ := scale_limits hg
  have hc := c_limit (P := P) (K := K) hg (hb.mono fun _ h => h.2.1)
  refine second_core hK (hg.mono_right nhdsWithin_le_nhds) hc hr hgr ?_
  filter_upwards [hb, hp] with i hi ⟨hgi,hri,_⟩
  exact ⟨hgi,hri,hi.1,hi.2.2⟩

end

end TIN.Cost
