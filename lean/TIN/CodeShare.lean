import TIN.PhysicalCode

/-!
# Time sharing at arbitrary real power allocations

The one-mode statement only needs codes at positive powers. Move the two
power pairs slightly toward half of the original budgets before rounding
the block lengths. This treats silent senders and irrational time shares
without changing either budget. The two ingredients are achievability
at all sufficiently large lengths and concatenation of physical trials.
-/

namespace TIN.CodeShare

open Encoding PhysicalCode TimeDivision Filter
open scoped Topology
noncomputable section

private def mix (a x y : ℝ) := a*x + (1-a)*y

private theorem mix_nonneg {a x y : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ mix a x y :=
  add_nonneg (mul_nonneg ha.le hx) (mul_nonneg (sub_nonneg.mpr ha'.le) hy)

private def adjust (P x δ : ℝ) := (1-δ)*x + δ*(P/2)

private theorem adjust_pos {P x δ : ℝ} (hP : 0 < P) (hx : 0 ≤ x)
    (hd : 0 < δ) (hd' : δ < 1) : 0 < adjust P x δ :=
  add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hd'.le) hx)
    (mul_pos hd (half_pos hP))

private theorem adjust_mix {P x y a δ : ℝ} (hP : 0 < P)
    (h : a*x + (1-a)*y = P) (hd : 0 < δ) :
    mix a (adjust P x δ) (adjust P y δ) < P := by
  calc
    _ = (1-δ)*(a*x + (1-a)*y) + δ*(P/2) := by unfold mix adjust; ring
    _ < P := by rw [h]; linarith only [mul_pos hd hP]

private theorem user_cont (P Q : ℝ) {t x y : ℝ}
    (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ContinuousAt (fun δ => Real.log ((adjust P x δ + noisePower t (adjust Q y δ)) /
      noisePower t (adjust Q y δ)) / 2) 0 := by
  have hX : ContinuousAt (adjust P x) 0 := by unfold adjust; fun_prop
  have hB : ContinuousAt (fun δ => noisePower t (adjust Q y δ)) 0 := by
    unfold noisePower adjust
    fun_prop
  have hx' : 0 ≤ adjust P x 0 := by simpa [adjust]
  have hy' : 0 ≤ adjust Q y 0 := by simpa [adjust]
  have hb : 0 < noisePower t (adjust Q y 0) :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht hy')
  have hv := div_pos (add_pos_of_nonneg_of_pos hx' hb) hb
  exact (((hX.add hB).div hB hb.ne').log hv.ne').div_const 2

private theorem adjust_cont (P Q : ℝ) {q t x y : ℝ}
    (hq : 0 ≤ q) (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ContinuousAt (fun δ => tinRate q t (adjust P x δ) (adjust Q y δ)) 0 :=
  (user_cont P Q ht hx hy).add (user_cont Q P hq hy hx)

private theorem adjust_rate {P Q q t x y z w a ε : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hq : 0 ≤ q) (ht : 0 ≤ t)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (hp : a*x + (1-a)*z = P) (hr : a*y + (1-a)*w = Q) (he : 0 < ε) :
    ∃ X Y Z W : ℝ, 0 < X ∧ 0 < Y ∧ 0 < Z ∧ 0 < W ∧
      mix a X Z < P ∧ mix a Y W < Q ∧
      mix a (tinRate q t x y) (tinRate q t z w) - ε <
        mix a (tinRate q t X Y) (tinRate q t Z W) := by
  let f := fun δ => mix a (tinRate q t (adjust P x δ) (adjust Q y δ))
    (tinRate q t (adjust P z δ) (adjust Q w δ))
  have hc : ContinuousAt f 0 :=
    (continuousAt_const.mul (adjust_cont P Q hq ht hx hy)).add
      (continuousAt_const.mul (adjust_cont P Q hq ht hz hw))
  have hh := (hc.continuousWithinAt (s := Set.Ioi (0:ℝ))).tendsto.eventually_const_lt
    (sub_lt_self (f 0) he)
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, hd, hd', hrate⟩ := (eventually_mem_nhdsWithin.and
    (hsmall.and hh)).exists
  change 0 < δ at hd
  refine ⟨_, _, _, _, adjust_pos hP hx hd hd', adjust_pos hQ hy hd hd',
    adjust_pos hP hz hd hd', adjust_pos hQ hw hd hd', adjust_mix hP hp hd,
    adjust_mix hQ hr hd, ?_⟩
  simpa [f,adjust] using hrate

private def fraction (n m : ℕ) := (n : ℝ) / ((n : ℝ) + m)

private theorem mix_fraction (n m : ℕ) (hn : 0 < n) (x y : ℝ) :
    mix (fraction n m) x y = ((n : ℝ)*x + m*y) / ((n : ℝ)+m) := by
  have h : 0 < (n : ℝ) + m := by positivity
  unfold mix fraction
  field_simp
  ring

private theorem lengths {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    ∃ n m : ℕ → ℕ, Tendsto n atTop atTop ∧ Tendsto m atTop atTop ∧
      Tendsto (fun i => fraction (n i) (m i)) atTop (𝓝 a) := by
  let n := fun i : ℕ => ⌊a * (i : ℝ)⌋₊
  let m := fun i : ℕ => ⌊(1-a) * (i : ℝ)⌋₊
  have hb := sub_pos.mpr ha'
  refine ⟨n,m,tendsto_nat_floor_mul_atTop a ha,tendsto_nat_floor_mul_atTop (1-a) hb,?_⟩
  have tn : Tendsto (fun i => (n i : ℝ) / (i : ℝ)) atTop (𝓝 a) :=
    (tendsto_nat_floor_mul_div_atTop ha.le).comp tendsto_natCast_atTop_atTop
  have tm : Tendsto (fun i => (m i : ℝ) / (i : ℝ)) atTop (𝓝 (1-a)) :=
    (tendsto_nat_floor_mul_div_atTop hb.le).comp tendsto_natCast_atTop_atTop
  have th := tn.add tm
  rw [add_sub_cancel] at th
  have hf := tn.div th one_ne_zero
  rw [div_one] at hf
  refine hf.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with i hi
  rw [Pi.div_apply, ← add_div, div_div_div_cancel_right₀ (by positivity)]
  rfl

private theorem mix_limit {a : ℝ} {f : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 a)) (x y : ℝ) :
    Tendsto (fun i => mix (f i) x y) atTop (𝓝 (mix a x y)) :=
  (hf.mul_const x).add (((tendsto_const_nhds (x := (1:ℝ))).sub hf).mul_const y)

private theorem budget {n m : ℕ} (hn : 0 < n) {x y P : ℝ}
    (hb : mix (fraction n m) x y < P) :
    (n : ℝ) * x + m * y ≤ ((n : ℝ) + m) * P := by
  rw [mix_fraction n m hn] at hb
  rw [mul_comm _ P]
  exact (div_le_iff₀ (by positivity)).mp hb.le

private theorem rate_lower {n m : ℕ} (hn : 0 < n) {x y r t ε : ℝ}
    (hr : x - ε ≤ r) (ht : y - ε ≤ t) :
    mix (fraction n m) x y - ε ≤ ((n : ℝ)*r + m*t) / ((n : ℝ)+m) := by
  rw [mix_fraction n m hn]
  have h : 0 < (n : ℝ) + m := by positivity
  rw [div_sub' h.ne', div_le_div_iff_of_pos_right h]
  linarith only [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg n : 0 ≤ (n:ℝ)),
    mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg m : 0 ≤ (m:ℝ))]

private theorem rate_nonneg {q t x y : ℝ}
    (hq : 0 ≤ q) (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ tinRate q t x y :=
  Deficits.Channel.rate_nonneg ⟨x,y,q,t,hx,hy,hq,ht⟩

/-- Integer block allocation for every real mixing weight in (0,1).
Both code lengths diverge, so separate one-mode codes suffice even when
the required block lengths depend on the power pair and error tolerance. -/
theorem sharing {c : Deficits.Channel} {g₁ g₂ : ℝ}
    (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    (hp : 0 < c.P₁) (hq : 0 < c.P₂)
    (single : ∀ {P Q ε : ℝ}, 0 < P → 0 < Q → 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∃ w : Trial, Realizes g₁ g₂ w ∧ w.Budget P Q ∧ w.n = n ∧ w.code.error ≤ ε ∧
        tinRate (g₁^2) (g₂^2) P Q - ε ≤ w.code.rate)
    (concat : ∀ {P Q X Y : ℝ} {w v : Trial}, Realizes g₁ g₂ w → Realizes g₁ g₂ v →
      w.Budget P Q → v.Budget X Y →
      ∃ t : Trial, Realizes g₁ g₂ t ∧ t.n = w.n + v.n ∧
        t.code.error ≤ w.code.error + v.code.error ∧
        t.code.rate = ((w.n:ℝ)*w.code.rate + v.n*v.code.rate)/((w.n:ℝ)+v.n) ∧
        ∀ A B : ℝ, (w.n:ℝ)*P + v.n*X ≤ ((w.n:ℝ)+v.n)*A →
          (w.n:ℝ)*Q + v.n*Y ≤ ((w.n:ℝ)+v.n)*B → t.Budget A B) :
    Model.Sharing c (Encoding.rates (experiment c g₁ g₂) c.P₁ c.P₂) := by
  intro a x y z w ha ha' hx hy hz hw hP hQ
  rw [← hg₁, ← hg₂]
  let R := fun X Y => tinRate (g₁^2) (g₂^2) X Y
  let T := mix a (R x y) (R z w)
  intro δ hδ
  refine ⟨T, ?_, sub_le_self _ hδ.le⟩
  refine ⟨mix_nonneg ha ha' (rate_nonneg (sq_nonneg _) (sq_nonneg _) hx hy)
    (rate_nonneg (sq_nonneg _) (sq_nonneg _) hz hw), ?_⟩
  intro k ε he
  have he' : 0 < ε/3 := by positivity
  obtain ⟨X,Y,Z,W,hX,hY,hZ,hW,hxz,hyw,hr⟩ :=
    adjust_rate hp hq (sq_nonneg g₁) (sq_nonneg g₂) hx hy hz hw hP hQ he'
  obtain ⟨n,m,hn,hm,hf⟩ := lengths ha ha'
  have hlen := hn.eventually (eventually_ge_atTop k)
  have hbudget₁ := (mix_limit hf X Z).eventually_lt_const hxz
  have hbudget₂ := (mix_limit hf Y W).eventually_lt_const hyw
  have hrate := (mix_limit hf (R X Y) (R Z W)).eventually_const_lt
    (sub_lt_self _ he')
  obtain ⟨i,hi,hb₁,hb₂,hr',⟨u,hu,hbu,heu,heru,hru⟩,v,hv,hbv,hev,herv,hrv⟩ :=
    (hlen.and (hbudget₁.and (hbudget₂.and (hrate.and
      ((hn.eventually (single hX hY he')).and (hm.eventually (single hZ hW he'))))))).exists
  obtain ⟨t,ht,htn,herr,htr,hb⟩ := concat hu hv hbu hbv
  rw [← heu, ← hev] at hb₁ hb₂ hr'
  refine ⟨t,ht,hb _ _ (budget u.hn hb₁) (budget u.hn hb₂), ?_, ?_, ?_⟩
  · rw [htn, heu]
    exact hi.trans (Nat.le_add_right _ _)
  · linarith only [herr,heru,herv,he]
  · rw [htr]
    have hlow := rate_lower (m := v.n) u.hn hru hrv
    change T - ε/3 < mix a (R X Y) (R Z W) at hr
    change mix (fraction u.n v.n) (R X Y) (R Z W) - ε/3 ≤ _ at hlow
    linarith only [hr,hr',hlow]

end

end TIN.CodeShare
