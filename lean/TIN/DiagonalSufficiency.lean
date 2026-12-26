import TIN.PhysicalDiagonal
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A direct proof of the two sharp tests for diagonal Gaussian inputs

For a fixed signal variance w, minimize the scalar slack over the noise
variance v. Write r = v/(w+v). The optimizing curve is parametrized by

  v = L(r+b),   w = v(1-r)/r,   L = 1/(1/(m+t)+b/t).

Its derivative has the sign of (r-r₀) times a decreasing function, where
r₀ = t/(m+t) denotes the matched pair. The two endpoint comparisons,
at the matched pair and at zero signal, therefore suffice on the entire
curve. This proves the diagonal Gaussian equivalence without assuming an
interpolation path or a comparison for general input laws.
-/

namespace TIN.DiagonalSufficiency
noncomputable section

open Sharp Necessity

variable {m t a b L r s w v : ℝ}

private def noise (L b r : ℝ) := L * (r + b)
private def signal (L b r : ℝ) := L * (r + b) * (1 - r) / r

/-- Every nonnegative signal variance occurs on the optimizing curve. -/
private theorem parametrize (hL : 0 < L) (hb : 0 < b) (hw : 0 ≤ w) :
    ∃ r, 0 < r ∧ r ≤ 1 ∧ signal L b r = w := by
  let f (r : ℝ) := r * w - L * (r + b) * (1 - r)
  have h0 : f 0 < 0 := by simp [f, mul_pos hL hb]
  have h1 : 0 ≤ f 1 := by simpa [f] using hw
  obtain ⟨r, ⟨hr, hr'⟩, he⟩ := intermediate_value_Icc zero_le_one
    (show ContinuousOn f _ from (show Continuous f by unfold f; fun_prop).continuousOn)
    (show (0 : ℝ) ∈ Set.Icc (f 0) (f 1) from ⟨h0.le, h1⟩)
  have hpos : 0 < r := lt_of_le_of_ne hr (fun h => h0.ne (h ▸ he))
  refine ⟨r, hpos, hr', (div_eq_iff hpos.ne').mpr ?_⟩
  unfold f at he
  linarith

private theorem stationary (hb : 0 < b)
    (hL : 0 < L) (he : L * (1 / (m+t) + b / t) = 1) (hr : 0 < r) :
    1 / (m+t) - 1 / (signal L b r + noise L b r) =
      b * (1 / noise L b r - 1 / t) := by
  have h : signal L b r + noise L b r = L * (r+b) / r := by
    unfold signal noise
    field_simp
    ring
  have h' : 1 / (L * (r+b) / r) + b * (1 / (L * (r+b))) = 1 / L := by
    field_simp
  rw [h]
  unfold noise
  have h'' := (eq_div_iff hL.ne').mpr ((mul_comm _ L).trans he)
  rw [show b / t = b * (1 / t) by ring] at h''
  linarith only [h', h'']

private theorem tangent {u R : ℝ} (hu : 0 < u) (hv : 0 < v) (hR : 0 < R) :
    psi (u/R) + (1/R - 1/u) * (v-u) ≤ psi (v/R) := by
  have ht := Real.log_le_sub_one_of_pos (div_pos hv hu)
  rw [Real.log_div hv.ne' hu.ne'] at ht
  have he : (1/R - 1/u) * (v-u) = v/R - u/R - (v/u-1) := by
    field_simp
  rw [he, psi, psi, Real.log_div hu.ne' hR.ne', Real.log_div hv.ne' hR.ne']
  linarith

/-- For fixed w, a zero derivative in v gives a global minimum. -/
private theorem minimize_noise {u : ℝ} (hm : 0 < m) (ht : 0 < t) (hb : 0 < b)
    (hw : 0 ≤ w) (hu : 0 < u) (hv : 0 < v)
    (he : 1 / (m+t) - 1 / (w+u) = b * (1/u - 1/t)) :
    slack m t a b w u ≤ slack m t a b w v := by
  have h1 := tangent (add_pos_of_nonneg_of_pos hw hu) (add_pos_of_nonneg_of_pos hw hv)
    (add_pos hm ht)
  have h2 := mul_le_mul_of_nonneg_left (tangent hu hv ht) hb.le
  rw [he] at h1
  unfold slack
  linarith only [h1, h2]

private def factor (m t a b w v : ℝ) :=
  b * (1 + m - a * (m+t)) * w + b * (1+m) - a * (b * (m+t) + t) * v

/-- Factor the derivative with respect to the signal at a stationary
noise variance. -/
private theorem factorization (hm : 0 < m) (ht : 0 < t) (hw : 0 ≤ w) (hv : 0 < v)
    (he : 1 / (m+t) - 1 / (w+v) = b * (1/v - 1/t)) :
    1 / (m+t) - 1 / (w+v) - a * (1 / (1+m) - 1 / (w+1)) =
      (t-v) * factor m t a b w v / (t*v*(1+m)*(w+1)) := by
  have hsum := add_pos_of_nonneg_of_pos hw hv
  rw [he]
  unfold factor
  field_simp at he ⊢
  linarith only [congrArg (fun u => a*u) he]

private theorem factor_decreases (hm : 0 < m) (ht : 0 < t)
    (ha : 0 ≤ a) (hb : 0 < b) (hL : 0 < L)
    (hslope : a ≤ (1+m)/(m+t)) (hr : 0 < r) (hrs : r ≤ s) :
    factor m t a b (signal L b s) (noise L b s) ≤
      factor m t a b (signal L b r) (noise L b r) := by
  have hs := hr.trans_le hrs
  have hw : signal L b s ≤ signal L b r := by
    have he : signal L b r - signal L b s = L * (s-r) * (1 + b/(r*s)) := by
      unfold signal
      field_simp
      ring
    rw [← sub_nonneg, he]
    have := sub_nonneg.mpr hrs
    positivity
  have hv : noise L b r ≤ noise L b s :=
    mul_le_mul_of_nonneg_left (add_le_add_left hrs b) hL.le
  have hpos := sub_nonneg.mpr ((le_div_iff₀ (add_pos hm ht)).mp hslope)
  exact sub_le_sub (add_le_add_left
    (mul_le_mul_of_nonneg_left hw (mul_nonneg hb.le hpos)) _)
    (mul_le_mul_of_nonneg_left hv (by positivity))

private theorem psi_deriv {f : ℝ → ℝ} {d c : ℝ} (hf : HasDerivAt f d r)
    (hc : 0 < c) (hp : 0 < f r) :
    HasDerivAt (fun u => psi (f u / c)) ((1 / c - 1 / f r) * d) r := by
  have h := hf.div_const c
  convert (h.sub_const 1).sub (h.log (div_pos hp hc).ne') using 1 <;> try rfl
  field_simp

private def curve (m t a b L r : ℝ) :=
  slack m t a b (signal L b r) (noise L b r)

private def scale (m t b L r : ℝ) :=
  L * (1 + b / r ^ 2) / (t * noise L b r * (1+m) * (signal L b r + 1))

private theorem signal_nonneg (hL : 0 < L) (hb : 0 < b) (hr : 0 < r) (hr' : r ≤ 1) :
    0 ≤ signal L b r := by
  have := sub_nonneg.mpr hr'
  unfold signal
  positivity

private theorem scale_pos (hm : 0 < m) (ht : 0 < t) (hb : 0 < b)
    (hL : 0 < L) (hr : 0 < r) (hr' : r ≤ 1) : 0 < scale m t b L r := by
  have hw := signal_nonneg hL hb hr hr'
  unfold scale noise
  positivity

/-- Along the curve the derivative in v vanishes. Its derivative in r
is thus the signal derivative times the velocity of w. -/
private theorem curve_deriv (hm : 0 < m) (ht : 0 < t) (hb : 0 < b)
    (hL : 0 < L) (he : L * (1 / (m+t) + b / t) = 1) (hr : 0 < r) (hr' : r ≤ 1) :
    HasDerivAt (curve m t a b L)
      ((noise L b r - t) * factor m t a b (signal L b r) (noise L b r) * scale m t b L r) r := by
  have hid := hasDerivAt_id' r
  have hn : HasDerivAt (noise L b) L r := by
    simpa only [mul_one] using! (hid.add_const b).const_mul L
  have hs : HasDerivAt (signal L b) (-L * (1 + b / r^2)) r := by
    convert (hn.mul (hid.const_sub 1)).div hid hr.ne' using 1 <;> try rfl
    simp only [Pi.mul_apply, noise]
    field_simp
    ring
  have hw := signal_nonneg hL hb hr hr'
  have hv : 0 < noise L b r := mul_pos hL (add_pos hr hb)
  have hu := psi_deriv (hs.add hn) (add_pos hm ht) (add_pos_of_nonneg_of_pos hw hv)
  have hv' := (psi_deriv hn ht hv).const_mul b
  have hw' := (psi_deriv (hs.add_const 1) (add_pos one_pos hm)
    (add_pos_of_nonneg_of_pos hw one_pos)).const_mul a
  have hh := stationary hb hL he hr
  have hf := factorization (a := a) hm ht hw hv hh
  convert (hu.add hv').sub hw' using 1 <;> try rfl
  simp only [Pi.add_apply]
  unfold scale
  rw [hh] at hf ⊢
  rw [show (noise L b r - t) * factor m t a b (signal L b r) (noise L b r) *
      (L * (1 + b / r ^ 2) / (t * noise L b r * (1+m) * (signal L b r + 1))) =
      ((t - noise L b r) * factor m t a b (signal L b r) (noise L b r) /
        (t * noise L b r * (1+m) * (signal L b r + 1))) * (-L * (1 + b / r^2)) by ring,
    ← hf]
  ring

/-- Only the matched point and the silent-input endpoint can attain
the minimum. This lemma isolates the derivative sign argument. -/
private theorem curve_min {f g h d : ℝ → ℝ} {c : ℝ}
    (hc : 0 < c) (hc' : c < 1) (hfc : f c = 0) (hf1 : 0 ≤ f 1)
    (hg : StrictMono g) (hgc : g c = 0)
    (hh : ∀ x y, 0 < x → x ≤ y → h y ≤ h x)
    (hd : ∀ x, 0 < x → x ≤ 1 → 0 < d x)
    (hf : ∀ x, 0 < x → x ≤ 1 → HasDerivAt f (g x * h x * d x) x)
    (hr : 0 < r) (hr' : r ≤ 1) : 0 ≤ f r := by
  have step {i j : ℝ} (hi : 0 < i) (hij : i < j) (hj : j ≤ 1) :
      ∃ u ∈ Set.Ioo i j, g u * h u * d u = (f j - f i) / (j-i) :=
    exists_hasDerivAt_eq_slope f (fun u => g u * h u * d u) hij
      (fun x hx => (hf x (hi.trans_le hx.1) (hx.2.trans hj)).continuousAt.continuousWithinAt)
      (fun x hx => hf x (hi.trans hx.1) (hx.2.le.trans hj))
  have hc0 : 0 ≤ h c := by
    obtain ⟨u, ⟨hcu, hu⟩, he⟩ := step hc hc' le_rfl
    have hd' := hd u (hc.trans hcu) hu.le
    have hg' : 0 < g u := hgc ▸ hg hcu
    have h₁ : 0 ≤ g u * h u * d u := by
      rw [he, hfc, sub_zero]
      exact div_nonneg hf1 (sub_nonneg.mpr hc'.le)
    exact ((mul_nonneg_iff_of_pos_left hg').mp
      ((mul_nonneg_iff_of_pos_right hd').mp h₁)).trans (hh c u hc hcu.le)
  rcases lt_trichotomy r c with hrc | hrc | hrc
  · obtain ⟨u, ⟨hru, huc⟩, he⟩ := step hr hrc hc'.le
    have hg' : g u < 0 := (hg huc).trans_eq hgc
    have hh' := hc0.trans (hh u c (hr.trans hru) huc.le)
    have hs := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hg'.le hh')
      (hd u (hr.trans hru) (huc.trans hc').le).le
    rw [he, hfc, div_le_iff₀ (sub_pos.mpr hrc)] at hs
    linarith
  · rw [hrc, hfc]
  rcases le_or_gt 0 (h r) with hp | hp
  · obtain ⟨u, ⟨hcu, hur⟩, he⟩ := step hc hrc hr'
    have hg' : 0 < g u := hgc ▸ hg hcu
    have hh' := hp.trans (hh u r (hc.trans hcu) hur.le)
    have hs := mul_nonneg (mul_nonneg hg'.le hh') (hd u (hc.trans hcu) (hur.le.trans hr')).le
    rw [he, hfc, le_div_iff₀ (sub_pos.mpr hrc)] at hs
    linarith
  rcases hr'.eq_or_lt with h | h
  · rwa [h]
  obtain ⟨u, ⟨hru, hu⟩, he⟩ := step hr h le_rfl
  have hg' : 0 < g u := hgc ▸ hg (hrc.trans hru)
  have hh' := (hh r u hr hru.le).trans hp.le
  have hs := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hg'.le hh')
    (hd u (hr.trans hru) hu.le).le
  rw [he, div_le_iff₀ (sub_pos.mpr h)] at hs
  linarith

/-- The scalar slope and intercept tests imply the full one-coordinate
Gaussian inequality, for any positive noise variance. -/
theorem slack_nonneg (hm : 0 < m) (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 < b)
    (test : scalarTest m t b a) (hw : 0 ≤ w) (hv : 0 < v) :
    0 ≤ slack m t a b w v := by
  let L := 1 / (1 / (m+t) + b/t)
  let c := t / (m+t)
  have hp : 0 < 1 / (m+t) + b/t := by positivity
  have hL : 0 < L := one_div_pos.mpr hp
  have hLc : L * (1 / (m+t) + b/t) = 1 := one_div_mul_cancel hp.ne'
  have hc : 0 < c := div_pos ht (add_pos hm ht)
  have hc' : c < 1 := (div_lt_one (add_pos hm ht)).mpr (lt_add_of_pos_left _ hm)
  have hnc : noise L b c = t := by
    unfold noise L c
    field_simp
  have hsc : signal L b c = m := by
    change noise L b c * (1-c) / c = m
    rw [hnc]
    unfold c
    field_simp
    ring
  have hfc : curve m t a b L c = 0 := by
    rw [curve, hnc, hsc, slack, div_self (add_pos hm ht).ne', div_self ht.ne', add_comm m 1,
      div_self (add_pos one_pos hm).ne', psi_one]
    ring
  have hf1 : 0 ≤ curve m t a b L 1 := by
    have h1 : signal L b 1 = 0 := by simp [signal]
    have hv0 : noise L b 1 = v0 m t b := by rw [noise, v0]; unfold L; ring
    rw [curve, h1, hv0, slack, zero_add, zero_add, gaussian_minimum hm ht hb, psi_reference hm]
    exact sub_nonneg.mpr test.2
  obtain ⟨r, hr, hr', hwr⟩ := parametrize hL hb hw
  have hg : StrictMono (fun u => noise L b u - t) :=
    fun _ _ h => sub_lt_sub_right (mul_lt_mul_of_pos_left (add_lt_add_left h b) hL) t
  have hf : 0 ≤ curve m t a b L r := curve_min
    (h := fun u => factor m t a b (signal L b u) (noise L b u))
    (d := scale m t b L) hc hc' hfc hf1 hg (sub_eq_zero.mpr hnc)
    (fun _ _ u h => factor_decreases hm ht ha hb hL test.1 u h)
    (fun _ u u' => scale_pos hm ht hb hL u u')
    (fun _ u u' => curve_deriv hm ht hb hL hLc u u') hr hr'
  have hs := stationary hb hL hLc hr
  unfold curve at hf
  rw [hwr] at hs hf
  exact hf.trans (minimize_noise hm ht hb hw (mul_pos hL (add_pos hr hb)) hv hs)

/-- Pointwise equivalence of the analytic tests (24) and the Gaussian
variance test (27), even with the receiver's noise floor. -/
theorem gaussian_iff_scalar {q : ℝ} (hm : 0 < m) (hq : 0 < q) (hqt : q ≤ t)
    (ha : 0 ≤ a) (hb : 0 < b) : gaussianTest m t q a b ↔ scalarTest m t b a := by
  refine ⟨scalar_of_gaussian hm hq hqt hb, ?_⟩
  intro test w v hw hv
  exact sub_nonneg.mp (slack_nonneg hm (hq.trans_le hqt) ha hb test hw (hq.trans_le hv))

open Deficits Weighted PhysicalCode PhysicalDiagonal EntropyKL Coordinates Weights

private theorem input_of_scalar {q q' P Q : ℝ} (hq : 0 < q) (hq' : 0 < q')
    (hP : 0 < P) (hQ : 0 < Q) (ha : 0 ≤ a) (hb : 0 < b)
    (h : scalarTest (q*P) (q*(1+q'*Q)) b a) : inputRow q q' P Q a b := by
  intro n x y hx hy _ _
  apply Finset.sum_nonneg
  intro i _
  have := hy i
  exact slack_nonneg (mul_pos hq hP) (by positivity) ha hb h
    (mul_nonneg hq.le (hx i)) (by positivity)

variable {c : Channel} {a₁ a₂ b₁ b₂ g₁ g₂ : ℝ}

/-- For a specified tuple of coefficients the balanced diagonal rows
are equivalent to both scalar tests. No sign assumptions on the tuple
are required. -/
theorem diagonal_iff_scalar (h₁ : 0 < c.P₁) (h₂ : 0 < c.P₂)
    (hq₁ : 0 < c.q₁) (hq₂ : 0 < c.q₂) :
    DiagonalRows c a₁ a₂ b₁ b₂ ↔ Converse.ScalarRows c a₁ a₂ b₁ b₂ := by
  refine ⟨scalar_rows_of_diagonal h₁ h₂ hq₁ hq₂, fun h => ?_⟩
  have ha₁ : 0 ≤ a₁ := (add_pos one_pos h.hb₂).le.trans h.ha₁
  have ha₂ : 0 ≤ a₂ := (add_pos one_pos h.hb₁).le.trans h.ha₂
  exact ⟨h.ha₁, h.ha₂, input_of_scalar hq₁ hq₂ h₁ h₂ ha₁ h.hb₁ h.test₁,
    input_of_scalar hq₂ hq₁ h₂ h₁ ha₂ h.hb₂ h.test₂⟩

/-- The block class consists only of actual independent centered
Gaussian laws with diagonal covariance and the two prescribed traces. -/
def Diagonal (c : Channel) (g₁ g₂ : ℝ) (n : ℕ) (e : Block) : Prop :=
  ∃ x y : Fin n → ℝ, (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ y i) ∧
    (∑ i, x i) = n * c.P₁ ∧ (∑ i, y i) = n * c.P₂ ∧
    e = channelBlock (input x) (input y) g₁ g₂

theorem diagonal_full {n : ℕ} {e : Block} (h : Diagonal c g₁ g₂ n e) :
    Full c g₁ g₂ n e := by
  obtain ⟨x, y, hx, hy, htx, hty, rfl⟩ := h
  exact ⟨⟨input x, inferInstance⟩, ⟨input y, inferInstance⟩,
    input_centered hx htx, input_centered hy hty, rfl⟩

/-- A fixed coefficient vector is tested on the same pair of Gaussian
laws at both receivers. -/
theorem physical_rows_iff (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    (hq₁ : 0 < c.q₁) (hq₂ : 0 < c.q₂) :
    (∀ n e, 0 < n → Diagonal c g₁ g₂ n e → Rows c n e a₁ a₂ b₁ b₂) ↔
      DiagonalRows c a₁ a₂ b₁ b₂ := by
  constructor
  · apply restrict_diagonal hq₁ hq₂
    intro n _ x y hx hy htx hty
    have hr₁ := receiver_profiles g₂ c.hp₁ c.hp₂ hx hy htx hty
    have hr₂ := receiver_profiles g₁ c.hp₂ c.hp₁ hy hx hty htx
    rw [hg₂] at hr₁
    rw [hg₁] at hr₂
    exact ⟨_, ⟨x, y, hx, hy, htx, hty, rfl⟩, hr₁.1, hr₂.1, hr₂.2, hr₁.2⟩
  · rintro h n e _ ⟨x, y, hx, hy, htx, hty, rfl⟩
    have hr₁ := receiver_profiles g₂ c.hp₁ c.hp₂ hx hy htx hty
    have hr₂ := receiver_profiles g₁ c.hp₂ c.hp₁ hy hx hty htx
    rw [hg₂] at hr₁
    rw [hg₁] at hr₂
    have h₁ := h.row₁ n x y hx hy htx hty
    have h₂ := h.row₂ n y x hy hx hty htx
    rw [sum_slack hq₁, ← hr₁.1, ← hr₁.2, ← hr₂.2] at h₁
    rw [sum_slack hq₂, ← hr₂.1, ← hr₂.2, ← hr₁.2] at h₂
    refine ⟨?_, ?_, h.balance₁, h.balance₂⟩
    · dsimp only [E₁, F₁, F₂, channelBlock, block, Channel.S₁, Channel.B₁, Channel.B₂]
      linarith only [h₁]
    · dsimp only [E₂, F₁, F₂, channelBlock, block, Channel.S₂, Channel.B₁, Channel.B₂]
      linarith only [h₂]

/-- The exact normalized test for the diagonal Gaussian block class.
There are no interpolation, converse or existence hypotheses. -/
theorem W_iff_test (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    (h₁ : 0 < c.P₁) (h₂ : 0 < c.P₂) (hq₁ : 0 < c.q₁) (hq₂ : 0 < c.q₂) :
    W c (Diagonal c g₁ g₂) ↔ Test c.q₁ c.q₂ c.P₁ c.P₂ := by
  unfold W
  simp_rw [physical_rows_iff hg₁ hg₂ hq₁ hq₂, diagonal_iff_scalar h₁ h₂ hq₁ hq₂]
  exact (Converse.test_iff_scalar_rows h₁ h₂).symm

/-- Theorem 3 restricted to diagonal Gaussian inputs, in the ordered
closed form. A single tuple of weights works for every positive dimension. -/
theorem theorem_three (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    (h₁ : 0 < c.P₁) (h₂ : 0 < c.P₂) (hq₁ : 0 < c.q₁) (hq₂ : 0 < c.q₂)
    (hord : signalFraction c.P₂ c.q₁ c.P₁ ≤ signalFraction c.P₁ c.q₂ c.P₂) :
    W c (Diagonal c g₁ g₂) ↔
      closedTest (signalFraction c.P₁ c.q₂ c.P₂) (signalFraction c.P₂ c.q₁ c.P₁)
        (gainRatio c.q₁ c.q₂ c.P₁ c.P₂) (gainRatio c.q₂ c.q₁ c.P₂ c.P₁) :=
  (W_iff_test hg₁ hg₂ h₁ h₂ hq₁ hq₂).trans (test_iff_closedTest hq₁ hq₂ h₁ h₂ hord)

end
end TIN.DiagonalSufficiency
