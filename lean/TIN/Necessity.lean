import TIN.Gaussian
import TIN.Converse

/-!
# Necessity for diagonal Gaussian tests

We start at scalar variances. The row assumption quantifies over *all* diagonal
allocations of the two scaled variances with prescribed traces, using twice
the scalar Gaussian divergence as in (27). The Gaussian-law formula, the
realization by a code, and general (non-Gaussian) entropy inequalities are
outside this statement.
-/

namespace TIN.Necessity

open TIN.Sharp TIN.Weights Filter Topology

noncomputable section

variable {m t q a b : ℝ}

/-- The family (27), with signal variance w and disturbance variance v. -/
def gaussianTest (m t q a b : ℝ) : Prop :=
  ∀ w v : ℝ, 0 ≤ w → q ≤ v →
    a * psi ((w + 1) / (1 + m)) ≤ psi ((w + v) / (m + t)) + b * psi (v / t)

/-- Twice the left side of the entropy comparison minus twice its right
side, expressed using the variance ratios. -/
def slack (m t a b w v : ℝ) : ℝ :=
  psi ((w + v) / (m + t)) + b * psi (v / t) - a * psi ((w + 1) / (1 + m))

/-- In one row the two diagonal variances are those of hⱼᵢ Xᵢ and hⱼᵢ Vᵢ.
Their averages are m,t, with v ≥ q accounting for receiver noise. -/
def diagonalTest (m t q a b : ℝ) : Prop :=
  ∀ (n : ℕ) (w v : Fin n → ℝ), (∀ i, 0 ≤ w i) → (∀ i, q ≤ v i) →
    (∑ i, w i) = n * m → (∑ i, v i) = n * t →
    0 ≤ ∑ i, slack m t a b (w i) (v i)


/-- Energy asymptotics of the scalar divergence, permitting an additive shift. -/
theorem psi_slope {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c) :
    Tendsto (fun x : ℝ => psi ((x + c) / r) / x) atTop (𝓝 (1 / r)) := by
  have htop : Tendsto (fun x : ℝ => x + c) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right hc) tendsto_id
  have hlog := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (htop.atTop_div_const hr)
  have hfac : Tendsto (fun x : ℝ => (x + c) / r / x) atTop (𝓝 (1 / r)) := by
    have h : Tendsto (fun x : ℝ => (1 + c / x) / r) atTop (𝓝 (1 / r)) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := c)).div_atTop (tendsto_id (x := atTop)))).div_const r
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [div_right_comm (x+c), add_div x c, div_self hx.ne']
  have hconst : Tendsto (fun x : ℝ => 1 / x) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_id
  have ht := (hfac.sub hconst).sub (hlog.mul hfac)
  rw [sub_zero, zero_mul, sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hv : 0 < (x + c) / r := by positivity
  simp only [Function.comp_apply, id_eq, psi, sub_div, ← mul_div_assoc,
    div_mul_cancel₀ _ hv.ne']

/-- The large-v limit gives the bound on b before its sign is known. -/
theorem disturbance_slope (hm : 0 < m) (ht : 0 < t) (h : gaussianTest m t q a b) :
    -t / (m + t) ≤ b := by
  have hr := add_pos hm ht
  have hl : Tendsto (fun x : ℝ => a * psi (1 / (1 + m)) / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlim : 0 ≤ 1 / (m + t) + b * (1 / t) := by
    apply le_of_tendsto_of_tendsto hl
      ((psi_slope hr (le_refl 0)).add ((psi_slope ht (le_refl 0)).const_mul b))
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop q] with x hx hxq
    have hw := div_le_div_of_nonneg_right (h 0 x le_rfl hxq) hx.le
    simpa only [zero_add, add_zero, add_div, mul_div_assoc b] using hw
  rw [div_le_iff₀ hr]
  have h' := mul_nonneg hlim (mul_pos hr ht).le
  field_simp at h'
  linarith

/-- The large-w limit at nominal disturbance t bounds a by 1/z. -/
theorem signal_slope (hm : 0 < m) (ht : 0 < t) (hqt : q ≤ t) (h : gaussianTest m t q a b) :
    a ≤ (1 + m) / (m + t) := by
  have hr := add_pos hm ht
  have hs := add_pos zero_lt_one hm
  have hlim : a * (1 / (1 + m)) ≤ 1 / (m + t) := by
    apply le_of_tendsto_of_tendsto ((psi_slope hs zero_le_one).const_mul a) (psi_slope hr ht.le)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hw := div_le_div_of_nonneg_right (h x t hx.le hqt) hx.le
    simpa only [div_self ht.ne', psi_one, mul_zero, add_zero, mul_div_assoc a] using hw
  rwa [← mul_div_assoc, mul_one, div_le_div_iff₀ hs hr, one_mul, ← le_div_iff₀ hr] at hlim

theorem b_gt_neg_one (hm : 0 < m) (ht : 0 < t) (h : gaussianTest m t q a b) :
    -1 < b := by
  apply lt_of_lt_of_le _ (disturbance_slope hm ht h)
  rw [lt_div_iff₀ (add_pos hm ht)]
  linarith

/-- A silent coordinate with v = m+t forces a strictly positive b once a > 0. -/
theorem b_pos (hm : 0 < m) (ht : 0 < t) (hqt : q ≤ t) (ha : 0 < a)
    (h : gaussianTest m t q a b) : 0 < b := by
  have hr := add_pos hm ht
  have hw := h 0 (m+t) le_rfl (hqt.trans (le_add_of_nonneg_left hm.le))
  rw [zero_add, zero_add, div_self hr.ne', psi_one, zero_add, psi_reference hm] at hw
  have hp := psi_pos (div_pos hr ht) ((one_lt_div ht).mpr (lt_add_of_pos_left _ hm)).ne'
  exact (mul_pos_iff_of_pos_right hp).mp ((mul_pos ha (h0_pos hm)).trans_le hw)

/-- For positive b, (27) forces both conditions in (24). -/
theorem scalar_of_gaussian (hm : 0 < m) (hq : 0 < q) (hqt : q ≤ t) (hb : 0 < b)
    (h : gaussianTest m t q a b) : scalarTest m t b a := by
  have ht := hq.trans_le hqt
  refine ⟨signal_slope hm ht hqt h, (zero_signal_iff hm ht hb hq hqt).mp ?_⟩
  intro v hv
  simpa only [zero_add] using h 0 v le_rfl hv


/-- The aggregate contribution of n compensating variance ratios tends to
zero, for either sign of the fixed displacement c. -/
theorem psi_compensation (c : ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ) * psi (1 + c / n)) atTop (𝓝 0) := by
  have hx : Tendsto (fun n : ℕ => 1 + c / n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := c)).div_atTop tendsto_natCast_atTop_atTop)
  have hu : Tendsto (fun n : ℕ => c^2 / n / (1 + c / n)) atTop (𝓝 0) := by
    simpa [Pi.div_def] using (((tendsto_const_nhds (x := c^2)).div_atTop tendsto_natCast_atTop_atTop).div
      hx one_ne_zero)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [hx.eventually (eventually_gt_nhds zero_lt_one)] with n h
    exact mul_nonneg (Nat.cast_nonneg n) (psi_nonneg h)
  filter_upwards [hx.eventually (eventually_gt_nhds zero_lt_one), eventually_gt_atTop 0]
    with n h hn
  have hn' : 0 < (n:ℝ) := by positivity
  have h₁ : ∀ v : ℝ, 0 < v → psi v ≤ (v - 1)^2 / v := by
    intro v hv
    calc
      psi v ≤ v - 1 - (1 - v⁻¹) := sub_le_sub_left (Real.one_sub_inv_le_log_of_pos hv) _
      _ = (v - 1)^2 / v := by field_simp
  apply (mul_le_mul_of_nonneg_left (h₁ _ h) hn'.le).trans
  rw [add_sub_cancel_left, ← mul_div_assoc]
  exact le_of_eq (congrArg (fun z => z / (1 + c / n))
    (show (n:ℝ) * (c / n)^2 = c^2 / n by field_simp))

private theorem compensate_slack (hm : 0 < m) (ht : 0 < t) (a b w v : ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ) * slack m t a b (m + (m-w)/n) (t + (t-v)/n))
      atTop (𝓝 0) := by
  have hr := add_pos hm ht
  have hs := add_pos zero_lt_one hm
  have h := ((psi_compensation (((m-w)+(t-v))/(m+t))).add
    ((psi_compensation ((t-v)/t)).const_mul b)).sub
      ((psi_compensation ((m-w)/(1+m))).const_mul a)
  simp only [mul_zero, add_zero, sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n:ℝ) := by positivity
  have eq₁ : (m+(m-w)/n + (t+(t-v)/n))/(m+t) = 1 + ((m-w)+(t-v))/(m+t)/n := by
    field_simp; ring
  have eq₂ : (t+(t-v)/n)/t = 1 + (t-v)/t/n := by field_simp
  have eq₃ : (m+(m-w)/n+1)/(1+m) = 1 + (m-w)/(1+m)/n := by field_simp; ring
  rw [slack, eq₁, eq₂, eq₃]
  ring

/-- Derive the unrestricted one-coordinate inequality (27) from all finite
diagonal allocations. Only one coordinate is exceptional. The remaining n
coordinates enforce the exact traces, including the noise floor q. -/
theorem gaussian_of_diagonal (hm : 0 < m) (hq : 0 < q) (hqt : q < t)
    (h : diagonalTest m t q a b) : gaussianTest m t q a b := by
  intro w v hw hv
  have ht := hq.trans hqt
  have hfloor : Tendsto (fun n : ℕ => t + (t - v) / n) atTop (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t)).add
      ((tendsto_const_nhds (x := t-v)).div_atTop tendsto_natCast_atTop_atTop)
  have hlim := (tendsto_const_nhds (x := slack m t a b w v)).add
    (compensate_slack hm ht a b w v)
  rw [add_zero] at hlim
  rw [← sub_nonneg]
  change 0 ≤ slack m t a b w v
  apply ge_of_tendsto hlim
  filter_upwards [Gaussian.allocation_feasible hm hw, Gaussian.allocation_feasible ht
      (hq.le.trans hv), hfloor.eventually (eventually_ge_nhds hqt)] with n hw' hv' hn
  have hnoise : ∀ i, q ≤ Gaussian.allocation t v n i := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [Gaussian.allocation] using hv
    · simpa [Gaussian.allocation] using hn
  have hh := h _ _ _ hw'.1 hnoise hw'.2 hv'.2
  rw [Fin.sum_univ_succ] at hh
  simpa only [Gaussian.allocation, Fin.cons_zero, Fin.cons_succ, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hh


/-- A test on diagonal input powers before multiplying by the outgoing gain.
Here q and q' are squared gains. The vectors x and y represent the desired
and interfering users' diagonal input variances, respectively. -/
def inputRow (q q' P P' a b : ℝ) : Prop :=
  ∀ (n : ℕ) (x y : Fin n → ℝ), (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) →
    (∑ i, x i) = n * P → (∑ i, y i) = n * P' →
    0 ≤ ∑ i, slack (q * P) (q * (1 + q' * P')) a b (q * x i) (q * (1 + q' * y i))

/-- Realize the two scaled allocations by nonnegative diagonal input powers
with exactly the prescribed traces. -/
theorem diagonal_of_input {q' P P' : ℝ} (hq : 0 < q) (hq' : 0 < q')
    (h : inputRow q q' P P' a b) : diagonalTest (q * P) (q * (1 + q' * P')) q a b := by
  intro n w v hw hv hsw hsv
  let x := fun i => w i / q
  let y := fun i => (v i / q - 1) / q'
  have hx : ∀ i, 0 ≤ x i := fun i => div_nonneg (hw i) hq.le
  have hy : ∀ i, 0 ≤ y i :=
    fun i => div_nonneg (sub_nonneg.mpr ((one_le_div hq).mpr (hv i))) hq'.le
  have hsx : ∑ i, x i = n * P := by
    simp only [x, ← Finset.sum_div, hsw]
    field_simp
  have hsy : ∑ i, y i = n * P' := by
    simp only [y, ← Finset.sum_div, Finset.sum_sub_distrib, hsv, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp
    ring
  have hh := h n x y hx hy hsx hsy
  simpa only [x, y, mul_div_cancel₀ _ hq'.ne', add_sub_cancel, mul_div_cancel₀ _ hq.ne'] using hh

/-- Start with arbitrary real coefficients for the two rows, subject only to the
two balance inequalities. Each row is tested on all full-trace input pairs. -/
structure DiagonalRows (c : Deficits.Channel) (a₁ a₂ b₁ b₂ : ℝ) : Prop where
  balance₁ : 1 + b₂ ≤ a₁
  balance₂ : 1 + b₁ ≤ a₂
  row₁ : inputRow c.q₁ c.q₂ c.P₁ c.P₂ a₁ b₁
  row₂ : inputRow c.q₂ c.q₁ c.P₂ c.P₁ a₂ b₂

variable {c : Deficits.Channel} {a₁ a₂ b₁ b₂ : ℝ}

/-- Necessity without a sign assumption on any coefficient. The two limits
in v first imply aᵢ > 0 by the opposite row's balance. The zero-signal test
then gives bᵢ > 0. The limits in w and the optimized silent coordinate give
the two scalar tests (24), including aᵢ ≤ 1/zᵢ. -/
theorem scalar_rows_of_diagonal (h₁ : 0 < c.P₁) (h₂ : 0 < c.P₂)
    (hq₁ : 0 < c.q₁) (hq₂ : 0 < c.q₂) (h : DiagonalRows c a₁ a₂ b₁ b₂) :
    Converse.ScalarRows c a₁ a₂ b₁ b₂ := by
  have hm₁ := mul_pos hq₁ h₁
  have hm₂ := mul_pos hq₂ h₂
  have ht₁ := mul_pos hq₁ c.B₁_pos
  have ht₂ := mul_pos hq₂ c.B₂_pos
  have hf₁ : c.q₁ < c.q₁ * c.B₁ := lt_mul_of_one_lt_right hq₁ (lt_add_of_pos_right _ hm₂)
  have hf₂ : c.q₂ < c.q₂ * c.B₂ := lt_mul_of_one_lt_right hq₂ (lt_add_of_pos_right _ hm₁)
  have g₁ := gaussian_of_diagonal hm₁ hq₁ hf₁ (diagonal_of_input hq₁ hq₂ h.row₁)
  have g₂ := gaussian_of_diagonal hm₂ hq₂ hf₂ (diagonal_of_input hq₂ hq₁ h.row₂)
  have ha₁ : 0 < a₁ := by linarith only [b_gt_neg_one hm₂ ht₂ g₂, h.balance₁]
  have ha₂ : 0 < a₂ := by linarith only [b_gt_neg_one hm₁ ht₁ g₁, h.balance₂]
  have hb₁ := b_pos hm₁ ht₁ hf₁.le ha₁ g₁
  have hb₂ := b_pos hm₂ ht₂ hf₂.le ha₂ g₂
  exact ⟨hq₁, hq₂, hb₁, hb₂, h.balance₁, h.balance₂,
    scalar_of_gaussian hm₁ hq₁ hf₁.le hb₁ g₁, scalar_of_gaussian hm₂ hq₂ hf₂.le hb₂ g₂⟩

/-- Necessity of the normalized test (29) from a single, length-independent
choice of coefficients valid on all diagonal input powers. -/
theorem test_of_diagonal (h₁ : 0 < c.P₁) (h₂ : 0 < c.P₂)
    (hq₁ : 0 < c.q₁) (hq₂ : 0 < c.q₂) (h : DiagonalRows c a₁ a₂ b₁ b₂) :
    Coordinates.Test c.q₁ c.q₂ c.P₁ c.P₂ :=
  (Converse.test_iff_scalar_rows h₁ h₂).mpr
    ⟨_, _, _, _, scalar_rows_of_diagonal h₁ h₂ hq₁ hq₂ h⟩

/-- In the order p₂ ≤ p₁ the same necessary condition is precisely (16)–(17). -/
theorem closed_of_diagonal (h₁ : 0 < c.P₁) (h₂ : 0 < c.P₂)
    (hq₁ : 0 < c.q₁) (hq₂ : 0 < c.q₂) (h : DiagonalRows c a₁ a₂ b₁ b₂)
    (hord : Coordinates.signalFraction c.P₂ c.q₁ c.P₁ ≤
      Coordinates.signalFraction c.P₁ c.q₂ c.P₂) :
    closedTest (Coordinates.signalFraction c.P₁ c.q₂ c.P₂)
      (Coordinates.signalFraction c.P₂ c.q₁ c.P₁)
      (Coordinates.gainRatio c.q₁ c.q₂ c.P₁ c.P₂) (Coordinates.gainRatio c.q₂ c.q₁ c.P₂ c.P₁) :=
  (Coordinates.test_iff_closedTest hq₁ hq₂ h₁ h₂ hord).mp (test_of_diagonal h₁ h₂ hq₁ hq₂ h)

end

end TIN.Necessity
