import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two noise levels for the symmetric channel

Real scalar algebra in (49) and (51) of the manuscript. The receiver comparisons
and Gaussian smoothing inequalities are hypotheses. No law of an input or output
is modeled here. The same coefficient pair is used at both receivers.
-/

namespace TIN.TwoLevels

/-- The mixing weight of the second comparison. -/
noncomputable def alpha (x : ℝ) : ℝ := 1 - 1 / x

/-- Coefficient of the opposite input in the first comparison, given the second. -/
noncomputable def first (x L₂ : ℝ) : ℝ := (x - 1) * (1 - L₂)

theorem alpha_mem {x : ℝ} (hx : 1 < x) : 0 < alpha x ∧ alpha x < 1 := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  exact ⟨sub_pos.mpr ((div_lt_one hx0).mpr hx), sub_lt_self 1 (one_div_pos.mpr hx0)⟩

theorem weights {x : ℝ} (hx : 1 < x) (L₂ : ℝ) :
    (1 - alpha x) * x = 1 ∧ (1 - alpha x) * first x L₂ + alpha x * L₂ = alpha x := by
  have h : (1 - alpha x) * x = 1 := by
    unfold alpha
    rw [sub_sub_cancel, one_div_mul_cancel (zero_lt_one.trans hx).ne']
  refine ⟨h, ?_⟩
  unfold first
  calc
    _ = ((1 - alpha x) * x - (1 - alpha x)) * (1 - L₂) + alpha x * L₂ := by ring
    _ = alpha x := by rw [h]; ring

/-- (49) at a single receiver. `Es` is its scaled smoothed deficit, `Gi` and
`Gj` are the scaled deficits at variance s. At variance 1 the deficit is x F. -/
theorem cancellation {x L₂ E Es F Gi Gj : ℝ} (hx : 1 < x)
    (hs : Es ≤ E) (h₁ : x * F - first x L₂ * Gj ≤ Es)
    (h₂ : Gi - L₂ * Gj ≤ Es) :
    alpha x * (Gi - Gj) ≤ Es - F ∧ Es - F ≤ E - F := by
  obtain ⟨ha, hb⟩ := alpha_mem hx
  obtain ⟨hw, hL⟩ := weights hx L₂
  refine ⟨?_, sub_le_sub hs le_rfl⟩
  have h := add_le_add (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hb.le))
    (mul_le_mul_of_nonneg_left h₂ ha.le)
  linarith only [h, congrArg (· * F) hw, congrArg (· * Gj) hL]

/-- Summing (49) cancels the auxiliary terms and retains both smoothing losses. -/
theorem cancellation_sum {x L₂ E₁ E₂ S₁ S₂ F₁ F₂ G₁ G₂ : ℝ} (hx : 1 < x)
    (hs₁ : S₁ ≤ E₁) (hs₂ : S₂ ≤ E₂)
    (h₁₁ : x * F₁ - first x L₂ * G₂ ≤ S₁) (h₁₂ : G₁ - L₂ * G₂ ≤ S₁)
    (h₂₁ : x * F₂ - first x L₂ * G₁ ≤ S₂) (h₂₂ : G₂ - L₂ * G₁ ≤ S₂) :
    0 ≤ (E₁ - S₁) + (E₂ - S₂) ∧
    (E₁ - S₁) + (E₂ - S₂) ≤ (E₁ - F₁) + (E₂ - F₂) := by
  refine ⟨add_nonneg (sub_nonneg.mpr hs₁) (sub_nonneg.mpr hs₂), ?_⟩
  linarith only [(cancellation hx hs₁ h₁₁ h₁₂).1, (cancellation hx hs₂ h₂₁ h₂₂).1]

/-- The positive lower bounds A, B on the two coefficients force 0 < L₂ < 1. -/
theorem coefficient_interval {x A B L₂ : ℝ} (hx : 1 < x) (hA : 0 < A) (hB : 0 < B) :
    (0 < L₂ ∧ L₂ < 1 ∧ A ≤ first x L₂ ∧ B ≤ L₂) ↔
    (B ≤ L₂ ∧ L₂ ≤ 1 - A / (x - 1)) := by
  have hx1 := sub_pos.mpr hx
  have hfirst : A ≤ first x L₂ ↔ L₂ ≤ 1 - A / (x - 1) := by
    rw [le_sub_comm, div_le_iff₀ hx1, first, mul_comm (1 - L₂)]
  exact ⟨fun h => ⟨h.2.2.2, hfirst.mp h.2.2.1⟩, fun h =>
    ⟨hB.trans_le h.1, h.2.trans_lt (sub_lt_self 1 (div_pos hA hx1)),
      hfirst.mpr h.2, h.1⟩⟩

/-- Feasibility is equivalent to nonemptiness of the interval in (51).
The proof takes the lower endpoint B as the witness. -/
theorem coefficient_elimination {x A B : ℝ} (hx : 1 < x) (hA : 0 < A) (hB : 0 < B) :
    (∃ L₂, 0 < L₂ ∧ L₂ < 1 ∧ A ≤ first x L₂ ∧ B ≤ L₂) ↔ B ≤ 1 - A / (x - 1) := by
  simp only [coefficient_interval hx hA hB]
  exact ⟨fun ⟨_, h₁, h₂⟩ => h₁.trans h₂, fun h => ⟨B, le_rfl, h⟩⟩

/-- The scalar deficit function M_m(v), with natural logarithms.
All analytic results below restrict m and the variance v to the positive reals. -/
noncomputable def M (m v : ℝ) : ℝ := (m + v) * Real.log (1 + m / v) - m

theorem M_pos {m v : ℝ} (hm : 0 < m) (hv : 0 < v) : 0 < M m v := by
  have hr : 1 < 1 + m / v := lt_add_of_pos_right 1 (div_pos hm hv)
  have hi : (1 + m / v)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  have h := Real.log_lt_sub_one_of_pos (inv_pos.mpr (zero_lt_one.trans hr)) hi.ne
  rw [Real.log_inv] at h
  have he : (m + v) * (1 + m / v)⁻¹ = v := by
    have hr0 := zero_lt_one.trans hr
    rw [← div_eq_mul_inv, div_eq_iff hr0.ne']
    field_simp
    ring
  unfold M
  linarith only [mul_lt_mul_of_pos_left h (add_pos hm hv), he]

/-- An explicit upper bound for the inverse search. -/
theorem M_upper {m v : ℝ} (hm : 0 < m) (hv : 0 < v) : M m v ≤ m^2 / v := by
  have h := Real.log_le_sub_one_of_pos (add_pos zero_lt_one (div_pos hm hv))
  calc
    M m v ≤ (m + v) * (1 + m / v - 1) - m :=
      sub_le_sub (mul_le_mul_of_nonneg_left h (add_pos hm hv).le) le_rfl
    _ = m^2 / v := by field_simp; ring

/-- Strict decrease from two elementary logarithm bounds, without differentiation. -/
theorem M_strictAntiOn {m : ℝ} (hm : 0 < m) : StrictAntiOn (M m) (Set.Ioi 0) := by
  intro u hu v hv huv
  change 0 < u at hu
  change 0 < v at hv
  have hr : 1 < 1 + m / v := lt_add_of_pos_right 1 (div_pos hm hv)
  have hu' := add_pos zero_lt_one (div_pos hm hu)
  have hv' := zero_lt_one.trans hr
  have h₁ := Real.log_lt_sub_one_of_pos hv' hr.ne'
  have h₂ := Real.log_le_sub_one_of_pos (div_pos hv' hu')
  rw [Real.log_div hv'.ne' hu'.ne'] at h₂
  have he : (m + u) * ((1 + m / v) / (1 + m / u) - 1) =
      -(v - u) * (m / v) := by
    field_simp
    ring
  unfold M
  linarith only [mul_lt_mul_of_pos_left h₁ (sub_pos.mpr huv),
    mul_le_mul_of_nonneg_left h₂ (add_pos hm hu).le, he]

theorem M_continuousOn {m : ℝ} (hm : 0 < m) : ContinuousOn (M m) (Set.Ioi 0) := by
  have hd : ContinuousOn (fun v => m / v) (Set.Ioi 0) :=
    continuousOn_const.div continuousOn_id (fun _ hv => (Set.mem_Ioi.mp hv).ne')
  have hl : ContinuousOn (fun v => Real.log (1 + m / v)) (Set.Ioi 0) :=
    (continuousOn_const.add hd).log fun _ hv =>
      (add_pos zero_lt_one (div_pos hm (Set.mem_Ioi.mp hv))).ne'
  exact ((continuousOn_const.add continuousOn_id).mul hl).sub continuousOn_const

/-- For 0 < τ < θ, the requested inverse argument M(τ)-M(θ) is strictly
between 0 and M(τ). An upper bracket τ + m²/(M(τ)-M(θ)) suffices. -/
theorem inverse_exists {m τ θ : ℝ} (hm : 0 < m) (hτ : 0 < τ) (hθ : τ < θ) :
    ∃ d ∈ Set.Ioi (0 : ℝ), M m d = M m τ - M m θ := by
  let z := M m τ - M m θ
  have hθ0 := hτ.trans hθ
  have hz : 0 < z := sub_pos.mpr (M_strictAntiOn hm hτ hθ0 hθ)
  let b := τ + m^2 / z
  have hτb : τ ≤ b := le_add_of_nonneg_right (div_nonneg (sq_nonneg m) hz.le)
  have hb : 0 < b := hτ.trans_le hτb
  have hmb : M m b ≤ z := by
    apply (M_upper hm hb).trans
    rw [div_le_iff₀ hb, mul_comm, ← div_le_iff₀ hz]
    exact le_add_of_nonneg_left hτ.le
  have hc : ContinuousOn (M m) (Set.Icc τ b) :=
    (M_continuousOn hm).mono fun _ h => hτ.trans_le h.1
  obtain ⟨d, hd, hmd⟩ := intermediate_value_Icc' hτb hc
    (show z ∈ Set.Icc (M m b) (M m τ) from ⟨hmb, (sub_lt_self _ (M_pos hm hθ0)).le⟩)
  exact ⟨d, hτ.trans_le hd.1, hmd⟩

/-- Inverse of M_m restricted to positive variances. We use it only at arguments
in its range, as certified by `inverse_exists`. -/
noncomputable def inverseM (m : ℝ) : ℝ → ℝ :=
  Function.invFunOn (M m) (Set.Ioi 0)

theorem inverse_spec {m τ θ : ℝ} (hm : 0 < m) (hτ : 0 < τ) (hθ : τ < θ) :
    let d := inverseM m (M m τ - M m θ)
    τ < d ∧ M m d = M m τ - M m θ := by
  have hex := inverse_exists hm hτ hθ
  have hd := Function.invFunOn_mem hex
  have eq := Function.invFunOn_eq hex
  exact ⟨(M_strictAntiOn hm |>.lt_iff_gt hd hτ).mp
    (eq.trans_lt (sub_lt_self _ (M_pos hm (hτ.trans hθ)))), eq⟩

/-- The normalized margin at target variance θ and coefficient L. -/
noncomputable def margin (m q s θ L : ℝ) : ℝ :=
  (M m (q * (m + s)) - M m ((q + L) * (m + s)) - M m θ) / (m + q * (m + s))

/-- The lower endpoint for a single coefficient in (51). -/
noncomputable def Lmin (m q s θ : ℝ) : ℝ :=
  (inverseM m (M m (q * (m + s)) - M m θ) - q * (m + s)) / (m + s)

theorem Lmin_pos {m q s θ : ℝ} (hm : 0 < m) (hq : 0 < q) (hs : 1 ≤ s)
    (hθ : q * (m + s) < θ) : 0 < Lmin m q s θ := by
  have hms := add_pos hm (zero_lt_one.trans_le hs)
  exact div_pos (sub_pos.mpr (inverse_spec hm (mul_pos hq hms) hθ).1) hms

/-- The single-comparison equivalence in (51), including its boundary. -/
theorem margin_nonneg_iff {m q s θ L : ℝ} (hm : 0 < m) (hq : 0 < q) (hs : 1 ≤ s)
    (hθ : q * (m + s) < θ) (hL : 0 ≤ L) :
    0 ≤ margin m q s θ L ↔ Lmin m q s θ ≤ L := by
  have hms := add_pos hm (zero_lt_one.trans_le hs)
  have hτ := mul_pos hq hms
  have hv := mul_pos (add_pos_of_pos_of_nonneg hq hL) hms
  obtain ⟨hd, he⟩ := inverse_spec hm hτ hθ
  unfold margin Lmin
  rw [le_div_iff₀ (add_pos hm hτ), zero_mul, div_le_iff₀ hms]
  have hanti := (M_strictAntiOn hm).le_iff_ge (Set.mem_Ioi.mpr hv) (Set.mem_Ioi.mpr (hτ.trans hd))
  rw [he, add_mul q L] at hanti
  rw [add_mul q L]
  constructor
  · intro h
    have hh := hanti.mp (by linarith only [h])
    linarith only [hh]
  · intro h
    have hh := hanti.mpr (by linarith only [h])
    linarith only [hh]

/-- The channel parameter x=B/R, with B=1+m and R=m+qB. -/
noncomputable def ratio (m q : ℝ) : ℝ := (1 + m) / (m + q * (1 + m))

theorem ratio_gt_one {m q s : ℝ} (hm : 0 < m) (hq : 0 < q) (hs : 1 ≤ s)
    (hτ : q * (m + s) < 1) : 1 < ratio m q := by
  unfold ratio
  rw [lt_div_iff₀ (add_pos hm (mul_pos hq (add_pos zero_lt_one hm)))]
  linarith only [hτ, mul_le_mul_of_nonneg_left hs hq.le]

/-- The two-level test at fixed s, retaining the witness L₂. -/
def admissible (m q s L₂ : ℝ) : Prop :=
  0 < L₂ ∧ L₂ < 1 ∧ 0 ≤ margin m q s 1 (first (ratio m q) L₂) ∧
    0 ≤ margin m q s s L₂

/-- The admissible coefficients are exactly the closed interval in the paper. -/
theorem admissible_iff {m q s L₂ : ℝ} (hm : 0 < m) (hq : 0 < q) (hs : 1 ≤ s)
    (hτ : q * (m + s) < 1) :
    admissible m q s L₂ ↔
      Lmin m q s s ≤ L₂ ∧ L₂ ≤ 1 - Lmin m q s 1 / (ratio m q - 1) := by
  have hx := ratio_gt_one hm hq hs hτ
  have hθ := hτ.trans_le hs
  rw [← coefficient_interval hx (Lmin_pos hm hq hs hτ) (Lmin_pos hm hq hs hθ)]
  unfold admissible
  have ha (h : L₂ < 1) := margin_nonneg_iff hm hq hs hτ
    (show 0 ≤ first (ratio m q) L₂ from
      (mul_pos (sub_pos.mpr hx) (sub_pos.mpr h)).le)
  constructor
  · rintro ⟨hL, hU, h₁, h₂⟩
    exact ⟨hL, hU, (ha hU).mp h₁, (margin_nonneg_iff hm hq hs hθ hL.le).mp h₂⟩
  · rintro ⟨hL, hU, h₁, h₂⟩
    exact ⟨hL, hU, (ha hU).mpr h₁, (margin_nonneg_iff hm hq hs hθ hL.le).mpr h₂⟩

/-- The feasibility-elimination step of (51) for the actual logarithmic M. -/
theorem feasible_iff {m q s : ℝ} (hm : 0 < m) (hq : 0 < q) (hs : 1 ≤ s)
    (hτ : q * (m + s) < 1) :
    (∃ L₂, admissible m q s L₂) ↔
      Lmin m q s s ≤ 1 - Lmin m q s 1 / (ratio m q - 1) := by
  simp only [admissible_iff hm hq hs hτ]
  exact ⟨fun ⟨_, h₁, h₂⟩ => h₁.trans h₂, fun h => ⟨_, le_rfl, h⟩⟩

/-- One inverse suffices. Reject the lower endpoint when it is at least one,
and otherwise check only the first margin there. -/
theorem lower_endpoint_iff {m q s : ℝ} (hm : 0 < m) (hq : 0 < q) (hs : 1 ≤ s)
    (hτ : q * (m + s) < 1) :
    (∃ L₂, admissible m q s L₂) ↔
      Lmin m q s s < 1 ∧ 0 ≤ margin m q s 1 (first (ratio m q) (Lmin m q s s)) := by
  constructor
  · intro h
    have he := (admissible_iff (L₂ := Lmin m q s s) hm hq hs hτ).mpr
      ⟨le_rfl, (feasible_iff hm hq hs hτ).mp h⟩
    exact ⟨he.2.1, he.2.2.1⟩
  · rintro ⟨hU, h₁⟩
    have hθ := hτ.trans_le hs
    have hL := Lmin_pos hm hq hs hθ
    exact ⟨_, hL, hU, h₁, (margin_nonneg_iff hm hq hs hθ hL.le).mpr le_rfl⟩

/-- The equal-coefficient choice L₂ = α also gives L₁ = α. -/
theorem first_alpha {x : ℝ} (hx : 1 < x) : first x (alpha x) = alpha x := by
  rw [first, alpha, sub_sub_cancel, sub_mul, mul_one_div_cancel (zero_lt_one.trans hx).ne',
    one_mul]

/-- At s=1 and L₂=α the common variance parameter v₁=v₂ is exactly one. -/
theorem variance_one {m q : ℝ} (hm : 0 < m) (hq : 0 < q) :
    (q + alpha (ratio m q)) * (m + 1) = 1 := by
  have hB := add_pos zero_lt_one hm
  have hR := add_pos hm (mul_pos hq hB)
  unfold alpha ratio
  field_simp
  ring

/-- With s=1, even optimizing the coefficients gives exactly the logarithmic
test. The constraint τ₁ < 1 follows from the logarithmic inequality itself. -/
theorem one_level_iff {m q : ℝ} (hm : 0 < m) (hq : 0 < q) :
    (q * (m + 1) < 1 ∧ ∃ L₂, admissible m q 1 L₂) ↔
      0 ≤ M m (q * (m + 1)) - 2 * M m 1 := by
  have ht0 := mul_pos hq (add_pos hm zero_lt_one)
  have htest : 0 ≤ margin m q 1 1 (alpha (ratio m q)) ↔
      0 ≤ M m (q * (m + 1)) - 2 * M m 1 := by
    rw [margin, variance_one hm hq, le_div_iff₀ (add_pos hm ht0), zero_mul]
    constructor <;> intro h <;> linarith only [h]
  constructor
  · rintro ⟨ht, h⟩
    have hx := ratio_gt_one hm hq le_rfl ht
    have hL := (feasible_iff hm hq le_rfl ht).mp h
    rw [le_sub_comm, div_le_iff₀ (sub_pos.mpr hx)] at hL
    apply htest.mp
    apply (margin_nonneg_iff hm hq le_rfl ht (alpha_mem hx).1.le).mpr
    apply (mul_le_mul_iff_right₀ (zero_lt_one.trans hx)).mp
    linarith only [hL, (weights hx 0).1]
  · intro h
    have ht : q * (m + 1) < 1 := by
      apply ((M_strictAntiOn hm).lt_iff_gt (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Ioi.mpr ht0)).mp
      linarith only [h, M_pos hm zero_lt_one]
    have hx := ratio_gt_one hm hq le_rfl ht
    obtain ⟨ha, hb⟩ := alpha_mem hx
    refine ⟨ht, alpha (ratio m q), ha, hb, ?_, htest.mpr h⟩
    rw [first_alpha hx]
    exact htest.mpr h

/-- The same equivalence at physical power P and squared gain q, with the
logarithmic threshold written in the channel variables as in (9). -/
theorem one_level_log {P q : ℝ} (hP : 0 < P) (hq : 0 < q) :
    (q * (1 + q * P) < 1 ∧ ∃ L₂, admissible (q * P) q 1 L₂) ↔
      2 * (1 + q * P) * Real.log (1 + q * P) - (1 + q * P) + 1 ≤
        q * (P + (1 + q * P)) * Real.log (1 + P / (1 + q * P)) := by
  have hm := mul_pos hq hP
  rw [add_comm 1 (q * P), one_level_iff hm hq, M, M, div_one,
    mul_div_mul_left P (q * P + 1) hq.ne', add_comm (q * P) 1]
  constructor <;> intro h <;> linarith only [h]

end TIN.TwoLevels
