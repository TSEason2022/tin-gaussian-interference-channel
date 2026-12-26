import TIN.Asymptotic
import TIN.Gaussian
import TIN.LogRoot
import TIN.Support
import TIN.Regions
import TIN.Exclusion

/-!
# The symmetric logarithmic and Gaussian thresholds

The scalar test J ≥ 0 gives a supporting plane at equal powers. The
axis exclusion argument therefore bounds g + g³P strictly by √e.
This proves the leading term of the Gaussian threshold and its ratio
to the logarithmic threshold without a coding assumption. For any
other family of powers, the two inclusions are explicit hypotheses.
-/

namespace TIN.Threshold

noncomputable section

open Filter
open scoped Topology

variable {g P q : ℝ}

/-- The two definitions of twice the rate agree at equal gains. -/
theorem twiceRate_eq_rate (q x y : ℝ) :
    Support.twiceRate q q x y = Gaussian.rate q x y := rfl

/-- At equal gains and powers the two plane coefficients coincide with 1/(BS). -/
theorem slope_eq_d (hP : 0 ≤ P) (hq : 0 ≤ q) :
    Support.slope q q P P = Gaussian.d P q := by
  unfold Support.slope Support.B Gaussian.d Gaussian.S Gaussian.B
  field_simp
  ring

/-- The common-slope support test is the symmetric specialization of
the supporting plane on the full nonnegative quadrant. -/
theorem supports_iff (hP : 0 ≤ P) (hq : 0 ≤ q) :
    Support.Supports q q P P ↔ Gaussian.Support P q := by
  have h (x y : ℝ) : Gaussian.d P q * (x + y - 2 * P) =
      Gaussian.d P q * (x - P) + Gaussian.d P q * (y - P) := by ring
  simp only [Support.Supports, Gaussian.Support, twiceRate_eq_rate, slope_eq_d hP hq,
    h, add_assoc]

/-- At positive power the Gaussian benchmark is equivalent to absence
of an improving two-mode allocation at the same average powers. -/
theorem J_iff_not_improvable (hP : 0 < P) (hq : 0 ≤ q) :
    0 ≤ Gaussian.J P q ↔ ¬ Support.Improvable q q P P :=
  (Gaussian.support_iff hP.le hq).symm.trans <|
    (supports_iff hP.le hq).symm.trans (Support.supports_iff_not_improvable hq hq hP hP)

/-- The axis witness for an excluded diagonal pair violates the
supporting plane and thus gives an actual improving allocation. -/
theorem excluded_improves (hP : 0 < P) (hg : 0 < g)
    (hex : ¬ Regions.Possible (g + g ^ 3 * P) (g + g ^ 3 * P)) :
    Support.Improvable (g ^ 2) (g ^ 2) P P := by
  have hu : 0 < g + g ^ 3 * P := by positivity
  obtain ⟨hmin, hmax⟩ := (Regions.excluded_pos hu hu).mp hex
  have hr : Real.sqrt (g ^ 2) * Gaussian.B P (g ^ 2) = g + g ^ 3 * P := by
    rw [Real.sqrt_sq hg.le, Gaussian.B]
    ring
  obtain ⟨hq, _, hor⟩ := Exclusion.ordered_gain_bounds (sq_nonneg g) (sq_nonneg g)
    hr hr hmin hmax
  obtain ⟨hu₁, hu₂⟩ := or_self_iff.mp hor
  exact Support.axis_violation_improves hq hq hP hP
    (Exclusion.axis_support_violation hq hq hP hP rfl rfl hu₁ hu₂)

/-- A nonnegative Gaussian margin strictly excludes the diagonal endpoint. -/
theorem scaled_power_lt (hP : 0 < P) (hg : 0 < g) (hj : 0 ≤ Gaussian.J P (g ^ 2)) :
    g + g ^ 3 * P < Real.sqrt (Real.exp 1) := by
  apply (Regions.diagonal (by positivity : 0 ≤ g + g ^ 3 * P)).2.mp
  by_contra hex
  exact (J_iff_not_improvable hP (sq_nonneg g)).mp hj (excluded_improves hP hg hex)

/-- Positive powers satisfying the Gaussian test in Section IV-B. -/
def gaussianPowers (g : ℝ) : Set ℝ := {P | 0 < P ∧ 0 ≤ Gaussian.J P (g ^ 2)}

/-- Supremum of the positive powers satisfying J ≥ 0. -/
def P_G (g : ℝ) := sSup (gaussianPowers g)

theorem logPowers_subset (hg : 0 < g) : Asymptotic.logPowers g ⊆ gaussianPowers g := by
  intro P hp
  exact ⟨hp.1, (Gaussian.J_pos_of_F_nonneg hp.1 (pow_pos hg 2) hp.2).le⟩

theorem gaussianPowers_bddAbove (hg : 0 < g) : BddAbove (gaussianPowers g) := by
  refine ⟨(Real.sqrt (Real.exp 1) - g) / g ^ 3, ?_⟩
  intro P hp
  rw [le_div_iff₀ (pow_pos hg 3), mul_comm]
  linarith only [scaled_power_lt hp.1 hg hp.2]

/-- A positive zero with the two strict signs is the supremum and
the greatest element of the positive feasible set. -/
private theorem endpoint_of_sign {f : ℝ → ℝ}
    (h : ∃ r : ℝ, 0 < r ∧ f r = 0 ∧
      (∀ x : ℝ, 0 < x → x < r → 0 < f x) ∧ (∀ x : ℝ, r < x → f x < 0)) :
    let A := {x : ℝ | 0 < x ∧ 0 ≤ f x}
    IsGreatest A (sSup A) ∧ f (sSup A) = 0 ∧ A = Set.Ioc 0 (sSup A) := by
  intro A
  obtain ⟨r, hr, hzero, hpos, hneg⟩ := h
  have hm : IsGreatest A r :=
    ⟨⟨hr, hzero.ge⟩, fun x hx => le_of_not_gt fun hxr => (hneg x hxr).not_ge hx.2⟩
  rw [hm.csSup_eq]
  refine ⟨hm, hzero, Set.ext fun x => ⟨fun hx => ⟨hx.1, hm.2 hx⟩, ?_⟩⟩
  rintro ⟨hx, hxr⟩
  rcases hxr.eq_or_lt with rfl | hlt
  · exact hm.1
  · exact ⟨hx, (hpos x hx hlt).le⟩

/-- On the full small-gain range, the Gaussian supremum is the positive
root and the set of positive powers passing the test is exactly (0,P_G]. -/
theorem P_G_spec (hg : 0 < g) (hg' : g ^ 2 < 1 / 2) :
    IsGreatest (gaussianPowers g) (P_G g) ∧ Gaussian.J (P_G g) (g ^ 2) = 0 ∧
    gaussianPowers g = Set.Ioc 0 (P_G g) :=
  endpoint_of_sign (f := fun p => Gaussian.J p (g ^ 2))
    (Gaussian.threshold (pow_pos hg 2) hg')

/-- The analogous identification for the logarithmic margin. The
definitions of F in the Gaussian and asymptotic analyses agree by reduction. -/
theorem P_W_spec (hg : 0 < g) (hg' : g ^ 2 < 1 / 2) :
    IsGreatest (Asymptotic.logPowers g) (Asymptotic.P_W g) ∧
    Asymptotic.F (Asymptotic.P_W g) (g ^ 2) = 0 ∧
    Asymptotic.logPowers g = Set.Ioc 0 (Asymptotic.P_W g) :=
  endpoint_of_sign (f := fun p => Asymptotic.F p (g ^ 2))
    (Gaussian.F_threshold (pow_pos hg 2) hg')

/-- For larger squared gains every positive power is ruled out by time division. -/
theorem gaussianPowers_nonempty_iff (hg : 0 < g) :
    (gaussianPowers g).Nonempty ↔ g ^ 2 < 1 / 2 := by
  constructor
  · rintro ⟨p, hp, hj⟩
    by_contra! hge
    have hB : 1 < Gaussian.B p (g ^ 2) :=
      lt_add_of_pos_right _ (mul_pos (pow_pos hg 2) hp)
    exact (Gaussian.J_neg_of_time_division hp (sq_nonneg g)
      (hge.trans_lt (lt_mul_of_one_lt_right (pow_pos hg 2) hB))).not_ge hj
  · intro hg'
    exact ⟨_, (P_G_spec hg hg').1.1⟩

theorem logPowers_nonempty_iff (hg : 0 < g) :
    (Asymptotic.logPowers g).Nonempty ↔ g ^ 2 < 1 / 2 := by
  constructor
  · intro h
    exact (gaussianPowers_nonempty_iff hg).mp (h.mono (logPowers_subset hg))
  · intro hg'
    exact ⟨_, (P_W_spec hg hg').1.1⟩

theorem P_G_isGreatest (hg : 0 < g) (hne : (gaussianPowers g).Nonempty) :
    IsGreatest (gaussianPowers g) (P_G g) :=
  (P_G_spec hg ((gaussianPowers_nonempty_iff hg).mp hne)).1

theorem P_G_root (hg : 0 < g) (hne : (gaussianPowers g).Nonempty) :
    0 < P_G g ∧ Gaussian.J (P_G g) (g ^ 2) = 0 :=
  ⟨(P_G_isGreatest hg hne).1.1, (P_G_spec hg ((gaussianPowers_nonempty_iff hg).mp hne)).2.1⟩

/-- A strictly positive margin admits some larger power. -/
theorem lt_P_G_of_J_pos (hP : 0 < P) (hg : 0 < g) (hj : 0 < Gaussian.J P (g ^ 2)) :
    P < P_G g := by
  have hp : P ∈ gaussianPowers g := ⟨hP, hj.le⟩
  have hne : (gaussianPowers g).Nonempty := ⟨P, hp⟩
  refine lt_of_le_of_ne ((P_G_isGreatest hg hne).2 hp) ?_
  intro he
  rw [he, (P_G_root hg hne).2] at hj
  exact hj.false

/-- Strict separation for every positive gain with a feasible logarithmic power. -/
theorem P_W_lt_P_G (hg : 0 < g) (hne : (Asymptotic.logPowers g).Nonempty) :
    Asymptotic.P_W g < P_G g := by
  obtain ⟨hp, hf⟩ := (Asymptotic.P_W_isGreatest hg hne).1
  exact lt_P_G_of_J_pos hp hg (Gaussian.J_pos_of_F_nonneg hp (pow_pos hg 2) hf)

/-- In the gain range in the paper, both scalar suprema are attained
positive roots, with strict separation and a strict outer bound. -/
theorem strict_thresholds (hg : 0 < g) (hg' : g < 1 / Real.sqrt 2) :
    0 < Asymptotic.P_W g ∧ Asymptotic.P_W g < P_G g ∧
    g + g ^ 3 * P_G g < Real.sqrt (Real.exp 1) ∧
    Asymptotic.F (Asymptotic.P_W g) (g ^ 2) = 0 ∧ Gaussian.J (P_G g) (g ^ 2) = 0 := by
  have hq := pow_lt_pow_left₀ hg' hg.le (by norm_num : (2 : ℕ) ≠ 0)
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hq
  obtain ⟨hw, hw0, _⟩ := P_W_spec hg hq
  obtain ⟨hG, hG0, _⟩ := P_G_spec hg hq
  exact ⟨hw.1.1, P_W_lt_P_G hg ⟨_, hw.1⟩, scaled_power_lt hG.1.1 hg hG.1.2, hw0, hG0⟩

/-- The Gaussian supremum is a positive root strictly above the logarithmic
threshold for all sufficiently small positive gains. -/
theorem eventually_strict_and_root :
    ∀ᶠ g : ℝ in 𝓝[>] 0, Asymptotic.P_W g < P_G g ∧
      0 < P_G g ∧ Gaussian.J (P_G g) (g ^ 2) = 0 := by
  filter_upwards [eventually_mem_nhdsWithin, Asymptotic.eventually_P_W_isGreatest] with g hg hw
  change 0 < g at hg
  exact ⟨P_W_lt_P_G hg ⟨_, hw.1⟩, P_G_root hg ⟨_, logPowers_subset hg hw.1⟩⟩

/-- Pointwise bounds for any intermediate set. It need not be an interval,
and its own supremum need not be attained. -/
theorem sandwiched_bounds (hg : 0 < g) (hne : (Asymptotic.logPowers g).Nonempty)
    {A : Set ℝ} (hlo : Asymptotic.logPowers g ⊆ A) (hhi : A ⊆ gaussianPowers g) :
    Asymptotic.P_W g ≤ sSup A ∧ sSup A ≤ P_G g ∧
    g + g ^ 3 * P_G g < Real.sqrt (Real.exp 1) := by
  have hwA := hlo (Asymptotic.P_W_isGreatest hg hne).1
  have hG := P_G_isGreatest hg ⟨_, hhi hwA⟩
  exact ⟨le_csSup ((gaussianPowers_bddAbove hg).mono hhi) hwA,
    csSup_le ⟨_, hwA⟩ (fun _ h => hG.2 (hhi h)), scaled_power_lt hG.1.1 hg hG.1.2⟩

/-- A conditional statement for an arbitrary family of power sets.
The inclusions need only hold for sufficiently small positive gains. -/
theorem tendsto_sandwiched (A : ℝ → Set ℝ)
    (hlo : ∀ᶠ g : ℝ in 𝓝[>] 0, Asymptotic.logPowers g ⊆ A g)
    (hhi : ∀ᶠ g : ℝ in 𝓝[>] 0, A g ⊆ gaussianPowers g) :
    Tendsto (fun g : ℝ => g ^ 3 * sSup (A g)) (𝓝[>] 0) (𝓝 (Real.sqrt (Real.exp 1))) := by
  apply Asymptotic.tendsto_power_supremum
  · exact hlo.mono fun _ h _ hp hf => h ⟨hp, hf⟩
  · filter_upwards [eventually_mem_nhdsWithin, hhi] with g hg h P hp
    exact scaled_power_lt (h hp).1 hg (h hp).2

/-- Conditional ratio for the same family of intermediate power sets. -/
theorem tendsto_sandwiched_ratio (A : ℝ → Set ℝ)
    (hlo : ∀ᶠ g : ℝ in 𝓝[>] 0, Asymptotic.logPowers g ⊆ A g)
    (hhi : ∀ᶠ g : ℝ in 𝓝[>] 0, A g ⊆ gaussianPowers g) :
    Tendsto (fun g : ℝ => Asymptotic.P_W g / sSup (A g)) (𝓝[>] 0) (𝓝 1) := by
  apply Asymptotic.tendsto_power_ratio
  · exact hlo.mono fun _ h _ hp hf => h ⟨hp, hf⟩
  · filter_upwards [eventually_mem_nhdsWithin, hhi] with g hg h P hp
    exact scaled_power_lt (h hp).1 hg (h hp).2

/-- Unconditional small-gain limit of the Gaussian power supremum. -/
theorem tendsto_P_G :
    Tendsto (fun g : ℝ => g ^ 3 * P_G g) (𝓝[>] 0) (𝓝 (Real.sqrt (Real.exp 1))) :=
  tendsto_sandwiched gaussianPowers
    (eventually_mem_nhdsWithin.mono fun _ hg => logPowers_subset hg)
    (Eventually.of_forall fun _ => Set.Subset.rfl)

/-- Unconditional asymptotic equality of the two scalar power thresholds. -/
theorem tendsto_P_W_div_P_G :
    Tendsto (fun g : ℝ => Asymptotic.P_W g / P_G g) (𝓝[>] 0) (𝓝 1) :=
  tendsto_sandwiched_ratio gaussianPowers
    (eventually_mem_nhdsWithin.mono fun _ hg => logPowers_subset hg)
    (Eventually.of_forall fun _ => Set.Subset.rfl)

end

end TIN.Threshold
