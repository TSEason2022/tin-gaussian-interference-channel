import TIN.Model
import TIN.Logarithmic
import TIN.Threshold

/-!
# Theorem 2 for a family of symmetric channel models

For each channel we assume only that the data in `Model.Inputs` exist.
They include the block comparisons, padding, the converse for supported
rates, and approximation of two-mode Gaussian rates. Constructing these
data for operational Gaussian codes is outside this theorem. The model
is arbitrary, so the result applies separately to each fixed sign pair
when the data are provided for it.
-/

namespace TIN.Symmetric

noncomputable section

open Filter
open scoped Topology

/-- Both powers are P and both squared gains are g². -/
def channel (g P : ℝ) (hP : 0 < P) : Deficits.Channel :=
  ⟨P, P, g ^ 2, g ^ 2, hP.le, hP.le, sq_nonneg g, sq_nonneg g⟩

/-- Restriction to symmetric channels, with the signs held fixed. -/
def capacity (cap : Model.Bound) (g P : ℝ) := cap (g ^ 2) (g ^ 2) P P

/-- The sole model hypothesis. It imposes no relation between the
attainable rates at different powers or gains. -/
def Family (cap : Model.Bound) : Prop :=
  ∀ g P : ℝ, 0 ≤ g → ∀ hP : 0 < P,
    Nonempty (Model.Inputs (channel g P hP) (capacity cap g P))

/-- Positive powers for which the symmetric TIN formula is optimal. -/
def optimalPowers (cap : Model.Bound) (g : ℝ) : Set ℝ :=
  {P | 0 < P ∧ capacity cap g P = Real.log (1 + P / Logarithmic.B P (g ^ 2))}

/-- The power supremum at positive gain. Its value on the empty set is zero. -/
def P_star (cap : Model.Bound) (g : ℝ) := sSup (optimalPowers cap g)

variable {cap : Model.Bound} {P g : ℝ}

/-- The sum of the two per-user rates is the logarithm in Theorem 2. -/
theorem rate_eq (g : ℝ) (hP : 0 < P) :
    (channel g P hP).rate = Real.log (1 + P / Logarithmic.B P (g ^ 2)) := by
  have hb : 0 < Logarithmic.B P (g ^ 2) := by unfold Logarithmic.B; positivity
  have he : 1 + P / Logarithmic.B P (g ^ 2) =
      Logarithmic.S P (g ^ 2) / Logarithmic.B P (g ^ 2) := by
    rw [Logarithmic.S, add_div, div_self hb.ne', add_comm]
  rw [he]
  let r := Real.log (Logarithmic.S P (g ^ 2) / Logarithmic.B P (g ^ 2))
  change r / 2 + r / 2 = r
  ring

/-- In symmetric coordinates the two restrictions zᵢ < 1 are identical.
All remaining terms in the closed test agree with the logarithmic reduction. -/
theorem test_iff_logarithmic (hP : 0 < P) (hg : g ≠ 0) :
    Coordinates.Test (g ^ 2) (g ^ 2) P P ↔ Logarithmic.logarithmic P g := by
  have hq := sq_pos_of_ne_zero hg
  rw [Coordinates.test_iff_closedTest hq hq hP hP le_rfl,
    ← Logarithmic.symmetric_specialization hP hg]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1, h.2⟩⟩

/-- The two zero gains satisfy the previous comparison directly.
For a nonzero gain use the normalized weights and the scalar converse. -/
theorem uniform_of_logarithmic (hP : 0 < P) (h : Logarithmic.logarithmic P g) :
    Chord.Uniform (channel g P hP) := by
  by_cases hg : g = 0
  · apply Chord.previous_uniform (c := channel g P hP) hP hP
    change Chord.previous (g ^ 2) (g ^ 2) P P
    simp [hg, Chord.previous, Chord.U]
  · exact Converse.test_uniform (c := channel g P hP) hP hP
      ((test_iff_logarithmic hP hg).mpr h)

/-- Pointwise sufficiency of (9), using data for just this channel. -/
theorem capacity_eq (hP : 0 < P)
    (d : Nonempty (Model.Inputs (channel g P hP) (capacity cap g P)))
    (h : Logarithmic.logarithmic P g) :
    capacity cap g P = Real.log (1 + P / Logarithmic.B P (g ^ 2)) := by
  obtain ⟨m⟩ := d
  exact (m.eq_of_uniform (uniform_of_logarithmic hP h)).trans (rate_eq g hP)

/-- At zero cross gain every positive power attains the interference-free rate. -/
theorem capacity_zero_gain (hP : 0 < P)
    (d : Nonempty (Model.Inputs (channel 0 P hP) (capacity cap 0 P))) :
    capacity cap 0 P = Real.log (1 + P) := by
  have h : Logarithmic.logarithmic P 0 := by simp [Logarithmic.logarithmic, Logarithmic.B]
  simpa [Logarithmic.B] using capacity_eq hP d h

/-- A negative Gaussian margin would give an improving allocation and,
by the sharing field of the model, strictly larger capacity. -/
theorem J_nonneg_of_optimal (hP : 0 < P)
    (d : Nonempty (Model.Inputs (channel g P hP) (capacity cap g P)))
    (he : capacity cap g P = Real.log (1 + P / Logarithmic.B P (g ^ 2))) :
    0 ≤ Gaussian.J P (g ^ 2) := by
  obtain ⟨m⟩ := d
  apply (Threshold.J_iff_not_improvable hP (sq_nonneg g)).mpr
  intro hi
  exact (m.strict_of_improvement hi).ne' (he.trans (rate_eq g hP).symm)

/-- Both set inclusions follow from the same abstract channel inputs. -/
theorem power_inclusions (d : Family cap) (hg : 0 ≤ g) :
    Asymptotic.logPowers g ⊆ optimalPowers cap g ∧
    optimalPowers cap g ⊆ Threshold.gaussianPowers g := by
  constructor
  · rintro p ⟨hp, hf⟩
    exact ⟨hp, capacity_eq hp (d g p hg hp) ((Logarithmic.F_iff_logarithmic hp g).mp hf)⟩
  · rintro p ⟨hp, he⟩
    exact ⟨hp, J_nonneg_of_optimal hp (d g p hg hp) he⟩

/-- The supremum used in the asymptotic argument is exactly the largest
positive power satisfying (9) throughout the gain range of Theorem 2. -/
theorem P_W_isGreatest (hg : 0 < g) (hg' : g < 1 / Real.sqrt 2) :
    IsGreatest {P : ℝ | 0 < P ∧ Logarithmic.logarithmic P g} (Asymptotic.P_W g) := by
  obtain ⟨hw, _, _, hf, _⟩ := Threshold.strict_thresholds hg hg'
  have hm := Asymptotic.P_W_isGreatest hg ⟨_, hw, hf.ge⟩
  refine ⟨⟨hw, (Logarithmic.F_iff_logarithmic hw g).mp hf.ge⟩, ?_⟩
  rintro p ⟨hp, hlog⟩
  exact hm.2 ⟨hp, (Logarithmic.F_iff_logarithmic hp g).mpr hlog⟩

/-- The two inclusions give exactly the same gain range for existence
of a positive optimal power, including the exclusion at g² = 1/2. -/
theorem optimalPowers_nonempty_iff (d : Family cap) (hg : 0 < g) :
    (optimalPowers cap g).Nonempty ↔ g ^ 2 < 1 / 2 := by
  obtain ⟨hlo, hhi⟩ := power_inclusions d hg.le
  exact ⟨fun h => (Threshold.gaussianPowers_nonempty_iff hg).mp (h.mono hhi),
    fun h => ((Threshold.logPowers_nonempty_iff hg).mpr h).mono hlo⟩

/-- The supremum of the optimal powers is bounded whether or not that
set is known to be an interval. The strict gap is between the two tests. -/
theorem power_bounds (d : Family cap) (hg : 0 < g) (hg' : g < 1 / Real.sqrt 2) :
    Asymptotic.P_W g ≤ P_star cap g ∧ P_star cap g ≤ Threshold.P_G g ∧
    Asymptotic.P_W g < Threshold.P_G g ∧
    g + g ^ 3 * Threshold.P_G g < Real.sqrt (Real.exp 1) := by
  obtain ⟨hw, hstrict, _, hf, _⟩ := Threshold.strict_thresholds hg hg'
  obtain ⟨hlo, hhi⟩ := power_inclusions d hg.le
  obtain ⟨hl, hu, hb⟩ := Threshold.sandwiched_bounds hg ⟨_, hw, hf.ge⟩ hlo hhi
  exact ⟨hl, hu, hstrict, hb⟩

private theorem eventually_inclusions (d : Family cap) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, Asymptotic.logPowers g ⊆ optimalPowers cap g ∧
      optimalPowers cap g ⊆ Threshold.gaussianPowers g := by
  filter_upwards [eventually_mem_nhdsWithin] with g hg
  exact power_inclusions d (show 0 < g from hg).le

theorem tendsto_P_star (d : Family cap) :
    Tendsto (fun g : ℝ => g ^ 3 * P_star cap g) (𝓝[>] 0) (𝓝 (Real.sqrt (Real.exp 1))) :=
  Threshold.tendsto_sandwiched (optimalPowers cap)
    ((eventually_inclusions d).mono fun _ h => h.1)
    ((eventually_inclusions d).mono fun _ h => h.2)

theorem tendsto_P_W_div_P_star (d : Family cap) :
    Tendsto (fun g : ℝ => Asymptotic.P_W g / P_star cap g) (𝓝[>] 0) (𝓝 1) :=
  Threshold.tendsto_sandwiched_ratio (optimalPowers cap)
    ((eventually_inclusions d).mono fun _ h => h.1)
    ((eventually_inclusions d).mono fun _ h => h.2)

/-- Theorem 2, including (9) at zero gain and both limits in (10),
conditional only on existence of the abstract model inputs. -/
theorem theorem_two (d : Family cap) :
    (∀ g P : ℝ, 0 ≤ g → 0 < P → Logarithmic.logarithmic P g →
      capacity cap g P = Real.log (1 + P / Logarithmic.B P (g ^ 2))) ∧
    Tendsto (fun g : ℝ => g ^ 3 * Asymptotic.P_W g) (𝓝[>] 0) (𝓝 (Real.sqrt (Real.exp 1))) ∧
    Tendsto (fun g : ℝ => g ^ 3 * P_star cap g) (𝓝[>] 0) (𝓝 (Real.sqrt (Real.exp 1))) :=
  ⟨fun g P hg hp => capacity_eq hp (d g P hg hp), Asymptotic.tendsto_P_W, tendsto_P_star d⟩

end

end TIN.Symmetric
