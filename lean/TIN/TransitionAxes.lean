import TIN.Crossover
import TIN.Rescale
import TIN.FixedPower
import TIN.TwoGap
import TIN.AppendixC
import TIN.LogCoordinates
import TIN.SharpBracket
import TIN.TwoOpen
import TIN.TwoDown
import TIN.TwoGainCompact

/-!
# The two-level transition at fixed interference power, gain, or input power

All three searches pass through the same logarithmic boundary. At each
point of this boundary, a strict improvement is equivalent to simultaneous
strict positivity of the two margins. The orientation of the crossover
on each axis follows from the monotonicity of the boundary coordinates.
-/
namespace TIN.TransitionAxes
noncomputable section

open Filter Set TwoLevels Crossover LogCoordinates TwoGainCompact
open scoped Topology

variable {m q g P : ℝ}

/-- The critical interference power is the unique positive zero of the
slope criterion on the logarithmic boundary. -/
def mCritical : ℝ := unique_transition.exists.choose

theorem critical_spec : 0 < mCritical ∧ criterion mCritical = 0 :=
  unique_transition.exists.choose_spec

theorem critical_bracket : 1.14394 < mCritical ∧ mCritical < 1.14395 :=
  Crossover.bracket critical_spec.1 critical_spec.2

theorem criterion_pos (hm : 0 < m) : 0 < criterion m ↔ mCritical < m := by
  obtain ⟨hc,he⟩ := critical_spec
  refine ⟨fun h => lt_of_not_ge fun hle => ?_, fun h => propagate hc h he.ge⟩
  rcases hle.eq_or_lt with heq | hlt
  · exact h.ne' (heq.symm ▸ he)
  · exact (propagate hm hlt h.le).ne' he

/-- Largest certified value of t at fixed interference power. -/
def tTwo (m : ℝ) := sSup (Rescale.region m)

theorem fixed_m (hm : 0 < m) :
    Rescale.region m = Ioc 0 (tTwo m) ∧ tLog m ≤ tTwo m ∧
    (tTwo m = tLog m ↔ m ≤ mCritical) ∧ (tLog m < tTwo m ↔ mCritical < m) := by
  obtain ⟨ht,_,hzero⟩ := tLog_spec hm
  obtain ⟨T,hT,hle,_,hlt⟩ := Rescale.transition hm ht hzero
  have hmax : IsGreatest (Rescale.region m) T := by
    rw [hT]
    exact ⟨⟨ht.trans_le hle,le_rfl⟩,fun _ h => h.2⟩
  have he : tTwo m = T := hmax.csSup_eq
  rw [he]
  have hi := hlt.trans (criterion_pos hm)
  refine ⟨hT,hle,?_,hi⟩
  rw [← not_lt, ← hi, not_lt]
  exact ⟨Eq.le, fun h => le_antisymm h hle⟩

/-- Uniqueness refers directly to the change of the certified threshold. -/
theorem unique_crossover :
    ∃! c : ℝ, 0 < c ∧ ∀ m : ℝ, 0 < m → (tLog m < tTwo m ↔ c < m) := by
  refine ⟨mCritical, ⟨critical_spec.1,fun _ hm => (fixed_m hm).2.2.2⟩, ?_⟩
  rintro c ⟨hc,h⟩
  apply le_antisymm
  · exact le_of_not_gt fun hlt =>
      (lt_irrefl c) ((h c hc).mp ((fixed_m hc).2.2.2.mpr hlt))
  · exact le_of_not_gt fun hlt =>
      (lt_irrefl mCritical) ((fixed_m critical_spec.1).2.2.2.mp ((h _ critical_spec.1).mpr hlt))

/-- A common witness for strictly positive margins at both noise levels. -/
def Strict (m q : ℝ) : Prop :=
  ∃ s L : ℝ, 1 ≤ s ∧ q * (m + s) < 1 ∧ 0 < L ∧ L < 1 ∧
    0 < margin m q s 1 (first (ratio m q) L) ∧ 0 < margin m q s s L

theorem strict_iff (hm : 0 < m) :
    Strict m (tLog m / (1+m)) ↔ mCritical < m :=
  (Tangent.endpoint_strict_iff hm (tLog_spec hm).1 (tLog_spec hm).2.1
    (tLog_spec hm).2.2).trans (criterion_pos hm)

private theorem witnesses :
    P ∈ Cost.powers g ↔ 0 < P ∧ ∃ s L : ℝ, 1 ≤ s ∧ g^2 * (g^2*P+s) < 1 ∧
      admissible (g^2*P) (g^2) s L := by
  constructor
  · rintro ⟨s,L,hP,h⟩
    exact ⟨hP,s,L,h⟩
  · rintro ⟨hP,s,L,h⟩
    exact ⟨s,L,hP,h⟩

theorem greatest_power (hg : 0 < g) (hg' : g < 1 / Real.sqrt 2) :
    IsGreatest (Cost.powers g) (Cost.P_two g) := by
  obtain ⟨hP,hF⟩ := LogCoordinates.P_W_spec hg hg'
  have hn : (Cost.powers g).Nonempty := ⟨_, PhysicalTwo.log_subset hg ⟨hP,hF.ge⟩⟩
  have hb : BddAbove (Cost.powers g) :=
    ((Threshold.gaussianPowers_bddAbove hg).mono
      (Operational.gaussian_necessary false false g)).mono (PhysicalTwo.two_subset false false hg)
  exact ⟨TwoCompact.attained hg hn,fun _ h => le_csSup hb h⟩

/-- Positive gains certified by the logarithmic condition. -/
def logGains (P : ℝ) := {g : ℝ | 0 < g ∧ 0 ≤ Asymptotic.F P (g^2)}

def gLog (P : ℝ) := sSup (logGains P)

theorem logarithmic (hP : 0 < P) :
    FixedPower.Crossing (fun g => Asymptotic.F P (g^2)) (gLog P) ∧
      logGains P = Ioc 0 (gLog P) := by
  obtain ⟨r,hr,_⟩ := FixedPower.logarithmic_squared hP
  have h : FixedPower.Crossing (fun g => Asymptotic.F P (g^2)) (Real.sqrt r) := hr.gain
  have hmax : IsGreatest (logGains P) (Real.sqrt r) :=
    ⟨⟨h.pos,h.zero.ge⟩,fun _ hx => (h.test hx.1).mp hx.2⟩
  have he : gLog P = Real.sqrt r := hmax.csSup_eq
  rw [he]
  refine ⟨h, ?_⟩
  ext x
  exact ⟨fun hx => ⟨hx.1,hmax.2 hx⟩, fun hx => ⟨hx.1,(h.test hx.1).mpr hx.2⟩⟩

def gCritical := Real.sqrt (qLog mCritical)
def pCritical := pLog mCritical

theorem critical_coordinates :
    gCritical ^ 2 = tLog mCritical / (1 + mCritical) ∧
    pCritical = mCritical / gCritical ^ 2 ∧
    Asymptotic.F pCritical (gCritical ^ 2) = 0 := by
  have he : gCritical ^ 2 = qLog mCritical := Real.sq_sqrt (qLog_pos critical_spec.1).le
  rw [he]
  exact ⟨rfl,rfl,boundary critical_spec.1⟩

theorem brackets :
    (0.4177404 < gCritical ∧ gCritical < 0.4177405) ∧
    (6.55527 < pCritical ∧ pCritical < 6.55528) :=
  SharpBracket.bracket critical_spec.1 critical_spec.2

/-- The physical logarithmic equation puts the channel on the boundary
where the strict two-margin test is decided by the sign of the slope. -/
theorem strict_at_root (hg : 0 < g) (hP : 0 < P) (hF : Asymptotic.F P (g^2) = 0) :
    Strict (g^2*P) (g^2) ↔ mCritical < g^2*P := by
  have h : Strict (g^2*P) (qLog (g^2*P)) ↔ mCritical < g^2*P :=
    strict_iff (mul_pos (sq_pos_of_pos hg) hP)
  rwa [qLog_eq hg hP hF] at h

theorem strict_at_power (hg : 0 < g) (hg' : g < 1 / Real.sqrt 2) :
    Strict (g^2 * Asymptotic.P_W g) (g^2) ↔ g < gCritical := by
  obtain ⟨hP,hF⟩ := LogCoordinates.P_W_spec hg hg'
  exact (strict_at_root hg hP hF).trans (gain_iff critical_spec.1 hg hg').symm

theorem strict_at_gain (hP : 0 < P) :
    Strict (gLog P ^ 2 * P) (gLog P ^ 2) ↔ pCritical < P := by
  have h := (logarithmic hP).1
  exact (strict_at_root h.pos hP h.zero).trans (power_iff critical_spec.1 hP h.pos h.zero).symm

theorem gain_bounds (hP : 0 < P) :
    0 < gLog P ∧ gLog P ≤ gTwo P ∧ gTwo P < 1 / Real.sqrt 2 := by
  have hw := (logarithmic hP).1
  have ht := greatest hP
  refine ⟨hw.pos,ht.2 ⟨hw.pos,PhysicalTwo.log_subset hw.pos ⟨hP,hw.zero.ge⟩⟩,?_⟩
  obtain ⟨_,gG,_,_,hG,_,hJ,_,_⟩ := FixedPower.thresholds hP
  exact lt_of_le_of_lt ((hJ.test ht.1.1).mp (TwoGap.feasible_strict ht.1.1 ht.1.2).le) hG

private theorem mem_of_strict (hP : 0 < P) (h : Strict (g^2*P) (g^2)) :
    P ∈ Cost.powers g := by
  obtain ⟨s,L,hs,ht,hL,hL',h₁,h₂⟩ := h
  exact ⟨s,L,hP,hs,ht,hL,hL',h₁.le,h₂.le⟩

/-- At fixed gain, strictly interior powers are precisely the ones at
which both comparisons can be made strict with a common pair of parameters. -/
theorem power_interior (hg : 0 < g) (hg' : g < 1 / Real.sqrt 2) (hP : 0 < P) :
    P < Cost.P_two g ↔ Strict (g^2*P) (g^2) := by
  have hmax := greatest_power hg hg'
  have hq := sq_pos_of_pos hg
  constructor
  · intro h
    exact TwoDown.strict_down (mul_pos hq hP) (mul_lt_mul_of_pos_left h hq)
      hq le_rfl (witnesses.mp hmax.1).2
  · intro h
    obtain ⟨Q,hQ,hmem⟩ := TwoOpen.power hg hP h
    exact hQ.trans_le (hmax.2 hmem)

/-- At fixed power, lowering the gain lowers both q and m. -/
theorem gain_interior (hg : 0 < g) (hP : 0 < P) :
    g < gTwo P ↔ Strict (g^2*P) (g^2) := by
  have hmax := greatest hP
  constructor
  · intro h
    have hq := pow_lt_pow_left₀ h hg.le (by norm_num : (2 : ℕ) ≠ 0)
    exact TwoDown.strict_down (mul_pos (sq_pos_of_pos hg) hP) (mul_lt_mul_of_pos_right hq hP)
      (sq_pos_of_pos hg) hq.le (witnesses.mp hmax.1.2).2
  · intro h
    obtain ⟨k,hk,hmem⟩ := TwoOpen.gain hg hP h
    exact hk.trans_le (hmax.2 ⟨hg.trans hk,hmem⟩)

theorem power_interval (hg : 0 < g) (hg' : g < 1 / Real.sqrt 2) :
    Cost.powers g = Ioc 0 (Cost.P_two g) := by
  have hmax := greatest_power hg hg'
  ext P
  constructor
  · exact fun h => ⟨(witnesses.mp h).1,hmax.2 h⟩
  · rintro ⟨hP,hle⟩
    rcases hle.eq_or_lt with rfl | hlt
    · exact hmax.1
    · exact mem_of_strict hP ((power_interior hg hg' hP).mp hlt)

theorem gain_interval (hP : 0 < P) : gains P = Ioc 0 (gTwo P) := by
  have hmax := greatest hP
  ext g
  constructor
  · exact fun h => ⟨h.1,hmax.2 h⟩
  · rintro ⟨hg,hle⟩
    rcases hle.eq_or_lt with rfl | hlt
    · exact hmax.1
    · exact ⟨hg,mem_of_strict hP ((gain_interior hg hP).mp hlt)⟩

theorem power_improvement (hg : 0 < g) (hg' : g < 1 / Real.sqrt 2) :
    Asymptotic.P_W g < Cost.P_two g ↔ g < gCritical :=
  (power_interior hg hg' (LogCoordinates.P_W_spec hg hg').1).trans (strict_at_power hg hg')

theorem gain_improvement (hP : 0 < P) :
    gLog P < gTwo P ↔ pCritical < P :=
  (gain_interior (logarithmic hP).1.pos hP).trans (strict_at_gain hP)

/-- Proposition 3, first axis. The threshold chain uses the operational
sum capacity for either choice of the two signs. -/
theorem fixed_gain (a b : Bool) (hg : 0 < g) (hg' : g < 1 / Real.sqrt 2) :
    Cost.powers g = Ioc 0 (Cost.P_two g) ∧
    Asymptotic.P_W g ≤ Cost.P_two g ∧
    Cost.P_two g ≤ Symmetric.P_star (Operational.sumCapacity a b) g ∧
    Symmetric.P_star (Operational.sumCapacity a b) g ≤ Threshold.P_G g ∧
    Cost.P_two g < Threshold.P_G g ∧
    (Asymptotic.P_W g < Cost.P_two g ↔ g < gCritical) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := TwoGap.thresholds a b hg hg'
  exact ⟨power_interval hg hg',h₁,h₂,h₃,h₄,power_improvement hg hg'⟩

/-- Proposition 3, second axis. Both positive gain intervals include
their right endpoints. -/
theorem fixed_power (hP : 0 < P) :
    logGains P = Ioc 0 (gLog P) ∧ gains P = Ioc 0 (gTwo P) ∧
    0 < gLog P ∧ gLog P ≤ gTwo P ∧ gTwo P < 1 / Real.sqrt 2 ∧
    (gLog P < gTwo P ↔ pCritical < P) := by
  obtain ⟨h₁,h₂,h₃⟩ := gain_bounds hP
  exact ⟨(logarithmic hP).2,gain_interval hP,h₁,h₂,h₃,gain_improvement hP⟩

/-- At the critical point equality holds in both searches. -/
theorem contact :
    Asymptotic.P_W gCritical = pCritical ∧ Cost.P_two gCritical = pCritical ∧
    gLog pCritical = gCritical ∧ gTwo pCritical = gCritical := by
  have hg : 0 < gCritical := Real.sqrt_pos.mpr (qLog_pos critical_spec.1)
  have hP : 0 < pCritical := pLog_pos critical_spec.1
  have hq : gCritical ^ 2 < 1 / 2 :=
    critical_coordinates.1.trans_lt (qLog_lt_half critical_spec.1)
  have hg' : gCritical < 1 / Real.sqrt 2 := by
    simpa only [Real.sqrt_div zero_le_one,Real.sqrt_one,Real.sqrt_sq hg.le] using
      Real.sqrt_lt_sqrt (sq_nonneg _) hq
  have hw : Asymptotic.P_W gCritical = pCritical :=
    (Gaussian.F_unique_positive_root (sq_pos_of_pos hg) hq).unique
      (LogCoordinates.P_W_spec hg hg') ⟨hP,critical_coordinates.2.2⟩
  have ht : Cost.P_two gCritical ≤ Asymptotic.P_W gCritical :=
    le_of_not_gt fun h => (lt_irrefl _) ((power_improvement hg hg').mp h)
  have hl : gLog pCritical = gCritical :=
    (logarithmic hP).1.unique.unique ⟨(logarithmic hP).1.pos,(logarithmic hP).1.zero⟩
      ⟨hg,critical_coordinates.2.2⟩
  have hu : gTwo pCritical ≤ gLog pCritical :=
    le_of_not_gt fun h => (lt_irrefl _) ((gain_improvement hP).mp h)
  exact ⟨hw,(le_antisymm ht (TwoGap.thresholds false false hg hg').1).trans hw,
    hl,(le_antisymm hu (gain_bounds hP).2.1).trans hl⟩

/-- Proposition 3. A single critical point controls all three searches.
The last assertion is the small-gain limit from Appendix C. -/
theorem proposition_three (a b : Bool) :
    (1.14394 < mCritical ∧ mCritical < 1.14395) ∧
    (0.4177404 < gCritical ∧ gCritical < 0.4177405) ∧
    (6.55527 < pCritical ∧ pCritical < 6.55528) ∧
    (∃! c : ℝ, 0 < c ∧ ∀ m : ℝ, 0 < m → (tLog m < tTwo m ↔ c < m)) ∧
    (∀ m : ℝ, 0 < m →
      Rescale.region m = Ioc 0 (tTwo m) ∧ tLog m ≤ tTwo m ∧
      (tTwo m = tLog m ↔ m ≤ mCritical) ∧ (tLog m < tTwo m ↔ mCritical < m)) ∧
    (∀ g : ℝ, 0 < g → g < 1 / Real.sqrt 2 →
      Cost.powers g = Ioc 0 (Cost.P_two g) ∧
      Asymptotic.P_W g ≤ Cost.P_two g ∧
      Cost.P_two g ≤ Symmetric.P_star (Operational.sumCapacity a b) g ∧
      Symmetric.P_star (Operational.sumCapacity a b) g ≤ Threshold.P_G g ∧
      Cost.P_two g < Threshold.P_G g ∧
      (Asymptotic.P_W g < Cost.P_two g ↔ g < gCritical)) ∧
    (∀ P : ℝ, 0 < P →
      logGains P = Ioc 0 (gLog P) ∧ gains P = Ioc 0 (gTwo P) ∧
      0 < gLog P ∧ gLog P ≤ gTwo P ∧ gTwo P < 1 / Real.sqrt 2 ∧
      (gLog P < gTwo P ↔ pCritical < P)) ∧
    Tendsto (fun g => g^2 * (Cost.P_two g - Asymptotic.P_W g)) (𝓝[>] 0) (𝓝 (1/2)) :=
  ⟨critical_bracket, brackets.1, brackets.2, unique_crossover, fun _ => fixed_m,
    fun _ => fixed_gain a b, fun _ => fixed_power, Cost.power_advantage⟩

end
end TIN.TransitionAxes
