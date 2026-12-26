import TIN.TimeDivision

/-!
# Geometry and quantifiers in Theorem 1

A predicate on channels is evaluated on the whole fibre over a reduced pair.
The two geometric tests have a common boundary on the axes. All statements in
this file concern exact real formulas, independently of a channel coding model.
-/

namespace TIN.Regions

open TimeDivision

noncomputable section

abbrev Property := ℝ → ℝ → ℝ → ℝ → Prop

def Every (C : Property) (u v : ℝ) : Prop :=
  ∀ ⦃q t P Q : ℝ⦄, Compatible u v q t P Q → C q t P Q

def SomeChannel (C : Property) (u v : ℝ) : Prop :=
  ∃ q t P Q : ℝ, Compatible u v q t P Q ∧ C q t P Q

def Disk (u v : ℝ) : Prop := u ^ 2 + v ^ 2 ≤ 1

/-- Off the axes this is exactly the union of the two open alternatives.
On an axis we use the closed quarter disk, including its unit intercept. -/
def Possible (u v : ℝ) : Prop :=
  Disk u v ∨ (0 < u ∧ 0 < v ∧ (min u v < 1 ∨ max u v < Real.sqrt (Real.exp 1)))

def TDsafe (q t P Q : ℝ) : Prop := tdRate P Q ≤ tinRate q t P Q

variable {u v q t P Q : ℝ}

theorem swap (h : Compatible u v q t P Q) : Compatible v u t q Q P :=
  ⟨h.hq₂, h.hq₁, h.hP₂, h.hP₁, h.red₂, h.red₁⟩

theorem inhabited_fibre (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∃ q t P Q : ℝ, Compatible u v q t P Q := by
  by_cases h : u = 0 ∨ v = 0
  · refine ⟨u^2, v^2, 1, 1, sq_nonneg _, sq_nonneg _, one_pos, one_pos, ?_, ?_⟩
    · rw [Real.sqrt_sq hu]
      rcases h with h|h <;> simp [noisePower, h]
    · rw [Real.sqrt_sq hv]
      rcases h with h|h <;> simp [noisePower, h]
  · push Not at h
    have h₂ : (1 : ℝ) < 2 := by norm_num
    exact ⟨_, _, _, _, (inverse_channel (hu.lt_of_ne (Ne.symm h.1))
      (hv.lt_of_ne (Ne.symm h.2)) h₂ h₂).1⟩

theorem every_tdsafe_iff (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Every TDsafe u v ↔ Disk u v := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨q,t,P,Q,hc,hg⟩ := (exists_strict_td_gain_iff hu hv).mpr (not_le.mp hn)
    exact not_lt.mpr (h hc) hg
  · intro hd q t P Q hc
    exact le_of_not_gt (fun hg => not_lt.mpr hd
      ((exists_strict_td_gain_iff hu hv).mp ⟨q,t,P,Q,hc,hg⟩))

theorem zero_gain_iff (h : Compatible u v q t P Q) : (u = 0 ↔ q = 0) := by
  have hB : 0 < noisePower t Q := add_pos_of_pos_of_nonneg one_pos (mul_nonneg h.hq₂ h.hP₂.le)
  rw [← h.red₁, mul_eq_zero, Real.sqrt_eq_zero h.hq₁, or_iff_left hB.ne']

theorem positive_gains (h : Compatible u v q t P Q) (hu : 0 < u) (hv : 0 < v) :
    0 < q ∧ 0 < t :=
  ⟨lt_of_le_of_ne h.hq₁ (Ne.symm (mt (zero_gain_iff h).mpr hu.ne')),
   lt_of_le_of_ne h.hq₂ (Ne.symm (mt (zero_gain_iff (swap h)).mpr hv.ne'))⟩

theorem axis_tdsafe (h : Compatible u v q t P Q) (hz : u = 0 ∨ v = 0) :
    TDsafe q t P Q ↔ Disk u v := by
  have hz' := hz.imp (zero_gain_iff h).mp (zero_gain_iff (swap h)).mp
  rw [TDsafe, Disk, ← not_lt, axis_strict_td_gain_iff h.hq₁ h.hq₂ h.hP₁ h.hP₂ hz',
    not_lt, ← h.red₁, ← h.red₂, mul_pow, mul_pow, Real.sq_sqrt h.hq₁, Real.sq_sqrt h.hq₂]
  rcases hz' with hq|hq <;> simp [noisePower, hq]

theorem possible_pos (hu : 0 < u) (hv : 0 < v) :
    Possible u v ↔ min u v < 1 ∨ max u v < Real.sqrt (Real.exp 1) := by
  refine ⟨?_, fun h => Or.inr ⟨hu,hv,h⟩⟩
  rintro (h|h)
  · left
    by_contra! hm
    have ha := le_min_iff.mp hm
    unfold Disk at h
    nlinarith [ha.1, ha.2]
  · exact h.2.2

theorem excluded_pos (hu : 0 < u) (hv : 0 < v) :
    ¬ Possible u v ↔ 1 ≤ min u v ∧ Real.sqrt (Real.exp 1) ≤ max u v := by
  rw [possible_pos hu hv, not_or, not_lt, not_lt]

theorem axes (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : u = 0 ∨ v = 0) :
    (Possible u v ↔ Disk u v) ∧ (Disk u v ↔ max u v ≤ 1) := by
  constructor
  · refine ⟨?_, Or.inl⟩
    rintro (h|h)
    · exact h
    · exact False.elim (hz.elim h.1.ne' h.2.1.ne')
  · rw [Disk, max_le_iff]
    rcases hz with rfl|rfl <;> constructor <;> intro h <;> first | nlinarith | (constructor <;> nlinarith)

theorem diagonal (hu : 0 ≤ u) :
    (Disk u u ↔ u ≤ 1 / Real.sqrt 2) ∧
    (Possible u u ↔ u < Real.sqrt (Real.exp 1)) := by
  have he : 1 < Real.sqrt (Real.exp 1) := by
    simpa using Real.sqrt_lt_sqrt zero_le_one (Real.one_lt_exp_iff.mpr one_pos)
  constructor
  · rw [Disk, le_div_iff₀ (by positivity : (0:ℝ) < Real.sqrt 2)]
    have e : (u * Real.sqrt 2)^2 = u^2 * 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
    have h0 : 0 ≤ u * Real.sqrt 2 := by positivity
    constructor <;> intro h <;> nlinarith
  · rcases hu.eq_or_lt with h|h
    · subst u
      exact iff_of_true (.inl (by norm_num [Disk])) (zero_lt_one.trans he)
    rw [possible_pos h h, min_self, max_self, or_iff_right_of_imp (fun h' => h'.trans he)]

end
end TIN.Regions
