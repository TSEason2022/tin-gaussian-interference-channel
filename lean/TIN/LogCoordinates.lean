import TIN.Crossover
import TIN.Threshold

/-!
# Power and gain coordinates on the logarithmic boundary

At fixed m = qP, F(P,q) is the implicit margin Ψ(m,q(1+m)).
Strict decrease of M in its second argument determines which side of
the boundary a given q lies on. At fixed q the unique positive power
root gives the other comparison. Together they order the whole curve.
-/

namespace TIN.LogCoordinates

noncomputable section

open Asymptotic Crossover TwoLevels Transition Set

variable {m n P q c g : ℝ}

/-- Squared cross gain at the logarithmic boundary with qP = m. -/
def qLog (m : ℝ) := tLog m / (1 + m)

/-- Power at the same point. -/
def pLog (m : ℝ) := m / qLog m

theorem qLog_pos (hm : 0 < m) : 0 < qLog m :=
  div_pos (tLog_spec hm).1 (add_pos zero_lt_one hm)

theorem pLog_pos (hm : 0 < m) : 0 < pLog m := div_pos hm (qLog_pos hm)

theorem qLog_mul_pLog (hm : 0 < m) : qLog m * pLog m = m :=
  mul_div_cancel₀ _ (qLog_pos hm).ne'

/-- Change of variables between the channel margin and the implicit root. -/
theorem F_eq_Psi (hP : 0 < P) (hq : 0 < q) :
    F P q = Psi (q * P) (q * (1 + q * P)) := by
  have hrat : S P q / B P q = 1 + q * P / (q * (1 + q * P)) := by
    unfold S B
    field_simp
    ring
  rw [F, hrat, Psi, M, M, div_one]
  unfold S B
  ring

theorem F_zero_iff (hP : 0 < P) (hq : 0 < q) :
    F P q = 0 ↔ q = qLog (q * P) := by
  have hm := mul_pos hq hP
  rw [F_eq_Psi hP hq, qLog, eq_div_iff (by positivity : 1 + q * P ≠ 0)]
  exact ⟨root_eq hm (by positivity), fun h => by rw [h]; exact (tLog_spec hm).2.2⟩

theorem F_pos_iff (hP : 0 < P) (hq : 0 < q) :
    0 < F P q ↔ q < qLog (q * P) := by
  have hm := mul_pos hq hP
  obtain ⟨ht, _, he⟩ := tLog_spec hm
  rw [F_eq_Psi hP hq, Psi, sub_pos, ← sub_eq_zero.mp he, qLog,
    lt_div_iff₀ (add_pos zero_lt_one hm)]
  exact (M_strictAntiOn hm).lt_iff_gt ht (mul_pos hq (add_pos zero_lt_one hm))

theorem F_neg_iff (hP : 0 < P) (hq : 0 < q) :
    F P q < 0 ↔ qLog (q * P) < q := by
  have hm := mul_pos hq hP
  obtain ⟨ht, _, he⟩ := tLog_spec hm
  rw [F_eq_Psi hP hq, Psi, sub_neg, ← sub_eq_zero.mp he, qLog,
    div_lt_iff₀ (add_pos zero_lt_one hm)]
  exact (M_strictAntiOn hm).lt_iff_gt (mul_pos hq (add_pos zero_lt_one hm)) ht

theorem boundary (hm : 0 < m) : F (pLog m) (qLog m) = 0 := by
  rw [F_zero_iff (pLog_pos hm) (qLog_pos hm), qLog_mul_pLog hm]

theorem qLog_lt_half (hm : 0 < m) : qLog m < 1 / 2 := by
  have hq := qLog_pos hm
  have hp := pLog_pos hm
  have hB : 1 < Gaussian.B (pLog m) (qLog m) := lt_add_of_pos_right _ (mul_pos hq hp)
  exact (lt_mul_of_one_lt_right hq hB).trans (Gaussian.t_lt_half hp hq (boundary hm).ge)

/-- A smaller m at the same gain means a strictly smaller power. Compare
to the unique positive power root and then return to fixed m. -/
theorem qLog_strictAntiOn : StrictAntiOn qLog (Ioi 0) := by
  intro m hm n hn hmn
  have hq := qLog_pos hn
  obtain ⟨r, _, _, hpos, hneg⟩ := Gaussian.F_threshold hq (qLog_lt_half hn)
  have hnr : pLog n = r := by
    rcases lt_trichotomy (pLog n) r with h | h | h
    · exact False.elim ((hpos _ (pLog_pos hn) h).ne' (boundary hn))
    · exact h
    · exact False.elim ((hneg _ h).ne (boundary hn))
  have hp := div_pos (show 0 < m from hm) hq
  have hlt : m / qLog n < r :=
    (div_lt_div_of_pos_right hmn hq).trans_eq hnr
  have h := (F_pos_iff hp hq).mp (hpos _ hp hlt)
  rwa [mul_div_cancel₀ _ hq.ne'] at h

theorem pLog_strictMonoOn : StrictMonoOn pLog (Ioi 0) := by
  intro m hm n hn hmn
  exact (div_lt_div_of_pos_right hmn (qLog_pos hm)).trans
    (div_lt_div_of_pos_left hn (qLog_pos hn) (qLog_strictAntiOn hm hn hmn))

theorem qLog_at_root (hP : 0 < P) (hq : 0 < q) (hF : F P q = 0) :
    qLog (q * P) = q := ((F_zero_iff hP hq).mp hF).symm

theorem pLog_at_root (hP : 0 < P) (hq : 0 < q) (hF : F P q = 0) :
    pLog (q * P) = P := by
  rw [pLog, qLog_at_root hP hq hF, mul_div_cancel_left₀ _ hq.ne']

theorem qLog_eq (hg : 0 < g) (hP : 0 < P) (hF : F P (g ^ 2) = 0) :
    qLog (g ^ 2 * P) = g ^ 2 := qLog_at_root hP (pow_pos hg 2) hF

theorem P_W_spec (hg : 0 < g) (hg' : g < 1 / Real.sqrt 2) :
    0 < P_W g ∧ F (P_W g) (g ^ 2) = 0 := by
  have hq := pow_lt_pow_left₀ hg' hg.le (by norm_num : (2 : ℕ) ≠ 0)
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hq
  obtain ⟨hw, hw0, _⟩ := Threshold.P_W_spec hg hq
  exact ⟨hw.1.1, hw0⟩

/-- Fixed gain on the positive logarithmic power boundary. -/
theorem gain_iff (hc : 0 < c) (hg : 0 < g) (hg' : g < 1 / Real.sqrt 2) :
    g < Real.sqrt (qLog c) ↔ c < g ^ 2 * P_W g := by
  obtain ⟨hP, hF⟩ := P_W_spec hg hg'
  have hq := pow_pos hg 2
  rw [Real.lt_sqrt hg.le]
  have h := qLog_strictAntiOn.lt_iff_gt (mem_Ioi.mpr (mul_pos hq hP)) (mem_Ioi.mpr hc)
  rwa [qLog_at_root hP hq hF] at h

/-- Fixed power and a positive gain solving the logarithmic equation. -/
theorem power_iff (hc : 0 < c) (hP : 0 < P) (hg : 0 < g) (hF : F P (g ^ 2) = 0) :
    pLog c < P ↔ c < g ^ 2 * P := by
  have hq := pow_pos hg 2
  have h := pLog_strictMonoOn.lt_iff_lt (mem_Ioi.mpr hc) (mem_Ioi.mpr (mul_pos hq hP))
  rwa [pLog_at_root hP hq hF] at h

end
end TIN.LogCoordinates
