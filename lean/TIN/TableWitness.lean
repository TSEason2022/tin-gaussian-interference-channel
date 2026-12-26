import TIN.PhysicalTwo
import TIN.MatrixBoxes
import TIN.TableLog

/-!
# Exact witnesses for the symmetric gains table

Every displayed gain is used as an exact rational number. For the last
three rows the two-level parameters are the radical expressions in the
paper. Monotonicity of M lets us enclose only its arguments. The strict
margin comparisons are between rational bounds on the resulting values.
-/

namespace TIN.TableWitness
noncomputable section
open TwoLevels Operational

variable {g P m q s z L : ℝ}

/-- The two-level test with the explicit choice of noise and coefficient.
Both margins are required to be strictly positive. -/
def Explicit (P g : ℝ) : Prop :=
  let m := g^2 * P
  let s := 13 / (20 * Real.sqrt g)
  let L := g * Real.sqrt g
  0 < P ∧ 0 < g ∧ 1 ≤ s ∧ g^2 * (m + s) < 1 ∧ 0 < L ∧ L < 1 ∧
    0 < margin m (g^2) s 1 (first (ratio m (g^2)) L) ∧ 0 < margin m (g^2) s s L

theorem Explicit.capacity (a b : Bool) (h : Explicit P g) :
    Symmetric.capacity (sumCapacity a b) g P = Real.log (1 + P / (1 + g^2 * P)) := by
  obtain ⟨hP, hg, hs, ht, hL, hL', h₁, h₂⟩ := h
  exact PhysicalTwo.proposition_two a b hg hP hs ht ⟨hL, hL', h₁.le, h₂.le⟩

private theorem positive_margin {t u v w A B C : ℝ}
    (hm : 0 < m) (hq : 0 < q) (hs : 1 ≤ s) (hv : 0 < v) (hw : 0 < w)
    (hu : q*(m+s) ≤ u) (hb : v ≤ (q+L)*(m+s)) (hc : w ≤ t)
    (ha : A ≤ M m u) (hB : M m v ≤ B) (hC : M m w ≤ C) (h : B+C < A) :
    0 < margin m q s t L := by
  have hs' := zero_lt_one.trans_le hs
  have ht := mul_pos hq (add_pos hm hs')
  have mono := (M_strictAntiOn hm).antitoneOn
  have h₁ := ha.trans (mono ht (ht.trans_le hu) hu)
  have h₂ := (mono hv (hv.trans_le hb) hb).trans hB
  have h₃ := (mono hw (hw.trans_le hc) hc).trans hC
  have hsum := (add_le_add h₂ h₃).trans_lt (h.trans_le h₁)
  exact div_pos (sub_pos.mpr (lt_sub_iff_add_lt'.mpr hsum)) (add_pos hm ht)

private theorem certify (P g m r R u v w t A B C D F : ℝ)
    (hP : 0 < P) (hg : 0 < g) (hm : m = g^2 * P) (hr : 0 < r)
    (hR : 0 ≤ R) (hl : r^2 ≤ g) (hh : g ≤ R^2)
    (hL : g * R < 1) (ht : 1 ≤ t) (ht' : t ≤ 13 / (20 * R))
    (hu : g^2 * (m + 13 / (20 * r)) ≤ u) (hu' : u < 1)
    (hv : 0 < v) (hw : 0 < w) (hV : v ≤ (g^2 + first (ratio m (g^2)) (g * R)) * (m + t))
    (hW : w ≤ (g^2 + g * r) * (m + t))
    (ha : A ≤ M m u) (hb : M m v ≤ B) (hc : M m 1 ≤ C)
    (hd : M m w ≤ D) (hf : M m t ≤ F) (h₁ : B + C < A) (h₂ : D + F < A) :
    Explicit P g := by
  let s := 13 / (20 * Real.sqrt g)
  let L := g * Real.sqrt g
  have hq := sq_pos_of_pos hg
  have hm0 : 0 < m := hm.symm ▸ mul_pos hq hP
  have hr' : r ≤ Real.sqrt g := Real.le_sqrt_of_sq_le hl
  have hR' : Real.sqrt g ≤ R := (Real.sqrt_le_iff.mpr ⟨hR, hh⟩)
  have hz := Real.sqrt_pos.mpr hg
  have hs : t ≤ s := ht'.trans (div_le_div_of_nonneg_left (by norm_num)
    (by positivity) (mul_le_mul_of_nonneg_left hR' (by norm_num)))
  have hs' := ht.trans hs
  have hu₀ : g^2 * (m + s) ≤ u := le_trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left hr' (by norm_num)))) hq.le) hu
  have hl' : L ≤ g * R := mul_le_mul_of_nonneg_left hR' hg.le
  have hratio := ratio_gt_one hm0 hq hs' (hu₀.trans_lt hu')
  have hmono : first (ratio m (g^2)) (g * R) ≤ first (ratio m (g^2)) L :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left hl' _) (sub_nonneg.mpr hratio.le)
  have hL' := hl'.trans_lt hL
  have hf' : 0 < first (ratio m (g^2)) L := mul_pos (sub_pos.mpr hratio) (sub_pos.mpr hL')
  have ht₀ := zero_lt_one.trans_le ht
  unfold Explicit
  rw [← hm]
  refine ⟨hP, hg, hs', hu₀.trans_lt hu', mul_pos hg hz, hL', ?_, ?_⟩
  · apply positive_margin hm0 hq hs' hv zero_lt_one hu₀ _ le_rfl ha hb hc h₁
    exact hV.trans (mul_le_mul (add_le_add le_rfl hmono) (add_le_add le_rfl hs)
      (add_pos hm0 ht₀).le (add_pos hq hf').le)
  · apply positive_margin hm0 hq hs' hw ht₀ hu₀ _ hs ha hd hf h₂
    exact hW.trans (mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_left hr' hg.le))
      (add_le_add le_rfl hs) (add_pos hm0 ht₀).le (by positivity))

/-- Low-power entries use the two independently certified path mixtures. -/
theorem one (a b : Bool) :
    Symmetric.capacity (sumCapacity a b) 0.5813 1 =
      Real.log (1 + 1 / (1 + 0.5813^2 * 1)) := by
  have h := MatrixBoxes.corollary_one a b (P := 1) (Q := 1) (q := 0.5813^2) (r := 0.5813^2)
    (by constructor <;> norm_num [Scaling.rho])
  exact h.trans (Symmetric.rate_eq 0.5813 zero_lt_one)

theorem ten (a b : Bool) :
    Symmetric.capacity (sumCapacity a b) 0.3821 10 =
      Real.log (1 + 10 / (1 + 0.3821^2 * 10)) := by
  have h := MatrixBoxes.corollary_ten a b (P := 10) (Q := 10) (q := 0.3821^2) (r := 0.3821^2)
    (by constructor <;> norm_num [Scaling.rho])
  exact h.trans (Symmetric.rate_eq 0.3821 (by norm_num : (0 : ℝ) < 10))

private theorem lower {v A : ℝ} (k : ℕ) (l : ℝ) (hv : 0 ≤ m+v)
    (hk : (2:ℝ)^k ≤ 1 + m/v) (hl : l ≤ TableLog.lower k (1 + m/v))
    (h : A ≤ (m+v)*l - m) : A ≤ M m v :=
  h.trans (sub_le_sub (mul_le_mul_of_nonneg_left (TableLog.log_lower k hk hl) hv) le_rfl)

private theorem upper {v A : ℝ} (k : ℕ) (u : ℝ) (hv : 0 ≤ m+v)
    (hk : (2:ℝ)^k ≤ 1 + m/v) (hu : TableLog.upper k (1 + m/v) ≤ u)
    (h : (m+v)*u - m ≤ A) : M m v ≤ A :=
  (sub_le_sub (mul_le_mul_of_nonneg_left (TableLog.log_upper k hk hu) hv) le_rfl).trans h

set_option maxHeartbeats 1600000 in
theorem hundred : Explicit 100 0.2097 := by
  apply certify 100 0.2097 4.397409 0.4579301 0.4579302
    0.255791 1.121042 0.814369 1.41943 9.10128 4.39812 4.7022 5.27703 3.80726
  all_goals try solve | norm_num [first, ratio]
  · apply lower 4 2.900948 <;> norm_num [TableLog.lower, TableLog.poly]
  · apply upper 2 1.59384 <;> norm_num [TableLog.upper, TableLog.poly]
  · apply upper 2 1.685921 <;> norm_num [TableLog.upper, TableLog.poly]
  · apply upper 2 1.856264 <;> norm_num [TableLog.upper, TableLog.poly]
  · apply upper 2 1.410503 <;> norm_num [TableLog.upper, TableLog.poly]

set_option maxHeartbeats 1600000 in
theorem thousand : Explicit 1000 0.10655 := by
  apply certify 1000 0.10655 11.3529025 0.3264199 0.32642
    0.151496 1.115006 0.615607 1.991299 38.46026 18.74837 19.70098 24.16278 14.03172
  all_goals try solve | norm_num [first, ratio]
  · apply lower 6 4.329924 <;> norm_num [TableLog.lower, TableLog.poly]
  · apply upper 3 2.4143 <;> norm_num [TableLog.upper, TableLog.poly]
  · apply upper 3 2.513893 <;> norm_num [TableLog.upper, TableLog.poly]
  · apply upper 4 2.967427 <;> norm_num [TableLog.upper, TableLog.poly]
  · apply upper 2 1.902296 <;> norm_num [TableLog.upper, TableLog.poly]

set_option maxHeartbeats 1600000 in
theorem ten_thousand : Explicit 10000 0.05192 := by
  apply certify 10000 0.05192 26.956864 0.2278596 0.2278597
    0.080358 1.087927 0.433017 2.852632 130.35859 64.17553 66.15806 86.63317 42.99369
  all_goals try solve | norm_num [first, ratio]
  · apply lower 8 5.818477 <;> norm_num [TableLog.lower, TableLog.poly]
  · apply upper 4 3.24953 <;> norm_num [TableLog.upper, TableLog.poly]
  · apply upper 4 3.330664 <;> norm_num [TableLog.upper, TableLog.poly]
  · apply upper 5 4.147153 <;> norm_num [TableLog.upper, TableLog.poly]
  · apply upper 3 2.346586 <;> norm_num [TableLog.upper, TableLog.poly]

/-- All five exact gains in the table. Each sign is arbitrary. -/
theorem gains (a b : Bool) :
    1 ∈ Symmetric.optimalPowers (sumCapacity a b) 0.581300 ∧
    10 ∈ Symmetric.optimalPowers (sumCapacity a b) 0.382100 ∧
    100 ∈ Symmetric.optimalPowers (sumCapacity a b) 0.209700 ∧
    1000 ∈ Symmetric.optimalPowers (sumCapacity a b) 0.106550 ∧
    10000 ∈ Symmetric.optimalPowers (sumCapacity a b) 0.051920 := by
  rw [show (0.581300 : ℝ) = 0.5813 by norm_num, show (0.382100 : ℝ) = 0.3821 by norm_num,
    show (0.209700 : ℝ) = 0.2097 by norm_num, show (0.106550 : ℝ) = 0.10655 by norm_num,
    show (0.051920 : ℝ) = 0.05192 by norm_num]
  exact ⟨⟨by norm_num, one a b⟩, ⟨by norm_num, ten a b⟩,
   ⟨by norm_num, hundred.capacity a b⟩, ⟨by norm_num, thousand.capacity a b⟩,
   ⟨by norm_num, ten_thousand.capacity a b⟩⟩

set_option maxHeartbeats 1600000 in
/-- Additional high-power example in the supplement. -/
theorem supplement : Explicit 1230 0.1 := by
  apply certify 1230 0.1 12.3 0.3162277 0.3162278
    0.143555 1.11296 0.597514 2.05548 43.2261 21.08755 22.11729 27.32135 15.60166
  all_goals try solve | norm_num [first, ratio]
  · apply lower 6 4.462238 <;> norm_num [TableLog.lower, TableLog.poly]
  · apply upper 3 2.4892 <;> norm_num [TableLog.upper, TableLog.poly]
  · apply upper 3 2.587766 <;> norm_num [TableLog.upper, TableLog.poly]
  · apply upper 4 3.072014 <;> norm_num [TableLog.upper, TableLog.poly]
  · apply upper 2 1.943624 <;> norm_num [TableLog.upper, TableLog.poly]

/-- A separate upper bound on the logarithmic margin, with lower and
upper bounds on the two logarithms respectively. -/
private theorem below (P g : ℝ) (j k : ℕ) (l u : ℝ) (hp : 0 < P) (hg : 0 < g)
    (hj : (2:ℝ)^j ≤ Asymptotic.B P (g^2))
    (hl : l ≤ TableLog.lower j (Asymptotic.B P (g^2)))
    (hk : (2:ℝ)^k ≤ Asymptotic.S P (g^2) / Asymptotic.B P (g^2))
    (hu : TableLog.upper k (Asymptotic.S P (g^2) / Asymptotic.B P (g^2)) ≤ u)
    (he : g^2 * Asymptotic.S P (g^2) * u - 2 * Asymptotic.B P (g^2) * l +
        Asymptotic.B P (g^2) - 1 < 0) :
    Asymptotic.F P (g^2) < 0 := by
  have hb : 0 < Asymptotic.B P (g^2) := by unfold Asymptotic.B; positivity
  have hs : 0 < Asymptotic.S P (g^2) := add_pos hp hb
  have h₁ := mul_le_mul_of_nonneg_left (TableLog.log_lower j hj hl)
    (show 0 ≤ 2 * Asymptotic.B P (g^2) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (TableLog.log_upper k hk hu)
    (show 0 ≤ g^2 * Asymptotic.S P (g^2) by positivity)
  exact lt_of_le_of_lt (sub_le_sub (add_le_add (sub_le_sub h₂ h₁) le_rfl) le_rfl) he

set_option maxHeartbeats 2400000 in
/-- Each certified table entry strictly fails the logarithmic test.
This statement concerns the displayed points, not a rounded root. -/
theorem logarithmic_margins :
    Asymptotic.F 1 (0.581300^2) < 0 ∧
    Asymptotic.F 10 (0.382100^2) < 0 ∧
    Asymptotic.F 100 (0.209700^2) < 0 ∧
    Asymptotic.F 1000 (0.106550^2) < 0 ∧
    Asymptotic.F 10000 (0.051920^2) < 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply below _ _ 0 0 0.291107 0.55815 <;>
      norm_num [TableLog.lower, TableLog.upper, TableLog.poly, Asymptotic.S, Asymptotic.B]
  · apply below _ _ 1 2 0.900162 1.622362 <;>
      norm_num [TableLog.lower, TableLog.upper, TableLog.poly, Asymptotic.S, Asymptotic.B]
  · apply below _ _ 2 4 1.685918 2.971821 <;>
      norm_num [TableLog.lower, TableLog.upper, TableLog.poly, Asymptotic.S, Asymptotic.B]
  · apply below _ _ 3 6 2.51389 4.406143 <;>
      norm_num [TableLog.lower, TableLog.upper, TableLog.poly, Asymptotic.S, Asymptotic.B]
  · apply below _ _ 4 8 3.330661 5.882471 <;>
      norm_num [TableLog.lower, TableLog.upper, TableLog.poly, Asymptotic.S, Asymptotic.B]

end
end TIN.TableWitness
