import TIN.CodeAchieve
import TIN.BlockMean
import TIN.BlockBooks
import TIN.BlockFlatten
import TIN.BlockScore
import TIN.BlockBudget

/-!
# Achievability for arbitrary independent input blocks

One use of the random coding argument transmits a whole vector. Only the
repetitions are independent. The coordinates within each input vector may
be dependent and its law may be singular. The two scores use the actual
noise-plus-interference laws and the physical signed gains.

At the power boundary, reserve one silent coordinate after every group
of m blocks. Equivalently, concatenate all these silent coordinates at the
end of the code. This restores strict slack without changing either
decoder's error probability.
-/

namespace TIN.BlockCoding

open MeasureTheory ProbabilityTheory Filter PhysicalCode Encoding EntropyKL KernelDPI
noncomputable section

variable {n : ℕ} {P Q g₁ g₂ R ε : ℝ} {c : Deficits.Channel}

/-- Codes at every sufficiently large number L of repetitions. -/
def Repeated (n : ℕ) (g₁ g₂ R P Q ε : ℝ) : Prop :=
  ∀ᶠ L : ℕ in atTop, ∃ w : Trial, Realizes g₁ g₂ w ∧ w.Budget P Q ∧
    w.n = L * n ∧ w.code.error ≤ ε ∧ R - ε ≤ w.code.rate

theorem silent (hn : 0 < n) (g₁ g₂ : ℝ) :
    ∃ v : Trial, Realizes g₁ g₂ v ∧ v.Budget 0 0 ∧ v.n = n ∧
      v.code.error = 0 ∧ v.code.rate = 0 := by
  let x : Fin 1 → Fin n → ℝ := fun _ _ => 0
  let d : Space n → Fin 1 := fun _ => 0
  have he (a : Fano.Joint 1) : a.error = 0 := by simp [Fano.Joint.error]
  refine ⟨_, trial_realizes hn zero_lt_one zero_lt_one x x g₁ g₂ d d
    measurable_const measurable_const, ?_, rfl, ?_, ?_⟩
  · simp [Trial.Budget, trial, x]
  · simp [Trial.code, Trial.first, Trial.second, trial, he]
  · simp [Trial.code, trial, Deficits.Code.rate]

theorem zero_rate (c : Deficits.Channel) (g₁ g₂ : ℝ) :
    0 ∈ rates (experiment c g₁ g₂) c.P₁ c.P₂ := by
  refine ⟨le_rfl, fun k ε he => ?_⟩
  obtain ⟨v,hv,hb,hk,herr,hr⟩ := silent (Nat.succ_pos k) g₁ g₂
  refine ⟨v,hv,⟨hb.1.trans ?_, hb.2.trans ?_⟩, hk ▸ Nat.le_succ k, herr.trans_le he.le,
    (sub_le_self _ he.le).trans hr.ge⟩
  · gcongr
    exact c.hp₁
  · gcongr
    exact c.hp₂

private theorem enlarged {P : ℝ} (hp : 0 < P) {d : ℕ} (hd : 0 < d) :
    P < P + P / d := lt_add_of_pos_right _ (div_pos hp (Nat.cast_pos.mpr hd))

private theorem restore {d k : ℕ} (hd : 0 < d) (P : ℝ) :
    ((k*d : ℕ) : ℝ) * (P + P / d) + k * (0 : ℝ) ≤ (((k*d : ℕ) : ℝ) + k)*P := by
  rw [Nat.cast_mul, mul_add, mul_assoc _ _ (_ / _), mul_div_cancel₀ _ (by positivity)]
  exact le_of_eq (by ring)

private theorem dilution {k d : ℕ} (hk : 0 < k) {r : ℝ} (he : 0 < ε)
    (hd : R ≤ (d : ℝ) * (ε / 2)) (hr : R - ε / 2 ≤ r) :
    R - ε ≤ (((k*d : ℕ) : ℝ) * r + k * (0 : ℝ)) / (((k*d : ℕ) : ℝ) + k) := by
  rw [Nat.cast_mul, le_div_iff₀ (by positivity)]
  have hh : (R - ε) * ((d : ℝ) + 1) ≤ (d : ℝ) * r := by
    linarith only [hd, he, mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg d : 0 ≤ (d : ℝ))]
  linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg k : 0 ≤ (k : ℝ))]

/-- One silent coordinate per m input blocks suffices at both power boundaries.
The number of groups can be taken arbitrarily large after fixing m. -/
theorem pad (hn : 0 < n) (hp : 0 < c.P₁) (hq : 0 < c.P₂) (hR : 0 ≤ R)
    (active : ∀ {P Q ε : ℝ}, c.P₁ < P → c.P₂ < Q → 0 < ε → Repeated n g₁ g₂ R P Q ε) :
    R ∈ rates (experiment c g₁ g₂) c.P₁ c.P₂ := by
  refine ⟨hR, fun k ε he => ?_⟩
  have he' := half_pos he
  obtain ⟨m,hm⟩ := exists_nat_gt (R / (ε / 2))
  have hm' : 0 < m := Nat.cast_pos.mp ((div_nonneg hR he'.le).trans_lt hm)
  have hd := Nat.mul_pos hm' hn
  have hrate : R ≤ ((m*n : ℕ) : ℝ) * (ε / 2) := by
    apply (div_le_iff₀ he').mp
    exact hm.le.trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_right m hn))
  obtain ⟨L,hL⟩ := eventually_atTop.1 (active (enlarged hp hd) (enlarged hq hd) he')
  let b := k + L + 1
  have hb : 0 < b := Nat.succ_pos _
  have hbk : k ≤ b := by unfold b; omega
  have hbL : L ≤ b * m := le_trans (by unfold b; omega : L ≤ b)
    (Nat.le_mul_of_pos_right b hm')
  obtain ⟨u,hu,hbu,hnu,heu,hru⟩ := hL (b*m) hbL
  rw [Nat.mul_assoc] at hnu
  obtain ⟨v,hv,hbv,hnv,hev,hrv⟩ := silent hb g₁ g₂
  obtain ⟨t,ht,htn,herr,htr,htb⟩ := CodeConcat.concat hu hv hbu hbv
  rw [hnu, hnv] at htb htn
  rw [hnu, hnv, hrv] at htr
  rw [hev, add_zero] at herr
  exact ⟨t,ht,htb _ _ (restore hd _) (restore hd _),
    htn ▸ hbk.trans (Nat.le_add_left _ _), herr.trans (heu.trans (half_le_self he.le)),
    htr ▸ dilution hb he hrate hru⟩

variable {μ ν : Measure (Space n)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- The information for a single user in n physical coordinates. -/
def information (μ ν : Measure (Space n)) (g : ℝ) :=
  entropy (μ ∗ noisy g ν) - entropy (noisy g ν)

theorem sum_eq_mutualInfo (hμ : Integrable (fun x => ‖x‖^2) μ)
    (hν : Integrable (fun y => ‖y‖^2) ν) (g₁ g₂ : ℝ) :
    (channelBlock μ ν g₁ g₂).sumI =
      (AdditiveMI.mutualInfo μ (noisy g₂ ν)).toReal +
      (AdditiveMI.mutualInfo ν (noisy g₁ μ)).toReal :=
  congrArg₂ (· + ·) (BlockMean.mutualInfo_eq hμ hν g₂).2.symm
    (BlockMean.mutualInfo_eq hν hμ g₁).2.symm

/-- Both individual rates are achieved by the same physical trial.
Rates on the right of these bounds are measured per n-vector. -/
def Pair (n : ℕ) (g₁ g₂ R₁ R₂ P Q ε : ℝ) : Prop :=
  ∀ᶠ L : ℕ in atTop, ∃ w : Trial, Realizes g₁ g₂ w ∧ w.Budget P Q ∧
    w.n = L * n ∧ w.code.error ≤ ε ∧
    L * R₁ ≤ Real.log w.M ∧ L * R₂ ≤ Real.log w.N

private theorem from_pair {I J : ℝ} (hn : 0 < n) (hr : R ≤ (I + J) / n) (he : 0 < ε)
    (h : ∀ r s : ℝ, r < I → s < J → Pair n g₁ g₂ r s P Q ε) :
    Repeated n g₁ g₂ R P Q ε := by
  have hδ : 0 < ε * n / 2 := by positivity
  filter_upwards [eventually_gt_atTop (0 : ℕ), h _ _ (sub_lt_self I hδ) (sub_lt_self J hδ)]
    with L hL hw
  obtain ⟨w,hw,hb,hwL,herr,h₁,h₂⟩ := hw
  refine ⟨w,hw,hb,hwL,herr,?_⟩
  change R - ε ≤ (Real.log w.M + Real.log w.N) / w.n
  rw [hwL, Nat.cast_mul, le_div_iff₀ (by positivity)]
  have hsum := (le_div_iff₀ (Nat.cast_pos.mpr hn : 0 < (n : ℝ))).mp hr
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg L : 0 ≤ (L : ℝ))]

private theorem of_repeated (hn : 0 < n) (hR : 0 ≤ R)
    (h : ∀ {ε : ℝ}, 0 < ε → Repeated n g₁ g₂ R c.P₁ c.P₂ ε) :
    R ∈ rates (experiment c g₁ g₂) c.P₁ c.P₂ := by
  refine ⟨hR, fun k ε he => ?_⟩
  obtain ⟨L,hL,w,hw,hb,hwL,herr,hr⟩ := ((eventually_ge_atTop k).and (h he)).exists
  exact ⟨w,hw,hb,hwL ▸ hL.trans (Nat.le_mul_of_pos_right L hn),herr,hr⟩

open BlockFlatten MessageCount

private theorem test (μ ν : Measure (Space n)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (g : ℝ) (L : ℕ) :
    BlockBooks.Test (repeatLaw μ L) (repeatLaw ν L) g
      (BlockScore.score (BlockInfo.score μ ν g) L) := by
  have hm := BlockInfo.measurable μ ν g
  have hp := BlockInfo.pos μ ν g
  exact BlockBooks.Test.of_normalized (BlockScore.measurable hm L)
    (fun z => (BlockScore.pos hp L z).le)
    (BlockScore.moment (μ := μ) (ν := ν) (g := g) hm hp (BlockInfo.moment μ ν g) L)

private theorem receiver {g r : ℝ}
    (hμ : Integrable (fun x => ‖x‖^2) μ) (hν : Integrable (fun x => ‖x‖^2) ν)
    (hr : r < information μ ν g) (he : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∃ T : ℝ, 0 < T ∧
      BlockBooks.miss (L*n) (repeatLaw μ L) (repeatLaw ν L) g
        (BlockScore.score (BlockInfo.score μ ν g) L) T +
        ((count r L - 1 : ℕ) : ℝ) * (1 / T) ≤ ε := by
  obtain ⟨t,hrt,ht⟩ := exists_between hr
  obtain ⟨hi,hmean⟩ := BlockMean.mean hμ hν g
  have hmiss := BlockScore.miss (μ := μ) (ν := ν) (g := g)
    (BlockInfo.measurable μ ν g) (BlockInfo.pos μ ν g) hi (ht.trans_eq hmean.symm) (half_pos he)
  filter_upwards [hmiss, (false_limit hrt).eventually_lt_const (half_pos he)] with L hm hf
  exact ⟨_, Real.exp_pos _, (add_le_add hm hf.le).trans_eq (add_halves ε)⟩

/-- Draw each codeword from L independent copies of its user's block law.
For any two rates strictly below the corresponding mutual informations,
one deterministic pair of codebooks satisfies both error and power bounds. -/
theorem pair {R₁ R₂ : ℝ} (hn : 0 < n) (hμ : Integrable (fun x => ‖x‖^2) μ)
    (hν : Integrable (fun x => ‖x‖^2) ν) (hP : (∫ x, ‖x‖^2 ∂μ) < n * P)
    (hQ : (∫ x, ‖x‖^2 ∂ν) < n * Q)
    (h₁ : R₁ < information μ ν g₂) (h₂ : R₂ < information ν μ g₁) (he : 0 < ε) :
    Pair n g₁ g₂ R₁ R₂ P Q ε := by
  have he' : 0 < ε / 4 := by positivity
  filter_upwards [eventually_gt_atTop (0 : ℕ), receiver hμ hν h₁ he', receiver hν hμ h₂ he',
    BlockBudget.budget hμ hν hP hQ (by norm_num : (0 : ℝ) < 1 / 4)]
    with L hL hi hj hb
  obtain ⟨T₁,ht₁,herr₁⟩ := hi
  obtain ⟨T₂,ht₂,herr₂⟩ := hj
  have hm := count_pos R₁ L
  have hk := count_pos R₂ L
  have hs : ε / 4 + ε / 4 < ε * (1 - 1 / 4) := by linarith only [he]
  obtain ⟨w,hw,hbw,hwn,herr,_,hM,hN⟩ := BlockBooks.one_shot g₁ g₂
    (test μ ν g₂ L) (test ν μ g₁ L) (Nat.mul_pos hL hn)
    hm hk ht₁ ht₂ he (hb _ _ hm hk) ((add_le_add herr₁ herr₂).trans_lt hs)
  exact ⟨w,hw,hbw,hwn,herr,hM ▸ rate_lower R₁ L,hN ▸ rate_lower R₂ L⟩

/-- The sum rate per physical coordinate can approach the normalized sum
of mutual informations, including when either of the two terms is zero. -/
theorem repeated (hn : 0 < n) (hμ : Integrable (fun x => ‖x‖^2) μ)
    (hν : Integrable (fun x => ‖x‖^2) ν) (hP : (∫ x, ‖x‖^2 ∂μ) < n * P)
    (hQ : (∫ x, ‖x‖^2 ∂ν) < n * Q)
    (hr : R ≤ (channelBlock μ ν g₁ g₂).sumI / n) (he : 0 < ε) :
    Repeated n g₁ g₂ R P Q ε :=
  from_pair (I := information μ ν g₂) (J := information ν μ g₁) hn hr he
    (fun _ _ h₁ h₂ => pair hn hμ hν hP hQ h₁ h₂ he)

theorem rate (hn : 0 < n) (hμ : Integrable (fun x => ‖x‖^2) μ)
    (hν : Integrable (fun x => ‖x‖^2) ν) (hP : (∫ x, ‖x‖^2 ∂μ) < n * c.P₁)
    (hQ : (∫ x, ‖x‖^2 ∂ν) < n * c.P₂) (hR : 0 ≤ R)
    (hr : R ≤ (channelBlock μ ν g₁ g₂).sumI / n) :
    R ∈ rates (experiment c g₁ g₂) c.P₁ c.P₂ :=
  of_repeated hn hR (fun he => repeated hn hμ hν hP hQ hr he)

theorem centered_rate {p q : ℝ} (hn : 0 < n) (hμ : Centered μ p) (hν : Centered ν q)
    (hp : p < c.P₁) (hq : q < c.P₂) (hR : 0 ≤ R)
    (hr : R ≤ (channelBlock μ ν g₁ g₂).sumI / n) :
    R ∈ rates (experiment c g₁ g₂) c.P₁ c.P₂ := by
  refine rate hn hμ.second hν.second ?_ ?_ hR hr
  · rw [hμ.power, finrank_euclideanSpace_fin]
    exact mul_lt_mul_of_pos_left hp (Nat.cast_pos.mpr hn)
  · rw [hν.power, finrank_euclideanSpace_fin]
    exact mul_lt_mul_of_pos_left hq (Nat.cast_pos.mpr hn)

/-- No strict slack in either second moment is required. -/
theorem boundary_rate (hp : 0 < c.P₁) (hq : 0 < c.P₂) (hn : 0 < n)
    (hμ : Integrable (fun x => ‖x‖^2) μ) (hν : Integrable (fun x => ‖x‖^2) ν)
    (hP : (∫ x, ‖x‖^2 ∂μ) ≤ n * c.P₁) (hQ : (∫ x, ‖x‖^2 ∂ν) ≤ n * c.P₂)
    (hR : 0 ≤ R) (hr : R ≤ (channelBlock μ ν g₁ g₂).sumI / n) :
    R ∈ rates (experiment c g₁ g₂) c.P₁ c.P₂ := by
  refine pad hn hp hq hR ?_
  intro P Q ε hp' hq' he
  exact repeated hn hμ hν
    (hP.trans_lt (mul_lt_mul_of_pos_left hp' (Nat.cast_pos.mpr hn)))
    (hQ.trans_lt (mul_lt_mul_of_pos_left hq' (Nat.cast_pos.mpr hn))) hr he

variable {e : Deficits.Block}

theorem full_rate (hp : 0 < c.P₁) (hq : 0 < c.P₂) (hn : 0 < n)
    (hf : Full c g₁ g₂ n e) (hR : 0 ≤ R) (hr : R ≤ e.sumI / n) :
    R ∈ rates (experiment c g₁ g₂) c.P₁ c.P₂ := by
  obtain ⟨μ,ν,hμ,hν,rfl⟩ := hf
  refine boundary_rate hp hq hn hμ.second hν.second ?_ ?_ hR hr
  · rw [hμ.power, finrank_euclideanSpace_fin]
  · rw [hν.power, finrank_euclideanSpace_fin]

/-- An operational capacity upper bound applies to every full-power
block, independently of the law and the block length. -/
theorem full_bound {C : ℝ} (hp : 0 < c.P₁) (hq : 0 < c.P₂) (hn : 0 < n)
    (hf : Full c g₁ g₂ n e)
    (hc : IsLUB (rates (experiment c g₁ g₂) c.P₁ c.P₂) C) :
    e.sumI ≤ n * C := by
  have h : 0 ≤ e.sumI := by
    obtain ⟨μ,ν,hμ,hν,rfl⟩ := hf
    exact add_nonneg (BlockMean.entropy_difference_nonneg hμ.second hν.second g₂)
      (BlockMean.entropy_difference_nonneg hν.second hμ.second g₁)
  rw [mul_comm]
  exact (div_le_iff₀ (Nat.cast_pos.mpr hn : 0 < (n : ℝ))).mp
    (hc.1 (full_rate hp hq hn hf (div_nonneg h (Nat.cast_nonneg _)) le_rfl))

end
end TIN.BlockCoding

