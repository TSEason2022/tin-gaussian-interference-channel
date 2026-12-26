import TIN.RateBound
import TIN.MatrixKL

/-!
# Reduction of the physical converse to finite input laws

Each centered codebook is a positive finite mixture, including multiplicities.
After independent repetition, both unused energy budgets can be filled with
a single binary coordinate per sender. Their amplitudes may depend on the
number of copies. Entropy additivity and nonnegative information on that
coordinate suffice, so no approximation of continuous priors is needed.
-/

namespace TIN.FinitePadding
noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology
open scoped ENNReal
open Encoding Deficits EntropyKL KernelDPI
open PhysicalCode (Space Realizes experiment)

/-- Independent, centered, finite inputs at the prescribed full powers.
The two probability vectors can be unequal and the locations may coincide. -/
def Full (c : Channel) (g₁ g₂ : ℝ) (n : ℕ) (e : Block) : Prop :=
  ∃ (m k : ℕ) (_ : 0 < m) (_ : 0 < k) (p : Fin m → ℝ) (q : Fin k → ℝ)
      (x : Fin m → Space n) (y : Fin k → Space n),
    (∀ i, 0 < p i) ∧ (∑ i, p i) = 1 ∧ (∀ j, 0 < q j) ∧ (∑ j, q j) = 1 ∧
    Centered (MatrixKL.law p x) c.P₁ ∧ Centered (MatrixKL.law q y) c.P₂ ∧
    e = channelBlock (MatrixKL.law p x) (MatrixKL.law q y) g₁ g₂

variable {n k m l : ℕ} {c d r : Channel} {g₁ g₂ : ℝ} {e f : Block}

/-- The empirical encoder law is the weighted atomic law with constant
weights, even when multiple messages have the same word. -/
theorem empirical (hm : 0 < m) (x : Fin m → Space n) :
    PhysicalCode.law hm x = MatrixKL.law (fun _ => 1 / (m : ℝ)) x := by
  rw [PhysicalCode.law, MatrixKL.law, Finset.smul_sum]
  simp only [one_div, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hm : (0 : ℝ) < m),
    ENNReal.ofReal_natCast]

/-- Product weights represent independent draws from arbitrary finite laws. -/
theorem product_law {p : Fin m → ℝ} (hp : ∀ i, 0 < p i) (q : Fin l → ℝ)
    (x : Fin m → Space n) (y : Fin l → Space k) :
    (MatrixKL.law p x).prod (MatrixKL.law q y) =
      MatrixKL.law (fun i : Fin m × Fin l => p i.1 * q i.2)
        (fun i => (x i.1, y i.2)) := by
  unfold MatrixKL.law
  rw [← Measure.sum_fintype, ← Measure.sum_fintype, Measure.prod_sum, Measure.sum_fintype]
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.prod_smul_left, Measure.prod_smul_right, Measure.dirac_prod_dirac, smul_smul,
    ENNReal.ofReal_mul (hp i.1).le]

/-- Orthogonal concatenation keeps an explicit positive finite representation.
The combined label set is reindexed by Fin (m*l). -/
theorem join_law {p : Fin m → ℝ} {q : Fin l → ℝ}
    (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1)
    (hq : ∀ i, 0 < q i) (hq1 : ∑ i, q i = 1)
    (x : Fin m → Space n) (y : Fin l → Space k) :
    ∃ (a : Fin (m*l) → ℝ) (z : Fin (m*l) → Space (n+k)),
      (∀ i, 0 < a i) ∧ (∑ i, a i = 1) ∧
      Padding.join (Padding.concatenate n k) (MatrixKL.law p x) (MatrixKL.law q y)
        = MatrixKL.law a z := by
  let b : Fin m × Fin l → ℝ := fun i => p i.1 * q i.2
  let s : Fin m × Fin l → Space n × Space k := fun i => (x i.1, y i.2)
  let T : Space n × Space k → Space (n+k) := fun z =>
    Padding.concatenate n k (WithLp.toLp 2 z)
  let D : Fin (m*l) ≃ Fin m × Fin l := finProdFinEquiv.symm
  refine ⟨b ∘ D, T ∘ s ∘ D, fun i => mul_pos (hp _) (hq _), ?_, ?_⟩
  · simp only [Function.comp_apply]
    rw [D.sum_comp b, Fintype.sum_prod_type]
    simp only [b, ← Finset.mul_sum, hq1, mul_one, hp1]
  · rw [Padding.join, product_law hp]
    change (MatrixKL.law b s).map T = _
    rw [MatrixKL.map_law b s (show Measurable T by unfold T; fun_prop)]
    exact (D.sum_comp (fun i => ENNReal.ofReal (b i) • Measure.dirac (T (s i)))).symm

/-- The five entropies add and both average powers are exact. -/
theorem Full.add (h : Full c g₁ g₂ n e) (h' : Full d g₁ g₂ k f)
    (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    (hd₁ : g₁ ^ 2 = d.q₁) (hd₂ : g₂ ^ 2 = d.q₂)
    (hr₁ : n * c.P₁ + k * d.P₁ = ((n + k : ℕ) : ℝ) * r.P₁)
    (hr₂ : n * c.P₂ + k * d.P₂ = ((n + k : ℕ) : ℝ) * r.P₂) :
    Full r g₁ g₂ (n + k) (Padding.plus e f) := by
  obtain ⟨m, l, hm, hl, p, q, x, y, hp, hp1, hq, hq1, hx, hy, rfl⟩ := h
  obtain ⟨m', l', hm', hl', p', q', x', y', hp', hp1', hq', hq1', hx', hy', rfl⟩ := h'
  have := MatrixKL.law_prob hp hp1 x
  have := MatrixKL.law_prob hq hq1 y
  have := MatrixKL.law_prob hp' hp1' x'
  have := MatrixKL.law_prob hq' hq1' y'
  obtain ⟨a, u, ha, ha1, hu⟩ := join_law hp hp1 hp' hp1' x x'
  obtain ⟨b, v, hb, hb1, hv⟩ := join_law hq hq1 hq' hq1' y y'
  refine ⟨_, _, Nat.mul_pos hm hm', Nat.mul_pos hl hl', a, b, u, v, ha, ha1, hb, hb1,
    ?_, ?_, ?_⟩
  · rw [← hu]
    exact Padding.centered_join _ hx hx' (by simpa only [Space, Padding.Space,
      finrank_euclideanSpace_fin] using hr₁)
  · rw [← hv]
    exact Padding.centered_join _ hy hy' (by simpa only [Space, Padding.Space,
      finrank_euclideanSpace_fin] using hr₂)
  · rw [← hu, ← hv]
    exact (Padding.channelBlock_join _ hg₁ hg₂ hd₁ hd₂ hx hy hx' hy').symm

theorem Full.repeat (h : Full c g₁ g₂ n e)
    (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂) (m : ℕ) (hm : 0 < m) :
    Full c g₁ g₂ (m*n) (Padding.copies m e) := by
  induction m, hm using Nat.le_induction with
  | base =>
    have he : Padding.copies 1 e = e := by simp [Padding.copies]
    change Full c g₁ g₂ (1*n) (Padding.copies 1 e)
    rwa [one_mul, he]
  | succ m _ ih =>
    have he : Padding.copies (m+1) e = Padding.plus (Padding.copies m e) e := by
      simp [Padding.copies, Padding.plus, add_mul]
    rw [Nat.succ_mul, he]
    exact ih.add h hg₁ hg₂ hg₁ hg₂ (by rw [Nat.cast_add, add_mul]) (by rw [Nat.cast_add, add_mul])

/-- Uniform message tables give a special case of finite positive priors. -/
theorem full_empirical (hm : 0 < m) (hl : 0 < l) (x : Fin m → Space n)
    (y : Fin l → Space n) (hx : Centered (PhysicalCode.law hm x) c.P₁)
    (hy : Centered (PhysicalCode.law hl y) c.P₂) (g₁ g₂ : ℝ) :
    Full c g₁ g₂ n (channelBlock (PhysicalCode.law hm x) (PhysicalCode.law hl y) g₁ g₂) := by
  have h1 (k : ℕ) (hk : 0 < k) : (∑ _i : Fin k, 1 / (k : ℝ)) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div, div_self (Nat.cast_pos.mpr hk : (0:ℝ) < k).ne']
  refine ⟨m, l, hm, hl, fun _ => 1 / (m : ℝ), fun _ => 1 / (l : ℝ), x, y,
    fun _ => by positivity, h1 m hm, fun _ => by positivity, h1 l hl, ?_, ?_, ?_⟩
  · rwa [← empirical hm x]
  · rwa [← empirical hl y]
  · rw [← empirical hm x, ← empirical hl y]

def amplitude (P : ℝ) : Space 1 := WithLp.toLp 2 (fun _ : Fin 1 => Real.sqrt P)

def binary (P : ℝ) : Fin 2 → Space 1 := ![amplitude P, -amplitude P]

/-- The two labels may have the same image if P = 0. -/
theorem centered_binary {P : ℝ} (hP : 0 ≤ P) :
    Centered (PhysicalCode.law (show 0 < 2 by norm_num) (binary P)) P := by
  refine ⟨PhysicalCode.integrable_law _ _ _, ?_, PhysicalCode.integrable_law _ _ _, ?_⟩
  · rw [PhysicalCode.integral_law, Fin.sum_univ_two]
    simp [binary]
  · have ha : ‖amplitude P‖^2 = P := by
      simp [EuclideanSpace.real_norm_sq_eq, amplitude, Real.sq_sqrt hP]
    rw [PhysicalCode.integral_law, Fin.sum_univ_two, finrank_euclideanSpace_fin, smul_eq_mul]
    simp [binary, ha]
    ring

theorem binary_full (c : Channel) (g₁ g₂ : ℝ) : ∃ e, Full c g₁ g₂ 1 e :=
  ⟨_, full_empirical (c := c) (by norm_num : 0 < 2) (by norm_num : 0 < 2)
    (binary c.P₁) (binary c.P₂) (centered_binary c.hp₁) (centered_binary c.hp₂) g₁ g₂⟩

private theorem info_nonneg {μ V : Measure (Space n)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure V] {v s : ℝ} (hv : Matched V v) (hy : Matched (μ ∗ V) s) :
    0 ≤ entropy (μ ∗ V) - entropy V := by
  have h := (AdditiveMI.mutualInfo_eq hv.ac hy.ac
    ((integrable_rnDeriv_mul_log_iff hv.ac).mp hv.entropy_int)
    ((integrable_rnDeriv_mul_log_iff hy.ac).mp hy.entropy_int)).2
  rw [← h]
  exact ENNReal.toReal_nonneg

theorem Full.nonneg (h : Full c g₁ g₂ n e)
    (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂) : 0 ≤ e.sumI := by
  obtain ⟨m, l, hm, hl, p, q, x, y, hp, hp1, hq, hq1, hx, hy, rfl⟩ := h
  have := MatrixKL.law_prob hp hp1 x
  have := MatrixKL.law_prob hq hq1 y
  have : IsProbabilityMeasure (noisy g₁ (MatrixKL.law p x)) := by unfold noisy; infer_instance
  have : IsProbabilityMeasure (noisy g₂ (MatrixKL.law q y)) := by unfold noisy; infer_instance
  obtain ⟨hy₁, hy₂, hv₁, hv₂⟩ := channel_matched hg₁ hg₂ hx hy
  exact add_nonneg (info_nonneg hv₁ hy₁) (info_nonneg hv₂ hy₂)

/-- Repeat the original inputs and append one independent pair of binary
symbols whose squared amplitudes exactly exhaust the two energy budgets. -/
theorem padded (h : Full d g₁ g₂ n e)
    (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    (hd₁ : g₁ ^ 2 = d.q₁) (hd₂ : g₂ ^ 2 = d.q₂)
    (hP : d.P₁ ≤ c.P₁) (hQ : d.P₂ ≤ c.P₂) (m : ℕ) (hm : 0 < m) :
    ∃ f, Full c g₁ g₂ (m*n+1) f ∧ m * e.sumI ≤ f.sumI := by
  have ha := mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg (α := ℝ) n)
  have hb := mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg (α := ℝ) n)
  let a := paddingChannel c n m ha hb
  obtain ⟨s, hs⟩ := binary_full a g₁ g₂
  refine ⟨Padding.plus (Padding.copies m e) s,
    (h.repeat hd₁ hd₂ m hm).add hs hd₁ hd₂ hg₁ hg₂ ?_ ?_, ?_⟩
  · rw [Nat.cast_mul, mul_assoc, Nat.cast_one, one_mul]
    exact energy_balance n m c.P₁ (n*d.P₁)
  · rw [Nat.cast_mul, mul_assoc, Nat.cast_one, one_mul]
    exact energy_balance n m c.P₂ (n*d.P₂)
  · have h0 := hs.nonneg hg₁ hg₂
    simp only [Padding.plus, Padding.copies, Block.sumI, I] at h0 ⊢
    linarith only [h0]

/-- Center the finite message laws of an actual trial without changing any
output entropy. Only the two powers may have decreased. -/
theorem centered_trial (w : Trial) (hw : Realizes g₁ g₂ w) (hb : w.Budget c.P₁ c.P₂) :
    ∃ d : Channel, d.q₁ = c.q₁ ∧ d.q₂ = c.q₂ ∧ d.P₁ ≤ c.P₁ ∧ d.P₂ ≤ c.P₂ ∧
      Full d g₁ g₂ w.n w.block := by
  obtain ⟨p, hp, hpc, hμ⟩ := PhysicalCode.centered_budget w.hm w.hn w.x₁ hb.1
  obtain ⟨q, hq, hqc, hν⟩ := PhysicalCode.centered_budget w.hk w.hn w.x₂ hb.2
  let d : Channel := ⟨p, q, c.q₁, c.q₂, hp, hq, c.hq₁, c.hq₂⟩
  refine ⟨d, rfl, rfl, hpc, hqc, ?_⟩
  rw [hw.block, ← PhysicalCode.block_shift w.hm w.hk (PhysicalCode.word w.x₁)
    (PhysicalCode.word w.x₂) g₁ g₂ (PhysicalCode.offset (PhysicalCode.word w.x₁))
      (PhysicalCode.offset (PhysicalCode.word w.x₂))]
  exact full_empirical (c := d) w.hm w.hk _ _ hμ hν g₁ g₂

/-- The overhead of the extra coordinate disappears as the repetition
count grows. The finite-prior hypothesis only concerns full powers. -/
theorem trial_bound (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    (h : ∀ n e, 0 < n → Full c g₁ g₂ n e → e.sumI ≤ n * c.rate)
    (w : Trial) (hw : Realizes g₁ g₂ w) (hb : w.Budget c.P₁ c.P₂) :
    w.block.sumI ≤ w.n * c.rate := by
  obtain ⟨d, hd₁, hd₂, hp, hq, hd⟩ := centered_trial (c := c) w hw hb
  have lim : Tendsto (fun m : ℕ => w.n * c.rate + c.rate / (m : ℝ)) atTop
      (𝓝 (w.n * c.rate)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (w.n : ℝ) * c.rate)).add
        (tendsto_natCast_atTop_atTop.const_div_atTop c.rate)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds lim
  filter_upwards [eventually_gt_atTop 0] with m hm
  obtain ⟨f, hf, hle⟩ := padded hd hg₁ hg₂ (hg₁.trans hd₁.symm) (hg₂.trans hd₂.symm) hp hq m hm
  have hu := hle.trans (h _ _ (Nat.succ_pos _) hf)
  rw [Nat.cast_succ, Nat.cast_mul] at hu
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  change w.block.sumI ≤ w.n * c.rate + c.rate / (m : ℝ)
  rw [← sub_le_iff_le_add', le_div_iff₀ hm']
  linarith only [hu]

/-- A finite full-power converse bounds every operationally achievable rate. -/
theorem upper (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    (h : ∀ n e, 0 < n → Full c g₁ g₂ n e → e.sumI ≤ n * c.rate) :
    c.rate ∈ upperBounds (rates (experiment c g₁ g₂) c.P₁ c.P₂) :=
  RateBound.bounded_of_information c (experiment c g₁ g₂)
    (fun _ hw _ => DecoderDPI.processing hw) (trial_bound hg₁ hg₂ h)

/-- The physical sum-capacity converse needs no input laws beyond finite
positive priors with the specified means and powers. -/
theorem capacity_le (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    (h : ∀ n e, 0 < n → Full c g₁ g₂ n e → e.sumI ≤ n * c.rate) :
    sSup (rates (experiment c g₁ g₂) c.P₁ c.P₂) ≤ c.rate :=
  (RateBound.physical_capacity hg₁ hg₂).2 (upper hg₁ hg₂ h)


end
end TIN.FinitePadding
