import TIN.KernelLP
import TIN.FinitePadding
import TIN.ScalarNormalize
import TIN.Capacity

/-!
# Theorem 4 for the operational Gaussian interference channel

The rows test the right derivatives of actual entropy deficits. Their
regularity is proved for the finite input laws needed in the converse.
The passage from rows to the operational sum capacity uses nonnegative
tails, finite-input padding and Gaussian-code achievability.
-/

namespace TIN.KernelCapacity

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
open Deficits EntropyKL KernelDPI CapacityTail MeasureTails
open PhysicalCode (Space)

variable {n : ℕ} {P η : ℝ} {μ : Measure (Space n)}

/-- Output law of the strength-η observation of a power-P input. -/
def observation (μ : Measure (Space n)) (P η : ℝ) :=
  μ.map (fun x => (Real.sqrt η / Real.sqrt P) • x) ∗ white (Space n) (1 - η)

/-- Entropy deficit in nats for the entire n-dimensional input. -/
def deficit (μ : Measure (Space n)) (P η : ℝ) : ℝ :=
  entropy (stdGaussian (Space n)) - entropy (observation μ P η)

/-- This convention gives the right derivative at zero. -/
def slope (μ : Measure (Space n)) (P : ℝ) : ℝ → ℝ :=
  derivWithin (deficit μ P) (Ici 0)

def gain (P η : ℝ) := Real.sqrt (ScalarMMSE.snr η) * (Real.sqrt P)⁻¹

theorem observation_rescale [IsProbabilityMeasure μ] (hη : η ∈ Ico (0:ℝ) 1) (P : ℝ) :
    observation μ P η =
      (noisy (gain P η) μ).map (fun z => Real.sqrt (1-η) • z) := by
  have h := sub_pos.mpr hη.2
  have hc : Real.sqrt (1-η) * gain P η = Real.sqrt η / Real.sqrt P := by
    rw [gain, ScalarMMSE.snr, ← mul_assoc, ← Real.sqrt_mul h.le,
      mul_div_cancel₀ _ h.ne', div_eq_mul_inv]
  have hm : ∀ ρ : Measure (Space n), IsProbabilityMeasure ρ →
      (ρ ∗ stdGaussian (Space n)).map (fun z => Real.sqrt (1-η) • z) =
      ρ.map (fun z => Real.sqrt (1-η) • z) ∗ white (Space n) (1-η) :=
    fun ρ _ => Measure.map_conv_continuousLinearMap
      (Real.sqrt (1-η) • ContinuousLinearMap.id ℝ (Space n))
  rw [observation, noisy, hm _ (by infer_instance), Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, smul_smul, hc]

theorem deficit_rescale [IsProbabilityMeasure μ] (hx : Centered μ P)
    (hP : 0 < P) (hη : η ∈ Ico (0:ℝ) 1) :
    deficit μ P η = -((n : ℝ) / 2) * Real.log (1 - η) -
      (entropy (noisy (gain P η) μ) - entropy (stdGaussian (Space n))) := by
  have h := sub_pos.mpr hη.2
  have hr : 0 ≤ ScalarMMSE.snr η := div_nonneg hη.1 h.le
  have he : 1 + gain P η ^ 2 * P = (1-η)⁻¹ := by
    rw [gain, mul_pow, Real.sq_sqrt hr, inv_pow, Real.sq_sqrt hP.le, ScalarMMSE.snr]
    field_simp
    ring
  have hp : 0 < (1-η)⁻¹ := inv_pos.mpr h
  have hz := hx.noisy (gain P η)
  rw [he] at hz
  let _ : IsProbabilityMeasure (noisy (gain P η) μ) := by unfold noisy; infer_instance
  have hle : noisy (gain P η) μ ≤ volume := by
    unfold noisy
    exact conv_le_volume _ stdGaussian_le_volume
  have hs := entropy_standardized hp (hz.matched hp hle)
  rw [Deficits.h, Real.sqrt_inv, Real.log_inv, Real.log_sqrt h.le] at hs
  simp only [inv_inv, Space, finrank_euclideanSpace_fin] at hs
  rw [deficit, observation_rescale hη, hs]
  ring

variable {ι : Type*} [Fintype ι] [Nonempty ι] {p : ι → ℝ} {x : ι → Space n}

/-- For finite inputs, the actual entropy deficit equals the normalized
information expression differentiated by the scalar I-MMSE theorem. -/
theorem deficit_eq (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    (hx : Centered (MatrixKL.law p x) P) (hP : 0 < P) (hη : η ∈ Ico (0:ℝ) 1) :
    deficit (MatrixKL.law p x) P η =
      ScalarMMSE.deficit p (fun i => (Real.sqrt P)⁻¹ • x i) η := by
  let _ := MatrixKL.law_prob hp h1 x
  rw [deficit_rescale hx hP hη, ← MatrixKL.scaled_entropy hp h1, ScalarMMSE.deficit]
  unfold ScalarMMSE.signal
  simp only [gain, smul_smul, Space, finrank_euclideanSpace_fin]

/-- Both the deficit and its actual derivative agree with the concrete
unit-power curve on the domain of the kernels. -/
theorem curve_exists (hn : 0 < n) (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    (hx : Centered (MatrixKL.law p x) P) (hP : 0 < P) :
    ∃ F : Profiles.Curve, EqOn (deficit (MatrixKL.law p x) P) F.D (Ico 0 1) ∧
      EqOn (slope (MatrixKL.law p x) P) F.slope (Ico 0 1) := by
  obtain ⟨hm, hw⟩ := ScalarNormalize.unit_moments hx hP hp
  let F := ScalarNormalize.unitCurve hp h1 hn hm hw
  have hD : EqOn (deficit (MatrixKL.law p x) P) F.D (Ico 0 1) :=
    fun _ ht => deficit_eq hp h1 hx hP ht
  refine ⟨F, hD, ?_⟩
  intro t ht
  have he : deficit (MatrixKL.law p x) P =ᶠ[𝓝[Ici 0] t] F.D := by
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds ht.2)] with u hu hl
    exact hD ⟨hu, hl⟩
  exact ((F.right ht).congr_of_eventuallyEq he (hD ht)).derivWithin
    (uniqueDiffOn_Ici _ _ ht.1)

theorem slope_properties (hn : 0 < n) (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    (hx : Centered (MatrixKL.law p x) P) (hP : 0 < P) :
    let f := slope (MatrixKL.law p x) P
    MonotoneOn f (Ico 0 1) ∧ ContinuousOn f (Ico 0 1) ∧ f 0 = 0 := by
  obtain ⟨F, _, h⟩ := curve_exists hn hp h1 hx hP
  exact ⟨F.mono.congr h.symm, F.slope_cont.congr h,
    (h (left_mem_Ico.mpr zero_lt_one)).trans F.slope_zero⟩

/-- Integrating the true right derivative recovers the entire deficit. -/
theorem integral_slope (hn : 0 < n) (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    (hx : Centered (MatrixKL.law p x) P) (hP : 0 < P) (hη : η ∈ Ico (0:ℝ) 1) :
    (∫ t in (0:ℝ)..η, slope (MatrixKL.law p x) P t) = deficit (MatrixKL.law p x) P η := by
  obtain ⟨F, hD, hs⟩ := curve_exists hn hp h1 hx hP
  rw [hD hη, ← F.primitive hη]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hη.1]
  exact hs.mono (Icc_subset_Ico_right hη.2)

omit [Fintype ι] [Nonempty ι] in
theorem fraction_mem {q : ℝ} (hP : 0 < P) (hq : 0 ≤ q) :
    Scaling.fraction (q*P) ∈ Ico (0:ℝ) 1 := by
  have hz := mul_nonneg hq hP.le
  have hv := add_pos_of_pos_of_nonneg one_pos hz
  exact ⟨div_nonneg hz hv.le, (div_lt_iff₀ hv).mpr (by linarith)⟩

/-- At the physical signal fraction the deficit equals that of the
disturbance at the opposite receiver, for either sign and also at zero gain. -/
theorem deficit_fraction (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    (hx : Centered (MatrixKL.law p x) P) (hP : 0 < P) {q g : ℝ} (hg : g^2 = q) :
    deficit (MatrixKL.law p x) P (Scaling.fraction (q*P)) =
      entropy (stdGaussian (Space n)) -
        Deficits.h n (entropy (noisy g (MatrixKL.law p x))) (1+q*P) := by
  have hq := hg ▸ sq_nonneg g
  rw [deficit_eq hp h1 hx hP (fraction_mem hP hq)]
  rcases eq_or_lt_of_le hq with hz | hq'
  · have hg0 : g = 0 := by nlinarith
    let _ := MatrixKL.law_prob hp h1 x
    rw [← hz, hg0, noisy_zero]
    simp [Scaling.fraction, Deficits.h, ScalarMMSE.deficit_zero h1]
  · exact ScalarNormalize.deficit_eq_entropy hp h1 x hP hq' hg

variable {b : ℝ} {L : Fin 2 → Type*}
  {K : (i : Fin 2) → L i → Fin 2 → MeasureTails.Kernel b}
  {w : (i : Fin 2) → L i → ℝ}
  {c : Channel} {g₁ g₂ : ℝ}

/-- The disturbance for input one is measured at receiver two. -/
theorem deficit_first (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    (hx : Centered (MatrixKL.law p x) c.P₁) (hP : 0 < c.P₁)
    (hg₁ : g₁ ^ 2 = c.q₁) (ν : Measure (Space n)) (g₂ : ℝ) :
    deficit (MatrixKL.law p x) c.P₁ (Scaling.fraction (c.q₁*c.P₁)) =
      F₁ c n (channelBlock (MatrixKL.law p x) ν g₁ g₂) :=
  deficit_fraction hp h1 hx hP hg₁

/-- The disturbance for input two is measured at receiver one. -/
theorem deficit_second (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    (hx : Centered (MatrixKL.law p x) c.P₂) (hP : 0 < c.P₂)
    (hg₂ : g₂ ^ 2 = c.q₂) (μ : Measure (Space n)) (g₁ : ℝ) :
    deficit (MatrixKL.law p x) c.P₂ (Scaling.fraction (c.q₂*c.P₂)) =
      F₂ c n (channelBlock μ (MatrixKL.law p x) g₁ g₂) :=
  deficit_fraction hp h1 hx hP hg₂

/-- The two columns are indexed by transmitter, independently of the row. -/
def column (c : Channel) (μ ν : Measure (Space n)) (r : Fin 2) : ℝ → ℝ :=
  if r = 0 then slope μ c.P₁ else slope ν c.P₂

/-- The entropy inequalities for a single pair of independent input laws. -/
def Row (c : Channel) (g₁ g₂ : ℝ)
    (K : (i : Fin 2) → L i → Fin 2 → MeasureTails.Kernel b)
    (μ ν : Measure (Space n)) : Prop :=
  ∀ i l, (∑ r, (K i l r).pair (column c μ ν r)) ≤
    gap c n (channelBlock μ ν g₁ g₂) i

/-- The row hypothesis in the paper. The product law used in channelBlock
enforces independence. No regularity of the deficit is assumed. -/
def Rows (c : Channel) (g₁ g₂ : ℝ)
    (K : (i : Fin 2) → L i → Fin 2 → MeasureTails.Kernel b) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (μ ν : Measure (Space n)),
    IsProbabilityMeasure μ → IsProbabilityMeasure ν →
    Centered μ c.P₁ → Centered ν c.P₂ → Row c g₁ g₂ K μ ν

/-- In fact, only finite input distributions are needed in the row hypothesis. -/
def FiniteRows (c : Channel) (g₁ g₂ : ℝ)
    (K : (i : Fin 2) → L i → Fin 2 → MeasureTails.Kernel b) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (m k : ℕ), 0 < m → 0 < k →
    ∀ (p : Fin m → ℝ) (q : Fin k → ℝ) (x : Fin m → Space n) (y : Fin k → Space n),
    (∀ i, 0 < p i) → (∑ i, p i) = 1 → (∀ j, 0 < q j) → (∑ j, q j) = 1 →
    Centered (MatrixKL.law p x) c.P₁ → Centered (MatrixKL.law q y) c.P₂ →
    Row c g₁ g₂ K (MatrixKL.law p x) (MatrixKL.law q y)

theorem Rows.finite (h : Rows c g₁ g₂ K) : FiniteRows c g₁ g₂ K := by
  intro n hn m k _ _ p q x y hp hp1 hq hq1
  exact h n hn _ _ (MatrixKL.law_prob hp hp1 x) (MatrixKL.law_prob hq hq1 y)

/-- Both occurrences of each input use its own fixed derivative, including
at atoms at zero. The regularity conditions follow from the finite priors. -/
theorem comparisons (hP : 0 < c.P₁) (hQ : 0 < c.P₂) (rows : FiniteRows c g₁ g₂ K)
    {e : Block} (hn : 0 < n) (he : FinitePadding.Full c g₁ g₂ n e) :
    Comparisons c n e K := by
  obtain ⟨m, k, hm, hk, p, q, x, y, hp, hp1, hq, hq1, hx, hy, rfl⟩ := he
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨mx, cx, zx⟩ := slope_properties hn hp hp1 hx hP
  obtain ⟨my, cy, zy⟩ := slope_properties hn hq hq1 hy hQ
  refine ⟨column c (MatrixKL.law p x) (MatrixKL.law q y), ?_, ?_, ?_,
    rows n hn m k hm hk p q x y hp hp1 hq hq1 hx hy⟩
  · intro r
    unfold column
    split
    · exact mx
    · exact my
  · intro r
    unfold column
    split
    · exact cx
    · exact cy
  · intro r
    unfold column
    split
    · exact zx
    · exact zy

variable [∀ i, Fintype (L i)]

/-- The two upper-tail tests suffice for every positive-length block
with independent, centered, finite input laws at full power. -/
theorem full_bound (hP : 0 < c.P₁) (hQ : 0 < c.P₂)
    (h : Feasible K w) (rows : FiniteRows c g₁ g₂ K) :
    ∀ n e, 0 < n → FinitePadding.Full c g₁ g₂ n e → e.sumI ≤ n * c.rate :=
  fun _ _ hn he => block_bound h (comparisons hP hQ rows hn he)

/-- Operational form with just finite-prior row tests. The lower bound
is the constant allocation in CodeAchieve.sharing. -/
theorem capacity_eq_finite (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    (hP : 0 < c.P₁) (hQ : 0 < c.P₂)
    (h : Feasible K w) (rows : FiniteRows c g₁ g₂ K) :
    sSup (Operational.ratesFor c g₁ g₂) = c.rate :=
  le_antisymm (FinitePadding.capacity_le hg₁ hg₂ (full_bound hP hQ h rows))
    (Operational.achieves_tin hg₁ hg₂ hP hQ)

/-- Theorem 4, first assertion. Each row holds for every independent
centered full-power input pair. The same weights apply to both columns.
Neither the derivative properties nor any coding premise is assumed. -/
theorem capacity_eq (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    (hP : 0 < c.P₁) (hQ : 0 < c.P₂)
    (h : Feasible K w) (rows : Rows c g₁ g₂ K) :
    sSup (Operational.ratesFor c g₁ g₂) = c.rate :=
  capacity_eq_finite hg₁ hg₂ hP hQ h rows.finite

/-- Theorem 4, second assertion, applied to the physical channel. The
finite tests include the right limit at zero and both traces at positive
interior knots, so interior atoms are counted with the correct convention. -/
theorem capacity_eq_lp_finite (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    (hP : 0 < c.P₁) (hQ : 0 < c.P₂) (P : KernelLP.Family b L) (hb : b ∈ Ico (0:ℝ) 1)
    (hw : ∀ i l, 0 ≤ w i l) (h1 : ∀ i, ∑ l, w i l = 1) (checks : KernelLP.Checks P w hb.2)
    (rows : FiniteRows c g₁ g₂ (KernelLP.kernels P)) :
    sSup (Operational.ratesFor c g₁ g₂) = c.rate :=
  capacity_eq_finite hg₁ hg₂ hP hQ ((KernelLP.feasible_iff P w hb).mpr ⟨hw, h1, checks⟩) rows

theorem capacity_eq_lp (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    (hP : 0 < c.P₁) (hQ : 0 < c.P₂) (P : KernelLP.Family b L) (hb : b ∈ Ico (0:ℝ) 1)
    (hw : ∀ i l, 0 ≤ w i l) (h1 : ∀ i, ∑ l, w i l = 1) (checks : KernelLP.Checks P w hb.2)
    (rows : Rows c g₁ g₂ (KernelLP.kernels P)) :
    sSup (Operational.ratesFor c g₁ g₂) = c.rate :=
  capacity_eq_lp_finite hg₁ hg₂ hP hQ P hb hw h1 checks rows.finite

end

end TIN.KernelCapacity
