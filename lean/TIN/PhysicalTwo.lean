import TIN.ScoreReceiver
import TIN.FinitePadding
import TIN.TwoComparison
import TIN.Capacity
import TIN.TwoOutput
import TIN.Cost

/-!
# The physical two-noise-level converse

The input profiles are deficits of the signed cross signals observed with
Gaussian noise. The output profile is the finite, noiseless sum observed
with a strictly positive Gaussian noise. This gives convexity on the whole
closed unit interval without evaluating a discrete endpoint entropy.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TIN.PhysicalTwo
noncomputable section
open KernelDPI EntropyKL Deficits TwoComparison
open PhysicalCode (Space)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {P m s g b q θ : ℝ}

/-- Observation of a signed cross signal in Gaussian noise of variance s. -/
def cross (μ : Measure E) (g s : ℝ) : Measure E :=
  μ.map (fun x => g • x) ∗ white E s

instance cross_prob (μ : Measure E) [IsProbabilityMeasure μ] (g s : ℝ) :
    IsProbabilityMeasure (cross μ g s) := by unfold cross; infer_instance

omit [BorelSpace E] in
theorem cross_one (μ : Measure E) (g : ℝ) : cross μ g 1 = noisy g μ := by
  rw [cross, noisy, white_one]

theorem cross_centered (hμ : Centered μ P) (hg : g ^ 2 = q) (hs : 0 ≤ s) :
    Centered (cross μ g s) (q * P + s) := by
  rw [← hg]
  exact (hμ.scale g).conv (Padding.centered_white hs)

theorem cross_le_volume (μ : Measure E) [IsProbabilityMeasure μ] (g : ℝ) (hs : 1 ≤ s) :
    cross μ g s ≤ volume := by
  have he : white E s = white E (s - 1) ∗ stdGaussian E := by
    rw [← white_one, Padding.white_conv (sub_nonneg.mpr hs) zero_le_one, sub_add_cancel]
  rw [cross, he]
  exact conv_le_volume _ (conv_le_volume _ stdGaussian_le_volume)

/-- Parameterize each transmitter profile by signal fraction. -/
def input (μ : Measure E) (g m ρ : ℝ) : ℝ :=
  divWhite (cross μ g (m / ρ - m)) (m / ρ)

omit [BorelSpace E] in
theorem input_eq (μ : Measure E) (g : ℝ) (hm : 0 < m) (_ht : 0 < θ) :
    input μ g m (m / (m + θ)) = divWhite (cross μ g θ) (m + θ) := by
  rw [input, div_div_eq_mul_div, mul_div_cancel_left₀ _ hm.ne', add_sub_cancel_left]

theorem normalized_input (μ : Measure E) [IsProbabilityMeasure μ] (g : ℝ)
    (hm : 0 < m) (ht : 0 < θ) :
    input μ g m (m / (m + θ)) = divWhite (noisy (g / Real.sqrt θ) μ) (1 + m / θ) := by
  have hs := Real.sqrt_pos.mpr ht
  have he : (Real.sqrt θ)⁻¹ ^ 2 * (m + θ) = 1 + m / θ := by
    rw [inv_pow, Real.sq_sqrt ht.le]
    field_simp
    ring
  have hlin : (cross μ g θ).map (fun y => (Real.sqrt θ)⁻¹ • y) =
      (μ.map (fun y => g • y)).map (fun y => (Real.sqrt θ)⁻¹ • y) ∗
      (white E θ).map (fun y => (Real.sqrt θ)⁻¹ • y) :=
    Measure.map_conv_continuousLinearMap ((Real.sqrt θ)⁻¹ • ContinuousLinearMap.id ℝ E)
  rw [input_eq μ g hm ht, divWhite, divWhite, ← he,
    ← FiniteReceiver.kl_scale _ (inv_ne_zero hs.ne') (add_pos hm ht).le, hlin,
    normalize_white ht, Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, smul_smul, div_eq_mul_inv g, mul_comm _ g, noisy]

variable [StandardBorelSpace E]

/-- The two comparisons use the same smoothed output, with a different
normalization at each target noise level. -/
theorem comparison (hμ : Centered μ P) (hν : Centered ν P)
    (hg : g ^ 2 = q) (hb : b ^ 2 = q) (hP : 0 < P) (hq : 0 < q)
    (hs : 1 ≤ s) (ht : 0 < θ)
    (hp : ∀ u v : ℝ, 0 < u → 0 < v → v < 1 → EnvelopeReceiver.FiniteEnvelopes E u v) :
    let m := q * P
    Chord.Comparison (m / θ) (q * (m + s) / θ)
      (divWhite (μ ∗ cross ν b s) (P + (m + s)))
      (input μ g m (m / (m + θ))) (input ν b m (m / (m + s))) := by
  intro m
  have hm : 0 < m := mul_pos hq hP
  have hs' : 0 < s := zero_lt_one.trans_le hs
  have h := EnvelopeReceiver.row (g := g / Real.sqrt θ) hμ
    (cross_centered hν hb hs'.le) hP.le (add_pos hm hs') (cross_le_volume ν b hs) (hp _ _)
  rw [div_pow, Real.sq_sqrt ht.le, hg, div_mul_eq_mul_div, div_mul_eq_mul_div] at h
  rw [normalized_input μ g hm ht, input_eq ν b hm hs']
  exact h

section Outputs

/-- Convexity survives restricting the signal fraction to a subinterval
strictly below one. The right endpoint has positive noise. -/
private theorem shrink {D : ℝ → ℝ} (hd : ConvexOn ℝ (Set.Ico 0 1) D)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ConvexOn ℝ (Set.Icc 0 1) (fun u => D (u * r)) := by
  have hh {u : ℝ} (h : u ∈ Set.Icc (0 : ℝ) 1) : u * r ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨mul_nonneg h.1 hr.le, ((mul_le_mul_of_nonneg_right h.2 hr.le).trans_eq (one_mul r)).trans_lt hr'⟩
  refine ⟨convex_Icc _ _, ?_⟩
  intro u hu v hv a b ha hb hab
  simpa only [smul_eq_mul, add_mul, mul_assoc] using hd.2 (hh hu) (hh hv) ha hb hab

variable {n d l : ℕ} {p : Fin d → ℝ} {r : Fin l → ℝ} {x : Fin d → Space n} {y : Fin l → Space n}

/-- The noiseless part of a receiver output is itself a finite law,
with independent product weights even when two sums coincide. -/
theorem sum_law (hp : ∀ i, 0 < p i) (x : Fin d → Space n)
    (r : Fin l → ℝ) (y : Fin l → Space n) (b : ℝ) :
    MatrixKL.law p x ∗ (MatrixKL.law r y).map (fun z => b • z) =
    MatrixKL.law (fun i : Fin d × Fin l => p i.1 * r i.2)
      (fun i => x i.1 + b • y i.2) := by
  rw [MatrixKL.map_law r y (by fun_prop), Measure.conv, FinitePadding.product_law hp,
    MatrixKL.map_law _ _ (by fun_prop)]

theorem output_profile (hn : 0 < n) (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1)
    (hr : ∀ i, 0 < r i) (hr1 : ∑ i, r i = 1)
    (hx : Centered (MatrixKL.law p x) P) (hy : Centered (MatrixKL.law r y) P)
    (hb : b ^ 2 = q) (hP : 0 < P) (hq : 0 < q) :
    let m := q * P
    ∃ U : ℝ → ℝ, ConvexOn ℝ (Set.Icc 0 1) U ∧ U 0 = 0 ∧
      ∀ s : ℝ, 0 < s → U (R m q 1 / R m q s) =
        divWhite (MatrixKL.law p x ∗ cross (MatrixKL.law r y) b s) (P + (m + s)) := by
  intro m
  have : Nonempty (Fin d) := by by_contra! he; simp at hp1
  have : Nonempty (Fin l) := by by_contra! he; simp at hr1
  have := MatrixKL.law_prob hp hp1 x
  have := MatrixKL.law_prob hr hr1 y
  let w := fun i : Fin d × Fin l => p i.1 * r i.2
  let z := fun i : Fin d × Fin l => x i.1 + b • y i.2
  have hw (i : Fin d × Fin l) : 0 < w i := mul_pos (hp _) (hr _)
  have hw1 : ∑ i, w i = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [w, ← Finset.mul_sum, hr1, mul_one, hp1]
  have hm : 0 < m := mul_pos hq hP
  have hA := add_pos hP hm
  have hz : Centered (MatrixKL.law w z) (P + m) := by
    rw [← sum_law hp x r y b]
    have hy' := hy.scale b
    rw [hb] at hy'
    exact hx.conv hy'
  have hn' : 0 < (Module.finrank ℝ (Space n) : ℝ) := by
    simpa only [Space, finrank_euclideanSpace_fin] using (Nat.cast_pos (α := ℝ)).mpr hn
  have hc := TwoOutput.profile_convex hw hw1 hn' z (P + m)
  refine ⟨_, shrink hc (div_pos hA (add_pos hA zero_lt_one))
    ((div_lt_one (add_pos hA zero_lt_one)).mpr (lt_add_one _)), ?_, ?_⟩
  · simpa only [zero_mul] using TwoOutput.profile_zero hw1 z (P + m)
  intro s hs
  have he : R m q 1 / R m q s * ((P + m) / (P + m + 1)) = (P + m) / (P + m + s) := by
    have hv (v : ℝ) : R m q v = q * (P + m + v) := by unfold R m; ring
    rw [hv, hv, mul_div_mul_left _ _ hq.ne']
    field_simp
  rw [he, TwoOutput.profile_eq hw hw1 hz hA hs, ← sum_law hp x r y b, Measure.conv_assoc,
    add_assoc]
  rfl

end Outputs

variable {n d l : ℕ} {p : Fin d → ℝ} {r : Fin l → ℝ} {x : Fin d → Space n} {y : Fin l → Space n}

/-- A receiver with arbitrary cross-gain signs and a choice of second
noise variance. No scalar margin assumption enters the profile construction. -/
theorem receiver (hn : 0 < n) (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1)
    (hr : ∀ i, 0 < r i) (hr1 : ∑ i, r i = 1)
    (hx : Centered (MatrixKL.law p x) P) (hy : Centered (MatrixKL.law r y) P)
    (hg : g ^ 2 = q) (hb : b ^ 2 = q) (hP : 0 < P) (hq : 0 < q)
    (hs : 1 ≤ s) :
    let m := q * P
    ∃ U, Receiver m q s
      (divWhite (MatrixKL.law p x ∗ noisy b (MatrixKL.law r y)) (P + (1 + m)))
      (divWhite (noisy g (MatrixKL.law p x)) (1 + m))
      U (input (MatrixKL.law p x) g m) (input (MatrixKL.law r y) b m) := by
  intro m
  have := MatrixKL.law_prob hp hp1 x
  have := MatrixKL.law_prob hr hr1 y
  have hm : 0 < m := mul_pos hq hP
  obtain ⟨U, hc, hz, hu⟩ := output_profile hn hp hp1 hr hr1 hx hy hb hP hq
  refine ⟨U, hc, hz, ?_, ?_, ?_⟩
  · have h := hu 1 zero_lt_one
    rw [div_self (R_pos hm hq zero_lt_one).ne', cross_one, add_comm m 1] at h
    exact h
  · rw [input_eq _ g hm zero_lt_one, cross_one, add_comm m 1]
  · intro θ hθ hu' hv hv' k a hk ha ht
    have ht' : 0 < θ := hθ.elim (fun h => h.symm ▸ zero_lt_one)
      (fun h => h.symm ▸ zero_lt_one.trans_le hs)
    rw [hu s (zero_lt_one.trans_le hs)]
    exact comparison hx hy hg hb hP hq hs ht' (ScoreReceiver.envelopes n hn) hu' hv hv' a k ha hk ht

variable {c : Channel} {g₁ g₂ L₂ : ℝ} {e : Block}

/-- The same two transmitter profiles occur at both receivers, with
their roles interchanged. -/
theorem block_facts (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    (hP : 0 < c.P₁) (hq : 0 < c.q₁)
    (hP' : c.P₂ = c.P₁) (hq' : c.q₂ = c.q₁)
    (hs : 1 ≤ s)
    (hn : 0 < n) (hf : FinitePadding.Full c g₁ g₂ n e) :
    BlockFacts c s n e := by
  obtain ⟨d, l, _, _, p, r, x, y, hp, hp1, hr, hr1, hx, hy, rfl⟩ := hf
  have := MatrixKL.law_prob hp hp1 x
  have := MatrixKL.law_prob hr hr1 y
  have : IsProbabilityMeasure (noisy g₁ (MatrixKL.law p x)) := by unfold noisy; infer_instance
  have : IsProbabilityMeasure (noisy g₂ (MatrixKL.law r y)) := by unfold noisy; infer_instance
  obtain ⟨hY₁, hY₂, hV₁, hV₂⟩ := channel_matched hg₁ hg₂ hx hy
  have hd := block_deficits (c := c) hY₁ hY₂ hV₁ hV₂
  rw [finrank_euclideanSpace_fin] at hd
  rw [hP'] at hy
  rw [hq'] at hg₂
  obtain ⟨U₁, h₁⟩ := receiver hn hp hp1 hr hr1 hx hy hg₁ hg₂ hP hq hs
  obtain ⟨U₂, h₂⟩ := receiver hn hr hr1 hp hp1 hy hx hg₂ hg₁ hP hq hs
  unfold BlockFacts channelBlock
  rw [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2, Channel.S₁, Channel.S₂, Channel.B₁, Channel.B₂, hP', hq']
  exact ⟨U₁, U₂, _, _, h₁, h₂⟩

/-- Proposition 2 at every positive blocklength and every full-power
finite pair, under the channel-independent finite-input envelope theorem. -/
theorem block_bound (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    (hP : 0 < c.P₁) (hq : 0 < c.q₁)
    (hP' : c.P₂ = c.P₁) (hq' : c.q₂ = c.q₁)
    (hs : 1 ≤ s) (ht : c.q₁ * (c.q₁ * c.P₁ + s) < 1)
    (ha : TwoLevels.admissible (c.q₁ * c.P₁) c.q₁ s L₂)
    (hn : 0 < n) (hf : FinitePadding.Full c g₁ g₂ n e) :
    e.sumI ≤ n * c.rate :=
  TwoComparison.block_bound hP hq hP' hq' hs ht ha
    (block_facts hg₁ hg₂ hP hq hP' hq' hs hn hf)

open Operational

/-- Operational Proposition 2 for both independent choices of gain sign.
The comparison uses the actual optimizer and both coding directions. -/
theorem capacity_eq (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    (hP : 0 < c.P₁) (hq : 0 < c.q₁)
    (hP' : c.P₂ = c.P₁) (hq' : c.q₂ = c.q₁)
    (hs : 1 ≤ s) (ht : c.q₁ * (c.q₁ * c.P₁ + s) < 1)
    (ha : TwoLevels.admissible (c.q₁ * c.P₁) c.q₁ s L₂) :
    sSup (ratesFor c g₁ g₂) = c.rate :=
  le_antisymm (FinitePadding.capacity_le hg₁ hg₂ fun _ _ hn hf =>
    block_bound hg₁ hg₂ hP hq hP' hq' hs ht ha hn hf)
    (achieves_tin hg₁ hg₂ hP (hP'.symm ▸ hP))

/-- Symmetric channel form, retaining the admissible witness. -/
theorem proposition_two (a b : Bool) (hg : 0 < g) (hP : 0 < P)
    (hs : 1 ≤ s) (ht : g ^ 2 * (g ^ 2 * P + s) < 1)
    (ha : TwoLevels.admissible (g ^ 2 * P) (g ^ 2) s L₂) :
    Symmetric.capacity (sumCapacity a b) g P =
      Real.log (1 + P / (1 + g ^ 2 * P)) := by
  let d := Symmetric.channel g P hP
  have h := capacity_eq (c := d) (gain_sq a d.hq₁) (gain_sq b d.hq₂) hP
    (sq_pos_of_pos hg) rfl rfl hs ht ha
  change sumCapacity a b d.q₁ d.q₂ d.P₁ d.P₂ = _
  unfold sumCapacity Encoding.capacity
  rw [physical a b d]
  exact h.trans (Symmetric.rate_eq g hP)

/-- A single inverse at the lower endpoint suffices. -/
theorem lower_endpoint (a b : Bool) (hg : 0 < g) (hP : 0 < P)
    (hs : 1 ≤ s) (ht : g ^ 2 * (g ^ 2 * P + s) < 1)
    (h : let m := g ^ 2 * P
         let L := TwoLevels.Lmin m (g ^ 2) s s
         L < 1 ∧ 0 ≤ TwoLevels.margin m (g ^ 2) s 1
           (TwoLevels.first (TwoLevels.ratio m (g ^ 2)) L)) :
    Symmetric.capacity (sumCapacity a b) g P =
      Real.log (1 + P / (1 + g ^ 2 * P)) := by
  have hq := sq_pos_of_pos hg
  obtain ⟨L, ha⟩ := (TwoLevels.lower_endpoint_iff (mul_pos hq hP) hq hs ht).mpr h
  exact proposition_two a b hg hP hs ht ha

/-- At the first noise level alone the threshold is the logarithmic test. -/
theorem log_subset (hg : 0 < g) : Asymptotic.logPowers g ⊆ Cost.powers g := by
  rintro P ⟨hP, h⟩
  obtain ⟨ht, L, ha⟩ := (TwoLevels.one_level_log hP (sq_pos_of_pos hg)).mpr
    ((Logarithmic.F_iff_logarithmic hP g).mp h)
  rw [add_comm 1] at ht
  exact ⟨1, L, hP, le_rfl, ht, ha⟩

theorem two_subset (a b : Bool) (hg : 0 < g) :
    Cost.powers g ⊆ Symmetric.optimalPowers (sumCapacity a b) g := by
  rintro P ⟨s, L, hP, hs, ht, ha⟩
  exact ⟨hP, proposition_two a b hg hP hs ht ha⟩

/-- All four power suprema in the paper refer to the same physical
signed channel. This order does not require attainment of the middle two. -/
theorem thresholds (a b : Bool) (hg : 0 < g) :
    Asymptotic.P_W g ≤ Cost.P_two g ∧
    Cost.P_two g ≤ Symmetric.P_star (sumCapacity a b) g ∧
    Symmetric.P_star (sumCapacity a b) g ≤ Threshold.P_G g := by
  have hlo := log_subset hg
  have htwo := two_subset a b hg
  have hhi := gaussian_necessary a b g
  have hb := Threshold.gaussianPowers_bddAbove hg
  by_cases hn : (Asymptotic.logPowers g).Nonempty
  case neg =>
    have hG : ¬(Threshold.gaussianPowers g).Nonempty :=
      fun h => hn ((Threshold.logPowers_nonempty_iff hg).mpr
        ((Threshold.gaussianPowers_nonempty_iff hg).mp h))
    have hO : ¬(Symmetric.optimalPowers (sumCapacity a b) g).Nonempty :=
      fun h => hG (h.mono hhi)
    have hT : ¬(Cost.powers g).Nonempty := fun h => hO (h.mono htwo)
    rw [Asymptotic.P_W, Cost.P_two, Symmetric.P_star, Threshold.P_G,
      Set.not_nonempty_iff_eq_empty.mp hn, Set.not_nonempty_iff_eq_empty.mp hO,
      Set.not_nonempty_iff_eq_empty.mp hT, Set.not_nonempty_iff_eq_empty.mp hG]
    exact ⟨le_rfl, le_rfl, le_rfl⟩
  exact ⟨csSup_le_csSup ((hb.mono hhi).mono htwo) hn hlo,
    csSup_le_csSup (hb.mono hhi) (hn.mono hlo) htwo,
    csSup_le_csSup hb ((hn.mono hlo).mono htwo) hhi⟩

end
end TIN.PhysicalTwo
