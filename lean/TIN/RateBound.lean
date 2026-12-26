import TIN.PhysicalCode
import TIN.DecoderDPI
import TIN.Padding

/-!
# A finite upper bound on every physical code rate

The two input distributions may have nonzero means. An elementary squared
norm estimate controls the received energy. Divergence to a standard Gaussian
bounds the output entropy from above. Every disturbance has density at most
one, so its entropy is nonnegative. This deliberately coarse bound requires
neither weighted entropy comparisons nor a specific TIN optimality condition.
-/

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology
open scoped ENNReal

namespace TIN.RateBound
noncomputable section

open EntropyKL KernelDPI Deficits Encoding

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Second moment bounded by nP, with no restriction on the mean. -/
structure Power (μ : Measure E) (P : ℝ) : Prop where
  finite : Integrable (fun x ↦ ‖x‖ ^ 2) μ
  bound : ∫ x, ‖x‖ ^ 2 ∂μ ≤ (Module.finrank ℝ E : ℝ) * P

variable {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {P Q : ℝ}

omit [IsProbabilityMeasure μ] in
theorem Power.scale (hμ : Power μ P) (g : ℝ) :
    Power (μ.map (fun x ↦ g • x)) (g ^ 2 * P) := by
  constructor
  · rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    simpa only [Function.comp_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      using hμ.finite.const_mul (g ^ 2)
  · rw [integral_map (by fun_prop) (by fun_prop)]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [integral_const_mul, mul_left_comm (Module.finrank ℝ E : ℝ)]
    exact mul_le_mul_of_nonneg_left hμ.bound (sq_nonneg _)

/-- The pointwise estimate does not require either law to be centered. -/
theorem Power.conv (hμ : Power μ P) (hν : Power ν Q) :
    Power (μ ∗ ν) (2 * (P + Q)) := by
  have major : Integrable (fun z : E × E => 2 * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) (μ.prod ν) :=
    ((hμ.finite.comp_fst ν).add (hν.finite.comp_snd μ)).const_mul _
  have bound (z : E × E) : ‖z.1 + z.2‖ ^ 2 ≤ 2 * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
    nlinarith only [sq_nonneg (‖z.1‖ - ‖z.2‖)]
  have hi : Integrable (fun z : E × E => ‖z.1 + z.2‖ ^ 2) (μ.prod ν) := by
    refine major.mono' (by fun_prop) (ae_of_all _ fun z => ?_)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖z.1 + z.2‖)] using bound z
  rw [Measure.conv]
  constructor
  · rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    exact hi
  · rw [integral_map (by fun_prop) (by fun_prop)]
    refine (integral_mono hi major bound).trans ?_
    rw [integral_const_mul, integral_add (hμ.finite.comp_fst ν) (hν.finite.comp_snd μ),
      integral_fun_fst (fun x : E => ‖x‖ ^ 2), integral_fun_snd (fun x : E => ‖x‖ ^ 2)]
    simp only [probReal_univ, one_smul]
    linarith only [hμ.bound, hν.bound]

theorem Power.noisy (hμ : Power μ P) (g : ℝ) :
    Power (KernelDPI.noisy g μ) (2 * (1 + g ^ 2 * P)) := by
  have hz : Power (stdGaussian E) 1 :=
    ⟨stdGaussian_power.1, by simpa using (stdGaussian_power (E := E)).2.le⟩
  rw [add_comm]
  exact (hμ.scale g).conv hz

/-- The power constraint may be loose. KL finiteness is proved for the
unit reference, so the real-valued energy estimate discards no infinities. -/
theorem entropy_bounds (hμ : Power μ P) (hle : μ ≤ volume) :
    0 ≤ entropy μ ∧ entropy μ ≤
      (Module.finrank ℝ E : ℝ) / 2 * (Real.log (2 * Real.pi) + P) := by
  have hf := finite_of_le_volume hle one_pos hμ.finite
  have he := integrable_exp_quadratic (E := E) (by norm_num : (0 : ℝ) < 1 / (2 * 1))
  rw [white_eq_tilted one_pos] at hf
  obtain ⟨hac, _⟩ := klDiv_ne_top_iff.mp hf
  have ha : μ ≪ volume := Measure.absolutelyContinuous_of_le hle
  have hq : Integrable (quadratic (1 / (2 * 1))) μ := hμ.finite.const_mul _
  have hll := DecoderDPI.integrable_log_density hle hμ.finite
  constructor
  · unfold entropy
    apply neg_nonneg.mpr
    apply integral_nonpos_of_ae
    filter_upwards [Measure.rnDeriv_le_one_of_le hle] with x hx
    apply mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg
    exact Real.log_nonpos ENNReal.toReal_nonneg
      ((ENNReal.toReal_mono ENNReal.one_ne_top hx).trans_eq ENNReal.toReal_one)
  · have : IsProbabilityMeasure ((volume : Measure E).tilted (quadratic (1 / (2 * 1)))) :=
      isProbabilityMeasure_tilted he
    have hn := ENNReal.toReal_nonneg (a := klDiv μ
      ((volume : Measure E).tilted (quadratic (1 / (2 * 1)))))
    rw [toReal_klDiv_of_measure_eq hac (by simp only [measure_univ]),
      integral_llr_tilted_right ha hq he hll, normalizer one_pos, ← integral_rnDeriv_mul_log ha,
      Real.log_rpow (by positivity), mul_one] at hn
    unfold quadratic at hn
    rw [integral_const_mul, mul_one (2 * Real.pi)] at hn
    unfold entropy density
    linarith only [hμ.bound, hn]
variable {c : Channel} {g₁ g₂ : ℝ}

/-- The bound is finite at every nonnegative pair of powers and gains. -/
def coarseBound (c : Channel) :=
  Real.log (2 * Real.pi) + (c.P₁ + 2 * c.B₁) + (c.P₂ + 2 * c.B₂)

/-- Bound for arbitrary independent input laws satisfying both power constraints.
Only domination by volume of the smoothed laws, and their second moments, enter. -/
theorem channel_bound (hμ : Power μ c.P₁) (hν : Power ν c.P₂)
    (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂) :
    (channelBlock μ ν g₁ g₂).sumI ≤ Module.finrank ℝ E * coarseBound c := by
  have : IsProbabilityMeasure (noisy g₂ ν) := by unfold noisy; infer_instance
  have : IsProbabilityMeasure (noisy g₁ μ) := by unfold noisy; infer_instance
  have hv₁ : Power (noisy g₂ ν) (2 * c.B₁) := by
    rw [Channel.B₁, ← hg₂]
    exact hν.noisy g₂
  have hv₂ : Power (noisy g₁ μ) (2 * c.B₂) := by
    rw [Channel.B₂, ← hg₁]
    exact hμ.noisy g₁
  have hl₁ : noisy g₂ ν ≤ volume := conv_le_volume _ stdGaussian_le_volume
  have hl₂ : noisy g₁ μ ≤ volume := conv_le_volume _ stdGaussian_le_volume
  have hy₁ := (entropy_bounds (hμ.conv hv₁) (conv_le_volume μ hl₁)).2
  have hy₂ := (entropy_bounds (hν.conv hv₂) (conv_le_volume ν hl₂)).2
  have he₁ := (entropy_bounds hv₁ hl₁).1
  have he₂ := (entropy_bounds hv₂ hl₂).1
  simp only [channelBlock, block, Block.sumI, I, coarseBound]
  linarith only [hy₁, hy₂, he₁, he₂]

/-- A uniform information estimate propagates to an upper bound on the set
of achievable rates. The estimate U need not be the Gaussian TIN rate. -/
theorem bounded_of_information (c : Channel) (d : Experiment) {U : ℝ}
    (process : ∀ w, d.realizes w → w.Budget c.P₁ c.P₂ → w.DPI)
    (upper : ∀ w, d.realizes w → w.Budget c.P₁ c.P₂ → w.block.sumI ≤ w.n * U) :
    U ∈ upperBounds (rates d c.P₁ c.P₂) := by
  intro R hR
  let δ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hδ : ∀ k, 0 < δ k := fun k => one_div_pos.mpr
    (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos)
  have lim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose w valid budget len err lower using fun k => hR.2 k (δ k) (hδ k)
  have l : Tendsto (fun k => ((w k).n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono len tendsto_id)
  have z : Tendsto (fun k => (w k).code.error) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
      (fun k => (w k).code.error_mem.1) err
  have lhs := ((tendsto_const_nhds (x := (1 : ℝ))).sub z).mul
    ((tendsto_const_nhds (x := R)).sub lim)
  have rhs := (tendsto_const_nhds (x := U)).add (l.const_div_atTop (2 * Real.log 2))
  suffices (1 - (0 : ℝ)) * (R - 0) ≤ U + 0 by simpa using this
  apply le_of_tendsto_of_tendsto lhs rhs
  apply Eventually.of_forall
  intro k
  refine (mul_le_mul_of_nonneg_left (lower k) (sub_nonneg.mpr (w k).code.error_mem.2)).trans ?_
  have hf := (w k).fano (process _ (valid k) (budget k))
  have hu := upper _ (valid k) (budget k)
  have hn : 0 < ((w k).n : ℝ) := Nat.cast_pos.mpr (w k).hn
  simp only [Code.rate, Trial.code, Code.fano] at hf ⊢
  rw [← mul_div_assoc, div_le_iff₀ hn, add_mul, div_mul_cancel₀ _ hn.ne']
  unfold Block.sumI at hu
  linarith only [hf.1, hf.2, hu]

open PhysicalCode

/-- The finite sum power constraint implies the distributional second-moment
bound for a uniform message, including codewords with multiplicity. -/
theorem power_of_words {M n : ℕ} (hM : 0 < M) (x : Fin M → Fin n → ℝ)
    (hx : (∑ i, ∑ t, x i t ^ 2) ≤ M * (n * P)) :
    Power (law hM (word x)) P := by
  refine ⟨integrable_law hM (word x) _, ?_⟩
  rw [integral_law, smul_eq_mul, inv_mul_le_iff₀ (Nat.cast_pos.mpr hM : (0 : ℝ) < M)]
  simpa only [EuclideanSpace.real_norm_sq_eq, Space, finrank_euclideanSpace_fin,
    word, WithLp.ofLp_toLp] using hx

/-- Every physically realized code meeting its power budgets satisfies the
same information bound. Centering and power padding are unnecessary. -/
theorem trial_bound (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    {w : Trial} (hw : Realizes g₁ g₂ w) (hb : w.Budget c.P₁ c.P₂) :
    w.block.sumI ≤ w.n * coarseBound c := by
  rw [hw.block]
  simpa only [Space, finrank_euclideanSpace_fin] using
    channel_bound (power_of_words w.hm w.x₁ hb.1) (power_of_words w.hk w.x₂ hb.2) hg₁ hg₂

/-- The concrete realization fixes both output laws. The only coding input
needed for boundedness is processing from the physical output to the estimate. -/
theorem bounded (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    (process : ∀ w, Realizes g₁ g₂ w → w.Budget c.P₁ c.P₂ → w.DPI) :
    BddAbove (rates (experiment c g₁ g₂) c.P₁ c.P₂) :=
  ⟨coarseBound c, bounded_of_information c (experiment c g₁ g₂) process
    (fun _ hw hb => trial_bound hg₁ hg₂ hw hb)⟩

/-- Build the operational interface without a separate boundedness assumption. -/
theorem laws (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    (admitBlock : ∀ w, Realizes g₁ g₂ w → w.Budget c.P₁ c.P₂ → Admissible c g₁ g₂ w.n w.block)
    (process : ∀ w, Realizes g₁ g₂ w → w.Budget c.P₁ c.P₂ → w.DPI)
    (pad : Deficits.Padding c (Admissible c g₁ g₂) (Full c g₁ g₂))
    (facts : ∀ n e, 0 < n → Full c g₁ g₂ n e → Chord.BlockFacts c n e)
    (share : Model.Sharing c (rates (experiment c g₁ g₂) c.P₁ c.P₂)) :
    Laws c (experiment c g₁ g₂) :=
  ⟨admitBlock, process, pad, facts, bounded hg₁ hg₂ process, share⟩

/-- A uniform bound for genuine Gaussian codes, using the actual receiver
data processing theorem. No comparisons, power padding or achievability
hypothesis is required. -/
theorem physical_upper (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂) :
    coarseBound c ∈ upperBounds (rates (experiment c g₁ g₂) c.P₁ c.P₂) :=
  bounded_of_information c (experiment c g₁ g₂) (fun _ hw _ => DecoderDPI.processing hw)
    (fun _ hw hb => trial_bound hg₁ hg₂ hw hb)

theorem physical_bounded (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂) :
    BddAbove (rates (experiment c g₁ g₂) c.P₁ c.P₂) :=
  ⟨coarseBound c, physical_upper hg₁ hg₂⟩

/-- After centering and processing have been supplied by the physical channel,
only the padding construction, full-block facts and power sharing remain. -/
theorem physical_laws (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    (pad : Deficits.Padding c (Admissible c g₁ g₂) (Full c g₁ g₂))
    (facts : ∀ n e, 0 < n → Full c g₁ g₂ n e → Chord.BlockFacts c n e)
    (share : Model.Sharing c (rates (experiment c g₁ g₂) c.P₁ c.P₂)) :
    Laws c (experiment c g₁ g₂) :=
  laws hg₁ hg₂ (fun _ hw hb => admissibility hw hb) (fun _ hw _ => DecoderDPI.processing hw)
    pad facts share

/-- Once a full-power information bound is available, every achievable
sum rate is bounded by the TIN formula. This direction uses no assumption
of achievability, either at constant power or under power sharing. -/
theorem full_upper (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    (upper : ∀ n e, 0 < n → Full c g₁ g₂ n e → e.sumI ≤ n * c.rate) :
    c.rate ∈ upperBounds (rates (experiment c g₁ g₂) c.P₁ c.P₂) := by
  have hu := full_power_reduction c (TIN.Padding.padding hg₁ hg₂) upper
  apply bounded_of_information c _ (fun _ hw _ => DecoderDPI.processing hw)
  intro w hw hb
  exact hu w.n w.block w.hn (admissibility hw hb)

/-- A direct weak Z-channel converse for the operational sum rates.
This includes a zero power at either transmitter and the unit intercepts. -/
theorem axis_upper (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    (hz : c.q₁ = 0 ∨ c.q₂ = 0) (hle : c.q₁ + c.q₂ ≤ 1) :
    c.rate ∈ upperBounds (rates (experiment c g₁ g₂) c.P₁ c.P₂) := by
  apply full_upper hg₁ hg₂
  rintro n _ _ ⟨μ, ν, hμ, hν, rfl⟩
  simpa only [Space, finrank_euclideanSpace_fin] using
    axis_block_bound hg₁ hg₂ hμ hν hz hle

/-- Under the approximation data, the uniform comparisons transfer to
all achievable rates of this physical channel. -/
theorem uniform_upper (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    (paths : Paths c g₁ g₂) (hu : Chord.Uniform c) :
    c.rate ∈ upperBounds (rates (experiment c g₁ g₂) c.P₁ c.P₂) := by
  obtain ⟨_, _, _, _, rows⟩ := hu
  exact full_upper hg₁ hg₂ fun n e hn he =>
    (rows n e (full_facts hg₁ hg₂ paths n e hn he)).2

/-- The full operational interface for actual signed gains. Its two
remaining premises are the receiver approximation data and achievability
of the two-mode Gaussian allocations. -/
theorem of_paths (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    (paths : Paths c g₁ g₂)
    (share : Model.Sharing c (rates (experiment c g₁ g₂) c.P₁ c.P₂)) :
    Laws c (experiment c g₁ g₂) :=
  physical_laws hg₁ hg₂ (TIN.Padding.padding hg₁ hg₂) (full_facts hg₁ hg₂ paths) share

/-! ## Nonemptiness from an explicit zero-rate code -/

private def singleDecoder : Decoder 1 1 where
  prob _ _ _ := 1
  nonneg _ _ _ := zero_le_one
  total _ _ := by simp

private theorem singleDecodes {n : ℕ} (x y : Fin 1 → Space n) (g : ℝ) :
    Decodes singleDecoder x y g := by
  refine ⟨fun _ => 0, measurable_const, fun i k j => ?_⟩
  have he : ({j} : Set (Fin 1)) = Set.univ :=
    Set.eq_univ_of_forall fun a => Subsingleton.elim a j
  rw [he]
  change 1 = ((stdGaussian (Space n)).map (fun _ => (0 : Fin 1))).real Set.univ
  have : IsProbabilityMeasure ((stdGaussian (Space n)).map (fun _ => (0 : Fin 1))) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  exact probReal_univ.symm

/-- Each sender uses the unique all-zero word and each receiver always
declares its only message. This proves nonemptiness for the actual rates
without any positive-rate coding theorem. -/
theorem zero_rate (c : Channel) (g₁ g₂ : ℝ) :
    0 ∈ rates (experiment c g₁ g₂) c.P₁ c.P₂ := by
  refine ⟨le_rfl, fun k ε hε => ?_⟩
  let x : Fin 1 → Fin (k + 1) → ℝ := fun _ _ => 0
  let μ := law Nat.one_pos (word x)
  let w : Trial := ⟨k + 1, 1, 1, Nat.succ_pos _, Nat.one_pos, Nat.one_pos,
    x, x, singleDecoder, singleDecoder, channelBlock μ μ g₁ g₂⟩
  refine ⟨w, ⟨rfl, singleDecodes _ _ _, singleDecodes _ _ _⟩, ?_, Nat.le_succ _, ?_, ?_⟩
  · have h₁ := mul_nonneg (Nat.cast_nonneg (α := ℝ) (k + 1)) c.hp₁
    have h₂ := mul_nonneg (Nat.cast_nonneg (α := ℝ) (k + 1)) c.hp₂
    simpa only [Trial.Budget, w, x, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero, Nat.cast_one, one_mul] using And.intro h₁ h₂
  · simpa [Trial.code, w, Fano.Joint.error] using hε.le
  · simpa [Trial.code, w, Code.rate] using hε.le

/-- Existence of the operational capacity as a real least upper bound follows
from the code construction above and the unconditional entropy estimate. -/
theorem physical_capacity (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂) :
    IsLUB (rates (experiment c g₁ g₂) c.P₁ c.P₂)
      (sSup (rates (experiment c g₁ g₂) c.P₁ c.P₂)) :=
  isLUB_csSup ⟨0, zero_rate _ _ _⟩ (physical_bounded hg₁ hg₂)

theorem axis_capacity_le (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    (hz : c.q₁ = 0 ∨ c.q₂ = 0) (hle : c.q₁ + c.q₂ ≤ 1) :
    sSup (rates (experiment c g₁ g₂) c.P₁ c.P₂) ≤ c.rate :=
  (physical_capacity hg₁ hg₂).2 (axis_upper hg₁ hg₂ hz hle)

end
end TIN.RateBound
