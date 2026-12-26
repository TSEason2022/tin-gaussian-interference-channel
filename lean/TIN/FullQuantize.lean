import TIN.FiniteInput
import TIN.FinitePadding

/-!
# Finite laws with exactly the same power

Take the finite conditional means of the identity variable. They have
mean zero. Radial normalization in L² recovers the original second moment
at every scale, and the sequence still converges in L² on the original
probability space. No positive lower bound on the power is required.
-/

namespace TIN.FullQuantize

open MeasureTheory Filter Topology EntropyKL
open scoped ENNReal

noncomputable section

/-- A convergent sequence can be radially normalized after dropping
finitely many terms. A zero limit is represented by zero throughout. -/
private theorem normalize {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v : ℕ → F} {x : F} (hv : Tendsto v atTop (𝓝 x)) :
    ∃ (N : ℕ) (c : ℕ → ℝ), Tendsto (fun i => c i • v (i + N)) atTop (𝓝 x) ∧
      ∀ i, ‖c i • v (i + N)‖ = ‖x‖ := by
  by_cases hx : x = 0
  · exact ⟨0, fun _ => 0, by simp [hx], by simp [hx]⟩
  have hpos := norm_pos_iff.mpr hx
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hv.norm.eventually (lt_mem_nhds hpos))
  have hh : Tendsto (fun i => v (i + N)) atTop (𝓝 x) := hv.comp (tendsto_add_atTop_nat N)
  refine ⟨N, fun i => ‖x‖ / ‖v (i + N)‖, ?_, fun i => ?_⟩
  · have hc : Tendsto (fun i => ‖x‖ / ‖v (i + N)‖) atTop (𝓝 1) := by
      rw [← div_self hpos.ne']
      exact tendsto_const_nhds.div hh.norm hpos.ne'
    simpa only [one_smul] using hc.smul hh
  · have hp : 0 < ‖v (i + N)‖ := hN _ (Nat.le_add_left N i)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hpos hp), div_mul_cancel₀ _ hp.ne']

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [mE : MeasurableSpace E] [BorelSpace E]
  {μ ν : Measure E} {P Q : ℝ}

/-- A finite approximation coupled to its source, with exact moments
and a positive finite probability vector at each index. -/
structure Family (μ : Measure E) (P : ℝ) where
  A : ℕ → E → E
  meas : ∀ i, Measurable (A i)
  lp : ∀ i, MemLp (A i) 2 μ
  base_lp : MemLp (id : E → E) 2 μ
  finite : ∀ i, (Set.range (A i)).Finite
  centered : ∀ i, Centered (μ.map (A i)) P
  l2 : Tendsto (fun i => eLpNorm (A i - id) 2 μ) atTop (𝓝 0)
  mse : Tendsto (fun i => ∫ x, ‖A i x - x‖ ^ 2 ∂μ) atTop (𝓝 0)
  atoms : ∀ i, ∃ m : ℕ, 0 < m ∧ ∃ (p : Fin m → ℝ) (x : Fin m → E),
    (∀ j, 0 < p j) ∧ (∑ j, p j) = 1 ∧ μ.map (A i) = MatrixKL.law p x

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem sq_norm {f : E → E} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have he : eLpNorm f 2 μ = ENNReal.ofReal (Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ)) := by
    rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) hf]
    simp [Real.sqrt_eq_rpow]
  rw [Lp.norm_toLp, he, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt]
  exact integral_nonneg fun x => sq_nonneg _

variable [IsProbabilityMeasure μ]

private theorem atomic {f : E → E} (hf : Measurable f) (hr : (Set.range f).Finite)
    (hp : MemLp f 2 μ) :
    ∃ m : ℕ, 0 < m ∧ ∃ (p : Fin m → ℝ) (x : Fin m → E),
      (∀ j, 0 < p j) ∧ (∑ j, p j) = 1 ∧ μ.map f = MatrixKL.law p x := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hs : Measurable[mE.comap f] f := Measurable.of_comap_le le_rfl
  have he : μ[f | mE.comap f] =ᵐ[μ] f :=
    EventuallyEq.of_eq (condExp_of_stronglyMeasurable hf.comap_le hs.stronglyMeasurable
      (hp.integrable (by norm_num)))
  obtain ⟨m, hm, p, x, _, hpos, hsum, _, _, hmap, _⟩ := FiniteInput.represent hf hr hf hp he
  exact ⟨m, hm, p, x, hpos, hsum, hmap⟩

/-- Any centered law with finite second moment admits a coupled sequence
of finite laws with exactly the same mean and power, including zero power. -/
theorem exists_family (h : Centered μ P) : Nonempty (Family μ P) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hm : Measurable (id : E → E) := measurable_id
  have hx : MemLp (id : E → E) 2 μ :=
    (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr h.second
  let B := Quantize.A μ hm
  have hb (i : ℕ) : MemLp (B i) 2 μ := Quantize.A_lp μ hm hx i
  have ht : Tendsto (fun i => (hb i).toLp (B i)) atTop (𝓝 (hx.toLp id)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hconv := (ENNReal.tendsto_toReal_zero_iff
      (fun i => ((hb i).sub hx).eLpNorm_ne_top)).mpr (Quantize.tendsto_l2 μ hm hx)
    refine hconv.congr' (Eventually.of_forall fun i => ?_)
    exact (Lp.norm_toLp _ ((hb i).sub hx)).symm
  obtain ⟨N, c, hc, hnorm⟩ := normalize ht
  let A := fun i => c i • B (i + N)
  have ha (i : ℕ) : Measurable (A i) := (Quantize.measurable_A μ hm _).const_smul _
  have hr (i : ℕ) : (Set.range (A i)).Finite := by
    change (Set.range ((fun z : E => c i • z) ∘ B (i + N))).Finite
    rw [Set.range_comp]
    exact (Quantize.A_finite μ hm _).image _
  have hp (i : ℕ) : MemLp (A i) 2 μ := (hb _).const_smul _
  have ht' : Tendsto (fun i => ‖((hp i).sub hx).toLp (A i - id)‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hc
  have hl : Tendsto (fun i => eLpNorm (A i - id) 2 μ) atTop (𝓝 0) := by
    apply (ENNReal.tendsto_toReal_zero_iff (fun i => ((hp i).sub hx).eLpNorm_ne_top)).mp
    exact ht'.congr' (Eventually.of_forall fun i => Lp.norm_toLp _ _)
  have hms : Tendsto (fun i => ∫ x, ‖A i x - x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    have hsq := ht'.pow 2
    rw [zero_pow (by norm_num : 2 ≠ 0)] at hsq
    exact hsq.congr' (Eventually.of_forall fun i => sq_norm ((hp i).sub hx))
  refine ⟨⟨A, ha, hp, hx, hr, ?_, hl, hms, fun i => atomic (ha i) (hr i) (hp i)⟩⟩
  intro i
  constructor
  · rw [integrable_map_measure (by fun_prop) (ha i).aemeasurable]
    exact (hp i).integrable (by norm_num)
  · rw [integral_map (ha i).aemeasurable (by fun_prop)]
    change (∫ x, c i • B (i + N) x ∂μ) = 0
    have he : (∫ x, B (i + N) x ∂μ) = 0 :=
      (integral_condExp ((Quantize.level_le hm (i + N)).trans hm.comap_le)).trans h.mean
    rw [integral_smul, he, smul_zero]
  · rw [integrable_map_measure (by fun_prop) (ha i).aemeasurable]
    exact (memLp_two_iff_integrable_sq_norm (ha i).aestronglyMeasurable).mp (hp i)
  · rw [integral_map (ha i).aemeasurable (by fun_prop), ← sq_norm (hp i)]
    have hh : ‖(hp i).toLp (A i)‖ = ‖hx.toLp id‖ := hnorm i
    rw [hh, sq_norm hx]
    exact h.power

variable [IsProbabilityMeasure ν]

omit [FiniteDimensional ℝ E] mE [BorelSpace E] in
private theorem add_sq (a b x y : E) (g : ℝ) :
    ‖a + g • b - (x + g • y)‖ ^ 2 ≤ 2 * ‖a - x‖ ^ 2 + (2 * g ^ 2) * ‖b - y‖ ^ 2 := by
  rw [add_sub_add_comm, ← smul_sub]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
  rw [norm_smul, Real.norm_eq_abs]
  nlinarith only [sq_nonneg (‖a - x‖ - |g| * ‖b - y‖),
    congrArg (fun z => z * ‖b - y‖ ^ 2) (sq_abs g)]

omit [BorelSpace E] in
/-- Joint approximation of the desired signal plus a signed multiple
of the interferer under the product of their original laws. -/
theorem Family.pair_mse (a : Family μ P) (b : Family ν Q) (g : ℝ) :
    Tendsto (fun i => ∫ p, ‖(a.A i p.1 + g • b.A i p.2) - (p.1 + g • p.2)‖ ^ 2
      ∂μ.prod ν) atTop (𝓝 0) := by
  have ht := (a.mse.const_mul 2).add (b.mse.const_mul (2 * g ^ 2))
  rw [mul_zero, mul_zero, add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun i => integral_nonneg fun _ => sq_nonneg _) ?_
  intro i
  let f := fun x => ‖a.A i x - x‖ ^ 2
  let h := fun y => ‖b.A i y - y‖ ^ 2
  have hf : Integrable f μ :=
    (memLp_two_iff_integrable_sq_norm ((a.lp i).sub a.base_lp).aestronglyMeasurable).mp
      ((a.lp i).sub a.base_lp)
  have hh : Integrable h ν :=
    (memLp_two_iff_integrable_sq_norm ((b.lp i).sub b.base_lp).aestronglyMeasurable).mp
      ((b.lp i).sub b.base_lp)
  have hf' : Integrable (fun p : E × E => 2 * f p.1) (μ.prod ν) :=
    (hf.comp_fst ν).const_mul _
  have hh' : Integrable (fun p : E × E => 2 * g ^ 2 * h p.2) (μ.prod ν) :=
    (hh.comp_snd μ).const_mul _
  calc
    _ ≤ ∫ p, 2 * f p.1 + 2 * g ^ 2 * h p.2 ∂μ.prod ν :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
        (hf'.add hh') (ae_of_all _ fun p => add_sq (a.A i p.1) (b.A i p.2) p.1 p.2 g)
    _ = _ := by
      rw [integral_add hf' hh', integral_const_mul, integral_const_mul,
        integral_fun_fst f, integral_fun_snd h, probReal_univ, probReal_univ, one_smul, one_smul]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
/-- Both finite approximations yield a genuine full-power finite block
in exactly the same dimension and with unchanged signed cross gains. -/
theorem full {n : ℕ} {c : Deficits.Channel} {μ ν : Measure (PhysicalCode.Space n)}
    (a : Family μ c.P₁) (b : Family ν c.P₂) (g₁ g₂ : ℝ) (i : ℕ) :
    FinitePadding.Full c g₁ g₂ n (channelBlock (μ.map (a.A i)) (ν.map (b.A i)) g₁ g₂) := by
  obtain ⟨m, hm, p, x, hp, hp1, he⟩ := a.atoms i
  obtain ⟨k, hk, q, y, hq, hq1, hf⟩ := b.atoms i
  refine ⟨m, k, hm, hk, p, q, x, y, hp, hp1, hq, hq1, ?_, ?_, ?_⟩
  · exact he ▸ a.centered i
  · exact hf ▸ b.centered i
  · rw [he, hf]

end
end TIN.FullQuantize
