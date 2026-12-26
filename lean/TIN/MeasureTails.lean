import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Stieltjes

/-!
# The nonnegative-tail criterion for real measures

Theorem 4 uses one column per input. A column pairs an observation profile
`f = Dᵣ'` with a finite signed measure on `[0, 1)`. We work with its positive and
negative parts separately. Both vanish above a common cutoff `c < 1`, so no
bound on the derivative near 1 is needed. We include the mass at the threshold
in every upper tail, even if the measure has atoms.

This file concerns the measure-theoretic inference from the column tails.
The entropy inequalities producing the kernels are hypotheses.
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace TIN.MeasureTails

noncomputable section

/-- Fubini on the triangle `0 < τ ≤ η`. The only finiteness required of
the measure of increments `ν` is on `(0,c]`. The two integrability conclusions
justify the real integrals before subtracting the negative part. -/
theorem fubini_initial_tail {c : ℝ} (μ ν : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ η ∂μ.restrict (Ico 0 1), η ≤ c) (hν : ν (Ioc 0 c) ≠ ∞)
    {f : ℝ → ℝ} (hf : ∀ η ∈ Icc 0 c, f η = ν.real (Ioc 0 η)) :
    IntegrableOn f (Ico 0 1) μ ∧
    IntegrableOn (fun τ => μ.real (Ico τ 1)) (Ioc 0 c) ν ∧
    (∫ η in Ico 0 1, f η ∂μ) = ∫ τ in Ioc 0 c, μ.real (Ico τ 1) ∂ν := by
  let : IsFiniteMeasure (ν.restrict (Ioc 0 c)) := isFiniteMeasure_restrict.mpr hν
  let k : ℝ → ℝ → ℝ := fun η τ => (Iic η).indicator 1 τ
  have hk : Integrable (Function.uncurry k)
      ((μ.restrict (Ico 0 1)).prod (ν.restrict (Ioc 0 c))) := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
      measurableSet_le measurable_snd measurable_fst
    have heq : Function.uncurry k = {p : ℝ × ℝ | p.2 ≤ p.1}.indicator 1 := by
      ext p
      simp [k, indicator, Function.uncurry]
    rw [heq]
    exact (integrable_const (1 : ℝ)).indicator hset
  have hleft : (fun η => ∫ τ in Ioc 0 c, k η τ ∂ν) =ᵐ[μ.restrict (Ico 0 1)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ico, hμ] with η hη hηc
    have hs : Iic η ∩ Ioc 0 c = Ioc 0 η := by
      ext τ
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans hηc⟩⟩
    dsimp only [k]
    rw [integral_indicator_one measurableSet_Iic, measureReal_restrict_apply measurableSet_Iic,
      hs, hf η ⟨hη.1, hηc⟩]
  have hright : (fun τ => ∫ η in Ico 0 1, k η τ ∂μ) =ᵐ[ν.restrict (Ioc 0 c)]
      (fun τ => μ.real (Ico τ 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    have hs : Ici τ ∩ Ico 0 1 = Ico τ 1 := by
      ext η
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hτ.1.le.trans h.1, h.2⟩⟩
    have heq : (fun η => k η τ) = (Ici τ).indicator 1 := by
      ext η
      simp [k, indicator]
    rw [heq, integral_indicator_one measurableSet_Ici, measureReal_restrict_apply measurableSet_Ici,
      hs]
  exact ⟨hk.integral_prod_left.congr hleft, hk.integral_prod_right.congr hright,
    (integral_congr_ae hleft).symm.trans ((integral_integral_swap hk).trans
      (integral_congr_ae hright))⟩

/-- A kernel is represented by a difference of finite Borel measures. Disjoint
support of the two parts is unnecessary. Only their restrictions to `[0,1)`
are used, and `c` is a common upper bound on those restrictions. -/
structure Kernel (c : ℝ) where
  pos : Measure ℝ
  neg : Measure ℝ
  pos_finite : IsFiniteMeasure pos
  neg_finite : IsFiniteMeasure neg
  pos_le : ∀ᵐ η ∂pos.restrict (Ico 0 1), η ≤ c
  neg_le : ∀ᵐ η ∂neg.restrict (Ico 0 1), η ≤ c

variable {c : ℝ}

/-- The signed mass of `[τ,1)`. -/
def Kernel.tail (K : Kernel c) (τ : ℝ) : ℝ :=
  K.pos.real (Ico τ 1) - K.neg.real (Ico τ 1)

/-- Pair a derivative profile with a signed kernel on `[0,1)`. -/
def Kernel.pair (K : Kernel c) (f : ℝ → ℝ) : ℝ :=
  (∫ η in Ico 0 1, f η ∂K.pos) - ∫ η in Ico 0 1, f η ∂K.neg

/-- The Fubini identity for a single signed kernel with the Stieltjes
representation of the profile supplied explicitly. -/
theorem Kernel.pair_eq_integral_tail (K : Kernel c) {ν : Measure ℝ} (hν : ν (Ioc 0 c) ≠ ∞)
    {f : ℝ → ℝ} (hf : ∀ η ∈ Icc 0 c, f η = ν.real (Ioc 0 η)) :
    IntegrableOn K.tail (Ioc 0 c) ν ∧ K.pair f = ∫ τ in Ioc 0 c, K.tail τ ∂ν := by
  have hp := K.pos_finite
  have hn := K.neg_finite
  obtain ⟨_, ip, ep⟩ := fubini_initial_tail K.pos ν K.pos_le hν hf
  obtain ⟨_, ineg, en⟩ := fubini_initial_tail K.neg ν K.neg_le hν hf
  refine ⟨ip.sub ineg, ?_⟩
  unfold Kernel.pair Kernel.tail
  rw [ep, en, integral_sub ip ineg]

/-- A continuous nondecreasing profile vanishing at zero is a cumulative
Stieltjes mass on every compact initial interval. Extend constantly past both
endpoints before applying the Stieltjes measure construction. -/
theorem exists_initial_mass (hc : c ∈ Ico (0 : ℝ) 1) {f : ℝ → ℝ}
    (hm : MonotoneOn f (Ico 0 1)) (hcont : ContinuousOn f (Ico 0 1)) (h0 : f 0 = 0) :
    ∃ ν : Measure ℝ, ν (Ioc 0 c) ≠ ∞ ∧ ∀ η ∈ Icc 0 c, f η = ν.real (Ioc 0 η) := by
  let p : ℝ → ℝ := fun x => projIcc 0 c hc.1 x
  have pm : Monotone p := fun _ _ h => monotone_projIcc hc.1 h
  have pc : Continuous p := continuous_subtype_val.comp continuous_projIcc
  have pr (x : ℝ) : p x ∈ Ico (0 : ℝ) 1 :=
    Icc_subset_Ico_right hc.2 (projIcc 0 c hc.1 x).property
  have pe (x : ℝ) (hx : x ∈ Icc 0 c) : p x = x := by
    simp only [p, projIcc_of_mem hc.1 hx]
  let F : StieltjesFunction ℝ :=
    { toFun := f ∘ p
      mono' := fun {x y} h => hm (pr x) (pr y) (pm h)
      right_continuous' := fun x => (hcont.comp_continuous pc pr).continuousWithinAt }
  refine ⟨F.measure, ?_, ?_⟩
  · rw [F.measure_Ioc]
    exact ENNReal.ofReal_ne_top
  intro η hη
  have nonneg : 0 ≤ F η - F 0 := sub_nonneg.mpr (F.mono hη.1)
  rw [measureReal_def, F.measure_Ioc, ENNReal.toReal_ofReal nonneg]
  change f η = f (p η) - f (p 0)
  rw [pe η hη, pe 0 ⟨le_rfl, hc.1⟩, h0, sub_zero]

/-- Nonnegative upper tails imply a nonnegative integral, for a signed
kernel and a derivative given by its mass on initial intervals. -/
theorem Kernel.pair_nonneg_of_tails (K : Kernel c) (hc : c < 1)
    {ν : Measure ℝ} (hν : ν (Ioc 0 c) ≠ ∞)
    {f : ℝ → ℝ} (hf : ∀ η ∈ Icc 0 c, f η = ν.real (Ioc 0 η))
    (ht : ∀ τ ∈ Ioo (0 : ℝ) 1, 0 ≤ K.tail τ) : 0 ≤ K.pair f := by
  rw [(K.pair_eq_integral_tail hν hf).2]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
  exact ht τ ⟨hτ.1, hτ.2.trans_lt hc⟩

/-- The signed Fubini identity commutes with the finite sum of comparisons
in a column. No sign hypothesis on the weights is needed for this equality. -/
theorem weighted_pair_eq_integral_tail {ι : Type*} [Fintype ι]
    (K : ι → Kernel c) (w : ι → ℝ) {ν : Measure ℝ} (hν : ν (Ioc 0 c) ≠ ∞)
    {f : ℝ → ℝ} (hf : ∀ η ∈ Icc 0 c, f η = ν.real (Ioc 0 η)) :
    (∑ i, w i * (K i).pair f) = ∫ τ in Ioc 0 c, ∑ i, w i * (K i).tail τ ∂ν := by
  have hi (i : ι) : Integrable (fun τ => w i * (K i).tail τ) (ν.restrict (Ioc 0 c)) :=
    ((K i).pair_eq_integral_tail hν hf).1.const_mul (w i)
  rw [integral_finsetSum Finset.univ (fun i _ => hi i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, ((K i).pair_eq_integral_tail hν hf).2]

/-- The column test for a continuous nondecreasing profile. Only the
combined tail needs to be nonnegative. The profile may diverge as η tends
to 1, since every kernel vanishes beyond `c` in the integration domain. -/
theorem weighted_nonneg_of_tails {ι : Type*} [Fintype ι] (hc : c ∈ Ico (0 : ℝ) 1)
    (K : ι → Kernel c) (w : ι → ℝ) {f : ℝ → ℝ}
    (hm : MonotoneOn f (Ico 0 1)) (hcont : ContinuousOn f (Ico 0 1)) (h0 : f 0 = 0)
    (ht : ∀ τ ∈ Ioo (0 : ℝ) 1, 0 ≤ ∑ i, w i * (K i).tail τ) :
    0 ≤ ∑ i, w i * (K i).pair f := by
  obtain ⟨ν, hν, hf⟩ := exists_initial_mass hc hm hcont h0
  rw [weighted_pair_eq_integral_tail K w hν hf]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
  exact ht τ ⟨hτ.1, hτ.2.trans_lt hc.2⟩

/-- The continuous nonnegative-tail criterion of Theorem 4 up to the
information-theoretic converse. For the paper, take `R = Fin 2`, gap
`Eᵢ − Fᵢ`, and profile `f r = Dᵣ'`. The comparison lists `L i` may have
different sizes. Each comparison uses one weight for all its columns.

The hypotheses are the derivative properties, the per-comparison bounds
and the weighted column tail tests. No entropy or coding theorem is assumed
in the measure-theoretic inference beyond the given real bounds. -/
theorem nonnegative_tails {R : Type*} [Fintype R] {L : R → Type*} [∀ i, Fintype (L i)]
    (hc : c ∈ Ico (0 : ℝ) 1) (gap : R → ℝ) (f : R → ℝ → ℝ)
    (K : (i : R) → L i → R → Kernel c) (w : (i : R) → L i → ℝ)
    (hm : ∀ r, MonotoneOn (f r) (Ico 0 1)) (hcont : ∀ r, ContinuousOn (f r) (Ico 0 1))
    (h0 : ∀ r, f r 0 = 0) (hw : ∀ i l, 0 ≤ w i l) (hs : ∀ i, ∑ l, w i l = 1)
    (hrow : ∀ i l, (∑ r, (K i l r).pair (f r)) ≤ gap i)
    (ht : ∀ r, ∀ τ ∈ Ioo (0 : ℝ) 1, 0 ≤ ∑ i, ∑ l, w i l * (K i l r).tail τ) :
    0 ≤ ∑ i, gap i := by
  have hcol (r : R) : 0 ≤ ∑ i, ∑ l, w i l * (K i l r).pair (f r) := by
    simpa only [Fintype.sum_sigma] using
      weighted_nonneg_of_tails hc (fun j : Sigma L => K j.1 j.2 r)
        (fun j => w j.1 j.2) (hm r) (hcont r) (h0 r)
        (fun τ hτ => by simpa only [Fintype.sum_sigma] using ht r τ hτ)
  calc
    0 ≤ ∑ r, ∑ i, ∑ l, w i l * (K i l r).pair (f r) :=
      Finset.sum_nonneg fun r _ => hcol r
    _ = ∑ i, ∑ l, w i l * (∑ r, (K i l r).pair (f r)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ ≤ ∑ i, gap i := by
      refine Finset.sum_le_sum fun i _ => ?_
      calc
        _ ≤ ∑ l, w i l * gap i :=
          Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hrow i l) (hw i l)
        _ = gap i := by rw [← Finset.sum_mul, hs i, one_mul]

end

end TIN.MeasureTails
