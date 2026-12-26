import TIN.HeatLimit

/-!
# A Gaussian split for relative entropy near zero signal strength

The first observation contains the approximant with one Gaussian noise.
The second contains the residual with an independent Gaussian noise.
The first observation and residual need not be independent.
-/

namespace TIN.ZeroSplit

open MeasureTheory ProbabilityTheory InformationTheory TIN.KernelDPI
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω]

private theorem conv_map (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    {X : Ω → E} (hx : Measurable X) (s : ℝ) :
    ρ.map X ∗ white E s = (ρ.prod (white E s)).map (fun q => X q.1 + q.2) := by
  have h := Measure.map_prod_map ρ (white E s) hx (measurable_id (α := E))
  rw [Measure.map_id] at h
  rw [Measure.conv, h, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- Split the total noise into variances t and s. Only the difference
between the input and its approximant needs a finite second moment. -/
theorem split_variances (ρ : Measure Ω) [IsProbabilityMeasure ρ] {X A : Ω → E}
    (hx : Measurable X) (ha : Measurable A)
    (hi : Integrable (fun x => ‖X x - A x‖ ^ 2) ρ)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 < s) :
    klDiv (ρ.map X ∗ white E (t + s)) (white E (t + s)) ≤
      klDiv (ρ.map A ∗ white E t) (white E t) +
        ENNReal.ofReal ((∫ x, ‖X x - A x‖ ^ 2 ∂ρ) / (2 * s)) := by
  let μ := ρ.prod (white E t)
  let B : Ω × E → E := fun q => A q.1 + q.2
  let d : Ω × E → E := fun q => X q.1 - A q.1
  let κ := Kernel.const (Ω × E) (white E s)
  let F : (Ω × E) × E → E × E := fun p => (B p.1, p.2 + d p.1)
  let W := (μ.prod (white E s)).map F
  have hb : Measurable B := (ha.comp measurable_fst).add measurable_snd
  have hd : Measurable d := (hx.sub ha).comp measurable_fst
  have hF : Measurable F := (hb.comp measurable_fst).prodMk
    (measurable_snd.add (hd.comp measurable_fst))
  have hdi : Integrable (fun x => ‖d x‖ ^ 2) μ := hi.comp_fst (white E t)
  have he : (∫ q, ‖d q‖ ^ 2 ∂μ) = ∫ x, ‖X x - A x‖ ^ 2 ∂ρ := by
    simpa only [probReal_univ, one_smul] using
      (integral_fun_fst (μ := ρ) (ν := white E t) (fun x => ‖X x - A x‖ ^ 2))
  have hw := Padding.centered_white (E := E) hs.le
  have hcost : klDiv W (W.fst.prod (white E s)) ≤
      ENNReal.ofReal ((∫ x, ‖X x - A x‖ ^ 2 ∂ρ) / (2 * s)) := by
    have h := PartitionKL.grouped_cost_le (μ := μ) κ hs hb hd hdi
      (ae_of_all _ fun x => Competitor.klDiv_shift hs hw.second hw.mean (d x))
    simp only [κ, Kernel.const_apply, Measure.compProd_const, klDiv_self,
      lintegral_zero, zero_add, he] at h
    exact h
  have hfst : W.fst = ρ.map A ∗ white E t := by
    unfold W
    rw [conv_map ρ ha, Measure.fst, Measure.map_map measurable_fst hF]
    change (μ.prod (white E s)).map (B ∘ Prod.fst) = μ.map B
    rw [← Measure.map_map hb measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  have hadd : Measurable (fun p : E × E => p.1 + p.2) := by fun_prop
  have hsum : W.map (fun p => p.1 + p.2) = ρ.map X ∗ white E (t + s) := by
    unfold W
    rw [Measure.map_map hadd hF, ← Padding.white_conv ht hs.le, ← Measure.conv_assoc,
      conv_map ρ hx, conv_map μ (show Measurable (fun q : Ω × E => X q.1 + q.2) by fun_prop)]
    congr 1
    funext p
    dsimp [F, B, d]
    abel
  have hchain := klDiv_compProd_eq_add W.fst (white E t) W.condKernel
    (Kernel.const E (white E s))
  rw [W.disintegrate W.condKernel, Measure.compProd_const, Measure.compProd_const] at hchain
  have hle := klDiv_map_le W ((white E t).prod (white E s)) hadd
  rw [hsum, hchain] at hle
  change klDiv _ (white E t ∗ white E s) ≤ _ at hle
  rw [Padding.white_conv ht hs.le] at hle
  exact hle.trans (add_le_add (le_of_eq (congrArg (fun ν => klDiv ν (white E t)) hfst)) hcost)

/-- Equal split between the approximant and the mean-square residual. -/
theorem split_le (ρ : Measure Ω) [IsProbabilityMeasure ρ] {X A : Ω → E}
    (hx : Measurable X) (ha : Measurable A)
    (hi : Integrable (fun x => ‖X x - A x‖ ^ 2) ρ) {s : ℝ} (hs : 0 < s) :
    klDiv (ρ.map X ∗ white E (s+s)) (white E (s+s)) ≤
      klDiv (ρ.map A ∗ white E s) (white E s) +
        ENNReal.ofReal ((∫ x, ‖X x - A x‖ ^ 2 ∂ρ) / (2 * s)) :=
  split_variances ρ hx ha hi hs.le hs

end TIN.ZeroSplit
