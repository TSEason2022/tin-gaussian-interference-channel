import TIN.BlockLLN
import TIN.BlockBooks
import TIN.BlockFlatten
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Repetition of a block likelihood score

Independent copies of the complete input pair and noise concatenate to
one physical experiment of length L n. The output has the concatenated
product law, so normalization of the score is preserved for each fixed
candidate. For the transmitted pair, the log score is the sum of the
single-block log scores.
-/

namespace TIN.BlockScore
open MeasureTheory ProbabilityTheory PhysicalCode BlockFlatten Filter
open BlockBooks (sent)
open CodeAchieve (received)
noncomputable section

variable {n : ℕ} {R : Space n × Space n → ℝ}
  {μ ν : Measure (Space n)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {g : ℝ}

private abbrev Triple (n : ℕ) := Space n × Space n × Space n

/-- Split both the proposed word and the observed word at the same boundaries. -/
def score (R : Space n × Space n → ℝ) (L : ℕ) (z : Space (L*n) × Space (L*n)) : ℝ :=
  ∏ i : Fin L, R ((flat n L).symm z.1 i, (flat n L).symm z.2 i)

theorem measurable (hR : Measurable R) (L : ℕ) : Measurable (score R L) := by
  unfold score
  fun_prop

theorem pos (hp : ∀ z, 0 < R z) (L : ℕ) (z : Space (L*n) × Space (L*n)) :
    0 < score R L z :=
  Finset.prod_pos fun _ _ => hp _

/-- Concatenate the two transmitted words and standard noises separately. -/
private def pack (n L : ℕ) (t : Fin L → Triple n) : Triple (L*n) :=
  (flat n L (fun i => (t i).1),
    flat n L (fun i => (t i).2.1), flat n L (fun i => (t i).2.2))

private theorem pack_law (μ ν : Measure (Space n)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (L : ℕ) :
    MeasurePreserving (pack n L) (Measure.pi (fun _ : Fin L => sent n μ ν))
      (sent (L*n) (repeatLaw μ L) (repeatLaw ν L)) := by
  have hflat (ρ : Measure (Space n)) :
      MeasurePreserving (flat n L) (Measure.pi (fun _ : Fin L => ρ)) (repeatLaw ρ L) :=
    ⟨measurable_flat n L, rfl⟩
  have hx := measurePreserving_arrowProdEquivProdArrow (Space n) (Space n × Space n)
    (Fin L) (fun _ => μ) (fun _ => ν.prod (stdGaussian (Space n)))
  have hw := measurePreserving_arrowProdEquivProdArrow (Space n) (Space n)
    (Fin L) (fun _ => ν) (fun _ => stdGaussian (Space n))
  have hz := hflat (stdGaussian (Space n))
  rw [noise n L] at hz
  exact ((hflat μ).prod (((hflat ν).prod hz).comp hw)).comp hx

private theorem received_pack (g : ℝ) {L : ℕ} (t : Fin L → Triple n) :
    received g (pack n L t) = flat n L (fun i => received g (t i)) := by
  unfold received pack
  change _ = flat n L ((fun i => (t i).1) + (g • (fun i => (t i).2.1) + (fun i => (t i).2.2)))
  rw [map_add, map_add, map_smul]

/-- The true received word has the repeated one-block output distribution.
No independence within a block is assumed. -/
theorem output_law (μ ν : Measure (Space n)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (g : ℝ) (L : ℕ) :
    (sent (L*n) (repeatLaw μ L) (repeatLaw ν L)).map (received g) =
      repeatLaw ((sent n μ ν).map (received g)) L := by
  have hm : Measurable (fun t : Fin L → Triple n => fun i => received g (t i)) :=
    by unfold received; fun_prop
  have hp := Measure.pi_map_pi (μ := fun _ : Fin L => sent n μ ν)
    (f := fun _ => received g) (fun _ => (BlockBooks.measurable_received g).aemeasurable)
  rw [← (pack_law μ ν L).map_eq, Measure.map_map (BlockBooks.measurable_received g) (pack_law μ ν L).measurable]
  unfold repeatLaw
  rw [← hp, Measure.map_map (measurable_flat n L) hm]
  exact congrArg (fun f => Measure.map f (Measure.pi (fun _ : Fin L => sent n μ ν)))
    (funext (received_pack g))

/-- A fixed proposed word can itself have arbitrary dependence across blocks. -/
theorem moment (hR : Measurable R) (_hp : ∀ z, 0 < R z)
    (hm : ∀ x, Integrable (fun y => R (x,y)) ((sent n μ ν).map (received g)) ∧
      (∫ y, R (x,y) ∂(sent n μ ν).map (received g)) = 1)
    (L : ℕ) (x : Space (L*n)) :
    Integrable (fun y => score R L (x,y))
      ((sent (L*n) (repeatLaw μ L) (repeatLaw ν L)).map (received g)) ∧
    (∫ y, score R L (x,y) ∂(sent (L*n) (repeatLaw μ L) (repeatLaw ν L)).map (received g)) = 1 := by
  let ρ := (sent n μ ν).map (received g)
  let f : Fin L → Space n → ℝ := fun i y => R ((flat n L).symm x i, y)
  have hs : Measurable (fun y => score R L (x,y)) :=
    (measurable hR L).comp (measurable_const.prodMk measurable_id)
  have hfi (i : Fin L) : Integrable (f i) ρ := (hm _).1
  have hfm (i : Fin L) : (∫ y, f i y ∂ρ) = 1 := (hm _).2
  rw [output_law, repeatLaw, integrable_map_measure hs.aestronglyMeasurable
    (measurable_flat _ _).aemeasurable, integral_map (measurable_flat _ _).aemeasurable
      hs.aestronglyMeasurable]
  simp only [Function.comp_def, score, LinearEquiv.symm_apply_apply]
  refine ⟨Integrable.fintype_prod (μ := fun _ => ρ) (f := f) hfi, ?_⟩
  change (∫ y, ∏ i, f i (y i) ∂Measure.pi (fun _ : Fin L => ρ)) = 1
  rw [integral_fintype_prod_eq_prod f]
  simp [hfm]

/-- Exact reduction of the transmitted miss event to a lower tail for
independent block log scores. -/
theorem miss_eq (μ ν : Measure (Space n)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (g : ℝ) (hR : Measurable R) (hp : ∀ z, 0 < R z) (L : ℕ) (T : ℝ) :
    BlockBooks.miss (L*n) (repeatLaw μ L) (repeatLaw ν L) g (score R L) (Real.exp (L*T)) =
      (Measure.pi (fun _ : Fin L => sent n μ ν)).real
        {t | ∑ i, Real.log (R ((t i).1,received g (t i))) < L * T} := by
  have hs : MeasurableSet {z : Triple (L*n) | score R L (z.1,received g z) < Real.exp (L*T)} :=
    measurableSet_lt ((measurable hR L).comp (measurable_fst.prodMk (BlockBooks.measurable_received g)))
      measurable_const
  unfold BlockBooks.miss
  rw [← (pack_law μ ν L).map_eq, measureReal_def, measureReal_def,
    Measure.map_apply (pack_law μ ν L).measurable hs]
  congr 2
  ext t
  change score R L ((pack n L t).1,received g (pack n L t)) < Real.exp (L*T) ↔ _
  rw [← Real.log_lt_iff_lt_exp (pos hp L _), received_pack]
  simp only [score, pack, LinearEquiv.symm_apply_apply, Real.log_prod (fun _ _ => (hp _).ne'),
    Set.mem_ofPred_eq]

/-- Below the one-block mean log score, the probability of a transmitted
miss tends to zero. Only an integrable single-block log score is required. -/
theorem miss (hR : Measurable R) (hp : ∀ z, 0 < R z)
    (hi : Integrable (fun t => Real.log (R (t.1, received g t))) (sent n μ ν))
    {T ε : ℝ} (ht : T < ∫ t, Real.log (R (t.1, received g t)) ∂sent n μ ν) (he : 0 < ε) :
    ∀ᶠ L : ℕ in atTop,
      BlockBooks.miss (L*n) (repeatLaw μ L) (repeatLaw ν L) g (score R L) (Real.exp (L*T)) ≤ ε := by
  have hm : Measurable (fun t : Triple n => Real.log (R (t.1,received g t))) :=
    (hR.comp (measurable_fst.prodMk (BlockBooks.measurable_received g))).log
  filter_upwards [BlockLLN.lower hm hi ht he] with L h
  rw [miss_eq μ ν g hR hp]
  exact h

/-- Under the independent product of any candidate law and the physical
output law the repeated score is integrable with expectation exactly one. -/
theorem unit_moment (hR : Measurable R) (hp : ∀ z, 0 < R z)
    (hm : ∀ x, Integrable (fun y => R (x,y)) ((sent n μ ν).map (received g)) ∧
      (∫ y, R (x,y) ∂(sent n μ ν).map (received g)) = 1)
    (L : ℕ) (ξ : Measure (Space (L*n))) [IsProbabilityMeasure ξ] :
    let P := ξ.prod ((sent (L*n) (repeatLaw μ L) (repeatLaw ν L)).map (received g))
    Integrable (score R L) P ∧ (∫ z, score R L z ∂P) = 1 :=
  BlockBooks.product_moment (measurable hR L) (fun z => (pos hp L z).le)
    (moment hR hp hm L) ξ

open scoped Topology in
theorem miss_tendsto (hR : Measurable R) (hp : ∀ z, 0 < R z)
    (hi : Integrable (fun t => Real.log (R (t.1, received g t))) (sent n μ ν))
    {T : ℝ} (ht : T < ∫ t, Real.log (R (t.1, received g t)) ∂sent n μ ν) :
    Tendsto (fun L : ℕ =>
      BlockBooks.miss (L*n) (repeatLaw μ L) (repeatLaw ν L) g (score R L) (Real.exp (L*T)))
      atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun _ =>
    ha.trans_le measureReal_nonneg, fun b hb => ?_⟩
  filter_upwards [miss hR hp hi ht (half_pos hb)] with L h
  exact h.trans_lt (half_lt_self hb)

end
end TIN.BlockScore
