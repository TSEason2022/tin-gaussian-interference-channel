import TIN.PhysicalCode
import TIN.Padding
import TIN.FiniteCost

/-!
# Gaussian likelihood test for two independent codebooks

The desired word has variance p and the disturbance has variance b per
coordinate. Under the product of the marginal word and output laws, the
likelihood ratio has expectation one. Its normalization in the output
variable is exact for each fixed candidate word.
-/

namespace TIN.CodeScore

open MeasureTheory ProbabilityTheory TIN.PhysicalCode TIN.KernelDPI
open scoped ENNReal

noncomputable section

/-- The density of the conditional observation at a candidate word,
relative to the output distribution of the Gaussian ensemble. -/
def score {n : ℕ} (p b : ℝ) (z : Space n × Space n) : ℝ :=
  Real.exp ((n : ℝ) * (Real.log (1 + p / b) / 2) +
    ‖z.2‖ ^ 2 / (2 * (p + b)) - ‖z.2 - z.1‖ ^ 2 / (2 * b))

theorem score_measurable (n : ℕ) (p b : ℝ) :
    Measurable (score (n := n) p b) := by
  unfold score
  fun_prop

theorem score_pos {n : ℕ} (p b : ℝ) (z : Space n × Space n) : 0 < score p b z :=
  Real.exp_pos _

/-- The independent interfering word and standard noise give a white
disturbance for every signed cross gain, including zero. -/
theorem noise_law (n : ℕ) {q : ℝ} (hq : 0 < q) (g : ℝ) :
    ((white (Space n) q).prod (stdGaussian (Space n))).map
      (fun z => g • z.1 + z.2) = white (Space n) (1 + g ^ 2 * q) := by
  have he := Measure.map_prod_map (white (Space n) q) (stdGaussian (Space n))
    (show Measurable (fun x : Space n => g • x) by fun_prop) measurable_id
  rw [Measure.map_id] at he
  rw [← Padding.noisy_white hq.le, noisy, Measure.conv, he,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- Law of the received word, in the order desired word, interfering word,
standard noise. -/
theorem output_law (n : ℕ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (g : ℝ) :
    ((white (Space n) p).prod ((white (Space n) q).prod (stdGaussian (Space n)))).map
      (fun z => z.1 + (g • z.2.1 + z.2.2)) = white (Space n) (p + (1 + g ^ 2 * q)) := by
  have he := Measure.map_prod_map (white (Space n) p)
    ((white (Space n) q).prod (stdGaussian (Space n))) measurable_id
    (show Measurable (fun z : Space n × Space n => g • z.1 + z.2) by fun_prop)
  rw [Measure.map_id] at he
  rw [← Padding.white_conv hp.le (show 0 ≤ 1 + g ^ 2 * q by positivity),
    ← noise_law n hq g, Measure.conv, he, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- The normalizing constant in the score is the log ratio of the two
Gaussian normalizers. -/
theorem score_constant (n : ℕ) {p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    FiniteCost.logRatio (Space n) (p + b) b =
      (n : ℝ) * (Real.log (1 + p / b) / 2) := by
  unfold FiniteCost.logRatio Space
  rw [finrank_euclideanSpace_fin, Real.log_rpow (by positivity), Real.log_rpow (by positivity),
    Real.log_mul (by positivity) (add_pos hp hb).ne', Real.log_mul (by positivity) hb.ne',
    show 1 + p / b = (p + b) / b by field_simp; ring,
    Real.log_div (add_pos hp hb).ne' hb.ne']
  ring

/-- Multiplication by the score produces the shifted disturbance law.
This is a statement about measures, so it also yields integrability. -/
theorem score_law (n : ℕ) {p b : ℝ} (hp : 0 < p) (hb : 0 < b) (x : Space n) :
    (white (Space n) (p + b)).withDensity (fun y => ENNReal.ofReal (score p b (x, y))) =
      (white (Space n) b).map (fun y => y + x) := by
  have he := FiniteCost.condRef_law (add_pos hp hb) hb (fun _ : Unit => x) ()
  unfold FiniteCost.law at he
  rw [score_constant n hp hb] at he
  refine Eq.trans ?_ he
  apply withDensity_congr_ae
  refine ae_of_all _ fun y => ?_
  unfold score Stationary.condRef
  apply congrArg ENNReal.ofReal
  apply congrArg Real.exp
  ring

theorem score_mass (n : ℕ) {p b : ℝ} (hp : 0 < p) (hb : 0 < b) (x : Space n) :
    (∫⁻ y, ENNReal.ofReal (score p b (x, y)) ∂white (Space n) (p + b)) = 1 := by
  have he := congrArg (fun μ : Measure (Space n) => μ Set.univ) (score_law n hp hb x)
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ] at he
  exact he

/-- The independent product test needs no assumption on the trial word law. -/
theorem product_moment (n : ℕ) {p b : ℝ} (hp : 0 < p) (hb : 0 < b)
    (μ : Measure (Space n)) [IsProbabilityMeasure μ] :
    let ν := μ.prod (white (Space n) (p + b))
    Integrable (score p b) ν ∧ (∫ z, score p b z ∂ν) = 1 := by
  intro ν
  have hm := score_measurable n p b
  have hpos : 0 ≤ᵐ[ν] score p b := ae_of_all _ fun z => (score_pos p b z).le
  have hn : (∫⁻ z, ENNReal.ofReal (score p b z) ∂ν) = 1 := by
    unfold ν
    rw [lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
    simp only [score_mass n hp hb, lintegral_const, measure_univ, mul_one]
  have hi := (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable hpos).mp
    (hn ▸ ENNReal.one_ne_top)
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hpos hm.aestronglyMeasurable, hn, ENNReal.toReal_one]

theorem unit_moment (n : ℕ) {p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    let μ := (white (Space n) p).prod (white (Space n) (p + b))
    Integrable (score p b) μ ∧ (∫ z, score p b z ∂μ) ≤ 1 := by
  have h := product_moment n hp hb (white (Space n) p)
  exact ⟨h.1, h.2.le⟩

end

end TIN.CodeScore
