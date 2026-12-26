import TIN.Reveal
import TIN.TestDensity
import TIN.HeatPrediction
import TIN.ScoreStationary
import TIN.ScoreEnergy
import TIN.HeatAnalytic

/-!
# Conditional and output score estimates for the finite optimizer

Tilted Gaussian moments are transferred to the Lebesgue densities of the
heat kernels. The posterior mean is the statistic propagated by the heat
flow. Its conditional contraction uses the weighted Poincaré inequality.
Revealing the input atom bounds the output term on the same probability law.
-/

namespace TIN.ActualScores

open MeasureTheory KernelDPI HeatFlow HeatBoundary HeatPrediction ScoreEnergy Sharp
open scoped ENNReal RealInnerProductSpace
noncomputable section

variable {E ι J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] [Fintype J] {α : J → ℝ} {w v t m k s : ℝ}

private local instance : ENNReal.HolderTriple 4 4 2 := by
  constructor
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

/-- A relative density with the exact normalization of the dual optimizer. -/
structure Tilt (w : ℝ) (r : E → ℝ) : Prop where
  pos : ∀ y, 0 < r y
  meas : Measurable r
  sq : MemLp r 2 (white E w)
  mass : (∫ y, r y ∂white E w) = 1

namespace Tilt
variable {r : E → ℝ}

def pdf (w : ℝ) (r : E → ℝ) (y : E) := gaussian w y * r y

theorem int (h : Tilt w r) (hw : 0 < w) : Integrable (pdf w r) :=
  integrable_density hw (h.sq.integrable (by norm_num))

omit [BorelSpace E] in
theorem positive (h : Tilt w r) (y : E) : 0 < pdf w r y :=
  mul_pos (gaussian_pos w y) (h.pos y)

theorem measurable (h : Tilt w r) : Measurable (pdf w r) := by
  unfold pdf
  exact (show Measurable (gaussian w : E → ℝ) from by unfold gaussian; fun_prop).mul h.meas

theorem prob (h : Tilt w r) (hw : 0 < w) : IsProbabilityMeasure (law (pdf w r)) := by
  have eq : law (pdf w r) = FiniteCost.law w r := FiniteCost.law_volume hw h.meas
  rw [eq]
  exact FiniteCost.law_prob (h.sq.integrable (by norm_num))
    (ae_of_all _ fun y => (h.pos y).le) h.mass

theorem change (h : Tilt w r) (hw : 0 < w) (U : E → ℝ) :
    (∫ y, U y ∂law (pdf w r)) = ∫ y, r y * U y ∂white E w := by
  have eq : law (pdf w r) = FiniteCost.law w r := FiniteCost.law_volume hw h.meas
  rw [eq, FiniteCost.law, integral_withDensity_eq_integral_toReal_smul
    h.meas.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (h.pos _).le, smul_eq_mul]

theorem transfer (h : Tilt w r) (hw : 0 < w) {U : E → ℝ}
    (hu : MemLp U 4 (white E w)) : MemLp U 2 (law (pdf w r)) := by
  have eq : law (pdf w r) = FiniteCost.law w r := FiniteCost.law_volume hw h.meas
  rw [eq, FiniteCost.law]
  refine (memLp_two_iff_integrable_sq
    (hu.aestronglyMeasurable.mono_ac (withDensity_absolutelyContinuous _ _))).mpr ?_
  rw [integrable_withDensity_iff_integrable_smul' h.meas.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (h.pos _).le, smul_eq_mul, _root_.sq]
  have hh : MemLp (fun y => U y * U y) 2 (white E w) := hu.fun_mul hu
  exact h.sq.integrable_mul hh

omit [BorelSpace E] in
theorem mixture {r : J → E → ℝ} (hα : ∀ j, 0 < α j) (ha : ∑ j, α j = 1)
    (hr : ∀ j, Tilt w (r j)) : Tilt w (Variational.mix α r) := by
  have : Nonempty J := by by_contra! he; simp at ha
  refine ⟨fun y => Variational.mix_pos hα fun j => (hr j).pos y, ?_, ?_, ?_⟩
  · exact Finset.measurable_fun_sum _ fun j _ => measurable_const.mul (hr j).meas
  · exact memLp_finsetSum _ fun j _ => (hr j).sq.const_mul _
  · unfold Variational.mix
    rw [integral_finsetSum _ fun j _ => ((hr j).sq.integrable (by norm_num)).const_mul _]
    simpa only [integral_const_mul, (hr _).mass, mul_one] using ha

end Tilt

private theorem condition_witness {Q G : ℝ} (hw : 0 < w) (hs : 0 < s)
    (hq : 0 ≤ Q) (hl : Q ≤ w / (w+s) * G) :
    ∃ P W : ℝ, s * P ≤ Q - W ∧ W ≤ w * P ∧ Q ^ 2 ≤ G * W := by
  refine ⟨Q / (w+s), w / (w+s) * Q, ?_, ?_, ?_⟩
  · apply le_of_eq
    field_simp
    ring
  · apply le_of_eq
    ring
  · linarith only [mul_le_mul_of_nonneg_right hl hq]

private theorem aggregate {b : J → ι → ℝ} {u : ι → ℝ} {g : J → ι → ℝ}
    (h : ∀ i, u i ≤ (∑ j, α j * b j i ^ 2) + k^2 * (∑ j, α j * g j i)) :
    (∑ i, u i) ≤ meanEnergy α b + k^2 * (∑ j, α j * ∑ i, g j i) := by
  refine le_trans (Finset.sum_le_sum (fun i _ => h i)) ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
  have he : (∑ i, ∑ j, α j * g j i) = ∑ j, α j * ∑ i, g j i := by
    rw [Finset.sum_comm]; simp only [Finset.mul_sum]
  rw [he, meanEnergy]
  simp only [Finset.mul_sum, le_refl]


open ScoreStationary

def moment (B : OrthonormalBasis ι ℝ E) (f Z : E → ℝ) (s : ℝ) : ℝ :=
  ∫ y, posterior B f Z s y ^ 2 ∂(law f ∗ white E s)

/-- Each summand is the conditional mean of one initial relative score
coordinate in its own smoothed observation experiment. -/
theorem norm_eq (B : OrthonormalBasis ι ℝ E) {r : E → ℝ} (hr : Tilt w r)
    (hw : 0 < w) (hs : 0 < s) {c : E}
    (hz : ∀ i, MemLp (rel w v c (B i) r) 2 (law (Tilt.pdf w r))) :
    predictedNorm B (Tilt.pdf w r) (densityGradient B w r) v c s =
      ∑ i, moment B (Tilt.pdf w r) (rel w v c (B i) r) s := by
  let _ := hr.prob hw
  have he (i : ι) : initial B (Tilt.pdf w r) (densityGradient B w r) v c i =
      rel w v c (B i) r := by
    funext y
    rw [initial, Tilt.pdf, densityGradient_score B w hr.pos, rel]
  have hh := predictedNorm_convolution B (hr.int hw) hr.measurable hr.positive hs
    (df := densityGradient B w r) (v := v) (c := c)
    (fun i => by rw [he]; exact hz i)
  simp_rw [he] at hh
  exact hh

private theorem combine (B : OrthonormalBasis ι ℝ E)
    {r : J → E → ℝ} {x : J → E} {b : J → ι → ℝ}
    (hm : 0 < m) (ht : 0 < t) (hk : 0 < k) (hw : w = v0 m t k)
    (hα : ∀ j, 0 < α j) (ha : ∑ j, α j = 1) (hr : ∀ j, Tilt w (r j))
    (hu : ∀ i, MemLp (rel w (m+t) 0 (B i) (Variational.mix α r)) 2
      (law (Tilt.pdf w (Variational.mix α r))))
    (hg : ∀ j i, MemLp (rel w t (x j) (B i) (r j)) 2 (law (Tilt.pdf w (r j))))
    {Dout Dc : ℝ}
    (ho : Heat.Flow (m+t) Dout
      (predictedNorm B (Tilt.pdf w (Variational.mix α r))
        (densityGradient B w (Variational.mix α r)) (m+t) 0))
    (hc : Heat.Flow t Dc (fun s => ∑ j, α j * predictedNorm B
        (Tilt.pdf w (r j)) (densityGradient B w (r j)) t (x j) s))
    (hout : ∀ s, 0 < s → ∀ i, moment B (Tilt.pdf w (Variational.mix α r))
      (rel w (m+t) 0 (B i) (Variational.mix α r)) s ≤
      (∑ j, α j * b j i ^ 2) + k ^ 2 * (∑ j, α j *
        moment B (Tilt.pdf w (r j)) (rel w t (x j) (B i) (r j)) s))
    (hnoise : ∀ s, 0 < s → ∀ j i,
      moment B (Tilt.pdf w (r j)) (rel w t (x j) (B i) (r j)) s ≤
        w / (w+s) * (∫ y, rel w t (x j) (B i) (r j) y ^ 2 ∂law (Tilt.pdf w (r j)))) :
    Heat.Scores m t k (meanEnergy α b)
      (G (white E w) α r (fun j i => rel w t (x j) (B i) (r j))) Dout Dc := by
  have hw' : 0 < w := hw.symm ▸ ht.trans (v0_between hm ht hk).1
  refine ⟨Finset.sum_nonneg (fun j _ => mul_nonneg (hα j).le
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)), ?_, _, _, ho, hc, ?_, ?_⟩
  · exact Finset.sum_nonneg (fun j _ => mul_nonneg (hα j).le
      (Finset.sum_nonneg fun _ _ => integral_nonneg fun y =>
        mul_nonneg ((hr j).pos y).le (sq_nonneg _)))
  · intro s hs
    rw [norm_eq B (Tilt.mixture hα ha hr) hw' hs hu]
    simp_rw [fun j => norm_eq B (hr j) hw' hs (hg j)]
    exact aggregate (hout s hs)
  · intro s hs
    rw [← hw]
    refine condition_witness hw' hs (hc.1 s hs) ?_
    rw [G, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_left_comm, norm_eq B (hr j) hw' hs (hg j), F, Finset.mul_sum (a := w / (w+s))]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (hα j).le
    have h := hnoise s hs j i
    rw [(hr j).change hw'] at h
    exact h


variable {x : J → E} {p : Coercive.Params J E}

/-- Both score estimates and their exact heat identities for each minimizing
stationary law. All smoothing and projection arguments use this same law. -/
theorem scores
    (B : OrthonormalBasis ι ℝ E)
    (hα : ∀ j, 0 < α j) (ha : ∑ j, α j = 1)
    {m t k : ℝ} (hm : 0 < m) (ht : 0 < t) (hk : 0 < k)
    (hp : ∀ z, Coercive.objective α x (v0 m t k) (k/(1+k)) p ≤
      Coercive.objective α x (v0 m t k) (k/(1+k)) z) :
    let W := v0 m t k
    let r := Stationary.density α x (k/(1+k)) p
    let b := fun j i => k * ⟪p.2 j,B i⟫ - k * ⟪x j,B i⟫/t
    let g := fun j i => rel W t (x j) (B i) (r j)
    Heat.Scores m t k (meanEnergy α b) (G (white E W) α r g)
      (Variational.kl (white E W) (Variational.mix α r)
        (Stationary.outRef W (m+t) (FiniteCost.logRatio E W (m+t))))
      (∑ j, α j * Variational.kl (white E W) (r j)
        (Stationary.condRef x W t (FiniteCost.logRatio E W t) j)) := by
  intro W r b g
  let η := k/(1+k)
  let q := Variational.mix α r
  let Z := fun i => rel W (m+t) 0 (B i) q
  have hw : 0 < W := ht.trans (v0_between hm ht hk).1
  have hη : 0 < η := div_pos hk (by positivity)
  have hη₁ : η ≤ 1 := (div_le_one (by positivity : 0 < 1+k)).mpr (by linarith)
  have hq : q = Coercive.integrand α x η p := funext (FiniteCost.mix_eq hα ha x η p)
  have hmass := Stationary.mass hα ha hη hη₁ hp
  have hr (j : J) : Tilt W (r j) :=
    ⟨(hmass j).1, (Stationary.density_continuous hα x η p j).measurable,
      FiniteCost.component_memLp_two hα ha hη.le x W p j, (hmass j).2.2⟩
  have hu : Tilt W q := Tilt.mixture hα ha hr
  have hZ (i : ι) : MemLp (Z i) 2 (law (Tilt.pdf W q)) := by
    apply hu.transfer hw
    rw [show Z i = rel W (m+t) 0 (B i) (Coercive.integrand α x η p) from
      congrArg (rel W (m+t) 0 (B i)) hq]
    exact (output_regular hα ha hη.le x W p (B i)).rel_mem hw 0 (m+t)
  have hg (j : J) (i : ι) : MemLp (g j i) 2 (law (Tilt.pdf W (r j))) :=
    (hr j).transfer hw ((component_regular hα ha hη.le x W p j (B i)).rel_mem hw (x j) t)
  have hz (j : J) (i : ι) : (∫ y, g j i y ∂law (Tilt.pdf W (r j))) = 0 := by
    rw [(hr j).change hw]
    exact center_score hα ha hη hη₁ hp hw (B.orthonormal.1 i) j t
  have hstat (j : J) (i : ι) (y : E) : Z i y + k * g j i y = b j i := by
    have hηk : η + k * (η - 1) = 0 := by unfold η; field_simp; ring
    have hwk : (1+k) / W = 1/(m+t) + k/t := by
      rw [show W = (1+k)/(1/(m+t)+k/t) from rfl, div_div_eq_mul_div,
        mul_div_cancel_left₀ _ (by positivity : 1+k ≠ 0)]
    unfold Z
    rw [hq]
    exact relative hα hηk hwk j (B i) y
  have hu' : IsProbabilityMeasure (law (Tilt.pdf W q)) := hu.prob hw
  have hr' : ∀ j, IsProbabilityMeasure (law (Tilt.pdf W (r j))) := fun j => (hr j).prob hw
  obtain ⟨ho,hc⟩ := HeatAnalytic.flows B hw hα ha hη hη₁ hp (add_pos hm ht) ht
  refine combine B hm ht hk rfl hα ha hr hZ hg ho hc ?_ ?_
  · intro s hs i
    have hmix (y : E) : Tilt.pdf W q y = ∑ j, α j * Tilt.pdf W (r j) y := by
      simp only [Tilt.pdf, q, Variational.mix, Finset.mul_sum, mul_left_comm (α _)]
    exact Reveal.bound B (f := fun j => Tilt.pdf W (r j)) (g := fun j => g j i)
      (u := Tilt.pdf W q) (b := fun j => b j i) (k := k) hs hα hmix (fun j => (hr j).int hw)
      (fun j => (hr j).measurable) (fun j => (hr j).positive)
      (hZ i) (fun j => hg j i) (fun j => hz j i) (fun j => hstat j i)
  · intro s hs j i
    have hi := (hg j i).integrable (by norm_num)
    have : IsProbabilityMeasure (law (row W α x η p j)) := hr' j
    exact TestDensity.score_component B (x := x) (p := p) (u := g j i) (G := posterior B (Tilt.pdf W (r j)) (g j i) s)
      hw hs hα hη₁ j (hr' j) (hg j i) (hz j i)
      (posterior_meas B (f := Tilt.pdf W (r j)) (hr j).measurable (hr j).positive hs hi)
      (posterior_condExp B (f := Tilt.pdf W (r j)) ((hr j).int hw) (hr j).measurable (hr j).positive hs hi)

end
end TIN.ActualScores
