import TIN.HeatBoundary
import TIN.HeatFlux
import TIN.ScoreStationary

/-!
# Heat identities at the actual finite-input optimizer

The Gaussian-tilted components and their mixture are dealt with at once.
Square integrability of the tilt gives the initial entropy integrability
and the finite second moment with respect to the induced Lebesgue density.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace TIN.HeatAnalytic

open KernelDPI HeatBoundary HeatFlow

noncomputable section

variable {ι E J : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (B : OrthonormalBasis ι ℝ E) {r : E → ℝ} {w v : ℝ}

private theorem initial_integrable (hw : 0 < w) (hv : 0 < v) (c : E)
    (hi : MemLp r 2 (white E w)) (hp : ∀ y, 0 < r y) :
    Integrable (fun y => Variational.term (gaussian w y * r y) ((normal B v c).p 0 y)) := by
  have hlog : MemLp (fun y => Real.log (ref w v c y)) 2 (white E w) :=
    FiniteCost.condRef_log_memLp_two (fun _ : Unit => c) w v (FiniteCost.logRatio E w v) ()
  have h := integrable_density hw (FiniteCost.integrable_term
    (ae_of_all _ fun y => (hp y).le) (ae_of_all _ fun _ => Real.exp_pos _) hi hlog)
  refine h.congr (ae_of_all _ fun y => ?_)
  dsimp only [normal]
  rw [add_zero, ← ref_eq hw hv, Variational.term, Variational.term,
    mul_div_mul_left _ _ (gaussian_pos _ _).ne', mul_assoc]
  rfl

/-- Local estimates and both endpoint limits for the physical density. -/
theorem analytic_density {f : E → ℝ} (hf : Integrable f) (hm : Measurable f)
    (hp : ∀ y, 0 < f y) (hprob : IsProbabilityMeasure (law f))
    (h₂ : Integrable (fun y => f y * ‖y‖ ^ 2)) (hv : 0 < v) (c : E)
    (h₀ : Integrable (fun y => Variational.term (f y) ((normal B v c).p 0 y))) :
    Analytic B f v c := by
  have dom := HeatEstimates.domination B hf hm hp hprob h₂ hv c
  have fluxes (s : ℝ) (hs : 0 < s) := HeatFlux.flux_pair B hf hm hp hprob h₂ hv c hs
  have he := entropy B hf hm hp hprob hv c h₀
  have hh := endpoints B hf hm hp hprob hv c
    ((weighted_iff hm hp (fun y => ‖y‖ ^ 2)).mpr h₂) (he 0 le_rfl)
  exact ⟨⟨he, HeatEstimates.measurable B hm v c, dom, fun s hs => (fluxes s hs).1,
    fun s hs => (fluxes s hs).2⟩, hh.1, hh.2⟩

theorem analytic (hw : 0 < w) (hv : 0 < v) (c : E)
    (hi : MemLp r 2 (white E w)) (hm : Measurable r) (hp : ∀ y, 0 < r y)
    (h₁ : (∫ y, r y ∂white E w) = 1) :
    Analytic B (fun x => gaussian w x * r x) v c := by
  have hmass := FiniteCost.law_prob (hi.integrable (by norm_num))
    (ae_of_all _ fun y => (hp y).le) h₁
  have hprob : IsProbabilityMeasure (law fun y => gaussian w y * r y) := by
    have he : law (fun y => gaussian w y * r y) = FiniteCost.law w r :=
      FiniteCost.law_volume hw hm
    rwa [he]
  exact analytic_density B (integrable_density hw (hi.integrable (by norm_num)))
    (by unfold gaussian; fun_prop) (fun y => mul_pos (gaussian_pos _ _) (hp y))
    hprob (FiniteCost.volume_integrable_sq hw hm (fun y => (hp y).le) hi)
    hv c (initial_integrable B hw hv c hi hp)

variable [Fintype J] {α : J → ℝ} {x : J → E} {ω : ℝ} {p : Coercive.Params J E}

/-- The minimizer, including each component translated to its prescribed
mean, satisfies the full heat regularity and both endpoint assertions. -/
theorem stationary (hw : 0 < w) (hα : ∀ j, 0 < α j) (ha : ∑ j, α j = 1)
    (hω : 0 < ω) (hω₁ : ω ≤ 1)
    (hp : ∀ z, Coercive.objective α x w ω p ≤ Coercive.objective α x w ω z)
    {R t : ℝ} (hR : 0 < R) (ht : 0 < t) :
    Analytic B (output w α x ω p) R 0 ∧ ∀ j, Analytic B (row w α x ω p j) t (x j) := by
  have : Nonempty J := by by_contra! he; simp at ha
  have hm := Stationary.mass hα ha hω hω₁ hp
  have hcont (j : J) := (Stationary.density_continuous hα x ω p j).measurable
  constructor
  · refine analytic B hw hR 0 (FiniteCost.mix_memLp_two hα ha hω.le x w p) ?_
      (fun y => Variational.mix_pos hα (fun j => (hm j).1 y)) ?_
    · exact Finset.measurable_fun_sum _ (fun j _ => measurable_const.mul (hcont j))
    · simp_rw [FiniteCost.mix_eq hα ha x ω p]
      exact Stationary.output_mass hα ha hω hω₁ hp
  · exact fun j => analytic B hw ht (x j) (FiniteCost.component_memLp_two hα ha hω.le x w p j)
      (hcont j) (hm j).1 (hm j).2.2

/-- The two relative heat-flow identities of the finite-input minimizing
law. The derivatives, admissibility of the integrations by parts, and both
limits follow from the Gaussian tilt and minimization. -/
theorem flows (hw : 0 < w) (hα : ∀ j, 0 < α j) (ha : ∑ j, α j = 1)
    (hω : 0 < ω) (hω₁ : ω ≤ 1)
    (hp : ∀ z, Coercive.objective α x w ω p ≤ Coercive.objective α x w ω z)
    {R t : ℝ} (hR : 0 < R) (ht : 0 < t) :
    let r := Stationary.density α x ω p
    let u := Variational.mix α r
    Heat.Flow R (Variational.kl (KernelDPI.white E w)
      u (Stationary.outRef w R (FiniteCost.logRatio E w R)))
      (predictedNorm B (output w α x ω p) (densityGradient B w u) R 0) ∧
    Heat.Flow t (∑ j, α j * Variational.kl (KernelDPI.white E w) (r j)
      (Stationary.condRef x w t (FiniteCost.logRatio E w t) j))
      (fun s => ∑ j, α j * predictedNorm B (row w α x ω p j)
        (densityGradient B w (r j)) t (x j) s) := by
  obtain ⟨ho, hc⟩ := stationary B hw hα ha hω hω₁ hp hR ht
  exact canonical_flows hw hα ha hω hω₁ hp hR ht ho hc
    (fun j i y => (ScoreStationary.component_deriv hα x ω p j (B i) y).lineDifferentiableAt)
    (fun j i => (ScoreStationary.component_regular hα ha hω.le x w p j (B i)).dmem.integrable
      (by norm_num))

end
end TIN.HeatAnalytic

