import TIN.Posterior

/-!
# Gram of the posterior residuals in an arbitrary realization

The canonical experiment draws a finite atom and independent standard
Gaussian noise. Its conditional mean given the information statistic is
a measurable function of that statistic. The defining set integrals pass
to any realization with the same joint input and statistic law, including
the singular Gaussian coupling used for the matrix comparison.
-/

namespace TIN.ResidualGram
open MeasureTheory ProbabilityTheory Filter TIN.Posterior TIN.Observation
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {K : Type*} [Fintype K] [Nonempty K] [MeasurableSpace K] [MeasurableSingletonClass K]
  {ρ : Measure K} [IsProbabilityMeasure ρ]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


/-- The posterior mean as a function of the information statistic. -/
def mean (p : K → ℝ) (A : E →L[ℝ] E) (t : K → E) (r : E) : E :=
  ∑ i, scorePosterior p A t r i • t i

omit [Nonempty K] [MeasurableSpace K] [MeasurableSingletonClass K] in
theorem mean_meas (p : K → ℝ) (A : E →L[ℝ] E) (t : K → E) :
    Measurable (mean p A t) := by
  unfold mean scorePosterior score
  fun_prop

omit [Nonempty K] [MeasurableSpace K] [MeasurableSingletonClass K] [MeasurableSpace E]
  [BorelSpace E] in
theorem mean_eq (p : K → ℝ) (A : E →L[ℝ] E) (t : K → E) (y : E) :
    mean p A t (A.adjoint y) = ∑ i, MatrixMI.posterior p (A ∘ t) y i • t i := by
  simp_rw [mean, factor]

/-- The white experiment has the same conditional mean when conditioning
on AᵀY as on the full observation. -/
theorem white_mean (hp : ∀ i, 0 < ρ.real {i}) (A : E →L[ℝ] E) (t : K → E) :
    let R := A.adjoint ∘ output (A ∘ t)
    let M := ρ.prod (stdGaussian E)
    M[fun z => t z.1 | obs R] =ᵐ[M] mean (fun i => ρ.real {i}) A t ∘ R := by
  intro R M
  let Y := output (A ∘ t)
  let g := mean (fun i => ρ.real {i}) A t
  have hle : obs R ≤ obs Y :=
    (A.adjoint.measurable.comp (comap_measurable Y)).comap_le
  have hy := (output_meas (A ∘ t)).comap_le
  have he : g ∘ R =ᵐ[M] M[fun z => t z.1 | obs Y] := by
    change (fun z => mean _ _ _ (A.adjoint (Y z))) =ᵐ[M] _
    simp only [mean_eq]
    exact posterior_mean _ hp t
  have hi : Integrable (g ∘ R) M := integrable_condExp.congr he.symm
  have hgm : StronglyMeasurable[obs R] (g ∘ R) :=
    ((mean_meas _ A t).comp (comap_measurable R)).stronglyMeasurable
  refine (condExp_condExp_of_le hle hy).symm.trans ((condExp_congr_ae he.symm).trans ?_)
  rw [condExp_of_stronglyMeasurable (hle.trans hy) hgm hi]

section Transfer

variable {Δ : Type*} [MeasurableSpace Δ] {η : Measure Δ} [IsProbabilityMeasure η]
  {X Y : Ω → E} {U V : Δ → E}

/-- A conditional mean expressed as a measurable function of an observation
depends only on the joint law. -/
theorem transfer (hX : Measurable X) (hY : Measurable Y) (hU : Measurable U)
    (hV : Measurable V)
    (hlaw : μ.map (fun w => (X w, Y w)) = η.map (fun z => (U z, V z)))
    (hi : Integrable U η) {g : E → E} (hg : Measurable g)
    (hpost : η[U | obs V] =ᵐ[η] g ∘ V) :
    Integrable X μ ∧ μ[X | obs Y] =ᵐ[μ] g ∘ Y := by
  have hx := (hX.prodMk hY).aemeasurable (μ := μ)
  have hu := (hU.prodMk hV).aemeasurable (μ := η)
  have hi' (F : E × E → E) (hF : Measurable F) (h : Integrable (fun z => F (U z,V z)) η) :
      Integrable (fun w => F (X w,Y w)) μ := by
    have hv := (integrable_map_measure hF.aestronglyMeasurable hu).mpr h
    rw [← hlaw] at hv
    exact (integrable_map_measure hF.aestronglyMeasurable hx).mp hv
  have hix : Integrable X μ := hi' Prod.fst measurable_fst hi
  have hiy : Integrable (g ∘ Y) μ :=
    hi' (g ∘ Prod.snd) (hg.comp measurable_snd) (integrable_condExp.congr hpost)
  refine ⟨hix, (ae_eq_condExp_of_forall_setIntegral_eq hY.comap_le hix
    (fun _ _ _ => hiy.integrableOn) ?_
    (hg.comp (comap_measurable Y)).aestronglyMeasurable).symm⟩
  rintro _ ⟨s,hs,rfl⟩ _
  have he (F : E × E → E) (hF : Measurable F) :
      (∫ w in Y ⁻¹' s, F (X w,Y w) ∂μ) = ∫ z in V ⁻¹' s, F (U z,V z) ∂η := by
    have h := setIntegral_map (measurable_snd hs) hF.aestronglyMeasurable hx
    rw [hlaw] at h
    exact h.symm.trans (setIntegral_map (measurable_snd hs) hF.aestronglyMeasurable hu)
  exact (he (g ∘ Prod.snd) (hg.comp measurable_snd)).trans
    ((integral_congr_ae (hpost.symm.filter_mono (ae_restrict_le))).trans
    ((setIntegral_condExp hV.comap_le hi (show MeasurableSet[obs V] (V ⁻¹' s) from
      ⟨s,hs,rfl⟩)).trans (he Prod.fst measurable_fst).symm))

end Transfer


section Canonical


/-- Fubini identifies the residual moment in the experiment with the
finite sum defining the entries of the matrix derivative. -/
theorem error_moment (hp : ∀ i, 0 < ρ.real {i}) (a : K → E) (u v : K → ℝ) :
    (∫ z, (u z.1 - MatrixMI.estimate (fun i => ρ.real {i}) a u (output a z)) *
      (v z.1 - MatrixMI.estimate (fun i => ρ.real {i}) a v (output a z)) ∂ρ.prod (stdGaussian E)) =
      MatrixMI.errorMoment (fun i => ρ.real {i}) a u v := by
  have h (w : K → ℝ) :
      MemLp (fun z => w z.1 - MatrixMI.estimate (fun i => ρ.real {i}) a w (output a z)) 2
        (ρ.prod (stdGaussian E)) := by
    refine MemLp.of_bound (((measurable_of_countable w).comp measurable_fst).sub
      ((MatrixMI.estimate_continuous hp a w).measurable.comp
        (output_meas a))).aestronglyMeasurable
      ((∑ i, ‖w i‖) + ∑ i, ‖w i‖) (ae_of_all _ fun z => ?_)
    exact (norm_sub_le _ _).trans (add_le_add
      (Finset.single_le_sum (f := fun i => ‖w i‖) (fun i _ => norm_nonneg _) (Finset.mem_univ z.1))
      (MatrixMI.estimate_bound hp a w _))
  have hi := (h u).integrable_mul (h v)
  refine (integral_prod _ hi).trans ?_
  rw [integral_fintype hi.integral_prod_left]
  rfl

variable {n : Type*} [Fintype n]

omit [MeasurableSpace K] [MeasurableSingletonClass K] [Nonempty K] in
theorem coord (q : K → ℝ) (A : Vec n →L[ℝ] Vec n) (t : K → Vec n) (y : Vec n) (k : n) :
    mean q A t (A.adjoint y) k = MatrixMI.estimate q (A ∘ t) (fun i => t i k) y := by
  rw [mean_eq]
  change EuclideanSpace.proj (𝕜 := ℝ) k (∑ i, MatrixMI.posterior q (A ∘ t) y i • t i) = _
  rw [map_sum]
  rfl

end Canonical


section Entries

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [IsProbabilityMeasure μ] in
/-- Every residual product is determined by the joint input and
information statistic law, even when the channel matrix has a kernel. -/
theorem error_eq (hp : ∀ i, 0 < ρ.real {i}) (t : K → Vec n)
    (B : Matrix n n ℝ) (X Y : Ω → Vec n) (hX : Measurable X) (hY : Measurable Y)
    (hlaw : let A := Matrix.toEuclideanCLM (𝕜 := ℝ) B
            μ.map (fun w => (X w, Y w)) = (ρ.prod (stdGaussian (Vec n))).map
              (fun z => (t z.1, (A.adjoint ∘ output (A ∘ t)) z))) (k l : n) :
    let A := Matrix.toEuclideanCLM (𝕜 := ℝ) B
    let g := mean (fun i => ρ.real {i}) A t
    (∫ w, (X w - g (Y w)) k * (X w - g (Y w)) l ∂μ) =
      MatrixMI.errorMatrix (fun i => ρ.real {i}) B (fun i => (t i).ofLp) k l := by
  intro A g
  let F : Vec n × Vec n → ℝ := fun z => (z.1 - g z.2) k * (z.1 - g z.2) l
  have hg : Measurable g := mean_meas _ _ _
  have hF : Measurable F := by
    have hm := (measurable_fst (β := Vec n)).sub (hg.comp measurable_snd)
    exact ((EuclideanSpace.proj (𝕜 := ℝ) k).measurable.comp hm).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) l).measurable.comp hm)
  have hz : Measurable (fun z : K × Vec n => (t z.1, (A.adjoint ∘ output (A ∘ t)) z)) :=
    ((measurable_of_countable t).comp measurable_fst).prodMk
      (A.adjoint.measurable.comp (output_meas _))
  have h := integral_map ((hX.prodMk hY).aemeasurable (μ := μ)) hF.aestronglyMeasurable
  rw [hlaw] at h
  rw [MatrixMI.errorMatrix_eq hp]
  refine h.symm.trans ((integral_map hz.aemeasurable hF.aestronglyMeasurable).trans ?_)
  refine Eq.trans ?_ (error_moment hp (A ∘ t) (fun i => t i k) (fun i => t i l))
  apply integral_congr_ae
  filter_upwards with z
  simp only [F, g, Function.comp_apply, PiLp.sub_apply, coord]

end Entries


section Blocks

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The Gram matrix of the blockwise L² residuals is the partial trace of
the full error matrix. The trace is a sum, with no dimension normalization. -/
theorem gram_eq (hp : ∀ i, 0 < ρ.real {i}) (t : K → Vec (I × J))
    (B : Matrix (I × J) (I × J) ℝ)
    (X Y : Ω → Vec (I × J)) (hX : Measurable X) (hY : Measurable Y)
    (hlaw : let A := Matrix.toEuclideanCLM (𝕜 := ℝ) B
            μ.map (fun w => (X w, Y w)) = (ρ.prod (stdGaussian (Vec (I × J)))).map
              (fun z => (t z.1, (A.adjoint ∘ output (A ∘ t)) z)))
    (T : I → Ω →₂[μ] Vec J)
    (hT : ∀ i, ⇑(T i) =ᵐ[μ] fun w => blockProj J i (X w)) :
    Matrix.gram ℝ (T - Martingale.posterior hY.comap_le T) =
      Observation.blockTrace
        (MatrixMI.errorMatrix (fun i => ρ.real {i}) B (fun i => (t i).ofLp)) := by
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) B
  let g := mean (fun i => ρ.real {i}) A t
  have hi : Integrable (fun z => t z.1) (ρ.prod (stdGaussian (Vec (I × J)))) :=
    Integrable.of_bound ((measurable_of_countable t).comp measurable_fst).aestronglyMeasurable
      (∑ i, ‖t i‖) (ae_of_all _ fun z =>
        Finset.single_le_sum (f := fun i => ‖t i‖) (fun i _ => norm_nonneg _) (Finset.mem_univ z.1))
  have hm := transfer hX hY ((measurable_of_countable t).comp measurable_fst)
    (A.adjoint.measurable.comp (output_meas (A ∘ t))) hlaw hi
    (mean_meas _ A t) (white_mean hp A t)
  have hr (i : I) : ⇑((T - Martingale.posterior hY.comap_le T) i) =ᵐ[μ]
      fun w => blockProj J i (X w - g (Y w)) := by
    have hc := (blockProj J i).comp_condExp_comm (m := obs Y) hm.1
    have hpost := (project_ae hY.comap_le (T i)).trans
      ((condExp_congr_ae (hT i)).trans hc.symm)
    change ⇑(T i - Martingale.project hY.comap_le (T i)) =ᵐ[μ] _
    refine (Lp.coeFn_sub _ _).trans ?_
    filter_upwards [hT i, hpost, hm.2] with w h1 h2 h3
    rw [Pi.sub_apply, h1, h2, Function.comp_apply, h3, map_sub]
    rfl
  ext i k
  rw [Observation.gram_L2 _ _ hr i k, Observation.blockTrace, Matrix.of_apply]
  exact Finset.sum_congr rfl fun j _ => error_eq hp t B X Y hX hY hlaw (i,j) (k,j)

open scoped MatrixOrder in
/-- Residual identity for the Gaussian information observation with any
positive semidefinite precision and a finite input law. -/
theorem block_gram (hp : ∀ i, 0 < ρ.real {i}) (t : K → Vec (I × J))
    {H : Matrix I I ℝ} (hH : H.PosSemidef)
    (X Y : Ω → Vec (I × J)) (hX : Measurable X) (hY : Measurable Y)
    (hlaw : μ.map (fun w => (X w, Y w)) =
      ((ρ.map t).prod (multivariateGaussian 0 (block J H))).map
        (fun z => (z.1, Observation.read (block J H) z.1 z.2)))
    (T : I → Ω →₂[μ] Vec J)
    (hT : ∀ i, ⇑(T i) =ᵐ[μ] fun w => blockProj J i (X w)) :
    Matrix.gram ℝ (T - Martingale.posterior hY.comap_le T) =
      Observation.blockTrace (MatrixMI.errorMatrix (fun i => ρ.real {i})
        (block J (CFC.sqrt H)) (fun i => (t i).ofLp)) :=
  gram_eq hp t (block J (CFC.sqrt H)) X Y hX hY
    (hlaw.trans (block_joint_law ρ t (measurable_of_countable t) hH)) T hT

end Blocks

end
end TIN.ResidualGram
