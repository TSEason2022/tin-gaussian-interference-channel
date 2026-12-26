import TIN.Martingale
import TIN.Observation
import TIN.MatrixMI
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Conditional

/-!
# Posterior sufficiency for a Gaussian matrix increment

The old observation decomposes into a linear function of the new observation
and a Gaussian residual independent of both input and new observation.
Both Grams and their increment may be singular, and the prior is arbitrary.
The L² posterior identities are applied to the block gradient argument.
A separate finite-input result identifies the normalized likelihood in
MatrixMI as an actual conditional probability given either the white
observation Y or its information statistic AᵀY.
-/

namespace TIN.Posterior
open ProbabilityTheory MeasureTheory MeasurableSpace Set Filter
open scoped RealInnerProductSpace

noncomputable section

variable {Ω E : Type*} {m₁ m₂ m₃ m : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ]

private def rectangles (s t : MeasurableSpace Ω) : Set (Set Ω) :=
  {u | ∃ a b, MeasurableSet[s] a ∧ MeasurableSet[t] b ∧ a ∩ b = u}

private theorem rectangles_pi (s t : MeasurableSpace Ω) : IsPiSystem (rectangles s t) := by
  rintro _ ⟨a,b,ha,hb,rfl⟩ _ ⟨c,d,hc,hd,rfl⟩ _
  exact ⟨a ∩ c, b ∩ d, ha.inter hc, hb.inter hd, by ext; simp; tauto⟩

private theorem rectangles_generate (s t : MeasurableSpace Ω) :
    s ⊔ t = generateFrom (rectangles s t) := by
  apply le_antisymm
  · refine sup_le (fun a ha => measurableSet_generateFrom ?_)
      (fun b hb => measurableSet_generateFrom ?_)
    · exact ⟨a, univ, ha, .univ, inter_univ _⟩
    · exact ⟨univ, b, .univ, hb, univ_inter _⟩
  · apply generateFrom_le
    rintro _ ⟨a,b,ha,hb,rfl⟩
    exact (show MeasurableSet[s ⊔ t] a from (le_sup_left : s ≤ s ⊔ t) _ ha).inter
      ((le_sup_right : t ≤ s ⊔ t) _ hb)

/-- Separate the residual from both coordinates of an independent input/noise pair. -/
theorem regroup (h₁ : m₁ ≤ m) (h₂ : m₂ ≤ m) (h₃ : m₃ ≤ m)
    (h : Indep m₁ (m₂ ⊔ m₃) μ) (h' : Indep m₂ m₃ μ) : Indep (m₁ ⊔ m₂) m₃ μ := by
  refine IndepSets.indep (sup_le h₁ h₂) h₃ (rectangles_pi _ _)
    (@isPiSystem_measurableSet Ω m₃)
    (rectangles_generate _ _) (@generateFrom_measurableSet Ω m₃).symm ?_
  rw [IndepSets_iff]
  rintro _ c ⟨a,b,ha,hb,rfl⟩ hc
  have hb' : MeasurableSet[m₂ ⊔ m₃] b := (le_sup_left : m₂ ≤ m₂ ⊔ m₃) _ hb
  have hc' : MeasurableSet[m₂ ⊔ m₃] c := (le_sup_right : m₃ ≤ m₂ ⊔ m₃) _ hc
  rw [Indep_iff] at h h'
  rw [inter_assoc, h _ _ ha (hb'.inter hc'), h _ _ ha hb', h' _ _ hb hc, mul_assoc]

section Integration
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem rectangle_integral {f : Ω → E} (h₂ : m₂ ≤ m) (h₃ : m₃ ≤ m)
    (hind : Indep m₂ m₃ μ) (hf : Integrable f μ) (hfm : StronglyMeasurable[m₂] f)
    {a b : Set Ω} (ha : MeasurableSet[m₃] a) (hb : MeasurableSet[m₂] b) :
    ∫ ω in a ∩ b, f ω ∂μ = μ.real a • ∫ ω in b, f ω ∂μ := by
  have h := condExp_indep_eq h₂ h₃ (hfm.indicator hb) hind
  rw [← setIntegral_indicator (h₂ _ hb),
    ← setIntegral_condExp h₃ (hf.indicator (h₂ _ hb)) ha,
    integral_congr_ae (ae_restrict_of_ae h), setIntegral_const, integral_indicator (h₂ _ hb)]

/-- Observing an independent residual does not improve the posterior of
any integrable statistic of the input. This uses the full joint independence
of the residual from input and new observation. -/
theorem condExp_sup {f : Ω → E} (h₁ : m₁ ≤ m) (h₂ : m₂ ≤ m) (h₃ : m₃ ≤ m)
    (hind : Indep (m₁ ⊔ m₂) m₃ μ) (hf : Integrable f μ) (hfm : StronglyMeasurable[m₁] f) :
    μ[f | m₃ ⊔ m₂] =ᵐ[μ] μ[f | m₂] := by
  have h32 := sup_le h₃ h₂
  have h12 := sup_le h₁ h₂
  have hg : Integrable (μ[f | m₂]) μ := integrable_condExp
  have hgm : StronglyMeasurable[m₂] (μ[f | m₂]) := stronglyMeasurable_condExp
  refine (ae_eq_condExp_of_forall_setIntegral_eq (g := μ[f | m₂]) h32 hf (fun _ _ _ => hg.integrableOn)
    (fun s hs _ => ?_) (hgm.mono (le_sup_right : m₂ ≤ m₃ ⊔ m₂)).aestronglyMeasurable).symm
  refine induction_on_inter (C := fun t _ => ∫ x in t, μ[f | m₂] x ∂μ = ∫ x in t, f x ∂μ)
    (rectangles_generate _ _) (rectangles_pi _ _) (by simp) ?_ ?_ ?_ s hs
  · rintro _ ⟨a,b,ha,hb,rfl⟩
    have hb' : MeasurableSet[m₁ ⊔ m₂] b := (le_sup_right : m₂ ≤ m₁ ⊔ m₂) _ hb
    rw [rectangle_integral h12 h₃ hind hg (hgm.mono le_sup_right) ha hb',
      rectangle_integral h12 h₃ hind hf (hfm.mono le_sup_left) ha hb', setIntegral_condExp h₂ hf hb]
  · intro t ht ih
    rw [setIntegral_compl (h32 _ ht) hg, setIntegral_compl (h32 _ ht) hf, integral_condExp h₂, ih]
  · intro u hd hu ih
    rw [integral_iUnion (fun i => h32 _ (hu i)) hd hg.integrableOn,
      integral_iUnion (fun i => h32 _ (hu i)) hd hf.integrableOn]
    exact tsum_congr ih

end Integration

section Lifting

variable {Δ X Y : Type*} [MeasurableSpace Δ] [MeasurableSpace X] [MeasurableSpace Y]
  {ν : Measure Δ} [IsProbabilityMeasure ν] {S : Δ → X} {W : Δ → Y}

private theorem lift_snd (μ : Measure Ω) [IsProbabilityMeasure μ] (hS : Measurable S)
    (hW : Measurable W) (h : IndepFun S W ν) :
    IndepFun (S ∘ Prod.snd) (W ∘ Prod.snd) (μ.prod ν) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have eq (a : Set Δ) (ha : MeasurableSet a) : (μ.prod ν) (Prod.snd ⁻¹' a) = ν a := by
    rw [← Measure.map_apply measurable_snd ha, Measure.map_snd_prod, measure_univ, one_smul]
  rw [preimage_comp, preimage_comp, ← preimage_inter, eq _ ((hS hs).inter (hW ht)),
    eq _ (hS hs), eq _ (hW ht)]
  exact h.measure_inter_preimage_eq_mul _ _ hs ht

theorem independent_pair (μ : Measure Ω) [IsProbabilityMeasure μ] (hS : Measurable S)
    (hW : Measurable W) (h : IndepFun S W ν) :
    IndepFun (fun p : Ω × Δ => (p.1, S p.2)) (W ∘ Prod.snd) (μ.prod ν) := by
  have h0 : IndepFun (Prod.fst : Ω × Δ → Ω) (fun p => (S p.2, W p.2)) (μ.prod ν) :=
    indepFun_prod measurable_id (hS.prodMk hW)
  change Indep (MeasurableSpace.comap Prod.fst m)
    (MeasurableSpace.comap (fun p : Ω × Δ => (S p.2, W p.2)) _) _ at h0
  change Indep (MeasurableSpace.comap (fun p : Ω × Δ => (p.1, S p.2)) _)
    (MeasurableSpace.comap (W ∘ Prod.snd) _) _
  erw [comap_prodMk (fun p : Ω × Δ => S p.2) (fun p => W p.2)] at h0
  erw [comap_prodMk Prod.fst (fun p : Ω × Δ => S p.2)]
  exact regroup measurable_fst.comap_le (hS.comp measurable_snd).comap_le
    (hW.comp measurable_snd).comap_le h0 (lift_snd μ hS hW h)

end Lifting

/-- Sufficiency expressed as the factorization of conditional event probabilities. -/
theorem condIndep_of_posterior [StandardBorelSpace Ω]
    (h₁ : m₁ ≤ m) (h₂ : m₂ ≤ m) (h₃ : m₃ ≤ m)
    (hp : ∀ a, MeasurableSet[m₁] a →
      μ[a.indicator (1 : Ω → ℝ) | m₃ ⊔ m₂] =ᵐ[μ] μ[a.indicator (1 : Ω → ℝ) | m₂]) :
    CondIndep m₂ m₁ m₃ h₂ μ := by
  rw [condIndep_iff _ _ _ _ h₁ h₃]
  intro a b ha hb
  let f := a.indicator (1 : Ω → ℝ)
  let g := b.indicator (1 : Ω → ℝ)
  have hf : Integrable f μ := (integrable_const (1 : ℝ)).indicator (h₁ _ ha)
  have hg : Integrable g μ := (integrable_const (1 : ℝ)).indicator (h₃ _ hb)
  have hfg : Integrable (f * g) μ := by
    unfold f g
    rw [← inter_indicator_one]
    exact (integrable_const (1 : ℝ)).indicator ((h₁ _ ha).inter (h₃ _ hb))
  have hm : StronglyMeasurable[m₃ ⊔ m₂] g :=
    stronglyMeasurable_const.indicator ((le_sup_left : m₃ ≤ m₃ ⊔ m₂) _ hb)
  have hi : Integrable (μ[f | m₂] * g) μ := by
    have he : μ[f | m₂] * g = b.indicator (μ[f | m₂]) := by
      ext x
      by_cases hx : x ∈ b <;> simp [g, hx]
    rw [he]
    exact integrable_condExp.indicator (h₃ _ hb)
  rw [show (fun ω : Ω => (1 : ℝ)) = 1 from rfl, inter_indicator_one]
  calc
    μ[f * g | m₂] =ᵐ[μ] μ[μ[f * g | m₃ ⊔ m₂] | m₂] :=
      (condExp_condExp_of_le le_sup_right (sup_le h₃ h₂)).symm
    _ =ᵐ[μ] μ[μ[f | m₂] * g | m₂] :=
      condExp_congr_ae ((condExp_mul_of_stronglyMeasurable_right hm hfg hf).trans
        ((hp a ha).mul EventuallyEq.rfl))
    _ =ᵐ[μ] μ[f | m₂] * μ[g | m₂] :=
      condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp hi hg

section L2
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Identify the L² projection used in Martingale with ordinary conditional expectation. -/
theorem project_ae (hm : m₁ ≤ m) (X : Ω →₂[μ] E) :
    Martingale.project hm X =ᵐ[μ] μ[(X : Ω → E) | m₁] := by
  have he := MemLp.condExpL2_ae_eq_condExp (𝕜 := ℝ) hm (Lp.memLp X)
  rw [Lp.toLp_coeFn] at he
  exact he

end L2

abbrev obs {X : Type*} [MeasurableSpace X] (f : Ω → X) :=
  MeasurableSpace.comap f inferInstance

section Gaussian
open TIN.Observation Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Vec (ι : Type*) [Fintype ι] := EuclideanSpace ℝ ι
abbrev Sample (ι : Type*) [Fintype ι] := Vec ι × (Vec ι × Vec ι)

def old (H : Matrix ι ι ℝ) (p : Sample ι) : Vec ι := read H p.1 p.2.1
def new (H' : Matrix ι ι ℝ) (p : Sample ι) : Vec ι := read H' p.1 (total p.2)

theorem old_meas (H : Matrix ι ι ℝ) : Measurable (old H) := by
  unfold old Observation.read
  fun_prop

theorem new_meas (H' : Matrix ι ι ℝ) : Measurable (new H') := by
  unfold new Observation.read total
  fun_prop

variable {H H' : Matrix ι ι ℝ} {ν : Measure (Vec ι)} [IsProbabilityMeasure ν]

/-- The paired observations generate the same sigma algebra as the new
observation paired with the independent Gaussian residual. -/
theorem join_eq (A : Vec ι →L[ℝ] Vec ι) (W : Sample ι → Vec ι)
    (split : old H = fun p => A (new H' p) + W p) :
    obs (old H) ⊔ obs (new H') = obs W ⊔ obs (new H') := by
  have back : W = fun p => old H p - A (new H' p) := by
    rw [split]
    funext p
    exact (add_sub_cancel_left _ _).symm
  have measurableA (X : Sample ι → Vec ι) : Measurable[obs X ⊔ obs (new H')] (A ∘ new H') :=
    A.continuous.measurable.comp
      ((comap_measurable (new H')).mono (le_sup_right : obs (new H') ≤ obs X ⊔ obs (new H')) le_rfl)
  have meas (X : Sample ι → Vec ι) : Measurable[obs X ⊔ obs (new H')] X :=
    (comap_measurable X).mono le_sup_left le_rfl
  apply le_antisymm
  · apply sup_le _ le_sup_right
    rw [split]
    exact ((measurableA W).add (meas W)).comap_le
  · apply sup_le _ le_sup_right
    change obs W ≤ _
    rw [back]
    exact ((meas (old H)).sub (measurableA (old H))).comap_le

/-- Lift the independent residual past the arbitrary prior, then compose
the total noise and the input with the Gaussian channel map. -/
theorem residual_joint (ν : Measure (Vec ι)) [IsProbabilityMeasure ν]
    {W : Vec ι × Vec ι → Vec ι} (hW : Measurable W)
    (hi : IndepFun W total (noisePair H H')) :
    Indep (obs (Prod.fst : Sample ι → Vec ι) ⊔ obs (new H'))
      (obs (W ∘ Prod.snd : Sample ι → Vec ι)) (ν.prod (noisePair H H')) := by
  have h := independent_pair ν measurable_total hW hi.symm
  have ha : Measurable (fun p : Vec ι × Vec ι => (p.1, read H' p.1 p.2)) := by
    unfold Observation.read
    fun_prop
  have h' : IndepFun (fun p : Sample ι => (p.1, new H' p)) (W ∘ Prod.snd)
      (ν.prod (noisePair H H')) := h.comp ha measurable_id
  unfold obs
  erw [← comap_prodMk Prod.fst (new H')]
  exact h'

/-- Sufficiency for every integrable input statistic, for any input law
independent of the Gaussian noises. -/
theorem sufficient [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hH : H.PosSemidef) (hle : H ≤ H')
    {f : Sample ι → E} (hf : Integrable f (ν.prod (noisePair H H')))
    (hm : StronglyMeasurable[obs (Prod.fst : Sample ι → Vec ι)] f) :
    (ν.prod (noisePair H H'))[f | obs (old H) ⊔ obs (new H')] =ᵐ[ν.prod (noisePair H H')]
      (ν.prod (noisePair H H'))[f | obs (new H')] := by
  obtain ⟨A, W, hW, hi, he⟩ := Observation.regression hH hle
  rw [join_eq A (W ∘ Prod.snd) (funext fun p => he p.1 p.2)]
  exact condExp_sup measurable_fst.comap_le (new_meas H').comap_le
    (hW.comp measurable_snd).comap_le (residual_joint ν hW hi) hf hm

/-- T and the old observation are conditionally independent given the new observation. -/
theorem gaussian_condIndep (ν : Measure (Vec ι)) [IsProbabilityMeasure ν]
    (hH : H.PosSemidef) (hle : H ≤ H') :
    CondIndep (obs (new H')) (obs (Prod.fst : Sample ι → Vec ι)) (obs (old H))
      (new_meas H').comap_le (ν.prod (noisePair H H')) := by
  refine condIndep_of_posterior measurable_fst.comap_le (new_meas H').comap_le
    (old_meas H).comap_le ?_
  intro a ha
  exact sufficient hH hle ((integrable_const (1 : ℝ)).indicator
    (measurable_fst.comap_le _ ha)) (stronglyMeasurable_const.indicator ha)

def fresh (p : Sample ι) : Vec ι := p.2.2

omit [DecidableEq ι] in
theorem fresh_meas : Measurable (fresh (ι := ι)) := measurable_snd.comp measurable_snd

/-- The increment noise is independent of the earlier observation. -/
theorem fresh_independent (ν : Measure (Vec ι)) [IsProbabilityMeasure ν]
    (H H' : Matrix ι ι ℝ) :
    IndepFun fresh (old H) (ν.prod (noisePair H H')) := by
  exact ((Observation.increment_indep ν H H').comp measurable_snd measurable_id).symm

theorem fresh_law (ν : Measure (Vec ι)) [IsProbabilityMeasure ν] (H H' : Matrix ι ι ℝ) :
    (ν.prod (noisePair H H')).map fresh = multivariateGaussian 0 (H'-H) := by
  exact Observation.map_increment ν H H'

/-- A linear block of the fresh noise has zero conditional mean. -/
theorem fresh_mean [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ν : Measure (Vec ι)) [IsProbabilityMeasure ν] (H H' : Matrix ι ι ℝ)
    (B : Vec ι →L[ℝ] E) :
    (ν.prod (noisePair H H'))[fun p => B (fresh p) | obs (old H)] =ᵐ[ν.prod (noisePair H H')]
      (fun _ => 0) := by
  have hm : StronglyMeasurable[obs (fresh (ι := ι))] (fun p => B (fresh p)) :=
    B.continuous.comp_stronglyMeasurable (comap_measurable fresh).stronglyMeasurable
  have hc := condExp_indep_eq fresh_meas.comap_le (old_meas H).comap_le hm
    (show Indep _ _ _ from fresh_independent ν H H')
  have hi : Integrable fresh (ν.prod (noisePair H H')) := by
    change Integrable (id ∘ fresh (ι := ι)) (ν.prod (noisePair H H'))
    rw [← integrable_map_measure (μ := ν.prod (noisePair H H')) (f := fresh (ι := ι))
        (g := id) (by fun_prop) fresh_meas.aemeasurable,
      fresh_law]
    exact IsGaussian.integrable_id
  have hz : ∫ p, fresh p ∂ν.prod (noisePair H H') = 0 := by
    change ∫ p, id (fresh p) ∂ν.prod (noisePair H H') = 0
    rw [← integral_map fresh_meas.aemeasurable (by fun_prop), fresh_law]
    exact integral_id_multivariateGaussian'
  rw [B.integral_comp_comm hi, hz, map_zero] at hc
  exact hc

section Blocks
variable {I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Exactly the sufficiency hypothesis of Martingale.estimate_martingale.
Blocks can be any square-integrable functions of the original input. -/
theorem posterior_joint (hH : H.PosSemidef) (hle : H ≤ H')
    (T : I → Sample ι →₂[ν.prod (noisePair H H')] E)
    (hT : ∀ i, AEStronglyMeasurable[obs (Prod.fst : Sample ι → Vec ι)] (T i)
      (ν.prod (noisePair H H'))) :
    Martingale.posterior (sup_le (old_meas H).comap_le (new_meas H').comap_le) T =
      Martingale.posterior (new_meas H').comap_le T := by
  funext i
  apply Lp.ext
  have hrep := hT i
  have hint := (Lp.memLp (T i)).integrable one_le_two
  refine (project_ae _ (T i)).trans ((condExp_congr_ae hrep.ae_eq_mk).trans ?_)
  refine (sufficient hH hle (hint.congr hrep.ae_eq_mk) hrep.stronglyMeasurable_mk).trans ?_
  exact (condExp_congr_ae hrep.ae_eq_mk.symm).trans (project_ae _ (T i)).symm

/-- The two observation sigma algebras need not be ordered, yet the tower
identity holds for every square-integrable input block. -/
theorem posterior_tower (hH : H.PosSemidef) (hle : H ≤ H')
    (T : I → Sample ι →₂[ν.prod (noisePair H H')] E)
    (hT : ∀ i, AEStronglyMeasurable[obs (Prod.fst : Sample ι → Vec ι)] (T i)
      (ν.prod (noisePair H H'))) :
    Martingale.posterior (old_meas H).comap_le
      (Martingale.posterior (new_meas H').comap_le T) =
      Martingale.posterior (old_meas H).comap_le T := by
  rw [← posterior_joint hH hle T hT]
  exact Martingale.tower _ _ le_sup_left T

/-- The zero-noise projection in the martingale step, for arbitrary linear
blocks of the increment noise. -/
theorem posterior_fresh
    (N : I → Sample ι →₂[ν.prod (noisePair H H')] E) (B : I → Vec ι →L[ℝ] E)
    (hN : ∀ i, N i =ᵐ[ν.prod (noisePair H H')] fun p => B i (fresh p)) :
    Martingale.posterior (old_meas H).comap_le N = 0 := by
  funext i
  apply Lp.ext
  refine (project_ae _ (N i)).trans ((condExp_congr_ae (hN i)).trans ?_)
  exact (fresh_mean ν H H' (B i)).trans (Lp.coeFn_zero _ _ _).symm

/-- Apply the Gaussian sufficiency and fresh-noise results to the block
gradient increment. A and A' act on user indices. H and H' are their
lifts to the coordinate space. The gradient representations and block
observation identity are explicit inputs. -/
theorem gradient_order [Fintype I]
    (hH : H.PosSemidef) (hle : H ≤ H')
    (P A A' G G' : Matrix I I ℝ)
    (T R R' N : I → Sample ι →₂[ν.prod (noisePair H H')] E)
    (hT : ∀ i, AEStronglyMeasurable[obs (Prod.fst : Sample ι → Vec ι)] (T i)
      (ν.prod (noisePair H H')))
    (hR : ∀ i, AEStronglyMeasurable[obs (old H)] (R i) (ν.prod (noisePair H H')))
    (B : I → Vec ι →L[ℝ] E)
    (hN : ∀ i, N i =ᵐ[ν.prod (noisePair H H')] fun p => B i (fresh p))
    (hc : R' = R + Martingale.act (A' - A) T + N)
    (hg : (2 : ℝ) • G = Matrix.gram ℝ
      (Martingale.estimate P A (Martingale.posterior (old_meas H).comap_le T) R))
    (hg' : (2 : ℝ) • G' = Matrix.gram ℝ
      (Martingale.estimate P A' (Martingale.posterior (new_meas H').comap_le T) R')) :
    G ≤ G' :=
  (Martingale.gradient_increment (old_meas H).comap_le (new_meas H').comap_le
    P A A' G G' T R R' N hR (posterior_fresh N B hN) hc (posterior_joint hH hle T hT) hg hg').2

end Blocks
end Gaussian

section Finite
open TIN.MatrixMI
variable {J : Type*} [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {p : J → ℝ}

/-- Posterior probabilities integrated over any measurable output event
recover the true joint probabilities of the input atom and that event. -/
theorem posterior_event (hp : ∀ i, 0 < p i) (a : J → E) (i : J)
    (s : Set E) (hs : MeasurableSet s) :
    (∑ j, p j * ∫ z, posterior p a (z + a j) i * s.indicator 1 (z + a j) ∂stdGaussian E) =
    p i * ∫ z, s.indicator (1 : E → ℝ) (z + a i) ∂stdGaussian E := by
  simp_rw [exchange p a _ i (s.indicator 1)]
  rw [← Finset.mul_sum]
  have hi (j : J) : Integrable
      (fun z => posterior p a (z + a i) j * s.indicator 1 (z + a i)) (stdGaussian E) := by
    have he : (fun z => posterior p a (z + a i) j * s.indicator 1 (z + a i)) =
        ((fun z => z + a i) ⁻¹' s).indicator (fun z => posterior p a (z + a i) j) := by
      funext z
      by_cases h : z + a i ∈ s <;> simp [h]
    rw [he]
    exact (posterior_integrable hp a i j).indicator ((measurable_id.add_const (a i)) hs)
  rw [← integral_finsetSum _ (fun j _ => hi j)]
  simp only [← Finset.sum_mul, posterior_sum hp, one_mul]

variable [MeasurableSpace J] [MeasurableSingletonClass J] {ν : Measure J}
  [IsProbabilityMeasure ν]

def output (a : J → E) (q : J × E) : E := q.2 + a q.1

omit [Fintype J] [Nonempty J] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem output_meas [Countable J] [SecondCountableTopology E] (a : J → E) :
    Measurable (output a) :=
  measurable_snd.add ((measurable_of_countable a).comp measurable_fst)

omit [Nonempty J] [IsProbabilityMeasure ν] in
private theorem output_event (a : J → E) {s : Set E} (hs : MeasurableSet s)
    {F : J × E → ℝ} (hf : Integrable F (ν.prod (stdGaussian E))) :
    (∫ q in (output a) ⁻¹' s, F q ∂ν.prod (stdGaussian E)) =
      ∑ j, ν.real {j} * ∫ z, F (j,z) * s.indicator 1 (z + a j) ∂stdGaussian E := by
  have h := output_meas a hs
  rw [← integral_indicator h, integral_prod _ (hf.indicator h),
    integral_fintype (hf.indicator h).integral_prod_left]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_eq_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases hz : z + a j ∈ s <;> simp [output, hz]

/-- For the actual prior × white Gaussian experiment the formula in
MatrixMI.posterior is a version of the conditional probability of atom i. -/
theorem posterior_atom (a : J → E) (hp : ∀ i, 0 < ν.real {i}) (i : J) :
    (fun q => posterior (fun j => ν.real {j}) a (output a q) i) =ᵐ[ν.prod (stdGaussian E)]
      (ν.prod (stdGaussian E))[(Prod.fst ⁻¹' {i}).indicator (1 : J × E → ℝ) | obs (output a)] := by
  have ho := output_meas a
  have hf : Integrable ((Prod.fst ⁻¹' {i}).indicator (1 : J × E → ℝ))
      (ν.prod (stdGaussian E)) :=
    (integrable_const (1 : ℝ)).indicator (measurable_fst (measurableSet_singleton _))
  let g := fun q => posterior (fun j => ν.real {j}) a (output a q) i
  have hgm : StronglyMeasurable[obs (output a)] g :=
    ((posterior_continuous hp a i).measurable.comp (comap_measurable _)).stronglyMeasurable
  have hg : Integrable g (ν.prod (stdGaussian E)) := by
    refine Integrable.of_bound (hgm.mono ho.comap_le).aestronglyMeasurable 1
      (ae_of_all _ fun q => ?_)
    rw [Real.norm_of_nonneg (posterior_nonneg hp a (output a q) i)]
    exact posterior_le_one hp a _ i
  refine ae_eq_condExp_of_forall_setIntegral_eq ho.comap_le hf (fun _ _ _ => hg.integrableOn)
    ?_ hgm.aestronglyMeasurable
  rintro _ ⟨s, hs, rfl⟩ _
  rw [output_event a hs hg, output_event a hs hf]
  symm
  rw [Finset.sum_eq_single i]
  · simpa [g, output] using (posterior_event hp a i s hs).symm
  · intro j _ hj
    simp [hj]
  · simp

/-- The conditional mean of any vector assigned to the atom is precisely
the weighted sum with the Gaussian posterior probabilities. -/
theorem posterior_mean {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (a : J → E) (hp : ∀ i, 0 < ν.real {i}) (t : J → F) :
    (fun q => ∑ i, posterior (fun j => ν.real {j}) a (output a q) i • t i)
      =ᵐ[ν.prod (stdGaussian E)]
      (ν.prod (stdGaussian E))[fun q => t q.1 | obs (output a)] := by
  classical
  let M := ν.prod (stdGaussian E)
  let X := fun i : J => (Prod.fst ⁻¹' {i}).indicator (1 : J × E → ℝ)
  let L := fun i : J => (ContinuousLinearMap.id ℝ ℝ).smulRight (t i)
  have hi (i : J) : Integrable (X i) M :=
    (integrable_const (1 : ℝ)).indicator (measurable_fst (measurableSet_singleton _))
  have ht : (fun q : J × E => t q.1) = ∑ i, L i ∘ X i := by
    ext q
    rw [Finset.sum_apply, Finset.sum_eq_single q.1]
    · simp [L, X]
    · intro j _ hj
      simp [L, X, Ne.symm hj]
    · simp
  have hsum := condExp_finsetSum (s := Finset.univ) (f := fun i => L i ∘ X i)
    (fun i _ => (L i).integrable_comp (hi i)) (obs (output a))
  rw [ht]
  refine EventuallyEq.trans ?_ hsum.symm
  have hmany : ∀ᵐ q ∂M, ∀ i : J,
      posterior (fun j => ν.real {j}) a (output a q) i • t i =
        M[L i ∘ X i | obs (output a)] q := by
    rw [ae_all_iff]
    intro i
    filter_upwards [posterior_atom a hp i,
      (L i).comp_condExp_comm (m := obs (output a)) (hi i)] with q hq he
    rw [hq]
    exact he
  filter_upwards [hmany] with q hq
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hq i

/-- The common exp(−‖y‖²/2) factor cancels. The only statistic of y in
the remaining likelihood is Aᵀy, including when the Gram matrix is singular. -/
def score (p : J → ℝ) (A : E →L[ℝ] E) (t : J → E) (r : E) (i : J) : ℝ :=
  p i * Real.exp (⟪t i, r⟫ - ‖A (t i)‖ ^ 2 / 2)

def scorePosterior (p : J → ℝ) (A : E →L[ℝ] E) (t : J → E) (r : E) (i : J) : ℝ :=
  score p A t r i / ∑ j, score p A t r j

omit [MeasurableSpace J] [MeasurableSingletonClass J] [Nonempty J] [MeasurableSpace E]
    [BorelSpace E] in
theorem factor (p : J → ℝ) (A : E →L[ℝ] E) (t : J → E) (y : E) (i : J) :
    posterior p (A ∘ t) y i = scorePosterior p A t (A.adjoint y) i := by
  have eq (j : J) : p j * likelihood (y - (A ∘ t) j) =
      likelihood y * score p A t (A.adjoint y) j := by
    unfold score likelihood
    rw [Function.comp_apply, norm_sub_sq_real, ContinuousLinearMap.adjoint_inner_right,
      real_inner_comm (A (t j)) y, mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  simp only [posterior, mix, eq, ← Finset.mul_sum, scorePosterior]
  rw [mul_div_mul_left _ _ (likelihood_pos y).ne']

/-- The information-form observation has exactly the white-channel
posterior. This proof does not require an inverse for A. -/
theorem information_posterior (hp : ∀ i, 0 < ν.real {i}) (A : E →L[ℝ] E) (t : J → E) (i : J) :
    (ν.prod (stdGaussian E))[(Prod.fst ⁻¹' {i}).indicator (1 : J × E → ℝ) |
        obs (A.adjoint ∘ output (A ∘ t))] =ᵐ[ν.prod (stdGaussian E)]
      (fun q => posterior (fun j => ν.real {j}) (A ∘ t) (output (A ∘ t) q) i) := by
  let Y := output (A ∘ t)
  let R := A.adjoint ∘ Y
  let M := ν.prod (stdGaussian E)
  let F := (Prod.fst ⁻¹' {i}).indicator (1 : J × E → ℝ)
  let g := fun q => posterior (fun j => ν.real {j}) (A ∘ t) (Y q) i
  have hle : obs R ≤ obs Y :=
    (A.adjoint.measurable.comp (comap_measurable Y)).comap_le
  have hy := (output_meas (A ∘ t)).comap_le
  have hpost : g =ᵐ[M] M[F | obs Y] := posterior_atom _ hp i
  have hi : Integrable g M := integrable_condExp.congr hpost.symm
  have hm : StronglyMeasurable[obs R] g := by
    have he : g = fun q => scorePosterior (fun j => ν.real {j}) A t (R q) i :=
      funext fun q => factor _ _ _ _ _
    rw [he]
    have hscore : Measurable (fun r => scorePosterior (fun j => ν.real {j}) A t r i) := by
      unfold scorePosterior score
      fun_prop
    exact (hscore.comp (comap_measurable R)).stronglyMeasurable
  change M[F | obs R] =ᵐ[M] g
  refine (condExp_condExp_of_le hle hy).symm.trans ((condExp_congr_ae hpost.symm).trans ?_)
  rw [condExp_of_stronglyMeasurable (hle.trans hy) hm hi]

end Finite

section BlockApplication
open TIN.Observation
open scoped MatrixOrder

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

abbrev pairLaw (ν : Measure (Vec (I × J))) (A A' : Matrix I I ℝ) :=
  ν.prod (noisePair (block J A) (block J A'))

/-- In block coordinates the two Gram representations of the gradients
suffice. The noise projection, posterior sufficiency, observation increment,
and observability hypotheses are derived from the joint experiment. -/
theorem block_gradient_order (ν : Measure (Vec (I × J))) [IsProbabilityMeasure ν]
    {A A' : Matrix I I ℝ} (hA : A.PosSemidef) (hle : A ≤ A')
    (P G G' : Matrix I I ℝ)
    (T R R' N : I → Sample (I × J) →₂[pairLaw ν A A'] Vec J)
    (hT : ∀ i, T i =ᵐ[pairLaw ν A A'] fun p => blockProj J i p.1)
    (hR : ∀ i, R i =ᵐ[pairLaw ν A A'] fun p => blockProj J i (old (block J A) p))
    (hR' : ∀ i, R' i =ᵐ[pairLaw ν A A'] fun p => blockProj J i (new (block J A') p))
    (hN : ∀ i, N i =ᵐ[pairLaw ν A A'] fun p => blockProj J i (fresh p))
    (hg : (2 : ℝ) • G = Matrix.gram ℝ
      (Martingale.estimate P A (Martingale.posterior (old_meas (block J A)).comap_le T) R))
    (hg' : (2 : ℝ) • G' = Matrix.gram ℝ
      (Martingale.estimate P A' (Martingale.posterior (new_meas (block J A')).comap_le T) R')) :
    G ≤ G' := by
  have hc := read_increment_L2 A A' T R R' N Prod.fst Prod.snd hT hR hR' hN
  refine gradient_order (block_psd J hA) (block_mono J hle)
    P A A' G G' T R R' N ?_ ?_ (blockProj J) hN hc hg hg'
  · intro i
    exact ⟨_, (blockProj J i).continuous.comp_stronglyMeasurable
      (comap_measurable Prod.fst).stronglyMeasurable, hT i⟩
  · intro i
    exact ⟨_, (blockProj J i).continuous.comp_stronglyMeasurable
      (comap_measurable (old (block J A))).stronglyMeasurable, hR i⟩

open scoped Matrix.Norms.L2Operator in
theorem block_sqrt (J : Type*) [Fintype J] [DecidableEq J] {H : Matrix I I ℝ}
    (hH : H.PosSemidef) : CFC.sqrt (block J H) = block J (CFC.sqrt H) := by
  have h := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)
  have h' := block_psd J h
  apply (CFC.sqrt_eq_iff _ _ (block_psd J hH).nonneg h'.nonneg).mpr
  have he := block_gram J (CFC.sqrt H)
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, h.isHermitian.eq,
      ← Matrix.conjTranspose_eq_transpose_of_trivial, h'.isHermitian.eq,
      CFC.sqrt_mul_sqrt_self H hH.nonneg] at he
  exact he.symm

open scoped Matrix.Norms.L2Operator in
/-- Equality of the input/observation joint laws before and after the
white-noise transformation. The finite-support application takes K to be
the set of input indices. -/
theorem block_joint_law {K : Type*} [MeasurableSpace K]
    (ρ : Measure K) [IsProbabilityMeasure ρ] (t : K → Vec (I × J)) (ht : Measurable t)
    {H : Matrix I I ℝ} (hH : H.PosSemidef) :
    let A := Matrix.toEuclideanCLM (𝕜 := ℝ) (block J (CFC.sqrt H))
    ((ρ.map t).prod (multivariateGaussian 0 (block J H))).map
      (fun p => (p.1, Observation.read (block J H) p.1 p.2)) =
      (ρ.prod (stdGaussian (Vec (I × J)))).map
        (fun p => (t p.1, (A.adjoint ∘ output (A ∘ t)) p)) := by
  intro A
  have ha : IsSelfAdjoint A :=
    (block_psd J (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H))).nonneg.isSelfAdjoint.map _
  have hw : (stdGaussian (Vec (I × J))).map A = multivariateGaussian 0 (block J H) := by
    simpa only [block_sqrt J hH] using white_map (block J H)
  rw [← hw, Measure.map_prod_map _ _ ht A.measurable,
    Measure.map_map (by unfold Observation.read; fun_prop) (by fun_prop)]
  refine congrArg (fun f => Measure.map f (ρ.prod (stdGaussian (Vec (I × J))))) ?_
  funext p
  have he := read_from_white (block_psd J hH) (t p.1) p.2
  rw [whiteRead, block_sqrt J hH, add_comm] at he
  rw [ha.adjoint_eq]
  exact Prod.ext rfl he.symm

/-- Pull the finite second moment of the input law to the common experiment. -/
theorem input_memLp (ν : Measure (Vec (I × J))) (hν : MemLp id 2 ν)
    (A A' : Matrix I I ℝ) : MemLp Prod.fst 2 (pairLaw ν A A') :=
  hν.comp_measurePreserving (show MeasurePreserving Prod.fst (pairLaw ν A A') ν from
    ⟨measurable_fst, by rw [pairLaw, Measure.map_fst_prod, measure_univ, one_smul]⟩)

/-- Monotonicity of the covariance expression in the gradient formula.
The only moment identity imposed is the original block-trace constraint on
the input law. Both error matrices here are the actual L² posterior errors
in the joint Gaussian experiment. -/
theorem block_mmse_order (ν : Measure (Vec (I × J))) [IsProbabilityMeasure ν]
    (hν : MemLp id 2 ν) {P A A' : Matrix I I ℝ}
    (hP : P.PosDef) (hA : A.PosSemidef) (hle : A ≤ A')
    (T : I → Sample (I × J) →₂[pairLaw ν A A'] Vec J)
    (hT : ∀ i, T i =ᵐ[pairLaw ν A A'] fun p => blockProj J i p.1)
    (hm : ∀ i k : I, (∑ j : J, ∫ x, x (i,j) * x (k,j) ∂ν) = (Fintype.card J : ℝ) * P i k) :
    (1 + P * A) * ((Fintype.card J : ℝ) • (P⁻¹ + A)⁻¹ -
      Matrix.gram ℝ (T - Martingale.posterior (old_meas (block J A)).comap_le T)) * (1 + A * P) ≤
    (1 + P * A') * ((Fintype.card J : ℝ) • (P⁻¹ + A')⁻¹ -
      Matrix.gram ℝ (T - Martingale.posterior (new_meas (block J A')).comap_le T)) * (1 + A' * P) := by
  let μ := pairLaw ν A A'
  have hGram : Matrix.gram ℝ T = (Fintype.card J : ℝ) • P := by
    ext i k
    rw [gram_L2 T Prod.fst hT, Matrix.smul_apply, smul_eq_mul, ← hm i k]
    have e : μ.map Prod.fst = ν := by
      rw [show μ = pairLaw ν A A' from rfl, pairLaw, Measure.map_fst_prod, measure_univ, one_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (integral_map (μ := μ) measurable_fst.aemeasurable
      (show AEStronglyMeasurable (fun x : Vec (I × J) => x (i,j) * x (k,j)) (μ.map Prod.fst)
        by fun_prop)).symm.trans (by rw [e])
  have h₀ := block_psd J hA
  have h₁ := block_mono J hle
  have hA' := Matrix.nonneg_iff_posSemidef.mp (hA.nonneg.trans hle)
  have hLaw := map_old_noise ν (block J A) (block J A')
  have hLaw' := map_new_noise ν h₀ h₁
  let n : Sample (I × J) → Vec (I × J) := fun p => p.2.1
  let n' : Sample (I × J) → Vec (I × J) := fun p => total p.2
  have hn : Measurable n := measurable_fst.comp measurable_snd
  have hn' : Measurable n' := measurable_total.comp measurable_snd
  have ht := input_memLp ν hν A A'
  have hr := read_memLp A ht (noise_memLp hn (noise_marginal A ν _ n measurable_fst hn hLaw))
  have hr' := read_memLp A' ht (noise_memLp hn' (noise_marginal A' ν _ n' measurable_fst hn' hLaw'))
  have hi := noise_memLp fresh_meas (fresh_law ν (block J A) (block J A'))
  let R := blocks (old (block J A)) hr
  let R' := blocks (new (block J A')) hr'
  let N := blocks fresh hi
  have hR := blocks_ae (old (block J A)) hr
  have hR' := blocks_ae (new (block J A')) hr'
  have hN := blocks_ae fresh hi
  have hmR (i : I) : AEStronglyMeasurable[obs (old (block J A))] (R i) μ :=
    ⟨_, (blockProj J i).continuous.comp_stronglyMeasurable
      (comap_measurable (old (block J A))).stronglyMeasurable, hR i⟩
  have hmR' (i : I) : AEStronglyMeasurable[obs (new (block J A'))] (R' i) μ :=
    ⟨_, (blockProj J i).continuous.comp_stronglyMeasurable
      (comap_measurable (new (block J A'))).stronglyMeasurable, hR' i⟩
  have hc := covariance_L2 hP hA ν T R Prod.fst n measurable_fst hn hLaw hT hR
    (old_meas (block J A)).comap_le hmR hGram
  have hc' := covariance_L2 hP hA' ν T R' Prod.fst n' measurable_fst hn' hLaw' hT hR'
    (new_meas (block J A')).comap_le hmR' hGram
  have htm (i : I) : AEStronglyMeasurable[obs (Prod.fst : Sample (I × J) → Vec (I × J))] (T i) μ :=
    ⟨_, (blockProj J i).continuous.comp_stronglyMeasurable
      (comap_measurable Prod.fst).stronglyMeasurable, hT i⟩
  have hstep := Martingale.estimate_martingale (old_meas (block J A)).comap_le
    (new_meas (block J A')).comap_le P A A' T R R' N hmR (posterior_fresh N (blockProj J) hN)
    (read_increment_L2 A A' T R R' N Prod.fst Prod.snd hT hR hR' hN)
    (posterior_joint h₀ h₁ T htm)
  rw [hc, hc', Matrix.le_iff, Martingale.gram_increment _ hstep]
  exact Matrix.posSemidef_gram ℝ _

end BlockApplication
end
end TIN.Posterior
