import TIN.FiniteEnvelope
import TIN.ScoreEnergy
import TIN.ScoreStationary

/-!
# The frozen-reference derivatives for an actual finite optimizer

Differentiate the relative entropy of the fixed probability law as its
Gaussian reference changes. The normalized integral identities convert the
physical KL values, including finiteness, to the density costs used for the
heat-flow estimates. The stationary score identities identify the weighted
derivative through first moments of the score, without differentiating the
minimizing law or integrating its score divergence separately.
-/

namespace TIN.LocalData
noncomputable section

open MeasureTheory InformationTheory KernelDPI FiniteCost
open Coercive (Params objective)
open Filter Topology Set ScoreEnergy
open scoped RealInnerProductSpace ENNReal

variable {ι J E : Type*} [Fintype ι] [Fintype J] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {W v t m τ a k : ℝ} {α : J → ℝ} {x : J → E} {p : Params J E}

/-- Only the changing Gaussian reference is differentiated. -/
theorem kl_deriv {μ : Measure E} [IsProbabilityMeasure μ] (hv : 0 < v)
    (hf : klDiv μ (white E v) ≠ ∞) :
    HasDerivAt (fun u => (klDiv μ (white E u)).toReal)
      (((Module.finrank ℝ E : ℝ) / v - (∫ y, ‖y‖ ^ 2 ∂μ) / v^2) / 2) v := by
  have hd := hasDerivAt_id' v
  have hz : HasDerivAt (VarianceKL.Z E) ((Module.finrank ℝ E : ℝ) / 2 * (1 / v)) v := by
    have h := ((hd.const_mul (2*Real.pi)).log (by positivity)).const_mul
      ((Module.finrank ℝ E : ℝ) / 2)
    apply h.congr_deriv
    field_simp
  have hi := (hd.inv hv.ne').sub_const (1/v)
  have hc := ((hz.sub_const (VarianceKL.Z E v)).const_add
    (klDiv μ (white E v)).toReal).add (hi.const_mul ((∫ y, ‖y‖ ^ 2 ∂μ) / 2))
  refine (hc.congr_deriv ?_).congr_of_eventuallyEq ?_
  · ring
  · filter_upwards [lt_mem_nhds hv] with u hu
    simpa only [one_div, Pi.inv_apply, Pi.add_apply] using (VarianceKL.change_exact hv hf hu).2

omit [BorelSpace E] in
private theorem moment {q : E → ℝ}
    (hi : Integrable q (white E W)) (hn : ∀ y, 0 < q y) (c : E) :
    (∫ y, ‖y-c‖ ^ 2 ∂law W q) = ∫ y, q y * ‖y-c‖ ^ 2 ∂white E W := by
  have ht : ∀ᵐ y ∂white E W, ENNReal.ofReal (q y) < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [law, integral_withDensity_eq_integral_toReal_smul₀ hi.aemeasurable.ennreal_ofReal ht]
  simp only [ENNReal.toReal_ofReal (hn _).le, smul_eq_mul]

private theorem out_deriv {q : E → ℝ}
    (hi : Integrable q (white E W)) (hn : ∀ y, 0 < q y)
    (hm : (∫ y, q y ∂white E W) = 1) (hv : 0 < m + t)
    (hf : klDiv (law W q) (white E (m+t)) ≠ ∞) :
    HasDerivAt (fun u => (klDiv (law W q) (white E (m+u))).toReal)
      (-shift W q 0 (m+t) / 2) t := by
  have := law_prob hi (ae_of_all _ fun y => (hn y).le) hm
  have h := (kl_deriv hv hf).comp t ((hasDerivAt_id' t).const_add m)
  apply h.congr_deriv
  have he := moment hi hn 0
  simp only [sub_zero] at he
  unfold shift
  simp only [he, sub_zero]
  ring

private theorem row_deriv {q : E → ℝ} {c : E}
    (hi : Integrable q (white E W)) (hn : ∀ y, 0 < q y)
    (hm : (∫ y, q y ∂white E W) = 1) (ht : 0 < t)
    (hf : klDiv ((law W q).map (fun y => y-c)) (white E t) ≠ ∞) :
    HasDerivAt (fun u => (klDiv ((law W q).map (fun y => y-c)) (white E u)).toReal)
      (-shift W q c t / 2) t := by
  have := law_prob hi (ae_of_all _ fun y => (hn y).le) hm
  have : IsProbabilityMeasure ((law W q).map (fun y => y-c)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  apply (kl_deriv ht hf).congr_deriv
  rw [integral_map (by fun_prop) (by fun_prop), moment hi hn c, shift]
  ring

open Stationary

private theorem noise_deriv {r : J → E → ℝ}
    (hα : ∀ j, 0 < α j)
    (hi : ∀ j, Integrable (r j) (white E W)) (hn : ∀ j y, 0 < r j y)
    (hm : ∀ j, (∫ y, r j y ∂white E W) = 1) (ht : 0 < t)
    (hf : ∀ j, klDiv ((law W (r j)).map (fun y => y-x j)) (white E t) ≠ ∞) :
    HasDerivAt (fun u => (EnvelopeCost.noise α x (fun j => law W (r j)) u).toReal)
      (-(∑ j, α j * shift W (r j) (x j) t) / 2) t := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    (row_deriv (hi j) (hn j) (hm j) ht (hf j)).const_mul (α j)
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [← mul_div_assoc, mul_neg, Finset.sum_neg_distrib, ← Finset.sum_div]
  · filter_upwards [lt_mem_nhds ht] with u hu
    have hfin (j : J) (_ : j ∈ Finset.univ) :
        ENNReal.ofReal (α j) * klDiv ((law W (r j)).map (fun y => y-x j)) (white E u) ≠ ∞ := by
      have := law_prob (hi j) (ae_of_all _ fun y => (hn j y).le) (hm j)
      have : IsProbabilityMeasure ((law W (r j)).map (fun y => y-x j)) :=
        (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (VarianceKL.change_exact ht (hf j) hu).1
    rw [EnvelopeCost.noise, ENNReal.toReal_sum hfin]
    exact Finset.sum_congr rfl fun j _ => by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hα j).le]

/-- Both frozen functions at one optimizer. The value and derivative of
each function use the same density, before and after converting to KL. -/
theorem frozen_pair {ω : ℝ}
    (hα : ∀ j, 0 < α j) (hs : ∑ j, α j = 1)
    (hω : 0 < ω) (hω₁ : ω ≤ 1)
    (hp : ∀ z, objective α x W ω p ≤ objective α x W ω z)
    (hw : 0 < W) (hm : 0 < m) (ht : 0 < t) :
    let r := density α x ω p
    let q := Variational.mix α r
    let U := fun j => law W (r j)
    let R := m+t
    let μ := white E W
    (EnvelopeCost.out α U R).toReal = Variational.kl μ q (outRef W R (logRatio E W R)) ∧
    (EnvelopeCost.noise α x U t).toReal =
      (∑ j, α j * Variational.kl μ (r j) (condRef x W t (logRatio E W t) j)) ∧
    HasDerivAt (fun u => (EnvelopeCost.out α U (m+u)).toReal) (-shift W q 0 R / 2) t ∧
    HasDerivAt (fun u => (EnvelopeCost.noise α x U u).toReal)
      (-(∑ j, α j * shift W (r j) (x j) t) / 2) t := by
  intro r q U R μ
  have : Nonempty J := by by_contra! he; simp at hs
  have hR := add_pos hm ht
  let F := outRef (E := E) W R (logRatio E W R)
  let H := condRef x W t (logRatio E W t)
  have hc := FiniteCost.finiteCost hα hs hω.le x p W R t (logRatio E W R) (logRatio E W t)
  have hr (j : J) := Stationary.mass hα hs hω hω₁ hp j
  have hi (j : J) : Integrable (r j) μ := (hr j).2.1
  have hn (j : J) (y : E) : 0 < r j y := (hr j).1 y
  have hrm (j : J) : (∫ y, r j y ∂μ) = 1 := (hr j).2.2
  have hq : Integrable q μ := (mix_memLp_two hα hs hω.le x W p).integrable (by norm_num)
  have hq' (y : E) : 0 < q y := Variational.mix_pos hα (fun j => hn j y)
  have hmq : (∫ y, q y ∂μ) = 1 := by
    have he : q = Coercive.integrand α x ω p := funext (mix_eq hα hs x ω p)
    rw [he]
    exact output_mass hα hs hω hω₁ hp
  have ho : law W F = white E R := outRef_law E hw hR
  have ho' := kl_law hq (ae_of_all _ fun y => (hq' y).le) hmq (s := F)
    (by unfold F outRef; fun_prop) (fun _ => Real.exp_pos _) (by rw [ho]; infer_instance)
  rw [ho] at ho'
  have hrow (j : J) :
      klDiv ((U j).map (fun y => y-x j)) (white E t) ≠ ∞ ∧
      (klDiv ((U j).map (fun y => y-x j)) (white E t)).toReal =
        Variational.kl μ (r j) (H j) := by
    have hpn := ae_of_all μ fun y => (hn j y).le
    have := law_prob (hi j) hpn (hrm j)
    have he : law W (H j) = (white E t).map (fun y => y + x j) :=
      condRef_law hw ht x j
    have h := kl_law (hi j) hpn (hrm j) (s := H j)
      (by unfold H condRef; fun_prop) (fun _ => Real.exp_pos _) (by rw [he]; infer_instance)
    rw [he, ← noise_kl] at h
    exact ⟨h.1.mpr (hc.cond j), h.2⟩
  have hmixed : law W q = ∑ j, ENNReal.ofReal (α j) • U j :=
    law_mix_of_nonneg hα (ae_of_all _ fun y j => (hn j y).le) hi
  unfold EnvelopeCost.out
  rw [← hmixed]
  refine ⟨ho'.2, ?_, out_deriv hq hq' hmq hR (ho'.1.mpr hc.out),
    noise_deriv hα hi hn hrm ht (fun j => (hrow j).1)⟩
  rw [EnvelopeCost.noise, ENNReal.toReal_sum
    (fun j _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hrow j).1)]
  exact Finset.sum_congr rfl fun j _ => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hα j).le, (hrow j).2]

/-- Weighted cancellation of the reference derivatives, with the energy
of the score split into its conditional mean and centered components. -/
theorem score_balance (B : OrthonormalBasis ι ℝ E)
    (hα : ∀ j, 0 < α j) (hs : ∑ j, α j = 1)
    (hm : 0 < m) (ht : 0 < t) (hk : 0 < k)
    (hp : ∀ z, objective α x (Sharp.v0 m t k) (k/(1+k)) p ≤
      objective α x (Sharp.v0 m t k) (k/(1+k)) z) :
    let W := Sharp.v0 m t k
    let r := density α x (k/(1+k)) p
    let q := Variational.mix α r
    let b := fun j i => k * ⟪p.2 j,B i⟫ - k * ⟪x j,B i⟫ / t
    let g := fun j i => ScoreStationary.rel W t (x j) (B i) (r j)
    shift W q 0 (m+t) + k * (∑ j, α j * shift W (r j) (x j) t) =
      meanEnergy α b + k ^ 2 * G (white E W) α r g + k * G (white E W) α r g := by
  intro W r q b g
  let ω := k / (1 + k)
  have hω : 0 < ω := by unfold ω; positivity
  have hω₁ : ω ≤ 1 := (div_le_one (by positivity : 0 < 1+k)).mpr (by linarith)
  have hW : 0 < W := ht.trans (Sharp.v0_between hm ht hk).1
  have hωk : ω + k * (ω - 1) = 0 := by unfold ω; field_simp; ring
  have hw : (1 + k) / W = 1 / (m+t) + k / t := by
    unfold W Sharp.v0
    field_simp
  let f := fun i => ScoreStationary.rel W (m+t) 0 (B i) (Coercive.integrand α x ω p)
  have ho := (ScoreStationary.output_regular hα hs hω.le x W p 0).mem
  have hr := FiniteCost.component_memLp_two hα hs hω.le x W p
  obtain ⟨h₁,h₂⟩ := ScoreEnergy.weighted B (x := x) (R := m+t) (k := k) (t := t)
    ho hr hs (f := f) (b := b) (g := g)
    (fun i => ScoreStationary.scalar hα hs hω hω₁ hp hW (B.orthonormal.1 i) hωk hw)
  have he : q = Coercive.integrand α x ω p := funext (mix_eq hα hs x ω p)
  rw [he, ← h₁, h₂]

/-- Heat-flow data in the exact normalization of the stationary optimizer. -/
def Estimates (B : OrthonormalBasis ι ℝ E) (α : J → ℝ) (x : J → E) (m : ℝ) : Prop :=
  ∀ t k : ℝ, 0 < t → 0 < k → ∀ p : Params J E,
    (∀ z, objective α x (Sharp.v0 m t k) (k/(1+k)) p ≤
      objective α x (Sharp.v0 m t k) (k/(1+k)) z) →
    let W := Sharp.v0 m t k
    let r := density α x (k/(1+k)) p
    let b := fun j i => k * ⟪p.2 j,B i⟫ - k * ⟪x j,B i⟫ / t
    let g := fun j i => ScoreStationary.rel W t (x j) (B i) (r j)
    Heat.Scores m t k (meanEnergy α b) (G (white E W) α r g)
      (Variational.kl (white E W) (Variational.mix α r)
        (outRef W (m+t) (logRatio E W (m+t))))
      (∑ j, α j * Variational.kl (white E W) (r j)
        (condRef x W t (logRatio E W t) j))

open EnvelopeCost

/-- Supply all the fixed-time data of the finite envelope from the heat
estimates. The two divergence expectations are represented by the difference
between the signed second-moment term and the corresponding score energy.
Only their weighted cancellation enters the derivative of the cost. -/
theorem local_of_scores (B : OrthonormalBasis ι ℝ E)
    (hα : ∀ j, 0 < α j) (hs : ∑ j, α j = 1)
    (hm : 0 < m) (hτ : 0 < τ) (hτ1 : τ < 1) (ha : 1 ≤ a)
    (hscores : Estimates B α x m) : FiniteEnvelope.Local α x m τ a := by
  intro K he _ Q hopt t ht htilt
  have ht' : t ∈ Ico τ 1 := ⟨ht.1.le, ht.2⟩
  have ht0 := hτ.trans ht.1
  have hk := (he t ht').1
  obtain ⟨hvalue,hbound⟩ := frozen hα hs hm hτ hτ1 ha he hopt ht'
  obtain ⟨p,hp,hQ⟩ := htilt
  let k := K t
  let W := Sharp.v0 m t k
  let ω := k / (1+k)
  let r := density α x ω p
  let q := Variational.mix α r
  let b := fun j i => k * ⟪p.2 j,B i⟫ - k * ⟪x j,B i⟫ / t
  let g := fun j i => ScoreStationary.rel W t (x j) (B i) (r j)
  let A := meanEnergy α b
  let C := G (white E W) α r g
  let H := shift W q 0 (m+t)
  let Jc := ∑ j, α j * shift W (r j) (x j) t
  have hW : 0 < W := ht0.trans (Sharp.v0_between hm ht0 hk).1
  have hω : 0 < ω := div_pos hk (add_pos zero_lt_one hk)
  have hw : ω ≤ 1 := (div_le_one (add_pos zero_lt_one hk)).mpr (by linarith)
  have hp' : ∀ z, objective α x W ω p ≤ objective α x W ω z := hp
  have hbal : H + k * Jc = A + k^2 * C + k * C :=
    score_balance B hα hs hm ht0 hk hp'
  obtain ⟨ho,hc,hd₁,hd₂⟩ := frozen_pair hα hs hω hw hp' hW hm ht0
  refine ⟨fun y => (out α (Q t) (m+y)).toReal, fun y => (noise α x (Q t) y).toReal,
    -H/2, -Jc/2, H - (A + k^2*C), Jc - C, A, C, A + k^2*C,
    ?_, ?_, ?_, hvalue, ?_, ?_, ?_, rfl, ?_⟩
  · rw [hQ]
    exact hd₁
  · rw [hQ]
    exact hd₂
  · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
    exact hbound y ⟨hy.1.le,hy.2⟩
  · ring
  · ring
  · change H - (A + k^2*C) + k * (Jc-C) = 0
    linarith only [hbal]
  · change Q t = (fun j => law W (r j)) at hQ
    simp only [hQ, r, ho, hc]
    exact hscores t k ht0 hk p hp'

end

end TIN.LocalData
