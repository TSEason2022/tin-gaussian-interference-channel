import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Independence.InfinitePi

/-!
# Weak law for finite blocks

The first L coordinates of the infinite product have the finite product
law. Passing from almost sure convergence on the common space to these
marginals needs only integrability, with no assumption on the variance.
-/

namespace TIN.BlockLLN
open MeasureTheory ProbabilityTheory Filter
open scoped Topology

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ] {f : E → ℝ}

/-- Convergence of the sample mean in probability under products of varying dimension. -/
theorem deviation (hm : Measurable f) (hi : Integrable f μ) {δ : ℝ} (hd : 0 < δ) :
    Tendsto (fun L : ℕ => (Measure.pi (fun _ : Fin L => μ)).real
      {x | δ ≤ dist ((∑ i, f (x i)) / (L : ℝ)) (∫ z, f z ∂μ)}) atTop (𝓝 0) := by
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let X : ℕ → (ℕ → E) → ℝ := fun i x => f (x i)
  have hdistr (i : ℕ) : IdentDistrib (X i) f P μ := by
    refine ⟨(hm.comp (measurable_pi_apply i)).aemeasurable, hm.aemeasurable, ?_⟩
    change P.map (f ∘ fun x => x i) = μ.map f
    rw [← Measure.map_map hm (measurable_pi_apply i), Measure.infinitePi_map_eval]
  have hind : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ => f) (fun _ => hm)
  have hsl := strong_law_ae_real X ((hdistr 0).symm.integrable_snd hi)
    (fun _ _ hne => hind.indepFun hne) (fun i => (hdistr i).trans (hdistr 0).symm)
  rw [(hdistr 0).integral_eq] at hsl
  have hconv : TendstoInMeasure P (fun L : ℕ => fun x =>
      (∑ i ∈ Finset.range L, X i x) / (L : ℝ)) atTop (fun _ => ∫ z, f z ∂μ) :=
    tendstoInMeasure_of_tendsto_ae (fun _ => Measurable.aestronglyMeasurable
      (by unfold X; fun_prop)) hsl
  refine Tendsto.congr ?_ (tendstoInMeasure_iff_measureReal_dist.mp hconv δ hd)
  intro L
  let π : (ℕ → E) → Fin L → E := fun x i => x i.val
  have hπ : P.map π = Measure.pi (fun _ : Fin L => μ) :=
    (Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => μ)
      (f := fun i : Fin L => i.val) Fin.val_injective).trans (Measure.infinitePi_eq_pi _)
  rw [← hπ, measureReal_def, measureReal_def, Measure.map_apply (by unfold π; fun_prop)
    (measurableSet_le measurable_const (by fun_prop))]
  simp only [Set.preimage_ofPred_eq, X, π, ← Fin.sum_univ_eq_sum_range]

/-- For a threshold strictly below the mean, the lower tail probability
is eventually at most any prescribed positive tolerance. -/
theorem lower (hm : Measurable f) (hi : Integrable f μ) {T ε : ℝ}
    (ht : T < ∫ x, f x ∂μ) (he : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, (Measure.pi (fun _ : Fin L => μ)).real
      {x | ∑ i, f (x i) < L * T} ≤ ε := by
  filter_upwards [eventually_gt_atTop 0,
    (deviation hm hi (sub_pos.mpr ht)).eventually (gt_mem_nhds he)] with L hL h
  refine le_trans (measureReal_mono ?_) (le_of_lt h)
  intro x hx
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have hlt : (∑ i, f (x i)) / (L : ℝ) < T := (div_lt_iff₀ hL').mpr (by rw [mul_comm]; exact hx)
  simp only [Set.mem_ofPred_eq, Real.dist_eq]
  exact le_trans (by linarith) (neg_le_abs _)

/-- The corresponding upper tail for a threshold strictly above the mean. -/
theorem upper (hm : Measurable f) (hi : Integrable f μ) {T ε : ℝ}
    (ht : (∫ x, f x ∂μ) < T) (he : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, (Measure.pi (fun _ : Fin L => μ)).real
      {x | L * T < ∑ i, f (x i)} ≤ ε := by
  filter_upwards [eventually_gt_atTop 0,
    (deviation hm hi (sub_pos.mpr ht)).eventually (gt_mem_nhds he)] with L hL h
  refine le_trans (measureReal_mono ?_) (le_of_lt h)
  intro x hx
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have hlt : T < (∑ i, f (x i)) / (L : ℝ) := (lt_div_iff₀ hL').mpr (by rw [mul_comm]; exact hx)
  simp only [Set.mem_ofPred_eq, Real.dist_eq]
  exact le_trans (by linarith) (le_abs_self _)

end TIN.BlockLLN
