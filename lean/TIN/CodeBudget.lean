import TIN.CodeBooks
import TIN.NormMoments
import Mathlib.Algebra.Order.Chebyshev

/-!
# Concentration of Gaussian codebook energy

The bound below is uniform in the message counts. A budget violation forces
a large sum of squared deviations of the individual codeword energies, by
Cauchy-Schwarz. Its expectation uses just the one-word marginal at each
message. No independence between the budget and decoding errors is needed.
-/

namespace TIN.CodeBudget

noncomputable section

open MeasureTheory ProbabilityTheory Filter PhysicalCode KernelDPI
open CodeBooks
open scoped Topology

variable {n M : ℕ} {p P : ℝ}

/-- Compare the sum of the squared deviations to the slack in the budget
for the whole book. The number of messages is not the block length. -/
private theorem large_deviation (hn : 0 < n) (hm : 0 < M) (hp : p < P)
    (x : Fin M → Space n)
    (h : ¬ (∑ i, ∑ t, x i t ^ 2) ≤ (M:ℝ) * (n * P)) :
    (M:ℝ) * (n * (P-p))^2 ≤ ∑ i, (‖x i‖^2 - n * p)^2 := by
  have hM : 0 < (M:ℝ) := by positivity
  have hn' : 0 < (n:ℝ) := by positivity
  have hd : 0 < P-p := sub_pos.mpr hp
  have hsum : (M:ℝ) * (n * (P-p)) ≤ ∑ i, (‖x i‖^2 - n * p) := by
    simp only [EuclideanSpace.real_norm_sq_eq, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith only [lt_of_not_ge h]
  have hsq := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun i : Fin M => ‖x i‖^2 - n * p)
  rw [Finset.card_univ, Fintype.card_fin] at hsq
  apply le_of_mul_le_mul_left _ hM
  rw [← mul_assoc, ← sq, ← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) hsum 2).trans hsq

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem from_moment (hn : 0 < n) (hm : 0 < M) (hp : p < P)
    (hi : Integrable (fun x : Space n => (‖x‖^2 - n*p)^2) (white (Space n) p))
    (he : (∫ x, (‖x‖^2 - n*p)^2 ∂white (Space n) p) = 2 * n * p^2)
    (X : Fin M → Ω → Space n)
    (hx : ∀ i, MeasurePreserving (X i) μ (white (Space n) p)) :
    μ.real {ω | ¬ (∑ i, ∑ t, X i ω t ^ 2) ≤ (M:ℝ) * (n * P)} ≤
      (2 * p^2 / (P-p)^2) / n := by
  let U := fun (i : Fin M) (ω : Ω) => (‖X i ω‖^2 - n*p)^2
  let A := (M:ℝ) * (n * (P-p))^2
  have hM : 0 < (M:ℝ) := by positivity
  have hn' : 0 < (n:ℝ) := by positivity
  have hd : 0 < P-p := sub_pos.mpr hp
  have ha : 0 < A := by unfold A; positivity
  have hsub : {ω | ¬ (∑ i, ∑ t, X i ω t ^ 2) ≤ (M:ℝ) * (n * P)} ⊆
      {ω | A ≤ ∑ i, U i ω} :=
    fun ω h => large_deviation hn hm hp (fun i => X i ω) h
  have hint : ∀ i ∈ Finset.univ, Integrable (U i) μ := by
    intro i _
    exact (hx i).integrable_comp_of_integrable hi
  have hmean (i : Fin M) : (∫ ω, U i ω ∂μ) = 2 * n * p^2 := by
    rw [← he, ← (hx i).map_eq, integral_map (hx i).measurable.aemeasurable (by fun_prop)]
  refine (measureReal_mono hsub).trans ?_
  calc
    _ ≤ (∫ ω, ∑ i, U i ω ∂μ) / A := by
      rw [le_div_iff₀ ha, mul_comm]
      exact mul_meas_ge_le_integral_of_nonneg
        (Eventually.of_forall fun ω => Finset.sum_nonneg fun i _ => sq_nonneg _)
        (integrable_finsetSum Finset.univ hint) A
    _ = _ := by
      rw [integral_finsetSum _ hint]
      simp only [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      unfold A
      field_simp

/-- The centered moment for one marginal controls the probability for the
whole book, without a factor proportional to its cardinality. -/
theorem single (hn : 0 < n) (hm : 0 < M) (hp : 0 < p) (hp' : p < P)
    (X : Fin M → Ω → Space n)
    (hx : ∀ i, MeasurePreserving (X i) μ (white (Space n) p)) :
    μ.real {ω | ¬ (∑ i, ∑ t, X i ω t ^ 2) ≤ (M:ℝ) * (n * P)} ≤
      (2 * p^2 / (P-p)^2) / n := by
  apply from_moment hn hm hp' _ _ X hx
  · exact ((NormMoments.memLp_two (E := Space n) hp).sub
      (memLp_const ((n:ℝ)*p))).integrable_sq
  · simpa only [finrank_euclideanSpace_fin] using
      (NormMoments.centered_moment (E := Space n) hp)

/-- Finite-block union bound for the two books with strict power slack. -/
theorem joint {N : ℕ} {q Q : ℝ} (hn : 0 < n) (hm : 0 < M) (hk : 0 < N)
    (hp : 0 < p) (hq : 0 < q) (hp' : p < P) (hq' : q < Q) :
    (CodeBooks.law n M N p q).real {ω | ¬
      ((∑ i, ∑ t, (ω.1 i t)^2) ≤ M * (n * P) ∧
       (∑ j, ∑ t, (ω.2 j t)^2) ≤ N * (n * Q))} ≤
      (2*p^2/(P-p)^2 + 2*q^2/(Q-q)^2) / n := by
  let A := {ω : Books n M N | ¬ (∑ i, ∑ t, (ω.1 i t)^2) ≤ M * (n * P)}
  let B := {ω : Books n M N | ¬ (∑ j, ∑ t, (ω.2 j t)^2) ≤ N * (n * Q)}
  rw [add_div]
  refine (measureReal_mono (s₂ := A ∪ B) ?_).trans ((measureReal_union_le _ _).trans ?_)
  · intro ω hw
    exact or_iff_not_imp_left.mpr fun h => fun h' => hw ⟨not_not.mp h, h'⟩
  · apply add_le_add
    · exact single hn hm hp hp' (fun i (ω : Books n M N) => ω.1 i)
        fun i => ⟨(measurable_pi_apply i).comp measurable_fst, word_X p q i⟩
    · exact single hn hk hq hq' (fun j (ω : Books n M N) => ω.2 j)
        fun j => ⟨(measurable_pi_apply j).comp measurable_snd, word_W p q j⟩

/-- One block-length threshold works simultaneously for all positive message
counts, even when both grow with n. -/
theorem budget {p q P Q ε : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hp' : p < P) (hq' : q < Q) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ M N : ℕ, 0 < M → 0 < N →
      (CodeBooks.law n M N p q).real {ω | ¬
        ((∑ i, ∑ t, (ω.1 i t)^2) ≤ M * (n * P) ∧
         (∑ j, ∑ t, (ω.2 j t)^2) ≤ N * (n * Q))} ≤ ε := by
  have hlim : Tendsto (fun n : ℕ =>
      (2*p^2/(P-p)^2 + 2*q^2/(Q-q)^2) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, hlim.eventually_lt_const he] with n hn hb
  exact fun M N hm hk => (joint hn hm hk hp hq hp' hq').trans hb.le

end

end TIN.CodeBudget
