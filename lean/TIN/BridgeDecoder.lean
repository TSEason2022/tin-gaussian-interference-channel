import Letters.Operational
import TIN.Subcode

/-!
# Equality of individual decoding errors across the two code descriptions

The physical table gives the distribution of a decoder conditional on both
message indices. In the individual receiver experiment the indices are
drawn independently and uniformly. Integrating the same decoder event over
the noise, then summing over this finite product, identifies the errors
exactly. No independence between the two receivers' errors is asserted.
-/

namespace TIN.BridgeDecoder

open MeasureTheory ProbabilityTheory Encoding PhysicalCode

noncomputable section

variable {M N n : ℕ} {g : ℝ} {d : Decoder M N}
  {x : Fin M → Space n} {y : Fin N → Space n}
  {f : Space n → Fin M} {f' : Space n → Fin N}

private theorem average_error (hM : 0 < M) (hN : 0 < N)
    (μ : Measure (Fin M)) (ν : Measure (Fin N)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : ∀ i, μ.real {i} = 1 / M) (hn : ∀ j, ν.real {j} = 1 / N)
    (hf : Measurable f)
    (h : ∀ i k j, d.prob i k j =
      ((stdGaussian (Space n)).map (fun z => f (x i + (g • y k + z)))).real {j}) :
    ((μ.prod ν).prod (stdGaussian (Space n))).real
      {w | f (x w.1.1 + g • y w.1.2 + w.2) ≠ w.1.1} = (d.table hM hN).error := by
  let Z := stdGaussian (Space n)
  let B := {w : (Fin M × Fin N) × Space n | f (x w.1.1 + g • y w.1.2 + w.2) ≠ w.1.1}
  have hx : Measurable x := measurable_of_finite _
  have hy : Measurable y := measurable_of_finite _
  have hb : MeasurableSet B := (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl
  have hp (i : Fin M) (j : Fin N) : (μ.prod ν).real {(i,j)} = 1 / M * (1 / N : ℝ) := by
    rw [← Set.singleton_prod_singleton, measureReal_prod_prod, hm, hn]
  have hs (i : Fin M) (k : Fin N) : Z.real (Prod.mk (i,k) ⁻¹' B) = 1 - d.prob i k i := by
    let F := fun z => f (x i + (g • y k + z))
    have hF : Measurable F := by unfold F; fun_prop
    have he : Prod.mk (i,k) ⁻¹' B = (F ⁻¹' {i})ᶜ := by
      ext z
      simp [B, F, add_assoc]
    rw [he, measureReal_compl (hF (measurableSet_singleton i)), probReal_univ, h,
      map_measureReal_apply hF (measurableSet_singleton i)]
  have he : ((μ.prod ν).prod Z).real B =
      ∫ a, Z.real (Prod.mk a ⁻¹' B) ∂μ.prod ν := by
    simp only [measureReal_def, Measure.prod_apply hb]
    exact (integral_toReal (measurable_measure_prodMk_left hb).aemeasurable
      (Filter.Eventually.of_forall fun _ => measure_lt_top _ _)).symm
  rw [he, integral_fintype Integrable.of_finite, Fintype.sum_prod_type, RandomCode.error_eq]
  simp only [hp, hs, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- Keep the original message labels, codewords and physical decoder. -/
def user (hM : 0 < M) (x : Fin M → Space n) (f : Space n → Fin M) (hf : Measurable f) :
    Letters.Operational.User n where
  M := Fin M
  nonempty := ⟨⟨0, hM⟩⟩
  X := x
  decode := f
  measurable_decode := hf

@[simp] theorem user_rate (hM : 0 < M) (x : Fin M → Space n) (f : Space n → Fin M)
    (hf : Measurable f) : (user hM x f hf).rate = Real.log M / n := by
  change Real.log (Fintype.card (Fin M)) / n = _
  rw [Fintype.card_fin]

/-- The peak constraint on every word is exactly the energy budget. -/
theorem energy_iff (hM : 0 < M) (x : Fin M → Fin n → ℝ) (f : Space n → Fin M)
    (hf : Measurable f) {P : ℝ} :
    (user hM (word x) f hf).energy P ↔ ∀ i, (∑ j, x i j ^ 2) ≤ n * P := by
  change (∀ i, ‖word x i‖ ^ 2 ≤ n * P) ↔ _
  simp only [EuclideanSpace.real_norm_sq_eq, word]

theorem energy (hM : 0 < M) (x : Fin M → Fin n → ℝ) (f : Space n → Fin M)
    (hf : Measurable f) {P : ℝ} (hx : ∀ i, (∑ j, x i j ^ 2) ≤ n * P) :
    (user hM (word x) f hf).energy P :=
  (energy_iff hM x f hf).mpr hx

private theorem uniform_singleton (i : Fin M) :
    (Letters.Fano.uniform (Fin M)).real {i} = 1 / M := by
  simp [Letters.Fano.uniform, measureReal_def, smul_apply,
    ENNReal.toReal_inv, one_div]

/-- Individual average error is identical in the two experiments. -/
theorem error_eq (hM : 0 < M) (hN : 0 < N) (hf : Measurable f) (hf' : Measurable f')
    (h : ∀ i k j, d.prob i k j =
      ((stdGaussian (Space n)).map (fun z => f (x i + (g • y k + z)))).real {j}) :
    (user hM x f hf).error (user hN y f' hf') g = (d.table hM hN).error := by
  have : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  have : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  exact average_error hM hN (Letters.Fano.uniform (Fin M)) (Letters.Fano.uniform (Fin N))
    uniform_singleton uniform_singleton hf h

end
end TIN.BridgeDecoder
