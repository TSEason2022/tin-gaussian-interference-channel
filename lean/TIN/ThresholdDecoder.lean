import TIN.PhysicalCode

/-!
# Deterministic threshold decoding on the physical channel

The finite acceptance pattern determines the decision. Its dependence on
the book and observation is jointly measurable whenever the score is measurable.
The trial records the actual Gaussian conditional probabilities at both
receivers and the entropy block of the two uniform empirical laws.
-/

namespace TIN.ThresholdDecoder
noncomputable section

open MeasureTheory ProbabilityTheory Encoding PhysicalCode EntropyKL

variable {M N n : ℕ} {E : Type*}

private def pick (hm : 0 < M) (b : Fin M → Bool) : Fin M :=
  if h : ∃ i, b i = true then h.choose else ⟨0, hm⟩

private theorem pick_hit {b : Fin M → Bool} (hm : 0 < M) {i : Fin M}
    (hi : b i = true) (hmiss : ∀ j, j ≠ i → b j = false) :
    pick hm b = i := by
  have h : ∃ j, b j = true := ⟨i, hi⟩
  rw [pick, dite_eq_left h]
  by_contra hne
  exact Bool.false_ne_true ((hmiss _ hne).symm.trans h.choose_spec)

/-- Decide from the binary vector of accepted messages, allowing arbitrary
ties and a fixed default output in the absence of a hit. -/
def guess (hm : 0 < M) (x : Fin M → E) (score : E × E → ℝ) (T : ℝ) (z : E) : Fin M :=
  pick hm fun j => if T ≤ score (x j, z) then true else false

theorem guess_unique (hm : 0 < M) (x : Fin M → E) (score : E × E → ℝ) (T : ℝ)
    (i : Fin M) (z : E) (hi : T ≤ score (x i, z))
    (hj : ∀ j, j ≠ i → score (x j, z) < T) : guess hm x score T z = i := by
  apply pick_hit
  · exact ite_eq_left hi
  · intro j hji
    exact ite_eq_right (not_le.mpr (hj j hji))

/-- Joint measurability with respect to the codebook and the output
is needed to take expectations over the random code ensemble. -/
theorem measurable_guess_comp {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (hm : 0 < M) {x : Ω → Fin M → E} {z : Ω → E} {score : E × E → ℝ}
    (T : ℝ) (hx : ∀ j, Measurable fun ω => x ω j) (hz : Measurable z)
    (hs : Measurable score) :
    Measurable (fun ω => guess hm (x ω) score T (z ω)) := by
  let b : Ω → Fin M → Bool := fun ω j => if T ≤ score (x ω j, z ω) then true else false
  have hb : Measurable b := by
    refine Measurable.of_eval fun j => ?_
    exact Measurable.ite (measurableSet_le measurable_const (hs.comp ((hx j).prodMk hz)))
      measurable_const measurable_const
  exact (measurable_of_countable (pick hm)).comp hb


variable {score : Space n × Space n → ℝ}

/-- Joint measurability for a book and a received vector. -/
theorem measurable_guess (hm : 0 < M) (T : ℝ) (hs : Measurable score) :
    Measurable (fun z : (Fin M → Space n) × Space n => guess hm z.1 score T z.2) :=
  measurable_guess_comp hm T (fun j => (measurable_pi_apply j).comp measurable_fst)
    measurable_snd hs

theorem measurable_output (hm : 0 < M) (x : Fin M → Space n) (T : ℝ)
    (hs : Measurable score) : Measurable (guess hm x score T) :=
  (measurable_guess hm T hs).comp (measurable_const.prodMk measurable_id)

/-- Conditional decision probabilities, indexed by the transmitted pair.
Their event interpretation below requires a measurable score. -/
def decoder (hm : 0 < M) (x : Fin M → Space n) (y : Fin N → Space n)
    (g : ℝ) (score : Space n × Space n → ℝ) (T : ℝ) : Decoder M N where
  prob i k j := ((stdGaussian (Space n)).map
    (fun z => guess hm x score T (x i + (g • y k + z)))).real {j}
  nonneg _ _ _ := measureReal_nonneg
  total _ _ := by simp

/-- In particular j=i gives the conditional success event used by
the random coding error calculation. -/
theorem prob_eq (hm : 0 < M) (x : Fin M → Space n) (y : Fin N → Space n)
    (g T : ℝ) (hs : Measurable score) (i : Fin M) (k : Fin N) (j : Fin M) :
    (decoder hm x y g score T).prob i k j =
      (stdGaussian (Space n)).real {z | guess hm x score T (x i + (g • y k + z)) = j} := by
  have h : Measurable (fun z => guess hm x score T (x i + (g • y k + z))) :=
    (measurable_output hm x T hs).comp (by fun_prop)
  exact map_measureReal_apply h (measurableSet_singleton j)

theorem decodes (hm : 0 < M) (x : Fin M → Space n) (y : Fin N → Space n)
    (g T : ℝ) (hs : Measurable score) : Decodes (decoder hm x y g score T) x y g :=
  ⟨guess hm x score T, measurable_output hm x T hs, fun _ _ _ => rfl⟩

/-- The first receiver sees interference through g₂ and the second through g₁. -/
def trial (hn : 0 < n) (hm : 0 < M) (hk : 0 < N) (x : Fin M → Space n)
    (y : Fin N → Space n) (g₁ g₂ : ℝ) (score₁ score₂ : Space n × Space n → ℝ)
    (T₁ T₂ : ℝ) : Trial where
  n := n
  M := M
  N := N
  hn := hn
  hm := hm
  hk := hk
  x₁ i t := x i t
  x₂ k t := y k t
  d₁ := decoder hm x y g₂ score₁ T₁
  d₂ := decoder hk y x g₁ score₂ T₂
  block := channelBlock (law hm x) (law hk y) g₁ g₂

/-- Measurable scores give a physical realization for every fixed pair
of codebooks, without any power or independence hypotheses on the books. -/
theorem trial_realizes (hn : 0 < n) (hm : 0 < M) (hk : 0 < N) (x : Fin M → Space n)
    (y : Fin N → Space n) (g₁ g₂ T₁ T₂ : ℝ) {score₁ score₂ : Space n × Space n → ℝ}
    (hs₁ : Measurable score₁) (hs₂ : Measurable score₂) :
    Realizes g₁ g₂ (trial hn hm hk x y g₁ g₂ score₁ score₂ T₁ T₂) :=
  ⟨rfl, decodes hm x y g₂ T₁ hs₁, decodes hk y x g₁ T₂ hs₂⟩

end
end TIN.ThresholdDecoder
