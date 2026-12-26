import TIN.CodeScore
import TIN.NormMoments

/-!
# Probability of missing the transmitted word

On the transmitted pair the log likelihood ratio equals the nominal rate
plus a difference of two normalized energies. We apply Chebyshev's inequality
to each energy under its own law. No independence between the disturbance
and the output is required. The resulting finite-length estimate is uniform
in both powers and the signed cross gain.
-/

namespace TIN.CodeMiss

open MeasureTheory ProbabilityTheory Filter PhysicalCode KernelDPI
open scoped Topology

noncomputable section

variable {v p q δ : ℝ} {n : ℕ}

/-- The tail event is expressed in energy units before normalizing the score. -/
def deviation (n : ℕ) (v δ : ℝ) : Set (Space n) :=
  {x | (n:ℝ) * v * δ ≤ |‖x‖ ^ 2 - (n:ℝ) * v|}

/-- Uniform concentration of a white Gaussian word's squared norm. -/
theorem white_deviation (hn : 0 < n) (hv : 0 < v) (hd : 0 < δ) :
    (white (Space n) v).real (deviation n v δ) ≤ 2 / ((n:ℝ) * δ^2) := by
  have hm := NormMoments.mean_norm_sq (E := Space n) hv
  have hvar := NormMoments.variance_norm_sq (E := Space n) hv
  have hlp := NormMoments.memLp_two (E := Space n) hv
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have ht := meas_ge_le_variance_div_sq hlp (show 0 < (n:ℝ)*v*δ by positivity)
  rw [hm, hvar, finrank_euclideanSpace_fin] at ht
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
  rw [ENNReal.toReal_ofReal (by positivity)] at hh
  refine hh.trans (le_of_eq ?_)
  field_simp

private theorem lift_deviation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y : Ω → Space n) (hY : Measurable Y) (hlaw : μ.map Y = white (Space n) v)
    (ht : (white (Space n) v).real (deviation n v δ) ≤ 2 / ((n:ℝ)*δ^2)) :
    μ.real (Y ⁻¹' (deviation n v δ)) ≤ 2 / ((n:ℝ)*δ^2) := by
  have hm : MeasurableSet (deviation n v δ) :=
    measurableSet_le measurable_const (by fun_prop)
  rw [measureReal_def, ← hlaw, Measure.map_apply hY hm] at ht
  exact ht

private theorem energy_between {x : Space n} (hv : 0 < v) (hx : x ∉ deviation n v δ) :
    (n:ℝ) * (1-δ) / 2 ≤ ‖x‖^2/(2*v) ∧ ‖x‖^2/(2*v) ≤ (n:ℝ)*(1+δ)/2 := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp (lt_of_not_ge (show
    ¬ (n:ℝ) * v * δ ≤ |‖x‖ ^ 2 - (n:ℝ) * v| from hx))
  rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> linarith only [h₁,h₂]

private theorem noise_prod_law (n : ℕ) (p q g : ℝ) :
    ((white (Space n) p).prod ((white (Space n) q).prod (stdGaussian (Space n)))).map
      (fun z => g • z.2.1 + z.2.2) =
      ((white (Space n) q).prod (stdGaussian (Space n))).map (fun z => g • z.1 + z.2) := by
  let W := (white (Space n) q).prod (stdGaussian (Space n))
  let f := fun z : Space n × Space n => g • z.1 + z.2
  change ((white (Space n) p).prod W).map (f ∘ Prod.snd) = W.map f
  rw [← Measure.map_map (show Measurable f by unfold f; fun_prop) measurable_snd,
    Measure.map_snd_prod, measure_univ, one_smul]

private theorem vanishing (_hd : 0 < δ) :
    Tendsto (fun n : ℕ => 4 / ((n:ℝ) * δ^2)) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := 4/δ^2)).div_atTop tendsto_natCast_atTop_atTop
  exact h.congr' (Eventually.of_forall fun _ => by rw [div_div, mul_comm])


/-- A threshold miss implies that one of the two energy deviations occurs.
Only their marginal distributions matter in the union bound. -/
theorem miss_of_energy_bounds {Ω : Type*} [MeasurableSpace Ω] {b : ℝ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X V : Ω → Space n)
    (hp : 0 < p) (hb : 0 < b)
    (hY : μ.real ((fun ω => X ω + V ω) ⁻¹' deviation n (p+b) δ) ≤ 2 / ((n:ℝ)*δ^2))
    (hV : μ.real (V ⁻¹' deviation n b δ) ≤ 2 / ((n:ℝ)*δ^2)) :
    μ.real {ω | Real.exp ((n:ℝ)*(Real.log (1+p/b)/2) +
      ‖X ω + V ω‖^2/(2*(p+b)) - ‖X ω + V ω - X ω‖^2/(2*b)) <
      Real.exp ((n:ℝ)*(Real.log (1+p/b)/2-δ))} ≤ 4 / ((n:ℝ)*δ^2) := by
  refine (measureReal_mono (μ := μ) (s₂ := ((fun ω => X ω + V ω) ⁻¹' deviation n (p+b) δ) ∪
    (V ⁻¹' deviation n b δ)) ?_).trans ?_
  · intro ω hω
    by_contra hbad
    have hlow := (energy_between (n := n) (δ := δ) (x := X ω + V ω)
      (add_pos hp hb) (fun h => hbad (.inl h))).1
    have hhigh := (energy_between (n := n) (δ := δ) (x := V ω) hb
      (fun h => hbad (.inr h))).2
    simp only [Set.mem_ofPred_eq, add_sub_cancel_left, Real.exp_lt_exp] at hω
    linarith only [hlow,hhigh,hω]
  · exact (measureReal_union_le _ _).trans ((add_le_add hY hV).trans (le_of_eq (by ring)))


/-- Finite block length. The first vector is the desired word, the second
the interfering word and the third the channel noise. -/
theorem miss_bound (hn : 0 < n) (hp : 0 < p) (hq : 0 < q) (g : ℝ) (hd : 0 < δ) :
    let b := 1 + g^2*q
    ((white (Space n) p).prod ((white (Space n) q).prod (stdGaussian (Space n)))).real
      {z | CodeScore.score p b (z.1, z.1 + (g • z.2.1 + z.2.2)) <
        Real.exp ((n:ℝ)*(Real.log (1+p/b)/2-δ))} ≤ 4 / ((n:ℝ)*δ^2) := by
  intro b
  have hb : 0 < b := by unfold b; positivity
  let μ := (white (Space n) p).prod ((white (Space n) q).prod (stdGaussian (Space n)))
  let V := fun z : Space n × Space n × Space n => g • z.2.1 + z.2.2
  have hV : μ.map V = white (Space n) b :=
    (noise_prod_law n p q g).trans (CodeScore.noise_law n hq g)
  exact miss_of_energy_bounds μ Prod.fst V hp hb
    (lift_deviation μ _ (by unfold V; fun_prop) (CodeScore.output_law n hp hq g)
      (white_deviation hn (add_pos hp hb) hd))
    (lift_deviation μ V (by unfold V; fun_prop) hV (white_deviation hn hb hd))

/-- With any fixed positive rate slack, the miss probability eventually
falls below every positive tolerance. -/
theorem miss {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (g : ℝ) {δ ε : ℝ}
    (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, let b := 1+g^2*q
      ((white (Space n) p).prod ((white (Space n) q).prod (stdGaussian (Space n)))).real
        {z | CodeScore.score p b (z.1, z.1 + (g • z.2.1 + z.2.2)) <
          Real.exp ((n:ℝ)*(Real.log (1+p/b)/2-δ))} ≤ ε := by
  filter_upwards [eventually_gt_atTop 0, (vanishing hd).eventually_lt_const he] with n hn h
  exact (miss_bound hn hp hq g hd).trans h.le

end
end TIN.CodeMiss
