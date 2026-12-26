import TIN.Comparison
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Appendix A without differentiating the optimizing law

At a fixed time the optimizer gives a function touching the value from above.
Its right derivative suffices. If the value increased between two times,
subtracting a small positive linear function would give an interior or
left-endpoint minimum. At that point the touching function would have
strictly positive right derivative. Lower semicontinuity supplies the
minimum and can itself be obtained from continuous dual lower bounds.
-/

namespace TIN.Envelope

open Set Filter Topology

variable {V : ℝ → ℝ} {s : Set ℝ} {t τ b : ℝ}

/-- Approximate dual lower supports suffice. No maximizer is required. -/
theorem lower_of_support
    (h : ∀ t ∈ s, ∀ c < V t, ∃ L : ℝ → ℝ,
      ContinuousWithinAt L s t ∧ c < L t ∧ ∀ᶠ u in 𝓝[s] t, L u ≤ V u) :
    LowerSemicontinuousOn V s := by
  intro t ht c hc
  obtain ⟨L, hL, hcL, hle⟩ := h t ht c hc
  filter_upwards [hL.eventually (lt_mem_nhds hcL), hle] with u hu hu'
  exact lt_of_lt_of_le hu hu'

/-- A frozen competitor need only be available to the right. -/
def Touch (V : ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ (U : ℝ → ℝ) (d : ℝ), V t = U t ∧ (∀ᶠ u in 𝓝[>] t, V u ≤ U u) ∧
    HasDerivWithinAt U d (Ioi t) t ∧ d ≤ 0

/-- At the very first time a continuous upper support suffices. -/
def Initial (V : ℝ → ℝ) (τ : ℝ) : Prop :=
  ∃ U : ℝ → ℝ, V τ = U τ ∧ (∀ᶠ u in 𝓝[>] τ, V u ≤ U u) ∧
    ContinuousWithinAt U (Ioi τ) τ

theorem Touch.initial (h : Touch V t) : Initial V t := by
  obtain ⟨U, _, he, hu, hd, _⟩ := h
  exact ⟨U, he, hu, hd.continuousWithinAt⟩

/-- The compact-minimum argument needs no derivative of the value itself. -/
theorem antitoneOn_of_touches (hs : OrdConnected s) (hl : LowerSemicontinuousOn V s)
    (hu : ∀ t ∈ s, Touch V t) : AntitoneOn V s := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hxy
  · exact le_rfl
  by_contra! hlt
  obtain ⟨ε, hε, hε'⟩ := exists_between (div_pos (sub_pos.mpr hlt) (sub_pos.mpr hxy))
  have htilt : ε * (y - x) < V y - V x := (lt_div_iff₀ (sub_pos.mpr hxy)).mp hε'
  have hc : ContinuousOn (fun z : ℝ => -(ε * z)) (Icc x y) :=
    (continuousOn_const.mul continuousOn_id).neg
  have hl' := (hl.mono (hs.out hx hy)).add hc.lowerSemicontinuousOn
  obtain ⟨t, ht, hmin⟩ := hl'.exists_isMinOn (nonempty_Icc.mpr hxy.le) isCompact_Icc
  have hty : t < y := by
    refine lt_of_le_of_ne ht.2 ?_
    rintro rfl
    have h := hmin (left_mem_Icc.mpr hxy.le)
    dsimp at h
    linarith only [h, htilt]
  obtain ⟨U, d, he, hle, hd, hd'⟩ := hu t (hs.out hx hy ht)
  suffices ε ≤ d from (hε.not_ge (this.trans hd')).elim
  apply ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (show t ∉ Ioi t by simp)).mp hd)
  filter_upwards [Ioo_mem_nhdsGT hty, hle] with u htu hu'
  rw [slope_def_field, le_div_iff₀ (sub_pos.mpr htu.1)]
  have hm := hmin (show u ∈ Icc x y from ⟨ht.1.trans htu.1.le, htu.2.le⟩)
  dsimp at hm
  linarith only [hm, hu', he]

/-- The initial time needs no derivative sign or lower semicontinuity. -/
theorem antitoneOn_Ico (hl : LowerSemicontinuousOn V (Ioo τ b)) (hτ : Initial V τ)
    (hu : ∀ t ∈ Ioo τ b, Touch V t) : AntitoneOn V (Ico τ b) := by
  have hv := antitoneOn_of_touches ordConnected_Ioo hl hu
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hxy
  · exact le_rfl
  have hy' : y ∈ Ioo τ b := ⟨hx.1.trans_lt hxy, hy.2⟩
  rcases hx.1.eq_or_lt with rfl | hx'
  · obtain ⟨U, he, hle, hc⟩ := hτ
    rw [he]
    apply ge_of_tendsto hc
    filter_upwards [Ioo_mem_nhdsGT hxy, hle] with u hu' hu''
    exact (hv ⟨hu'.1, hu'.2.trans hy.2⟩ hy' hu'.2.le).trans hu''
  · exact hv ⟨hx', hx.2⟩ hy' hxy.le

end TIN.Envelope

namespace TIN.Heat

open Set Filter Topology Sharp

variable {m τ a t : ℝ} {V K : ℝ → ℝ}

/-- On freezing a minimizing law, its cost is its own upper bound.
The heat and calibration argument therefore applies to this differentiable
function, with no differentiability assumption on the value. -/
theorem LocalData.touch (hm : 0 < m) (hτ : 0 < τ) (ha : 1 ≤ a)
    (hu : a ≤ (1 + m) / (m + τ))
    (he : ∀ x ∈ Ico τ 1, 0 < K x ∧ weight τ a x * H m x (K x) = a * h0 m)
    (ht : t ∈ Ioo τ 1) (hdata : LocalData m τ a K V t) : Envelope.Touch V t := by
  obtain ⟨Do, Dc, do', dc', Lo, Lc, B, G, F, hdo, hdc, hle, heq,
    ho, hc, hl, hstation, hs⟩ := hdata
  let U := fun x => weight τ a x * Do x + mu τ a K x * Dc x
  have hK := ((interpolation_smooth hm hτ ha he).differentiableOn
    (by simp)).differentiableAt (Ico_mem_nhds ht.1 ht.2)
  have hw := (weight_deriv τ a t).differentiableAt
  have hd : DifferentiableAt ℝ U t :=
    (hw.mul hdo.differentiableAt).add ((hw.mul hK).mul hdc.differentiableAt)
  have hU : LocalData m τ a K U t :=
    ⟨Do, Dc, do', dc', Lo, Lc, B, G, F, hdo, hdc, Eventually.of_forall (fun _ => le_rfl),
      rfl, ho, hc, hl, hstation, hs⟩
  exact ⟨U, deriv U t, heq, hle.filter_mono nhdsWithin_le_nhds, hd.hasDerivAt.hasDerivWithinAt,
    value_deriv_nonpos hm hτ ha hu he ht hd hU⟩

/-- Even if the scalar interpolation is specified only on the half-open
interval, the frozen cost supplies a right-continuous support at its start. -/
theorem LocalData.initial (hm : 0 < m) (hτ : 0 < τ) (hτ1 : τ < 1) (ha : 1 ≤ a)
    (he : ∀ x ∈ Ico τ 1, 0 < K x ∧ weight τ a x * H m x (K x) = a * h0 m)
    (hdata : LocalData m τ a K V τ) : Envelope.Initial V τ := by
  obtain ⟨Do, Dc, _, _, _, _, _, _, _, hdo, hdc, hle, heq, _⟩ := hdata
  have hK : ContinuousWithinAt K (Ioi τ) τ :=
    ((interpolation_smooth hm hτ ha he).continuousOn τ ⟨le_rfl, hτ1⟩).mono_of_mem_nhdsWithin
      (Ico_mem_nhdsGT hτ1)
  have hw : ContinuousWithinAt (weight τ a) (Ioi τ) τ :=
    (weight_deriv τ a τ).continuousAt.continuousWithinAt
  exact ⟨fun x => weight τ a x * Do x + mu τ a K x * Dc x, heq,
    hle.filter_mono nhdsWithin_le_nhds,
    (hw.mul hdo.continuousAt.continuousWithinAt).add
      ((hw.mul hK).mul hdc.continuousAt.continuousWithinAt)⟩

theorem value_antitoneOn_of_envelope (hm : 0 < m) (hτ : 0 < τ) (ha : 1 ≤ a)
    (hu : a ≤ (1 + m) / (m + τ))
    (he : ∀ x ∈ Ico τ 1, 0 < K x ∧ weight τ a x * H m x (K x) = a * h0 m)
    (hl : LowerSemicontinuousOn V (Ioo τ 1)) (hi : Envelope.Initial V τ)
    (hdata : ∀ t ∈ Ioo τ 1, LocalData m τ a K V t) :
    AntitoneOn V (Ico τ 1) :=
  Envelope.antitoneOn_Ico hl hi fun t ht =>
    LocalData.touch hm hτ ha hu he ht (hdata t ht)

end TIN.Heat

namespace TIN.Comparison

open MeasureTheory Filter Topology Sharp Endpoint Set
open scoped ContDiff

noncomputable section

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {m τ a k out noise : ℝ} {P Q : ProbabilityMeasure E} {K : ℝ → ℝ}

/-- The optimizing laws can be chosen separately at each time. Only the
value has a lower semicontinuity requirement, restricted to interior times.
At the initial time only an upper support is needed. -/
structure EnvelopePath (P Q : ProbabilityMeasure E) (m τ a out noise : ℝ) (K : ℝ → ℝ) where
  J : ℝ → ProbabilityMeasure (E × E)
  R : ℝ → ProbabilityMeasure (E × E)
  G : ℝ → ProbabilityMeasure E
  V : ℝ → ℝ
  lower : LowerSemicontinuousOn V (Ioo τ 1)
  initial : Envelope.Initial V τ
  data : ∀ t ∈ Ioo τ 1, Heat.LocalData m τ a K V t
  realized : ∀ t ∈ Ico τ 1, D (output (J t), G t) ≠ ⊤ ∧ D (J t, R t) ≠ ⊤ ∧
      V t = weight τ a t * (D (output (J t), G t)).toReal +
        weight τ a t * K t * (D (J t, R t)).toReal
  competitor : V τ ≤ out + K τ * noise
  weakOutput : Tendsto (fun t => output (R t)) (𝓝[<] 1) (𝓝 P)
  weakReference : Tendsto G (𝓝[<] 1) (𝓝 Q)

/-- Any path in the original formulation supplies these weaker data. -/
def Path.toEnvelope (p : Path P Q m τ a out noise K) (hτ1 : τ < 1) :
    EnvelopePath P Q m τ a out noise K where
  J := p.J
  R := p.R
  G := p.G
  V := p.V
  lower := p.continuous.lowerSemicontinuousOn.mono Ioo_subset_Ico_self
  initial := ⟨p.V, rfl, Eventually.of_forall (fun _ => le_rfl),
    (p.continuous τ ⟨le_rfl, hτ1⟩).mono_of_mem_nhdsWithin (Ico_mem_nhdsGT hτ1)⟩
  data := p.data
  realized := p.realized
  competitor := p.competitor
  weakOutput := p.weakOutput
  weakReference := p.weakReference

def EnvelopeRealized (P Q : ProbabilityMeasure E) (m τ a out noise : ℝ) : Prop :=
  ∀ K : ℝ → ℝ,
    (∀ t ∈ Ico τ 1, 0 < K t ∧ weight τ a t * H m t (K t) = a * h0 m) →
    ContDiffOn ℝ ∞ K (Ico τ 1) → Nonempty (EnvelopePath P Q m τ a out noise K)

theorem finite_input_of_envelope (hm : 0 < m) (ht : 0 < τ) (ht1 : τ < 1)
    (ha : 1 ≤ a) (hk : 0 < k) (test : scalarTest m τ k a) (hn : 0 ≤ noise)
    (opt : EnvelopeRealized P Q m τ a out noise) :
    D (P,Q) ≠ ⊤ ∧ a * (D (P,Q)).toReal ≤ out + k * noise := by
  obtain ⟨K, he, hinit, hs, _⟩ := smooth_interpolation hm ht ht1 hk ha test
  obtain ⟨p⟩ := opt K he hs
  have hv := Heat.value_antitoneOn_of_envelope hm ht ha test.1 he p.lower p.initial p.data
  obtain ⟨hf, hl⟩ := Pinsker.endpoint hm ht ht1 ha he hv p.realized
    p.weakOutput p.weakReference (lowerSemicontinuous_D (P, Q))
  exact ⟨hf, hl.trans (p.competitor.trans (by gcongr))⟩

/-- The receiver comparison for an arbitrary input, using paths of the
weaker kind only for the approximating inputs. -/
theorem receiver_of_envelopes (M : ProbabilityMeasure Ω) {X Z : Ω → E} (hz : Measurable Z)
    {A : ℕ → Ω → E} {cost : ℕ → ℝ}
    (meas : ∀ i, Measurable (A i))
    (lp : ∀ i, MemLp (A i - X) 2 (M : Measure Ω))
    (mse : Tendsto (fun i => ∫ x, ‖A i x - X x‖ ^ 2 ∂(M : Measure Ω)) atTop (𝓝 0))
    (nonneg : ∀ i, 0 ≤ cost i)
    (change : ∀ i, cost i ≤ noise + (∫ x, ‖A i x - X x‖ ^ 2 ∂(M : Measure Ω)) / (2 * τ))
    (path : ∀ i b, 1 ≤ b → b ≤ (1 + m) / (m + τ) →
      EnvelopeRealized (M.map (A i + Z)) Q m τ b out (cost i))
    (ho : 0 ≤ out) (hn : 0 ≤ noise) :
    Chord.Comparison m τ out (D (M.map (X + Z), Q)).toReal noise := by
  intro hm ht ht1 b k hb hk test
  exact (arbitrary_input M meas hz lp mse (zero_lt_one.trans_le hb) hk.le ht ho hn
    (fun i => finite_input_of_envelope hm ht ht1 hb hk test (nonneg i) (path i b hb test.1))
    change (lowerSemicontinuous_D _)).2

end

end TIN.Comparison
