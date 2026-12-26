import TIN.Fano
import TIN.Symmetric
import TIN.Weighted
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# From finite encoders and decoder laws to the two capacity statements

The deterministic encoders have separate, independent uniform messages. A
receiver's decoding kernel specifies the probabilities of its estimates given
both messages. Averaging over the other message constructs the joint table
used by the finite Fano theorem. We use the maximum of the two average errors.
Its convergence to zero is equivalent to vanishing probability of either
receiver making an error, by the union bound.

An experiment supplies a realizability predicate for these finite records.
Its continuous channel interpretation remains external. The assumptions in
Laws identify precisely the entropy and coding inputs to the two results.
-/

namespace TIN.Encoding

noncomputable section

open Deficits Filter Topology Regions

/-- Decoding probabilities conditional on the intended and interfering messages,
respectively. No independence of the two estimates is required. -/
structure Decoder (M N : ℕ) where
  prob : Fin M → Fin N → Fin M → ℝ
  nonneg : ∀ i k j, 0 ≤ prob i k j
  total : ∀ i k, ∑ j, prob i k j = 1

/-- The two independent uniform message probabilities are multiplied before
summing over the interfering message. -/
def Decoder.table {M N : ℕ} (d : Decoder M N) (hM : 0 < M) (hN : 0 < N) : Fano.Joint M where
  size_pos := hM
  p i j := (1 / (M : ℝ)) * ((1 / (N : ℝ)) * ∑ k, d.prob i k j)
  nonneg i j := mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _))
    (mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun k _ => d.nonneg i k j))
  uniform i := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    simp only [d.total, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, one_div_mul_cancel (Nat.cast_pos.mpr hN : 0 < (N : ℝ)).ne']

/-- The transmitted n-vectors are deterministic functions of the individual
messages. The block field contains the five unscaled differential entropies. -/
structure Trial where
  n : ℕ
  M : ℕ
  N : ℕ
  hn : 0 < n
  hm : 0 < M
  hk : 0 < N
  x₁ : Fin M → Fin n → ℝ
  x₂ : Fin N → Fin n → ℝ
  d₁ : Decoder M N
  d₂ : Decoder N M
  block : Block

namespace Trial

variable (w : Trial)

def first := w.d₁.table w.hm w.hk
def second := w.d₂.table w.hk w.hm

/-- Both average power constraints with the two message counts cleared. -/
def Budget (P Q : ℝ) : Prop :=
  (∑ i, ∑ t, w.x₁ i t ^ 2) ≤ w.M * (w.n * P) ∧
  (∑ j, ∑ t, w.x₂ j t ^ 2) ≤ w.N * (w.n * Q)

/-- Each decoder's average error and each message count are computed or
taken from the actual finite record. -/
def code : Code where
  length := w.n
  messages₁ := w.M
  messages₂ := w.N
  error := max w.first.error w.second.error
  block := w.block
  length_pos := w.hn
  size₁_pos := w.hm
  size₂_pos := w.hk
  error_mem := ⟨w.first.error_mem.1.trans (le_max_left ..),
    max_le w.first.error_mem.2 w.second.error_mem.2⟩

/-- The only two data processing inequalities used for the decoders. -/
def DPI : Prop :=
  w.first.information ≤ I w.block.hY₁ w.block.hV₁ ∧
  w.second.information ≤ I w.block.hY₂ w.block.hV₂

theorem fano (h : w.DPI) : w.code.fano :=
  Fano.code_fano w.code w.first w.second (le_max_left ..) (le_max_right ..) h.1 h.2

end Trial

/-- At fixed gains and powers, the realizable finite records, the admissible
entropy blocks and the centered full-power blocks. -/
structure Experiment where
  realizes : Trial → Prop
  admissible : ℕ → Block → Prop
  full : ℕ → Block → Prop

/-- Arbitrarily accurate finite codes exist beyond any requested length.
Each scheme has its own message counts, encoders and decoding laws. -/
def rates (d : Experiment) (P Q : ℝ) : Set ℝ :=
  {R | 0 ≤ R ∧ ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∃ w : Trial,
    d.realizes w ∧ w.Budget P Q ∧ k ≤ w.n ∧ w.code.error ≤ ε ∧ R - ε ≤ w.code.rate}

/-- External hypotheses on one experiment. The two-mode Gaussian coding
assumption concerns the set of rates defined by finite trials above. -/
structure Laws (c : Channel) (d : Experiment) : Prop where
  admissibility : ∀ w, d.realizes w → w.Budget c.P₁ c.P₂ → d.admissible w.n w.block
  processing : ∀ w, d.realizes w → w.Budget c.P₁ c.P₂ → w.DPI
  padding : Padding c d.admissible d.full
  comparisons : ∀ n e, 0 < n → d.full n e → Chord.BlockFacts c n e
  bounded : BddAbove (rates d c.P₁ c.P₂)
  sharing : Model.Sharing c (rates d c.P₁ c.P₂)

variable {c : Channel} {d : Experiment}

/-- Choose tolerances 1/(k+1). The sequence of code lengths tends to infinity,
both average errors tend to zero and the lower limit of the sum rates is at
least R. The per-receiver Fano inequalities are derived from the finite tables. -/
theorem Laws.supported (h : Laws c d) {R : ℝ} (hr : R ∈ rates d c.P₁ c.P₂) :
    Supported d.admissible R := by
  let δ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hδ : ∀ k, 0 < δ k := fun k => one_div_pos.mpr
    (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos)
  have lim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose w valid budget len err lower using fun k => hr.2 k (δ k) (hδ k)
  refine ⟨fun k => (w k).code, fun k => h.admissibility _ (valid k) (budget k),
    fun k => (w k).fano (h.processing _ (valid k) (budget k)), ?_, ?_, ?_⟩
  · exact tendsto_atTop_mono len tendsto_id
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
      (fun k => (w k).code.error_mem.1) err
  · intro ε hε
    filter_upwards [lim.eventually (gt_mem_nhds hε)] with k hk
    exact (sub_le_sub_left (le_of_lt hk) R).trans (lower k)

/-- The rate set is nonempty by approximation at the original powers.
Its supremum is consequently a genuine least upper bound. -/
theorem Laws.capacity (h : Laws c d) :
    IsLUB (rates d c.P₁ c.P₂) (sSup (rates d c.P₁ c.P₂)) := by
  obtain ⟨R, hR, _⟩ := h.sharing (1/2) c.P₁ c.P₂ c.P₁ c.P₂
    (by norm_num) (by norm_num) c.hp₁ c.hp₂ c.hp₁ c.hp₂ (by ring) (by ring) 1 one_pos
  exact isLUB_csSup ⟨R, hR⟩ h.bounded

/-- The map to the abstract model derives its codes and capacity fields. -/
def Laws.inputs (h : Laws c d) : Model.Inputs c (sSup (rates d c.P₁ c.P₂)) where
  admissible := d.admissible
  full := d.full
  rates := rates d c.P₁ c.P₂
  pad := h.padding
  facts := h.comparisons
  codes _ hr := h.supported hr
  capacity := h.capacity
  sharing := h.sharing

/-! ## Complete statements for a family of experiments -/

/-- The signs can be fixed separately for each family. Arguments are the two
squared cross gains followed by the two powers. -/
abbrev Family := ℝ → ℝ → ℝ → ℝ → Experiment

/-- Capacity is defined from the finite-code criterion. The bound in Laws
and two-mode achievability ensure this supremum exists as a real number. -/
def capacity (f : Family) : Model.Bound :=
  fun q t P Q => sSup (rates (f q t P Q) P Q)

/-- Only experiments on the specified fibre need to satisfy the hypotheses. -/
def OnPair (f : Family) (u v : ℝ) : Prop :=
  ∀ ⦃q t P Q⦄ (h : TimeDivision.Compatible u v q t P Q), Laws (Model.channel h) (f q t P Q)

/-- Existence of one weight vector for all centered full-power blocks of a
specified channel. The four proofs supply the domain of the channel parameters. -/
def ByRows (f : Family) : Property :=
  fun q t P Q => ∀ (hp : 0 ≤ P) (hs : 0 ≤ Q) (hq : 0 ≤ q) (ht : 0 ≤ t),
    Weighted.W ⟨P, Q, q, t, hp, hs, hq, ht⟩ (f q t P Q).full

variable {f : Family} {u v : ℝ}

theorem OnPair.model (h : OnPair f u v) : Model.Family (capacity f) u v :=
  fun _ _ _ _ hc => ⟨(h hc).inputs⟩

theorem Laws.weighted (h : Laws c d) (hu : Chord.Uniform c) : Weighted.W c d.full := by
  obtain ⟨a, b, k, l, hw⟩ := hu
  exact ⟨a, b, k, l, fun n e hn he => (hw n e (h.comparisons n e hn he)).1⟩

/-- Sufficiency comes from the two comparisons. Necessity for the projection
uses the operational improvement in the same experiment. -/
theorem OnPair.row_bridges (h : OnPair f u v) : Projection.Bridges (ByRows f) u v where
  previous := by
    intro q t P Q hc hp _ _ _ _
    exact (h hc).weighted (Chord.previous_uniform (c := Model.channel hc) hc.hP₁ hc.hP₂ hp)
  normalized := by
    intro q t P Q hc ht _ _ _ _
    exact Weighted.W_of_test (c := Model.channel hc) hc.hP₁ hc.hP₂ (h hc).comparisons ht
  obstruction := by
    intro q t P Q hc hw
    have he := Weighted.capacity_of_W (h hc).inputs (hw hc.hP₁.le hc.hP₂.le hc.hq₁ hc.hq₂)
    exact (Model.bridges h.model).obstruction hc he

/-- Theorem 1 for positive reduced parameters. The last two statements apply
to the weighted comparisons for exactly the same full-power block classes. -/
theorem theorem_one (hu : 0 < u) (hv : 0 < v) (h : OnPair f u v) :
    (Every (Model.Optimal (capacity f)) u v ↔ u ^ 2 + v ^ 2 ≤ 1) ∧
    (SomeChannel (Model.Optimal (capacity f)) u v ↔ min u v < 1 ∨ max u v < Real.sqrt (Real.exp 1)) ∧
    (Every (ByRows f) u v ↔ u ^ 2 + v ^ 2 ≤ 1) ∧
    (SomeChannel (ByRows f) u v ↔ min u v < 1 ∨ max u v < Real.sqrt (Real.exp 1)) := by
  obtain ⟨ha, he⟩ := Model.theorem_one hu hv h.model
  obtain ⟨wa, we⟩ := Projection.classification hu.le hv.le h.row_bridges
  exact ⟨ha, he, wa, we.trans (possible_pos hu hv)⟩

/-- Theorem 1 on the axes, including both unit intercepts and the origin. -/
theorem axis (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : u = 0 ∨ v = 0) (h : OnPair f u v) :
    (Every (Model.Optimal (capacity f)) u v ↔ max u v ≤ 1) ∧
    (SomeChannel (Model.Optimal (capacity f)) u v ↔ max u v ≤ 1) ∧
    (Every (ByRows f) u v ↔ max u v ≤ 1) ∧
    (SomeChannel (ByRows f) u v ↔ max u v ≤ 1) := by
  obtain ⟨ha, he⟩ := Model.axis hu hv hz h.model
  obtain ⟨wa, we⟩ := Projection.classification hu hv h.row_bridges
  obtain ⟨hp, hd⟩ := axes hu hv hz
  exact ⟨ha, he, wa.trans hd, we.trans (hp.trans hd)⟩

/-- All symmetric experiments, with no relation assumed between different
choices of power or cross gain. -/
def OnSymmetric (f : Family) : Prop :=
  ∀ g P : ℝ, 0 ≤ g → ∀ hP : 0 < P, Laws (Symmetric.channel g P hP) (f (g ^ 2) (g ^ 2) P P)

theorem OnSymmetric.model (h : OnSymmetric f) : Symmetric.Family (capacity f) :=
  fun g P hg hp => ⟨(h g P hg hp).inputs⟩

/-- Theorem 2. The logarithmic condition includes zero gain. The first
threshold is a maximum, while the second is defined by the supremum of the
powers where the operational rate supremum equals the TIN rate. -/
theorem theorem_two (h : OnSymmetric f) :
    (∀ g P : ℝ, 0 ≤ g → 0 < P → Logarithmic.logarithmic P g →
      Symmetric.capacity (capacity f) g P = Real.log (1 + P / Logarithmic.B P (g ^ 2))) ∧
    (∀ g : ℝ, 0 < g → g < 1 / Real.sqrt 2 →
      IsGreatest {P : ℝ | 0 < P ∧ Logarithmic.logarithmic P g} (Asymptotic.P_W g)) ∧
    Tendsto (fun g : ℝ => g ^ 3 * Asymptotic.P_W g) (𝓝[>] 0) (𝓝 (Real.sqrt (Real.exp 1))) ∧
    Tendsto (fun g : ℝ => g ^ 3 * Symmetric.P_star (capacity f) g)
      (𝓝[>] 0) (𝓝 (Real.sqrt (Real.exp 1))) := by
  obtain ⟨he, hlim⟩ := Symmetric.theorem_two h.model
  exact ⟨he, fun _ hg hg' => Symmetric.P_W_isGreatest hg hg', hlim⟩

end
end TIN.Encoding
