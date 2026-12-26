import TIN.Cost

/-!
# Uniformity of the scaled two-level margins

On each fixed box the physical domain varies with the gain. A failure of a
uniform bound would allow selection of one violating physical triple at
each gain along a sequence tending to zero from the right. Taking the
supremum of the joint absolute error then gives a single vanishing error
function. This requires neither closed boxes nor attained extrema.
-/

namespace TIN.Cost

open Filter
open scoped Topology

/-- Sequential convergence for every admissible selection yields a common
upper envelope. Empty fibres are allowed, with real supremum zero. -/
private theorem envelope_of_sequences
    (A : ℝ → ℝ → ℝ → ℝ → Prop) (R : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hn : ∀ g P s L, 0 ≤ R g P s L)
    (hseq : ∀ g P s L : ℕ → ℝ, Tendsto g atTop (𝓝[>] 0) →
      (∀ᶠ n in atTop, A (g n) (P n) (s n) (L n)) →
      Tendsto (fun n => R (g n) (P n) (s n) (L n)) atTop (𝓝 0)) :
    ∃ e : ℝ → ℝ, Tendsto e (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ P s L : ℝ, A g P s L → R g P s L ≤ e g := by
  have small (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ P s L : ℝ, A g P s L → R g P s L ≤ ε := by
    by_contra h
    obtain ⟨g, hg, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp h)
    push Not at hbad
    choose P s L hA hR using hbad
    have ht := hseq g P s L hg (Eventually.of_forall hA)
    obtain ⟨n, hn⟩ := (ht.eventually_lt_const hε).exists
    exact (hR n).not_ge hn.le
  let errors := fun g => {x : ℝ | ∃ P s L : ℝ, A g P s L ∧ x = R g P s L}
  have bound {g ε : ℝ} (hb : ∀ P s L, A g P s L → R g P s L ≤ ε) :
      ε ∈ upperBounds (errors g) := by
    rintro _ ⟨P, s, L, ha, rfl⟩
    exact hb P s L ha
  refine ⟨fun g => sSup (errors g), tendsto_order.mpr ⟨?_, ?_⟩, ?_⟩
  · intro a ha
    refine Eventually.of_forall fun g => ha.trans_le (Real.sSup_nonneg ?_)
    rintro _ ⟨P, s, L, _, rfl⟩
    exact hn g P s L
  · intro a ha
    obtain ⟨b, hb, hba⟩ := exists_between ha
    filter_upwards [small b hb] with g hsmall
    exact (Real.sSup_le (fun _ hx => bound hsmall hx) hb.le).trans_lt hba
  · filter_upwards [small 1 zero_lt_one] with g hsmall P s L hA
    exact le_csSup (s := errors g) ⟨1, bound hsmall⟩ ⟨P, s, L, hA, rfl⟩

/-- Combine the two signed residual limits without requiring either
rescaled parameter to be bounded away from zero. -/
theorem uniform_of_sequences
    (hF : ∀ (K : ℝ), 0 < K → ∀ (g P s L : ℕ → ℝ), Tendsto g atTop (𝓝[>] 0) →
      (∀ᶠ n in atTop, Domain (g n) (P n) (s n) (L n) ∧
        |d (g n) (P n)| ≤ K ∧ u (g n) (s n) ≤ K ∧ v (g n) (L n) ≤ K) →
      Tendsto (fun n => F (g n) (P n) (s n) (L n) + d (g n) (P n) +
        (u (g n) (s n) + v (g n) (L n)) / 2) atTop (𝓝 0))
    (hG : ∀ (K : ℝ), 0 < K → ∀ (g P s L : ℕ → ℝ), Tendsto g atTop (𝓝[>] 0) →
      (∀ᶠ n in atTop, Domain (g n) (P n) (s n) (L n) ∧
        |d (g n) (P n)| ≤ K ∧ u (g n) (s n) ≤ K ∧ v (g n) (L n) ≤ K) →
      Tendsto (fun n => G (g n) (P n) (s n) (L n) -
        u (g n) (s n) * v (g n) (L n)) atTop (𝓝 0)) :
    UniformExpansion := by
  intro K hK
  let box := fun g P s L => Domain g P s L ∧ |d g P| ≤ K ∧ u g s ≤ K ∧ v g L ≤ K
  let R := fun g P s L =>
    |F g P s L + d g P + (u g s + v g L) / 2| + |G g P s L - u g s * v g L|
  have hs : ∀ g P s L : ℕ → ℝ, Tendsto g atTop (𝓝[>] 0) →
      (∀ᶠ n in atTop, box (g n) (P n) (s n) (L n)) →
      Tendsto (fun n => R (g n) (P n) (s n) (L n)) atTop (𝓝 0) := by
    intro g P s L hg hb
    have ht := (hF K hK g P s L hg hb).abs.add (hG K hK g P s L hg hb).abs
    simpa only [abs_zero, add_zero] using ht
  obtain ⟨e, he, hen⟩ := envelope_of_sequences box R
    (fun _ _ _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) hs
  refine ⟨e, he, ?_⟩
  filter_upwards [hen] with g hbound P s L hdom hd hu hv
  have hb := hbound P s L ⟨hdom, hd, hu, hv⟩
  exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans hb,
    (le_add_of_nonneg_left (abs_nonneg _)).trans hb⟩

end TIN.Cost
