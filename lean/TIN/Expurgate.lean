import TIN.Operational
import TIN.Subcode

/-!
# Average-power and per-codeword converses

Fix the power slack before choosing codes. A constant multiplicative error
loss can be absorbed by demanding a smaller error. A constant loss in the
logarithm of the number of message pairs costs arbitrarily little per use
by requesting a sufficiently long code. Only then do we send the power
slack to zero. The external per-codeword converse is a separate hypothesis.
-/

namespace TIN.Expurgate

noncomputable section

open Deficits Encoding PhysicalCode Operational Filter
open scoped Topology

variable {c : Channel} {g₁ g₂ ε R : ℝ}

/-- Achievable sum rates with a block energy constraint on every message.
The reliability and length quantifiers coincide with those of Encoding.rates. -/
def PeakRates (g₁ g₂ P Q : ℝ) : Set ℝ :=
  {r | 0 ≤ r ∧ ∀ k : ℕ, ∀ δ : ℝ, 0 < δ → ∃ w : Trial,
    Realizes g₁ g₂ w ∧ Subcode.Peak w P Q ∧ k ≤ w.n ∧
      w.code.error ≤ δ ∧ r - δ ≤ w.code.rate}

/-- A per-codeword constraint implies the average constraint at equal powers. -/
theorem peak_subset_average :
    PeakRates g₁ g₂ c.P₁ c.P₂ ⊆ ratesFor c g₁ g₂ := by
  rintro r ⟨hr, h⟩
  refine ⟨hr, fun k δ hd => ?_⟩
  obtain ⟨w, hw, hb, hn, he, ht⟩ := h k δ hd
  exact ⟨w, hw, hb.budget, hn, he, ht⟩

/-- Equivalent sequential formulation for a converse stated for families
of codes with vanishing average error and a lower limit on the sum rate. -/
theorem peak_iff_sequence {P Q : ℝ} :
    R ∈ PeakRates g₁ g₂ P Q ↔ 0 ≤ R ∧ ∃ w : ℕ → Trial,
      (∀ k, Realizes g₁ g₂ (w k)) ∧ (∀ k, Subcode.Peak (w k) P Q) ∧
      Tendsto (fun k => (w k).n) atTop atTop ∧
      Tendsto (fun k => (w k).code.error) atTop (𝓝 0) ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, R - δ ≤ (w k).code.rate := by
  constructor
  · rintro ⟨hr, h⟩
    let δ := fun k : ℕ => 1 / ((k : ℝ) + 1)
    have hδ : ∀ k, 0 < δ k := fun k => by unfold δ; positivity
    have lim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    choose w hw hp hn he hl using fun k => h k (δ k) (hδ k)
    refine ⟨hr, w, hw, hp, tendsto_atTop_mono hn tendsto_id, ?_, ?_⟩
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
        (fun k => (w k).code.error_mem.1) he
    · intro ε hε
      filter_upwards [lim.eventually (gt_mem_nhds hε)] with k hk
      exact (sub_le_sub_left (le_of_lt hk) R).trans (hl k)
  · rintro ⟨hr, w, hw, hp, hn, he, hl⟩
    refine ⟨hr, fun k δ hd => ?_⟩
    obtain ⟨m, hm, herr, hrate⟩ := ((hn.eventually (eventually_ge_atTop k)).and
      ((he.eventually (gt_mem_nhds hd)).and (hl δ hd))).exists
    exact ⟨w m, hw m, hp m, hm, le_of_lt herr, hrate⟩

/-- Expurgate at fixed positive slack. The required original tolerance is
the smaller of half the target tolerance and the target divided by the
error factor. Request length at least twice the log loss divided by the
target tolerance. -/
theorem subset_peak_nonneg (hp : 0 ≤ c.P₁) (hq : 0 ≤ c.P₂) (he : 0 < ε) :
    ratesFor c g₁ g₂ ⊆ PeakRates g₁ g₂ (c.P₁ + ε) (c.P₂ + ε) := by
  intro R hr
  refine ⟨hr.1, fun k δ hδ => ?_⟩
  let C := Subcode.C c.P₁ c.P₂ ε
  let L := Subcode.L c.P₁ c.P₂ ε
  have hC : 0 < C := Subcode.C_pos hp hq he
  obtain ⟨m, hm⟩ := exists_nat_gt (L / (δ / 2))
  have ht : 0 < min (δ / 2) (δ / C) := lt_min (half_pos hδ) (div_pos hδ hC)
  obtain ⟨w, hw, hb, hn, herr, hrate⟩ := hr.2 (max k m) _ ht
  obtain ⟨v, hv, hlen, hgood, herr', hr'⟩ := Subcode.subcode hp hq he hw hb
  obtain ⟨hk, hm'⟩ := max_le_iff.mp hn
  refine ⟨v, hv, hgood, hlen.symm ▸ hk, herr'.trans ?_, ?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ hC).mp (herr.trans (min_le_right _ _))
  · have hL : L / w.n ≤ δ / 2 := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr w.hn), mul_comm]
      exact (div_le_iff₀ (half_pos hδ)).mp (hm.le.trans (Nat.cast_le.mpr hm'))
    exact le_trans (by linarith only [hL, hrate, min_le_left (δ / 2) (δ / C)]) hr'

/-- The inclusion in the positive-power setting of the transition theorem. -/
theorem subset_peak (hp : 0 < c.P₁) (hq : 0 < c.P₂) (he : 0 < ε) :
    ratesFor c g₁ g₂ ⊆ PeakRates g₁ g₂ (c.P₁ + ε) (c.P₂ + ε) :=
  subset_peak_nonneg hp.le hq.le he

/-- The converse need only hold for all sufficiently small positive
increments. Its upper bound may vary with the increment. -/
theorem limit_upper {U : ℝ → ℝ} {B : ℝ}
    (hlim : Tendsto U (𝓝[>] 0) (𝓝 B))
    (hu : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      U ε ∈ upperBounds (PeakRates g₁ g₂ (c.P₁ + ε) (c.P₂ + ε))) :
    B ∈ upperBounds (ratesFor c g₁ g₂) := by
  intro r hr
  apply ge_of_tendsto hlim
  filter_upwards [eventually_mem_nhdsWithin, hu] with ε hε h
  exact h (subset_peak_nonneg (c := c) c.hp₁ c.hp₂ hε hr)

/-- A corresponding upper bound on the supremum of the average-power
rates. The always silent code supplies nonemptiness. -/
theorem limit_capacity {U : ℝ → ℝ} {B : ℝ}
    (hlim : Tendsto U (𝓝[>] 0) (𝓝 B))
    (hu : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      U ε ∈ upperBounds (PeakRates g₁ g₂ (c.P₁ + ε) (c.P₂ + ε))) :
    sSup (ratesFor c g₁ g₂) ≤ B :=
  csSup_le ⟨0, RateBound.zero_rate c g₁ g₂⟩ (fun _ hr => limit_upper (c := c) hlim hu hr)

end

end TIN.Expurgate
