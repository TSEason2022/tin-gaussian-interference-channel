import TIN.Expurgate

/-!
# From an achievable sum rate to a fixed pair of rates

Truncate the first rate at the target sum before passing to a convergent
subsequence. The complementary target is then achievable on the very same
codes, even when the original individual rates do not converge.
-/

namespace TIN.RatePair

open Encoding PhysicalCode Filter
open scoped Topology

variable {R g₁ g₂ P Q : ℝ}

private theorem rate_nonneg {m : ℕ} (hm : 0 < m) (n : ℕ) :
    0 ≤ Real.log m / n :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast hm : 1 ≤ (m : ℝ))) (Nat.cast_nonneg n)

private theorem truncate_sum (w : Trial) {δ : ℝ} (hd : 0 < δ)
    (h : R - δ ≤ w.code.rate) :
    R - δ ≤ min R (Real.log w.M / w.n) + Real.log w.N / w.n := by
  rcases le_total R (Real.log w.M / w.n) with h₁ | h₁
  · rw [min_eq_left h₁]
    exact (sub_le_self _ hd.le).trans (le_add_of_nonneg_right (rate_nonneg w.hk w.n))
  · rw [min_eq_right h₁, ← add_div]
    exact h

/-- One fixed nonnegative split of R works at every accuracy and length
requirement. Both individual rate guarantees hold on a single trial. -/
theorem split (hr : R ∈ Expurgate.PeakRates g₁ g₂ P Q) :
    ∃ r₁ r₂ : ℝ, 0 ≤ r₁ ∧ 0 ≤ r₂ ∧ r₁ + r₂ = R ∧
      ∀ k : ℕ, ∀ δ : ℝ, 0 < δ → ∃ w : Trial, Realizes g₁ g₂ w ∧
        Subcode.Peak w P Q ∧ k ≤ w.n ∧ w.code.error ≤ δ ∧
        r₁ - δ ≤ Real.log w.M / w.n ∧ r₂ - δ ≤ Real.log w.N / w.n := by
  obtain ⟨hR, w, hw, hp, hn, he, hs⟩ := Expurgate.peak_iff_sequence.mp hr
  let u := fun i => min R (Real.log (w i).M / (w i).n)
  have hu (i : ℕ) : u i ∈ Set.Icc 0 R :=
    ⟨le_min hR (rate_nonneg (w i).hm _), min_le_left ..⟩
  obtain ⟨r, hr, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hu
  refine ⟨r, R - r, hr.1, sub_nonneg.mpr hr.2, add_sub_cancel .., ?_⟩
  intro k δ hδ
  have ht := hφ.tendsto_atTop
  have hd := half_pos hδ
  have hgood : ∀ᶠ i in atTop, k ≤ (w (φ i)).n ∧ (w (φ i)).code.error ≤ δ ∧
      r - δ ≤ Real.log (w (φ i)).M / (w (φ i)).n ∧
      R - r - δ ≤ Real.log (w (φ i)).N / (w (φ i)).n := by
    filter_upwards [ht.eventually (hn.eventually (eventually_ge_atTop k)),
      ht.eventually (he.eventually (gt_mem_nhds hδ)), ht.eventually (hs _ hd),
      hlim.eventually_const_lt (sub_lt_self r hδ),
      hlim.eventually_lt_const (lt_add_of_pos_right r hd)] with i hlen herr hsum hlo hhi
    refine ⟨hlen, le_of_lt herr, hlo.le.trans (min_le_right ..), ?_⟩
    have h := truncate_sum (w (φ i)) hd hsum
    change min R (Real.log (w (φ i)).M / (w (φ i)).n) < r + δ / 2 at hhi
    linarith only [h, hhi]
  obtain ⟨i, hi⟩ := hgood.exists
  exact ⟨w (φ i), hw _, hp _, hi⟩

end TIN.RatePair
