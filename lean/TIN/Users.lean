import Letters.Operational
import TIN.RatePair
import TIN.BridgeDecoder

/-!
# Peak-constrained trials give operational rate pairs

In a physical trial the gain index labels the interfering transmitter.
Letters indexes the same gains by receiving terminal. Thus the pair
of signed gains is reversed, while message rates and powers stay in order.
Both models use natural logarithms per real channel use.
-/

namespace TIN.Users

open Encoding PhysicalCode

variable {R g₁ g₂ P Q : ℝ} {w : Trial}

/-- No rate or individual error changes when a finite trial is written
as two users. The two decoders need only be measurable. -/
theorem users_exact (hw : Realizes g₁ g₂ w) (hb : Subcode.Peak w P Q) :
    ∃ u v : Letters.Operational.User w.n,
      u.energy P ∧ v.energy Q ∧
      u.rate = Real.log w.M / w.n ∧ v.rate = Real.log w.N / w.n ∧
      u.error v g₂ = w.first.error ∧ v.error u g₁ = w.second.error := by
  obtain ⟨f, hf, h₁⟩ := hw.first
  obtain ⟨j, hj, h₂⟩ := hw.second
  refine ⟨BridgeDecoder.user w.hm (word w.x₁) f hf,
    BridgeDecoder.user w.hk (word w.x₂) j hj,
    BridgeDecoder.energy w.hm w.x₁ f hf hb.1,
    BridgeDecoder.energy w.hk w.x₂ j hj hb.2,
    BridgeDecoder.user_rate _ _ _ _, BridgeDecoder.user_rate _ _ _ _, ?_, ?_⟩
  · exact BridgeDecoder.error_eq w.hm w.hk hf hj h₁
  · exact BridgeDecoder.error_eq w.hk w.hm hj hf h₂

/-- The common experiment uses the probability of at least one error.
Its upper bound by twice the larger marginal error is a union bound. -/
theorem users (hw : Realizes g₁ g₂ w) (hb : Subcode.Peak w P Q) :
    ∃ u v : Letters.Operational.User w.n,
      u.energy P ∧ v.energy Q ∧
      u.rate = Real.log w.M / w.n ∧ v.rate = Real.log w.N / w.n ∧
      u.rate + v.rate = w.code.rate ∧
      Letters.Operational.error g₂ g₁ u v ≤ 2 * w.code.error := by
  obtain ⟨u, v, hu, hv, hr, hs, he₁, he₂⟩ := users_exact hw hb
  refine ⟨u, v, hu, hv, hr, hs, ?_, ?_⟩
  · rw [hr, hs, ← add_div]
    rfl
  · apply (Letters.Operational.error_le u v g₂ g₁).trans
    rw [he₁, he₂, two_mul]
    exact add_le_add (le_max_left ..) (le_max_right ..)

/-- Split the sum rate into two simultaneous limiting rates and ask for
half the target error tolerance to absorb the preceding union bound. -/
theorem mem_sum (hr : R ∈ Expurgate.PeakRates g₁ g₂ P Q) :
    R ∈ (fun z : ℝ × ℝ => z.1 + z.2) '' Letters.Operational.region g₂ g₁ P Q := by
  obtain ⟨r, s, hr₀, hs₀, hrs, code⟩ := RatePair.split hr
  refine ⟨(r, s), ⟨hr₀, hs₀, ?_⟩, hrs⟩
  intro ε hε N
  obtain ⟨w, hw, hb, hn, he, hr, hs⟩ := code N (ε / 2) (half_pos hε)
  obtain ⟨u, v, hu, hv, hu', hv', _, herr⟩ := users hw hb
  refine ⟨w.n, w.hn, hn, u, v, hu, hv, ?_, ?_, ?_⟩
  · rw [hu']
    exact (sub_le_sub_left (half_le_self hε.le) r).trans hr
  · rw [hv']
    exact (sub_le_sub_left (half_le_self hε.le) s).trans hs
  · linarith only [he, herr]

/-- The real supremum is an upper bound once the image set is bounded. -/
theorem le_sumCapacity (hr : R ∈ Expurgate.PeakRates g₁ g₂ P Q)
    (hb : BddAbove ((fun z : ℝ × ℝ => z.1 + z.2) '' Letters.Operational.region g₂ g₁ P Q)) :
    R ≤ Letters.Operational.sumCapacity g₂ g₁ P Q :=
  le_csSup hb (mem_sum hr)

/-- A nonzero capacity identity also certifies boundedness because the
real supremum of a set unbounded above is defined to be zero in Lean. -/
theorem le_sumCapacity_of_ne_zero (hr : R ∈ Expurgate.PeakRates g₁ g₂ P Q)
    (hc : Letters.Operational.sumCapacity g₂ g₁ P Q ≠ 0) :
    R ≤ Letters.Operational.sumCapacity g₂ g₁ P Q :=
  le_sumCapacity hr (by
    by_contra hu
    exact hc (Real.sSup_of_not_bddAbove hu))


end TIN.Users
