import TIN.Weights
import TIN.Logarithmic
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Strict decrease of the comparison ratio

In the symmetrized double series the two powers of z and y/x have
the same ordering. All terms of the difference are nonnegative,
and the pair of exponents one and two gives a strict inequality.
-/

namespace TIN.RatioStrict

open Weights Set

noncomputable section

private def term (x : ℝ) (i : ℕ) := x ^ (i + 1) / ((i : ℝ) + 2)

private theorem term_mul (z x : ℝ) (i : ℕ) :
    term (z*x) i = z ^ (i+1) * term x i := by
  rw [term, term, mul_pow, mul_div_assoc]

private theorem pair_sum {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    HasSum (fun p : ℕ × ℕ => term x p.1 * term y p.2) (phi x * phi y) := by
  have hx' : HasSum (term x) (phi x) := Logarithmic.phi_hasSum hx.1.le hx.2
  have hy' : HasSum (term y) (phi y) := Logarithmic.phi_hasSum hy.1.le hy.2
  have hx₀ := hx.1
  have hy₀ := hy.1
  exact hx'.mul hy' (hx'.summable.mul_of_nonneg hy'.summable
    (fun _ => by unfold term; positivity) (fun _ => by unfold term; positivity))

/-- Strict version of the ratio comparison in the elimination of the weights. -/
theorem phi_ratio_strict {x y z : ℝ} (hy : 0 < y) (hyx : y < x) (hx : x < 1)
    (hz : 0 < z) (hz' : z < 1) :
    phi (z * x) / phi x < phi (z * y) / phi y := by
  have hx₀ := hy.trans hyx
  have hy₁ := hyx.trans hx
  have hzx : z*x ∈ Ioo (0 : ℝ) 1 :=
    ⟨mul_pos hz hx₀, (mul_lt_of_lt_one_left hx₀ hz').trans hx⟩
  have hzy : z*y ∈ Ioo (0 : ℝ) 1 :=
    ⟨mul_pos hz hy, (mul_lt_of_lt_one_left hy hz').trans hy₁⟩
  have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨hx₀,hx⟩
  have hy' : y ∈ Ioo (0 : ℝ) 1 := ⟨hy,hy₁⟩
  let q := y / x
  have hq : 0 < q := div_pos hy hx₀
  have hq' : q < 1 := (div_lt_one hx₀).mpr hyx
  have hqmul : q * x = y := div_mul_cancel₀ y hx₀.ne'
  have gap (i j : ℕ) :
      (term (z*y) i * term x j + term x i * term (z*y) j) -
      (term (z*x) i * term y j + term y i * term (z*x) j) =
      (z^(i+1) - z^(j+1)) * (q^(i+1) - q^(j+1)) * (term x i * term x j) := by
    rw [← hqmul, term_mul z, term_mul z, term_mul z, term_mul z, term_mul q, term_mul q]
    ring
  rw [div_lt_div_iff₀ (phi_pos hx₀ hx) (phi_pos hy hy₁)]
  suffices phi (z*x) * phi y + phi y * phi (z*x) <
      phi (z*y) * phi x + phi x * phi (z*y) by linarith only [this]
  refine hasSum_lt (i := (0,1)) ?_ ?_
    ((pair_sum hzx hy').add (pair_sum hy' hzx))
    ((pair_sum hzy hx').add (pair_sum hx' hzy))
  · rintro ⟨i,j⟩
    dsimp only
    rw [← sub_nonneg, gap]
    apply mul_nonneg _ (by unfold term; positivity)
    rcases le_total i j with h | h
    · exact mul_nonneg
        (sub_nonneg.mpr (pow_le_pow_of_le_one hz.le hz'.le (Nat.succ_le_succ h)))
        (sub_nonneg.mpr (pow_le_pow_of_le_one hq.le hq'.le (Nat.succ_le_succ h)))
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (pow_le_pow_of_le_one hz.le hz'.le (Nat.succ_le_succ h)))
        (sub_nonpos.mpr (pow_le_pow_of_le_one hq.le hq'.le (Nat.succ_le_succ h)))
  · dsimp only
    rw [← sub_pos, gap]
    have hs {u : ℝ} (hu : 0 < u) (hu' : u < 1) : 0 < u^(0+1) - u^(1+1) := by
      rw [pow_one, pow_two]
      exact sub_pos.mpr (mul_lt_of_lt_one_right hu hu')
    exact mul_pos (mul_pos (hs hz hz') (hs hq hq')) (by unfold term; positivity)

theorem strictAntiOn {z : ℝ} (hz : 0 < z) (hz' : z < 1) :
    StrictAntiOn (fun v => phi (z*v) / phi v) (Ioo (0 : ℝ) 1) :=
  fun _ hu _ hv huv => phi_ratio_strict hu.1 huv hv.2 hz hz'

end
end TIN.RatioStrict
