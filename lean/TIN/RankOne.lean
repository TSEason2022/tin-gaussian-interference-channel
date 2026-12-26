import TIN.Gram
import TIN.PathIntegral
import Mathlib.Tactic.FinCases

/-!
# The rank-one endpoint in Appendix D

The sign of the interfering gain is part of the second input block. Both
coefficients in the informative row can therefore be chosen nonnegative.
The scalar d is the signal attenuation in a channel with unit noise.
-/

namespace TIN.RankOne

noncomputable section

open Matrix Gram Scaling PathData PathCheck

/-- For a rank-one parameter, the inverse in the Gram map reduces to one
scalar denominator. Its positivity is checked in physical coordinates below. -/
private theorem gram_ratio {a b c p w δ : ℝ} (hb : b^2 = a*c)
    (hδ : 1 - a*p - c*w = δ) :
    gram !![p,0;0,w] !![a,b;b,c] = !![a/δ,b/δ;b/δ,c/δ] := by
  have hdet : (1 - !![a,b;b,c] * !![p,0;0,w]).det = δ := by
    rw [det_fin_two, ← hδ]
    simp
    ring_nf
    rw [hb]
    ring
  rw [gram, Matrix.inv_def, hdet, Ring.inverse_eq_inv, Matrix.smul_mul,
    Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [div_eq_mul_inv] <;>
    ring_nf <;> rw [hb] <;> ring

/-- Reference covariance determinant for one informative row. -/
theorem reference_rank_one (p w u v : ℝ) :
    reference !![p,0;0,w] !![u^2,u*v;u*v,v^2] =
      Real.log (1 + p*u^2 + w*v^2) := by
  rw [reference, det_fin_two]
  congr 1
  simp
  ring

/-- The Gram factor and the Gaussian reference normalizer at a physical
endpoint. The same d multiplies both input signals after undoing the
two block scalings. This includes a strictly degraded endpoint. -/
theorem endpoint {P q Q r a : ℝ} (hP : 0 < P) (hq : 0 < q)
    (hQ : 0 < Q) (hr : 0 < r) (ha : 0 < a)
    (hax : a ≤ 1 / (fraction (q*P) + rho P q Q r)) :
    let D : Gram.Mat2 := !![fraction (q*P),0;0,fraction (r*Q)]
    let c := rho P q Q r * a
    let M : Gram.Mat2 := !![a,Real.sqrt (a*c);Real.sqrt (a*c),c]
    ∃ d u v : ℝ, 0 < d ∧ d ≤ 1 ∧ u * Real.sqrt (q/(1+q*P)) = d ∧
      v / Real.sqrt (1+r*Q) = d ∧
      gram D M = !![u^2,u*v;u*v,v^2] ∧
      reference D (gram D M) = Real.log (1 + d^2 * ((P+(1+r*Q))-1)) := by
  intro D c M
  let B := 1+r*Q
  let A := q/(1+q*P)
  let t := a*A
  let S := P+B
  let δ := 1 - t*(S-1)
  have hB : 0 < B := by unfold B; positivity
  have hA : 0 < A := by unfold A; positivity
  have ht : 0 < t := mul_pos ha hA
  have hc : c = t*B := by
    dsimp [c, t, B, A, rho]
    ring
  have hc0 : 0 < c := hc.symm ▸ mul_pos ht hB
  have hx : fraction (q*P) + rho P q Q r = A*S := by
    dsimp [fraction, rho, A, S, B]
    ring
  have hsmall : t*S ≤ 1 := by
    rw [hx, le_div_iff₀ (mul_pos hA (add_pos hP hB))] at hax
    rwa [show t*S = a*(A*S) by unfold t; ring]
  have htd : t ≤ δ := by unfold δ; linarith
  have hδ : 0 < δ := ht.trans_le htd
  have hsum : a * fraction (q*P) + c * fraction (r*Q) = t*(S-1) := by
    rw [hc]
    dsimp [fraction, S, B, t, A]
    field_simp
    ring
  have hden : 1 - a * fraction (q*P) - c * fraction (r*Q) = δ := by
    rw [sub_sub, hsum]
  let d := Real.sqrt (t/δ)
  let u := Real.sqrt (a/δ)
  let v := Real.sqrt (c/δ)
  have hd : 0 < d := Real.sqrt_pos.2 (div_pos ht hδ)
  have hd2 : d^2 = t/δ := Real.sq_sqrt (by positivity)
  have hu2 : u^2 = a/δ := Real.sq_sqrt (by positivity)
  have hv2 : v^2 = c/δ := Real.sq_sqrt (by positivity)
  have huv : u*v = Real.sqrt (a*c) / δ := by
    dsimp [u,v]
    rw [Real.sqrt_div ha.le, Real.sqrt_div hc0.le, div_mul_div_comm,
      ← Real.sqrt_mul ha.le, Real.mul_self_sqrt hδ.le]
  have hgram : gram D M = !![u^2,u*v;u*v,v^2] := by
    rw [hu2, hv2, huv]
    exact gram_ratio (Real.sq_sqrt (mul_pos ha hc0).le) hden
  refine ⟨d,u,v,hd,?_,?_,?_,hgram,?_⟩
  · have : d^2 ≤ 1 := hd2.trans_le ((div_le_one hδ).mpr htd)
    nlinarith
  · change Real.sqrt (a/δ) * Real.sqrt A = Real.sqrt (t/δ)
    rw [← Real.sqrt_mul (div_pos ha hδ).le, div_mul_eq_mul_div]
  · change Real.sqrt (c/δ) / Real.sqrt B = Real.sqrt (t/δ)
    rw [← Real.sqrt_div (div_pos hc0 hδ).le, hc]
    congr 1
    field_simp
  · rw [hgram]
    dsimp only [D]
    rw [reference_rank_one, hu2, hv2, hd2]
    change Real.log _ = Real.log (1 + t/δ * (S-1))
    congr 1
    rw [← mul_div_assoc, ← mul_div_assoc, add_assoc, ← add_div,
      mul_comm _ a, mul_comm _ c, hsum, div_mul_eq_mul_div]

/-- Scaling the off-diagonal entry by the square root of the second
coordinate scale preserves the positive rank-one representation. -/
theorem scaling {g₀ P₀ P q Q r : ℝ} {C : Corner}
    (h : Scaling.Endpoint P₀ g₀ P q Q r)
    (hx : phys C C.x = 1 / (fraction (P₀ * g₀^2) + g₀^2))
    (hy : phys C C.y = g₀^2 * phys C C.x) (J : ℝ → ℝ → ℝ → ℝ) :
    let a := phys C C.x
    let c := rho P q Q r * a
    PathIntegral.scaledEndpoint J C (kappa g₀ P q Q r) = J a (Real.sqrt (a*c)) c := by
  have he : kappa g₀ P q Q r * phys C C.y = rho P q Q r * phys C C.x := by
    rw [hy, hx]
    exact h.2.2.2.2.2.2.2
  dsimp only [PathIntegral.scaledEndpoint]
  rw [← Real.sqrt_mul h.1.le, mul_left_comm (kappa g₀ P q Q r), he]

theorem corner5813_x :
    phys corner5813 corner5813.x = 1 / (fraction (1 * 0.5813^2) + 0.5813^2) := by
  norm_num [phys, unitDen, grid, corner5813, fraction]

theorem corner5813_y :
    phys corner5813 corner5813.y = 0.5813^2 * phys corner5813 corner5813.x := by
  norm_num [phys, unitDen, grid, corner5813]

theorem corner3821_x :
    phys corner3821 corner3821.x = 1 / (fraction (10 * 0.3821^2) + 0.3821^2) := by
  norm_num [phys, unitDen, grid, corner3821, fraction]

theorem corner3821_y :
    phys corner3821 corner3821.y = 0.3821^2 * phys corner3821 corner3821.x := by
  norm_num [phys, unitDen, grid, corner3821]

/-- At the full output endpoint the Gram map multiplies the outer product
by the physical output variance. The squared incoming gain may be zero. -/
theorem full_endpoint {P q Q r : ℝ} (hP : 0 < P) (hq : 0 < q)
    (hQ : 0 < Q) (hr : 0 ≤ r) :
    let S := P+(1+r*Q)
    let x := 1 / (fraction (q*P) + rho P q Q r)
    let y := rho P q Q r * x
    let v : Fin 2 → ℝ := ![Real.sqrt x, Real.sqrt y]
    let D : Mat2 := !![fraction (q*P),0;0,fraction (r*Q)]
    dotProduct v (D *ᵥ v) = 1 - 1 / S ∧
    gram D (vecMulVec v v) = S • vecMulVec v v := by
  intro S x y v D
  have hS : 0 < S := by unfold S; positivity
  have hx : x = (1+q*P)/(q*S) := by
    unfold x fraction rho
    rw [← add_div, ← mul_add, one_div_div]
  have hy : y = (1+r*Q)/S := by
    unfold y rho
    rw [hx]
    field_simp
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hsum : x * fraction (q*P) + y * fraction (r*Q) = 1 - 1 / S := by
    rw [hx, hy, fraction, fraction]
    field_simp
    unfold S
    ring
  have hv : vecMulVec v v =
      !![x, Real.sqrt x * Real.sqrt y; Real.sqrt x * Real.sqrt y, y] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [v, vecMulVec, Real.mul_self_sqrt hx0, Real.mul_self_sqrt hy0, mul_comm]
  constructor
  · simp [v, D, dotProduct, mulVec, Fin.sum_univ_two]
    rw [← one_div, ← hsum]
    ring_nf
    rw [Real.sq_sqrt hx0, Real.sq_sqrt hy0]
    ring
  · have hb : (Real.sqrt x * Real.sqrt y)^2 = x*y := by
      rw [mul_pow, Real.sq_sqrt hx0, Real.sq_sqrt hy0]
    have hδ : 1 - x * fraction (q*P) - y * fraction (r*Q) = 1 / S := by linarith
    rw [hv, gram_ratio hb hδ]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.smul_apply, mul_comm]

end

end TIN.RankOne
