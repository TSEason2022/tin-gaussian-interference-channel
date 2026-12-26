import TIN.FirstTransition

/-!
# From scaled stationary powers and equal prices to a common supporting line

The physical powers are p/q and s/(2q²). Both scaled rate expressions
omit the same additive constant −log q. Their equality after charging
the same price per unit of scaled power therefore equates the physical
intercepts. The two global upper bounds follow from log tangents.
-/

namespace TIN.BridgeSupport

open FirstTransition Gaussian

variable {q α p s P Q x : ℝ}

/-- Convert the private rate to the physical symmetric TIN formula. -/
theorem tin_scaled (hq : 0 < q) (hp : 0 < p) :
    tin q (p/q) = Real.log (((1+q)*p+q)/(1+p)) - Real.log q := by
  have he : S (p/q) q / B (p/q) q = (((1+q)*p+q)/(1+p)) / q := by
    unfold S B
    field_simp
    ring
  rw [tin, he, Real.log_div (by positivity) hq.ne']

/-- Each sender is active half the time, at active power s/q². -/
theorem td_scaled (hq : 0 < q) (hs : 0 < s) :
    td (s/(2*q^2)) = Real.log (s+q^2)/2 - Real.log q := by
  have he : 1 + 2*(s/(2*q^2)) = (s+q^2)/q^2 := by field_simp; ring
  rw [td, he, Real.log_div (by positivity) (by positivity), Real.log_pow]
  push_cast
  ring

private theorem td_tangent (hQ : 0 < Q) (hx : 0 < x) :
    td x ≤ td Q + 1/(1+2*Q)*(x-Q) := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (1+2*x)/(1+2*Q) by positivity)
  rw [Real.log_div (by positivity) (by positivity),
    show (1+2*x)/(1+2*Q)-1 = 2*(1/(1+2*Q))*(x-Q) by field_simp; ring] at h
  unfold td
  linarith only [h]

private theorem support (hq : 0 < q) (hP : 0 < P) (hQ : 0 < Q)
    (h₁ : d P q = α*q^2) (h₂ : 1/(1+2*Q) = α*q^2)
    (he : tin q P - α*(q^2*P) = td Q - α*(q^2*Q)) :
    CommonSupport q P Q := by
  refine ⟨α, tin q P - α*(q^2*P), ?_, ?_, by ring, by linarith only [he]⟩
  · intro x hx
    have h := diagonal_tangent hP.le hq.le hx.le
    rw [rate_diag, rate_diag, h₁] at h
    unfold tin
    linarith only [h]
  · intro x hx
    have h := td_tangent hQ hx
    rw [h₂] at h
    linarith only [h, he]

/-- The two stationary equations determine the common slope. The
price equation gives the same intercept for both schemes. -/
theorem commonSupport (hq : 0 < q) (hα : 0 < α) (hp : 0 < p) (hs : 0 < s)
    (hstat : α*q*((1+q)*p+q)*(1+p) = 1) (hsingle : s = 1/α-q^2)
    (hprice : 2 * (Real.log (((1+q)*p+q)/(1+p)) - α*q*p) = Real.log (s+q^2)-α*s) :
    FirstTransition.CommonSupport q (p/q) (s/(2*q^2)) := by
  apply support (α := α) hq (by positivity) (by positivity)
  · unfold d S B
    rw [div_eq_iff (by positivity)]
    calc
      1 = α*q*((1+q)*p+q)*(1+p) := hstat.symm
      _ = _ := by field_simp; ring
  · rw [div_eq_iff (by positivity), hsingle]
    field_simp
    ring
  · rw [tin_scaled hq hp, td_scaled hq hs,
      show α*(q^2*(p/q)) = α*q*p by field_simp,
      show α*(q^2*(s/(2*q^2))) = α*s/2 by field_simp]
    linarith only [hprice]

end TIN.BridgeSupport
