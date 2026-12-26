import TIN.TwoDown

/-!
# Strict increase of the integral in the rescaled comparison

At fixed a, lowering π lowers ν = π/a. For positive L the kernel
strictly increases on the open interval (0,1), even at fixed q and L.
The coefficient may then increase and the gain may decrease as well.
-/

namespace TIN.StrictIntegral

open Rescale Logarithmic

variable {q Q u v L K a π₁ π₂ : ℝ}

private theorem continuous_kernel (hq : 0 < q) (hu : 0 < u) (hL : 0 < L) :
    ContinuousOn (kernel q u L) (Set.Icc 0 1) := by
  unfold kernel
  refine ContinuousOn.div (f := fun x : ℝ => (1-x)*L) (g := fun x => (q+u*x)*(q+L+u*x))
    (by fun_prop) (by fun_prop) ?_
  intro x hx
  have hx₀ := hx.1
  dsimp
  positivity

/-- Strictness holds away from both endpoints of the integration interval. -/
theorem kernel_lt (hq : 0 < q) (hu : 0 < u) (huv : u < v) (hL : 0 < L)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    kernel q v L x < kernel q u L x := by
  have hx₀ := hx.1
  have hv := hu.trans huv
  unfold kernel
  refine div_lt_div_of_pos_left (mul_pos (sub_pos.mpr hx.2) hL) (by positivity) ?_
  gcongr

/-- Strict form of the integral comparison when ν decreases strictly,
q decreases weakly and L increases weakly. -/
theorem integral_lt (hq : 0 < q) (hQ : q ≤ Q) (hu : 0 < u) (huv : u < v)
    (hL : 0 < L) (hK : L ≤ K) :
    (∫ x : ℝ in 0..1, kernel Q v L x) < ∫ x : ℝ in 0..1, kernel q u K x := by
  refine lt_of_lt_of_le ?_ (TwoDown.integral_le hq hQ hu le_rfl hL hK)
  have hQ₀ := hq.trans_le hQ
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    zero_lt_one (continuous_kernel hQ₀ (hu.trans huv) hL) (continuous_kernel hQ₀ hu hL) ?_ ?_
  · intro x hx
    rcases hx.2.eq_or_lt with rfl | hx₁
    · simp [kernel]
    · exact (kernel_lt hQ₀ hu huv hL ⟨hx.1, hx₁⟩).le
  · exact ⟨1/2, by constructor <;> norm_num, kernel_lt hQ₀ hu huv hL (by constructor <;> norm_num)⟩

/-- With a fixed and positive, the integral increases strictly as π
decreases, including the second comparison with an unchanged L. -/
theorem integral_lt_of_pi_lt (hq : 0 < q) (ha : 0 < a)
    (hπ : 0 < π₁) (hππ : π₁ < π₂) (hL : 0 < L) (hK : L ≤ K) :
    (∫ x : ℝ in 0..1, kernel q (π₂/a) L x) <
      ∫ x : ℝ in 0..1, kernel q (π₁/a) K x :=
  integral_lt hq le_rfl (div_pos hπ ha) (div_lt_div_of_pos_right hππ ha) hL hK

/-- Both right-hand sides of the rescaled comparison increase strictly
at fixed q, a and second coefficient. The first coefficient is evaluated
at its new value. -/
theorem comparisons_lt_of_pi_lt (hq : 0 < q) (ha : 1 ≤ a)
    (hπ : 0 < π₁) (hππ : π₁ < π₂) (hπq : π₂ + q < 1)
    (hL : 0 < L) (hL₁ : L < 1) :
    let A := fun p : ℝ => TwoLevels.first (1/(p+q)) L
    ((∫ x : ℝ in 0..1, kernel q (π₂/a) (A π₂) x) - a*phi π₂/π₂ <
     (∫ x : ℝ in 0..1, kernel q (π₁/a) (A π₁) x) - a*phi π₁/π₁) ∧
    ((∫ x : ℝ in 0..1, kernel q (π₂/a) L x) - phi (π₂/a)/(π₂/a) <
     (∫ x : ℝ in 0..1, kernel q (π₁/a) L x) - phi (π₁/a)/(π₁/a)) := by
  intro A
  have ha₀ := zero_lt_one.trans_le ha
  have hπ₂ := hπ.trans hππ
  have hπ₂' : π₂ < 1 := (lt_add_of_pos_right π₂ hq).trans hπq
  have hA : 0 < A π₂ := by
    refine mul_pos (sub_pos.mpr ?_) (sub_pos.mpr hL₁)
    rwa [lt_div_iff₀ (add_pos hπ₂ hq), one_mul]
  have hAA : A π₂ ≤ A π₁ :=
    mul_le_mul_of_nonneg_right (sub_le_sub_right (one_div_le_one_div_of_le
      (add_pos hπ hq) (by gcongr)) 1) (sub_nonneg.mpr hL₁.le)
  constructor
  · refine sub_lt_sub (integral_lt_of_pi_lt hq ha₀ hπ hππ hA hAA) ?_
    simpa only [mul_div_assoc] using
      mul_lt_mul_of_pos_left (TwoDown.phi_ratio_strict hπ hππ hπ₂') ha₀
  · refine sub_lt_sub (integral_lt_of_pi_lt hq ha₀ hπ hππ hL le_rfl) ?_
    exact TwoDown.phi_ratio_strict (div_pos hπ ha₀) (div_lt_div_of_pos_right hππ ha₀)
      ((div_lt_one ha₀).mpr (hπ₂'.trans_le ha))

end TIN.StrictIntegral
