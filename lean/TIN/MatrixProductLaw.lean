import TIN.MatrixKL
import TIN.MatrixDiagonal

/-!
# Independent finite inputs and the convolution of their laws

The product weights retain repeated signal points, including collisions in the sum.
-/

namespace TIN.MatrixProductLaw

open MeasureTheory

variable {ι κ E : Type*} [Fintype ι] [Fintype κ]
  [AddMonoid E] [MeasurableSpace E] [MeasurableAdd₂ E]

/-- The sum under product weights has the convolution of the two marginal laws. -/
theorem add (p : ι → ℝ) (q : κ → ℝ) (x : ι → E) (y : κ → E)
    (hp : ∀ i, 0 ≤ p i) (_hq : ∀ j, 0 ≤ q j) :
    MatrixKL.law (MatrixDiagonal.weights p q) (fun ij => x ij.1 + y ij.2) =
      MatrixKL.law p x ∗ MatrixKL.law q y := by
  simp only [MatrixKL.law, Measure.conv, ← Measure.sum_fintype]
  rw [Measure.prod_sum, Measure.map_sum (by fun_prop)]
  refine congrArg Measure.sum ?_
  funext ij
  rw [MatrixDiagonal.weights, ENNReal.ofReal_mul (hp ij.1), Measure.prod_smul_left,
    Measure.prod_smul_right, smul_smul, Measure.map_smul _ measurable_add.aemeasurable,
    Measure.dirac_prod_dirac, Measure.map_dirac' measurable_add]

end TIN.MatrixProductLaw
