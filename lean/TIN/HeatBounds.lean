import TIN.HeatBoundary

/-!
# Local uniform estimates for the Gaussian heat kernel

On a fixed time interval bounded away from zero, one Gaussian factor
controls the polynomial in the second spatial derivative and a second
factor supplies the common integrable tail.
-/

namespace TIN.HeatBounds

open TIN.HeatFlow MeasureTheory
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem split_kernel {s t : ℝ} (hs : 0 < s) (ht : t ∈ Set.Ioo (s/2) (2*s))
    (u : E) :
    gaussian t u ≤ gaussian (s/2) (0 : E) / gaussian (4*s) (0 : E)^2 *
      (gaussian (4*s) u * gaussian (4*s) u) := by
  have ht₀ := (half_pos hs).trans ht.1
  have hlog := Real.log_le_log (show 0 < 2 * Real.pi * (s/2) by positivity)
    (mul_le_mul_of_nonneg_left ht.1.le (by positivity : 0 ≤ 2 * Real.pi))
  have hn := mul_le_mul_of_nonneg_left hlog
    (show (0:ℝ) ≤ (Module.finrank ℝ E : ℝ) / 2 by positivity)
  have hq : ‖u‖ ^ 2 / (2 * (2 * s)) ≤ ‖u‖ ^ 2 / (2 * t) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left ht.2.le (by norm_num))
  have he : ‖u‖ ^ 2 / (2 * (2 * s)) = 2 * (‖u‖ ^ 2 / (2 * (4 * s))) := by
    field_simp; ring
  rw [he] at hq
  rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos (gaussian_pos _ _)), sq (gaussian _ _)]
  unfold gaussian
  simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero,
    ← Real.exp_add, Real.exp_le_exp]
  linarith only [hn,hq]

variable {ι : Type*} [Fintype ι]

private theorem coefficient_bound (B : OrthonormalBasis ι ℝ E) {s t : ℝ}
    (hs : 0 < s) (ht : t ∈ Set.Ioo (s/2) (2*s)) (u : E) (i : ι) :
    |⟪u, B i⟫ ^ 2 / t ^ 2 - 1 / t| * gaussian (4*s) u ≤
      2 * (4*s) * gaussian (4*s) (0 : E) / (s/2)^2 + gaussian (4*s) (0 : E) / (s/2) := by
  have ht₀ := (half_pos hs).trans ht.1
  have hpos : 0 < 4*s := by positivity
  have hg := gaussian_pos (4*s) u
  have hi : |⟪u, B i⟫| ≤ ‖u‖ := by
    simpa [B.orthonormal.norm_eq_one i] using abs_real_inner_le_norm u (B i)
  have hsq : ⟪u, B i⟫ ^ 2 ≤ ‖u‖ ^ 2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hi 2
  refine (mul_le_mul_of_nonneg_right (abs_sub _ _) hg.le).trans ?_
  rw [abs_of_nonneg (show 0 ≤ ⟪u, B i⟫ ^ 2 / t ^ 2 by positivity),
    abs_of_nonneg (show 0 ≤ 1 / t by positivity), add_mul, div_mul_eq_mul_div,
    div_mul_eq_mul_div, one_mul]
  refine add_le_add ?_ (div_le_div₀ (gaussian_pos _ _).le (gaussian_le hpos _)
    (half_pos hs) ht.1.le)
  apply div_le_div₀ (by have := gaussian_pos (4*s) (0:E); positivity)
    ((mul_le_mul_of_nonneg_right hsq hg.le).trans (gaussian_quad_le hpos _)) (by positivity)
  exact pow_le_pow_left₀ (half_pos hs).le ht.1.le _

/-- A single constant, independent of the coordinate, center and time. -/
theorem uniform_kernel (B : OrthonormalBasis ι ℝ E) {s : ℝ} (hs : 0 < s) :
    ∃ K : ℝ, 0 < K ∧ ∀ t ∈ Set.Ioo (s/2) (2*s), ∀ (x y : E),
      (normal B 0 y).p t x ≤ K * gaussian (4*s) (x-y) ∧
      ∀ i, ‖(normal B 0 y).dx t i x‖ ≤ K * gaussian (4*s) (x-y) ∧
        ‖(normal B 0 y).dxx t i x‖ ≤ K * gaussian (4*s) (x-y) := by
  let D := gaussian (4*s) (0 : E)
  let A := gaussian (s/2) (0 : E) / D^2
  let R := 2 * (4*s) * D / (s/2)^2 + D / (s/2)
  have hD : 0 < D := gaussian_pos _ _
  have hA : 0 < A := div_pos (gaussian_pos _ _) (sq_pos_of_pos hD)
  have hR : 0 < R := by unfold R; positivity
  let M := D + R + D / (s/2)
  have hM : D + R ≤ M := le_add_of_nonneg_right (by positivity)
  refine ⟨A * M, mul_pos hA ((add_pos hD hR).trans_le hM), ?_⟩
  intro t ht x y
  let z := gaussian (4*s) (x-y)
  have hz : 0 < z := gaussian_pos _ _
  have h := split_kernel hs ht (x-y)
  change gaussian t (x-y) ≤ A * (z * z) at h
  dsimp only [normal]
  rw [zero_add]
  constructor
  · refine h.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((gaussian_le (by positivity : 0 < 4*s) _).trans
        ((le_add_of_nonneg_right hR.le).trans hM)) hA.le) hz.le
  · intro i
    have htransfer (w : ℝ) (hw : |w| * z ≤ M) :
        ‖w * gaussian t (x-y)‖ ≤ A * M * z := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussian_pos _ _)]
      refine (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans ?_
      calc
        _ = A * (|w| * z) * z := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hA.le) hz.le
    have h₂ : |⟪x-y, B i⟫ ^ 2 / t ^ 2 - 1 / t| * z ≤ R :=
      coefficient_bound B hs ht _ _
    constructor
    · apply htransfer
      have hlin : |-⟪x-y, B i⟫ / t| ≤ 1 + |⟪x-y, B i⟫ ^ 2 / t ^ 2 - 1 / t| + 1/t := by
        have hq := sq_nonneg (|-⟪x-y, B i⟫ / t| - 1)
        rw [sub_sq, sq_abs, div_pow, neg_sq] at hq
        linarith only [hq, le_abs_self (⟪x-y, B i⟫ ^ 2 / t ^ 2 - 1 / t),
          div_nonneg (sq_nonneg ⟪x-y, B i⟫) (sq_nonneg t)]
      refine (mul_le_mul_of_nonneg_right hlin hz.le).trans ?_
      rw [add_mul, add_mul, one_mul, div_mul_eq_mul_div, one_mul]
      have hzD : z ≤ D := gaussian_le (by positivity) _
      exact add_le_add (add_le_add hzD h₂) (div_le_div₀ hD.le hzD (half_pos hs) ht.1.le)
    · exact htransfer _ (h₂.trans ((le_add_of_nonneg_left hD.le).trans hM))

private theorem constant_log_anti {t a : ℝ} (ha : 0 < a) (hat : a ≤ t) :
    Real.log (gaussian t (0:E)) ≤ Real.log (gaussian a (0:E)) := by
  have hlog := Real.log_le_log (show 0 < 2 * Real.pi * a by positivity)
    (mul_le_mul_of_nonneg_left hat (by positivity : 0 ≤ 2 * Real.pi))
  simp only [gaussian, Real.log_exp, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero]
  exact mul_le_mul_of_nonpos_left hlog (by simp; positivity)

private theorem kernel_log {a t b : ℝ} (ha : 0 < a) (hat : a ≤ t) (htb : t ≤ b)
    (x y : E) :
    let A := |Real.log (gaussian a (0:E))| + |Real.log (gaussian b (0:E))|;
    -A - ‖x‖^2/a - ‖y‖^2/a ≤ Real.log (gaussian t (x-y)) ∧
      Real.log (gaussian t (x-y)) ≤ A := by
  have ht := ha.trans_le hat
  have hl := constant_log_anti (E := E) ht htb
  have hu := constant_log_anti (E := E) ha hat
  have hi : ‖x-y‖^2 / (2*t) ≤ ‖x‖^2/a + ‖y‖^2/a := by
    rw [← add_div]
    refine (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left hat (by norm_num : (0:ℝ) ≤ 2))).trans ?_
    rw [div_le_div_iff₀ (by positivity) ha]
    have hx := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2
    have h : ‖x-y‖^2 ≤ 2 * (‖x‖^2+‖y‖^2) := by
      linarith only [hx, sq_nonneg (‖x‖-‖y‖)]
    linarith only [mul_le_mul_of_nonneg_right h ha.le]
  have hid : Real.log (gaussian t (x-y)) =
      Real.log (gaussian t (0:E)) - ‖x-y‖^2 / (2*t) := by simp [gaussian]
  dsimp only
  rw [hid]
  constructor
  · linarith only [hl, hi, neg_le_abs (Real.log (gaussian b (0:E))),
      abs_nonneg (Real.log (gaussian a (0:E)))]
  · linarith only [hu, le_abs_self (Real.log (gaussian a (0:E))),
      abs_nonneg (Real.log (gaussian b (0:E))),
      (by positivity : 0 ≤ ‖x-y‖^2 / (2*t))]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [Fintype ι] in
private theorem mass_one {f : E → ℝ} (hm : Measurable f) (hp : ∀ y, 0 < f y)
    (hprob : IsProbabilityMeasure (HeatBoundary.law f)) : (∫ y, f y) = 1 := by
  have h : (∫ _ : E, (1:ℝ) ∂HeatBoundary.law f) = 1 := by simp
  rw [HeatBoundary.law, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h
  simpa only [ENNReal.toReal_ofReal (hp _).le, smul_eq_mul, mul_one] using h

/-- The lower bound follows from log(u) ≤ u−1 at the ratio of the kernel
and its mixture. It only requires the second moment of the initial law. -/
private theorem mixture_log (B : OrthonormalBasis ι ℝ E) {f : E → ℝ}
    (hf : Integrable f) (hp : ∀ y, 0 < f y) (hm : (∫ y, f y) = 1)
    (h₂ : Integrable (fun y => f y * ‖y‖^2)) {a t b : ℝ} (ha : 0 < a) (hat : a ≤ t)
    (htb : t ≤ b) (x : E) :
    let A := |Real.log (gaussian a (0:E))| + |Real.log (gaussian b (0:E))|;
    -A - ‖x‖^2/a - (∫ y, f y * ‖y‖^2)/a ≤ Real.log ((smooth B f).p t x) ∧
      Real.log ((smooth B f).p t x) ≤ A := by
  let A := |Real.log (gaussian a (0:E))| + |Real.log (gaussian b (0:E))|
  let p := (smooth B f).p t x
  have ht := ha.trans_le hat
  have hpos : 0 < p := smooth_positive hf hp B ht x
  have he : (∫ y, f y * gaussian t (x-y)) = p := by
    simp only [p, smooth, normal, ite_eq_right ht.ne', zero_add]
  have hi : Integrable (fun y => f y * gaussian t (x-y)) := by
    refine (hf.norm.mul_const (gaussian t (0:E))).mono'
      (hf.aestronglyMeasurable.mul (by unfold gaussian; fun_prop)) (ae_of_all _ ?_)
    intro y
    rw [norm_mul, Real.norm_of_nonneg (gaussian_pos _ _).le]
    exact mul_le_mul_of_nonneg_left (gaussian_le ht _) (norm_nonneg _)
  constructor
  · let d := -A - ‖x‖^2/a + 1 - Real.log p
    have hle (y : E) : f y * d - f y * ‖y‖^2/a ≤ f y * gaussian t (x-y) / p := by
      have hy := gaussian_pos t (x-y)
      have hlog := Real.log_le_sub_one_of_pos (div_pos hy hpos)
      rw [Real.log_div hy.ne' hpos.ne'] at hlog
      have hlow : -A - ‖x‖^2/a - ‖y‖^2/a ≤ Real.log (gaussian t (x-y)) :=
        (kernel_log ha hat htb x y).1
      rw [mul_div_assoc, ← mul_sub, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (by unfold d; linarith only [hlow,hlog]) (hp y).le
    have hi' := integral_mono ((hf.mul_const d).sub (h₂.div_const a)) (hi.div_const p) hle
    simp only [Pi.sub_apply] at hi'
    rw [integral_sub (hf.mul_const d) (h₂.div_const a), integral_mul_const, hm, one_mul,
      integral_div, integral_div, he, div_self hpos.ne'] at hi'
    change -A - ‖x‖^2/a - (∫ y, f y * ‖y‖^2)/a ≤ Real.log p
    unfold d at hi'
    linarith only [hi']
  · apply (Real.log_le_iff_le_exp hpos).mpr
    have hle (y : E) : f y * gaussian t (x-y) ≤ f y * Real.exp A :=
      mul_le_mul_of_nonneg_left ((Real.log_le_iff_le_exp (gaussian_pos _ _)).mp
        (kernel_log ha hat htb x y).2) (hp y).le
    have hi' := integral_mono hi (hf.mul_const (Real.exp A)) hle
    rwa [he, integral_mul_const, hm, one_mul] at hi'

/-- Local uniform quadratic envelope for the log likelihood ratio,
including the constant that appears in the time derivative of entropy. -/
theorem uniform_log (B : OrthonormalBasis ι ℝ E) {f : E → ℝ} (hf : Integrable f)
    (hm : Measurable f) (hp : ∀ y, 0 < f y) (hprob : IsProbabilityMeasure (HeatBoundary.law f))
    (h₂ : Integrable (fun y => f y * ‖y‖^2)) {v : ℝ} (hv : 0 < v) (c : E) {s : ℝ}
    (hs : 0 < s) :
    ∃ K : ℝ, 0 < K ∧ ∀ t ∈ Set.Ioo (s/2) (2*s), ∀ x : E,
      ‖1 + Real.log ((smooth B f).p t x / (normal B v c).p t x)‖ ≤ K*(1+‖x‖^2) := by
  let a := s/2
  let b := v+2*s
  let A := |Real.log (gaussian a (0:E))| + |Real.log (gaussian b (0:E))|
  let M := ∫ y, f y * ‖y‖^2
  have ha : 0 < a := half_pos hs
  have hA : 0 ≤ A := by unfold A; positivity
  have hM : 0 ≤ M := integral_nonneg fun y => mul_nonneg (hp y).le (sq_nonneg _)
  let K := 1 + 2*A + M/a + ‖c‖^2/a + 1/a
  refine ⟨K, by unfold K; positivity, ?_⟩
  intro t ht x
  have hat : a ≤ t := ht.1.le
  have htb : t ≤ b := ht.2.le.trans (le_add_of_nonneg_left hv.le)
  have ht₀ := ha.trans_le hat
  have hm₁ := mass_one hm hp hprob
  have hpos := smooth_positive hf hp B ht₀ x
  obtain ⟨hlo,hhi⟩ := mixture_log B hf hp hm₁ h₂ ha hat htb x
  obtain ⟨klo,khi⟩ := kernel_log ha
    (hat.trans (le_add_of_nonneg_left hv.le)) (show v+t ≤ b from add_le_add_right ht.2.le v) x c
  dsimp only [normal]
  rw [Real.norm_eq_abs, Real.log_div hpos.ne' (gaussian_pos (v+t) (x-c)).ne']
  have hdom : 1 + 2*A + M/a + ‖c‖^2/a + ‖x‖^2/a ≤ K*(1+‖x‖^2) := by
    rw [show ‖x‖^2/a = (1/a)*‖x‖^2 by ring, mul_add K, mul_one]
    exact add_le_add (le_add_of_nonneg_right (by positivity))
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (sq_nonneg _))
  apply le_trans _ hdom
  apply abs_le.mpr
  dsimp only [M,A]
  constructor
  · linarith only [hlo,khi,(by positivity : 0 ≤ ‖c‖^2/a)]
  · linarith only [hhi,klo,(div_nonneg hM ha.le : 0 ≤ (∫ y, f y * ‖y‖^2)/a)]

end TIN.HeatBounds
