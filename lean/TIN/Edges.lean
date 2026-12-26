import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matrix-path edge algebra

This file proves the least correction in (58) of the manuscript, the
pointwise trace inequality in the proof of (59), and the geometry of the
diagonal bounds in (57). Symmetric real matrices are represented by the
three entries in their upper triangles. All quadratic-form tests quantify
over the whole real plane. The trace estimate assumes the two gradient
bounds and makes no assumptions on the signs of the uncorrected increments
other than `0 < Δa`. It does not establish gradient monotonicity or the
entropy inequality obtained after integration.
-/

namespace TIN.Edges

noncomputable section

/-- Positive semidefiniteness of the symmetric matrix with rows `(a,b)` and `(b,c)`. -/
def PSD (a b c : ℝ) : Prop :=
  ∀ x y : ℝ, 0 ≤ a * x ^ 2 + 2 * b * x * y + c * y ^ 2

/-- Determinant test for a positive leading pivot. -/
theorem psd_iff_det {a b c : ℝ} (ha : 0 < a) :
    PSD a b c ↔ b ^ 2 ≤ a * c := by
  constructor
  · intro h
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ ha
    linarith only [h (-b) a]
  · intro h x y
    apply nonneg_of_mul_nonneg_right _ ha
    linarith only [sq_nonneg (a * x + b * y), mul_nonneg (sub_nonneg.mpr h) (sq_nonneg y)]

/-- The correction on the second diagonal entry of the increment. -/
def K (a b c : ℝ) : ℝ := max (b ^ 2 / a - c) 0

/-- The corrected second diagonal entry. -/
def W (a b c : ℝ) : ℝ := c + K a b c

/-- An exact description of all admissible corrections, including the endpoint. -/
theorem correction_iff {a b c k : ℝ} (ha : 0 < a) :
    0 ≤ k ∧ PSD a b (c + k) ↔ K a b c ≤ k := by
  rw [psd_iff_det ha, K, max_comm _ (0 : ℝ), max_le_iff, sub_le_iff_le_add, div_le_iff₀ ha, add_comm k c,
    mul_comm (c + k) a]

/-- Equation (58). The entries `a,b,c` stand for `Δa,Δb,Δc`, respectively. -/
theorem correction_isLeast {a b c : ℝ} (ha : 0 < a) :
    IsLeast {k : ℝ | 0 ≤ k ∧ PSD a b (c + k)} (K a b c) :=
  ⟨(correction_iff ha).mpr le_rfl, fun _ hk => (correction_iff ha).mp hk⟩

/-- Equivalent form used to evaluate the coefficients in the certificate. -/
theorem W_eq_max (a b c : ℝ) : W a b c = max c (b ^ 2 / a) := by
  rw [W, K, max_comm _ (0 : ℝ), add_max, add_zero, add_sub_cancel]

/-- Positive leading pivot gives a nonnegative determinant after correction. -/
theorem corrected_det {a b c : ℝ} (ha : 0 < a) : b ^ 2 ≤ a * W a b c :=
  (psd_iff_det ha).mp (correction_isLeast ha).1.2

/-- Off-diagonal entry at the `k`-th vertex of the `N`-edge path of (57). -/
def offDiag (k N : ℕ) (aN cN : ℝ) : ℝ :=
  (k : ℝ) / N * Real.sqrt (aN * cN)

/-- The square of the off-diagonal increment is independent of the vertex index. -/
theorem offDiag_step_sq (k : ℕ) {N : ℕ} (hN : 0 < N) {aN cN : ℝ}
    (ha : 0 ≤ aN) (hc : 0 ≤ cN) :
    (offDiag (k + 1) N aN cN - offDiag k N aN cN) ^ 2 = aN * cN / (N : ℝ) ^ 2 := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [offDiag, offDiag, Nat.cast_add, Nat.cast_one, ← sub_mul, div_sub_div_same,
    add_sub_cancel_left, mul_pow, Real.sq_sqrt (mul_nonneg ha hc)]
  field_simp

/-- The trace product of a PSD matrix and a PSD increment with strictly
positive first diagonal entry is nonnegative. -/
theorem trace_nonneg {a b c g h j : ℝ} (ha : 0 < a)
    (hM : PSD a b c) (hG : PSD g h j) : 0 ≤ a * g + 2 * b * h + c * j := by
  have hj : 0 ≤ j := by simpa using hG 0 1
  have hdet := (psd_iff_det ha).mp hM
  apply nonneg_of_mul_nonneg_right _ ha
  linarith only [hG a b, mul_nonneg (sub_nonneg.mpr hdet) hj]

/-- The algebraic step in (59). With `G = [[g,h],[h,j]]`, assume
`G ⪰ diag(l₁,l₂)` and `G₂₂ ≤ u₂`. This bounds the trace product
with the original increment from below. -/
theorem edge_trace_lower {a b c g h j l₁ l₂ u₂ : ℝ} (ha : 0 < a)
    (hlo : PSD (g - l₁) h (j - l₂)) (hup : j ≤ u₂) :
    a * l₁ + W a b c * l₂ - K a b c * u₂ ≤ a * g + 2 * b * h + c * j := by
  obtain ⟨hk, hp⟩ := (correction_isLeast (b := b) (c := c) ha).1
  have ht := trace_nonneg ha hp hlo
  unfold W
  linarith only [ht, mul_nonneg hk (sub_nonneg.mpr hup)]

/-- Principal-minor criterion used by the finite certificate, including
the singular vertices where the first pivot can vanish. -/
theorem psd_iff_minors {a b c : ℝ} :
    PSD a b c ↔ 0 ≤ a ∧ 0 ≤ c ∧ b ^ 2 ≤ a * c := by
  constructor
  · intro h
    have ha : 0 ≤ a := by simpa using h 1 0
    have hc : 0 ≤ c := by simpa using h 0 1
    refine ⟨ha, hc, ?_⟩
    rcases ha.eq_or_lt with he | hp
    · subst a
      linarith only [h (-(1 + c)) b, sq_nonneg b, mul_nonneg hc (sq_nonneg b)]
    · exact (psd_iff_det hp).mp h
  · rintro ⟨ha, hc, hdet⟩
    rcases ha.eq_or_lt with he | hp
    · subst a
      rw [zero_mul, sq_nonpos_iff] at hdet
      subst b
      intro x y
      simpa using mul_nonneg hc (sq_nonneg y)
    · exact (psd_iff_det hp).mpr hdet

/-- The two Loewner inequalities in (57). Here `L = 1/πᵢ`. -/
structure Bounds (a b c d s L U : ℝ) : Prop where
  lower : PSD (a - d) b (c - s)
  upper : PSD (L - a) (-b) (U - c)

/-- The grid points used for the interior vertices may round the lower
level down and the upper level up. The directions suffice for both
diagonal bounds, independently of the precision of the grid. -/
theorem bounds_of_rounding {a b c d s L U : ℝ} (hs : s < c) (ha : a < L)
    (hd : d ≤ a - b ^ 2 / (c - s)) (hu : c + b ^ 2 / (L - a) ≤ U) :
    Bounds a b c d s L U := by
  have hd' := le_sub_comm.mp hd
  have hu' := le_sub_iff_add_le'.mpr hu
  constructor
  · exact psd_iff_minors.mpr
      ⟨(div_nonneg (sq_nonneg b) (sub_nonneg.mpr hs.le)).trans hd',
       sub_nonneg.mpr hs.le, (div_le_iff₀ (sub_pos.mpr hs)).mp hd'⟩
  · rw [psd_iff_det (sub_pos.mpr ha), neg_sq, mul_comm]
    exact (div_le_iff₀ (sub_pos.mpr ha)).mp hu'

/-- Scalar interpolation from `x` to `y`, applied entrywise along an edge. -/
def mix (t x y : ℝ) : ℝ := (1 - t) * x + t * y

/-- Diagonal bounds at the two vertices give the bounds at every point
of the edge, with all levels interpolated at the same parameter. -/
theorem Bounds.interpolate {a b c d s L U a' b' c' d' s' L' U' t : ℝ}
    (h : Bounds a b c d s L U) (h' : Bounds a' b' c' d' s' L' U')
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Bounds (mix t a a') (mix t b b') (mix t c c') (mix t d d')
      (mix t s s') (mix t L L') (mix t U U') := by
  constructor
  · intro x y
    unfold mix
    linarith only [mul_nonneg (sub_nonneg.mpr ht') (h.lower x y), mul_nonneg ht (h'.lower x y)]
  · intro x y
    unfold mix
    linarith only [mul_nonneg (sub_nonneg.mpr ht') (h.upper x y), mul_nonneg ht (h'.upper x y)]

/-- Strict positive definiteness, tested on all nonzero vectors. -/
def PD (a b c : ℝ) : Prop :=
  ∀ x y : ℝ, x ≠ 0 ∨ y ≠ 0 → 0 < a * x ^ 2 + 2 * b * x * y + c * y ^ 2

/-- The matrix stays strictly below `diag(L,R)` even if its upper bound
has first diagonal entry exactly `L`. Here `R = 1/πⱼ`. -/
theorem Bounds.strict_upper {a b c d s L U R : ℝ}
    (h : Bounds a b c d s L U) (ha : a < L) (hU : U < R) :
    PD (L - a) (-b) (R - c) := by
  intro x y hxy
  by_cases hy : y = 0
  · subst y
    have hx := hxy.resolve_right (not_not.mpr rfl)
    simpa using mul_pos (sub_pos.mpr ha) (sq_pos_of_ne_zero hx)
  · linarith only [h.upper x y, mul_pos (sub_pos.mpr hU) (sq_pos_of_ne_zero hy)]

/-- Interior approximation for the edge argument. The same map
`A ↦ (1-ε)A + εI` moves both diagonal bounds and the middle matrix.
The two new lower entries are positive, and the upper entries lie
strictly below the corresponding entries of `diag(L,R)`. -/
theorem Bounds.regularize {a b c d s L U R ε : ℝ}
    (h : Bounds a b c d s L U) (hd : 0 ≤ d) (hs : 0 ≤ s)
    (hL : 1 < L) (hR : 1 < R) (hU : U ≤ 1) (hε : 0 < ε) (hε' : ε < 1) :
    0 < mix ε d 1 ∧ 0 < mix ε s 1 ∧
    Bounds (mix ε a 1) ((1 - ε) * b) (mix ε c 1) (mix ε d 1)
      (mix ε s 1) (mix ε L 1) (mix ε U 1) ∧
    mix ε L 1 < L ∧ mix ε U 1 < R := by
  have hI : Bounds 1 0 1 1 1 1 1 := by
    constructor <;> intro x y <;> simp
  have hpos := (sub_pos.mpr hε').le
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold mix
    linarith only [hε, mul_nonneg hpos hd]
  · unfold mix
    linarith only [hε, mul_nonneg hpos hs]
  · simpa only [mix, mul_zero, add_zero] using h.interpolate hI hε.le hε'.le
  · unfold mix
    linarith only [mul_pos hε (sub_pos.mpr hL)]
  · unfold mix
    linarith only [hR, mul_nonneg hpos (sub_nonneg.mpr hU)]

/-- Congruence by `diag(1,√κ)` preserves the bounds. The first upper level
may also increase, as happens when leaving a symmetric corner. -/
theorem Bounds.scale {a b c d s L U κ L' : ℝ}
    (h : Bounds a b c d s L U) (hκ : 0 ≤ κ) (hL : L ≤ L') :
    Bounds a (Real.sqrt κ * b) (κ * c) d (κ * s) L' (κ * U) := by
  constructor
  · intro x y
    have hl := h.lower x (Real.sqrt κ * y)
    rw [mul_pow, Real.sq_sqrt hκ] at hl
    linarith only [hl]
  · intro x y
    have hu := h.upper x (Real.sqrt κ * y)
    rw [mul_pow, Real.sq_sqrt hκ] at hu
    linarith only [hu, mul_nonneg (sub_nonneg.mpr hL) (sq_nonneg x)]

/-- The same congruence scales both weights in (58) by `κ`. -/
theorem scale_weights (a b c : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    K a (Real.sqrt κ * b) (κ * c) = κ * K a b c ∧
    W a (Real.sqrt κ * b) (κ * c) = κ * W a b c := by
  have hk : K a (Real.sqrt κ * b) (κ * c) = κ * K a b c := by
    rw [K, K, mul_pow, Real.sq_sqrt hκ, mul_max_of_nonneg _ _ hκ,
      mul_zero, mul_sub, mul_div_assoc]
  exact ⟨hk, by rw [W, W, hk, mul_add]⟩

/-- Corner normalization. Here `p` is the paper's `πᵢ`, `p₀` is `π_*`,
and `r,r₀` are the corresponding `ρ` values. The inequalities justify
using the old first upper level and the fixed final first diagonal entry. -/
theorem corner_normalization {p p₀ r r₀ : ℝ} (hp : 0 < p) (hpp : p ≤ p₀)
    (hr : 0 < r) (hrr : r ≤ r₀) :
    0 < r / r₀ ∧ r / r₀ ≤ 1 ∧ 1 / p₀ ≤ 1 / p ∧
    1 / (p₀ + r₀) ≤ 1 / (p + r) ∧
    r / r₀ * (r₀ * (1 / (p₀ + r₀))) = r * (1 / (p₀ + r₀)) := by
  have hr₀ := hr.trans_le hrr
  exact ⟨div_pos hr hr₀, (div_le_one hr₀).mpr hrr, one_div_le_one_div_of_le hp hpp,
    one_div_le_one_div_of_le (add_pos hp hr) (add_le_add hpp hrr),
    by rw [← mul_assoc, div_mul_cancel₀ _ hr₀.ne']⟩

/-- One-edge example, with `p = pᵢ` and `r = πᵢ`. The terminal matrix
is rank one and its upper diagonal bound is tight. -/
theorem one_edge_geometry {p r : ℝ} (hr : 0 < r) (hrp : r < p) (hp : p < 1) :
    let x := p / r
    let y := 1 - p
    let b := Real.sqrt (x * y)
    1 < x ∧ x < 1 / r ∧
    Bounds 1 0 0 1 0 (1 / r) 0 ∧ Bounds x b y 0 0 (1 / r) 1 ∧
    (1 / r - x) * (1 - y) = b ^ 2 ∧ K (x - 1) b y = y / (x - 1) := by
  intro x y b
  have hx : 1 < x := (one_lt_div hr).mpr hrp
  have hx' : x < 1 / r := div_lt_div_of_pos_right hp hr
  have hx₀ : 0 < x := zero_lt_one.trans hx
  have hy : 0 < y := sub_pos.mpr hp
  have hb : b ^ 2 = x * y := Real.sq_sqrt (mul_pos hx₀ hy).le
  have ht : (1 / r - x) * (1 - y) = b ^ 2 := by
    rw [hb]
    unfold x y
    ring
  refine ⟨hx, hx', ⟨?_, ?_⟩, ⟨?_, ?_⟩, ht, ?_⟩
  · intro u v
    simp
  · intro u v
    simpa using mul_nonneg (sub_nonneg.mpr (hx.trans hx').le) (sq_nonneg u)
  · rw [sub_zero, sub_zero, psd_iff_det hx₀, hb]
  · rw [psd_iff_det (sub_pos.mpr hx'), neg_sq, ht]
  · have hden := sub_pos.mpr hx
    have hfrac : b ^ 2 / (x - 1) - y = y / (x - 1) := by
      rw [hb]
      field_simp
      ring
    rw [K, hfrac, max_eq_left (div_nonneg hy.le hden.le)]

/-- The same one-edge coefficient expressed using the powers `mᵢ,tᵢ`. -/
theorem one_edge_coefficient {m t : ℝ} (hm : 0 < m) (ht : 0 < t) (ht' : t < 1) :
    let x := (1 + m) / (m + t)
    let y := t / (m + t)
    1 < x ∧ y / (x - 1) = t / (1 - t) := by
  intro x y
  have hs := add_pos hm ht
  have hx : 1 < x := (one_lt_div hs).mpr (by linarith only [ht'])
  refine ⟨hx, ?_⟩
  apply (div_eq_div_iff (sub_pos.mpr hx).ne' (sub_pos.mpr ht').ne').mpr
  unfold x y
  field_simp
  ring

end
end TIN.Edges
