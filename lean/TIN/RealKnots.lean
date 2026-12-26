import TIN.Suffix
import TIN.Knots
import TIN.Scaling
import Mathlib.Tactic.FieldSimp

/-!
# From the integer suffix certificate to the real triangular region

A knot coordinate is divided by G, and both tails by the same D.
The hypothesis Samples links the externally aggregated rows to values
of the specified functions at every positive knot and their limits at zero.
The interpolation hypotheses exclude jumps at positive knots.

A strict inequality between integers leaves at least one integer unit.
After clearing the denominator zⱼ of the second knot, this gives a
uniform slack of 1/(G D) on the normalized triangle, including the limit
as the first coordinate tends to zero. In particular the conclusion is
strict for the infimum in (95).
-/

namespace TIN.RealKnots

open TIN.Suffix TIN.Knots

noncomputable section

variable {rows : List Row} {margin a₀ cp₀ cm₀ : ℕ}
variable {G D : ℝ} {i j : Row} {g : Grid} {A C : ℝ → ℝ}

def tick (G : ℝ) (i : Row) : ℝ := (z i : ℝ) / G

def lowerA (D : ℝ) (i : Row) : ℝ := (a i : ℝ) / D

def lowerC (D : ℝ) (i : Row) : ℝ := ((cp i : ℝ) - cm i) / D

/-- The original margin plus a uniform slack after normalization. -/
def level (margin : ℕ) (G D : ℝ) : ℝ := ((margin : ℝ) + 1 / G) / D

theorem level_strict (margin : ℕ) (hG : 0 < G) (hD : 0 < D) :
    (margin : ℝ) / D < level margin G D :=
  (div_lt_div_iff_of_pos_right hD).2 (lt_add_of_pos_right _ (one_div_pos.mpr hG))

/-- The link to the measured functions. The grid need only be covered
by the rows. Extra rows do not affect this implication. -/
structure Samples (g : Grid) (A C : ℝ → ℝ) (G D : ℝ)
    (rows : List Row) (a₀ cp₀ cm₀ : ℕ) : Prop where
  own : (a₀ : ℝ) / D ≤ A 0
  cross : ((cp₀ : ℝ) - cm₀) / D ≤ C 0
  cover : ∀ x ∈ g.knots, 0 < x → ∃ i ∈ rows,
    x = tick G i ∧ lowerA D i ≤ A x ∧ lowerC D i ≤ C x

theorem level_le (hG : 1 ≤ G) (hD : 0 < D) {n : ℕ} (h : margin < n) :
    level margin G D ≤ (n : ℝ) / D := by
  apply (div_le_div_iff_of_pos_right hD).2
  have hn : (margin : ℝ) + 1 ≤ n := by exact_mod_cast h
  exact (add_le_add le_rfl ((div_le_one (zero_lt_one.trans_le hG)).2 hG)).trans hn

theorem zero_tests (hG : 1 ≤ G) (hD : 0 < D)
    (hz : margin < a₀ ∧ margin + cm₀ < a₀ + cp₀) :
    level margin G D ≤ (a₀ : ℝ) / D ∧
    level margin G D ≤ (a₀ : ℝ) / D + ((cp₀ : ℝ) - cm₀) / D := by
  refine ⟨level_le hG hD hz.1, ?_⟩
  rw [level, ← add_div, div_le_div_iff_of_pos_right hD]
  have ht : (margin : ℝ) + cm₀ + 1 ≤ (a₀ : ℝ) + cp₀ := by exact_mod_cast hz.2
  have hu := (div_le_one (zero_lt_one.trans_le hG)).2 hG
  linarith only [ht, hu]

/-- The signed tail uses subtraction in ℝ, never truncated subtraction. -/
theorem real_pair (hG : 0 < G) (hD : 0 < D) (hb : Bounds margin rows)
    (hi : i ∈ rows) (hj : j ∈ rows) (hij : tick G i ≤ tick G j)
    (hj1 : tick G j ≤ 1) :
    level margin G D ≤ lowerA D i + (tick G i / tick G j) * lowerC D j := by
  have hzi : (z i : ℝ) ≤ z j := (div_le_div_iff_of_pos_right hG).mp hij
  have hzj : (0 : ℝ) < z j := by exact_mod_cast (hb _ hj).1
  have hraw := (hb _ hi).2.2 j hj (by exact_mod_cast hzi)
  have hgap : (margin : ℝ) * z j + (z i : ℝ) * cm j + 1 ≤
      (a i : ℝ) * z j + (z i : ℝ) * cp j := by exact_mod_cast hraw
  have hunit : (1 / G) * z j ≤ 1 := by
    rw [one_div, inv_mul_eq_div]
    exact hj1
  rw [level, lowerA, lowerC, ← mul_div_assoc, ← add_div,
    div_le_div_iff_of_pos_right hD, tick, tick, div_div_div_cancel_right₀ hG.ne']
  apply le_of_mul_le_mul_right _ hzj
  rw [add_mul, add_mul, mul_right_comm ((z i : ℝ) / (z j : ℝ)) _ (z j : ℝ),
    div_mul_cancel₀ _ hzj.ne']
  linarith only [hgap, hunit]

/-- The real scan for a shifted own tail. Any shift through the strengthened
level is allowed, including the exact bounds used in (95). -/
theorem continuous_tests (hG : 1 ≤ G) (hD : 0 < D)
    (hb : Bounds margin rows) (hz : margin < a₀ ∧ margin + cm₀ < a₀ + cp₀)
    (hs : Samples g A C G D rows a₀ cp₀ cm₀)
    (hA : Pieces g A A) (hC : Pieces g C C)
    {d : ℝ} (hd : d ≤ level margin G D) :
    ∀ x v : ℝ, 0 < x → x ≤ v → v ≤ 1 →
      d ≤ A x ∧ d ≤ A x + x / v * C v := by
  have hGp := zero_lt_one.trans_le hG
  have hshift : Pieces g (fun x => A x - d) (fun x => A x - d) := by
    intro a b h x hax hxb
    linarith only [hA h hax hxb]
  have htest : ∀ x ∈ g.knots, 0 < x → 0 ≤ (A x - d) + x * scan g C x := by
    intro x hx hx0
    obtain ⟨i, hi, hxi, hai, _⟩ := hs.cover x hx hx0
    refine (scan_iff (A := fun x => A x - d) (C := C) (g := g) hx0).2 ⟨sub_nonneg.mpr
      (hd.trans ((level_le hG hD (hb _ hi).2.1).trans hai)), ?_⟩
    intro v hv hxv
    have hv0 := hx0.trans_le hxv
    obtain ⟨j, hj, hvj, _, hcj⟩ := hs.cover v hv hv0
    have bound : level margin G D ≤ lowerA D i + x / v * lowerC D j := by
      rw [hxi, hvj]
      exact real_pair hGp hD hb hi hj (hxi ▸ hvj ▸ hxv)
        (hvj ▸ (g.bounds v hv).2)
    have he := hd.trans (bound.trans
      (add_le_add hai (mul_le_mul_of_nonneg_left hcj (div_nonneg hx0.le hv0.le))))
    have hmul := mul_le_mul_of_nonneg_right he hv0.le
    rw [add_mul, mul_right_comm (x / v) _ v, div_mul_cancel₀ _ hv0.ne'] at hmul
    linarith only [hmul]
  have hzero := zero_tests hG hD hz
  have hzero₁ : 0 ≤ A 0 - d := sub_nonneg.mpr (hd.trans (hzero.1.trans hs.own))
  have hzero₂ : 0 ≤ A 0 - d + C 0 := by
    linarith only [hd.trans (hzero.2.trans (add_le_add hs.own hs.cross))]
  intro x v hx hxv hv
  obtain ⟨ha, hm⟩ := (box_iff hshift hC).mp ⟨hzero₁, hzero₂, htest⟩ x v hx hxv hv
  have hv0 := hx.trans_le hxv
  refine ⟨sub_nonneg.mp ha, ?_⟩
  apply le_of_mul_le_mul_right _ hv0
  rw [add_mul, mul_right_comm (x / v) _ v, div_mul_cancel₀ _ hv0.ne']
  linarith only [hm]

/-- Conditional bridge to the exact corner hypothesis in Scaling.box_transfer.
The integer tables must give lower bounds at the prescribed grid, and both
tails must interpolate affinely on its cells with the specified limits at zero. -/
theorem inf_strict (hG : 1 ≤ G) (hD : 0 < D)
    (hb : Bounds margin rows) (hz : margin < a₀ ∧ margin + cm₀ < a₀ + cp₀)
    (hs : Samples g A C G D rows a₀ cp₀ cm₀)
    (hA : Pieces g A A) (hC : Pieces g C C) :
    (margin : ℝ) / D < sInf (Scaling.cornerValues A C) := by
  have ht := continuous_tests hG hD hb hz hs hA hC le_rfl
  apply lt_of_lt_of_le (level_strict margin (zero_lt_one.trans_le hG) hD)
  apply le_csInf
  · exact ⟨_, 1, 1, one_pos, le_rfl, le_rfl, rfl⟩
  · rintro _ ⟨x, v, hx, hxv, hv, rfl⟩
    exact le_min_iff.mpr (ht x v hx hxv hv)

/-- Equality of corner value sets only uses positive arguments. In particular,
the right limits in the interpolation need not equal the masses at zero. -/
theorem corner_congr {A' C' : ℝ → ℝ}
    (he : ∀ t, 0 < t → t ≤ 1 → A t = A' t ∧ C t = C' t) :
    Scaling.cornerValues A C = Scaling.cornerValues A' C' := by
  ext r
  constructor
  · rintro ⟨x, v, hx, hxv, hv, rfl⟩
    refine ⟨x, v, hx, hxv, hv, ?_⟩
    rw [(he x hx (hxv.trans hv)).1, (he v (hx.trans_le hxv) hv).2]
  · rintro ⟨x, v, hx, hxv, hv, rfl⟩
    refine ⟨x, v, hx, hxv, hv, ?_⟩
    rw [(he x hx (hxv.trans hv)).1, (he v (hx.trans_le hxv) hv).2]

/-- A and C are extensions with their right limits at zero. The original
mixture may include a different value at zero due to constant levels there. -/
theorem mixture_inf_strict {L N : ℕ} {m : Scaling.Mixture L N}
    (hG : 1 ≤ G) (hD : 0 < D)
    (hb : Bounds margin rows) (hz : margin < a₀ ∧ margin + cm₀ < a₀ + cp₀)
    (hs : Samples g A C G D rows a₀ cp₀ cm₀)
    (hA : Pieces g A A) (hC : Pieces g C C)
    (he : ∀ t, 0 < t → t ≤ 1 → A t = m.A t ∧ C t = m.C t) :
    (margin : ℝ) / D < sInf (Scaling.cornerValues m.A m.C) := by
  rw [← corner_congr he]
  exact inf_strict hG hD hb hz hs hA hC

end

end TIN.RealKnots
