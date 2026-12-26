import TIN.Transition
import TIN.Tangent
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The unique change of sign on the logarithmic boundary

All logarithms are natural. The sign at small m follows from the first two
positive terms of the logarithm series. At common zeros we differentiate N
directly and factor its derivative instead of differentiating the integral U.
-/

namespace TIN.Crossover

noncomputable section
open TIN.TwoLevels TIN.Transition Filter Set
open scoped Topology

variable {m t u x y : ℝ}

/-- Differential of the implicit equation along a varying noise parameter. -/
theorem psi_deriv {f : ℝ → ℝ} {d : ℝ} (hm : 0 ≤ m) (ht : 0 < f m)
    (hd : HasDerivAt f d m) :
    HasDerivAt (fun z => Psi z (f z))
      (Real.log (1 + m / f m) - 2 * Real.log (1 + m) + M' m (f m) * d) m := by
  have hi := hasDerivAt_id' m
  have h₁ := (hi.add hd).mul (((hi.div hd ht.ne').const_add 1).log
    (show 1 + m / f m ≠ 0 by positivity))
  have h₂ := (hi.add_const 1).mul ((hi.const_add 1).log (by dsimp; positivity))
  convert (h₁.sub hi).sub ((h₂.sub hi).const_mul 2) using 1
  · ext z
    simp [Psi, M]
  · simp only [M', Pi.div_apply, Pi.add_apply]
    field_simp
    ring

def d (m : ℝ) : ℝ := 2 / (m + 4)

private theorem along_d (hm : 0 ≤ m) :
    HasDerivAt (fun x => Psi x (d x))
      (Real.log (1 + m * (m + 4) / 2) - 2 * Real.log (1 + m) +
       2 * (m * (m + 4) / 2 - Real.log (1 + m * (m + 4) / 2)) / (m + 4)^2) m := by
  have hd : HasDerivAt d ((0 * (m + 4) - 2 * 1) / (m + 4)^2) m :=
    (hasDerivAt_const m (2 : ℝ)).div ((hasDerivAt_id' m).add_const 4) (by dsimp; positivity)
  convert psi_deriv hm (show 0 < d m by unfold d; positivity) hd using 1
  simp only [M', d, div_div_eq_mul_div]
  ring

private theorem along_d_neg (hm : 0 < m) (hm1 : m ≤ 1) :
    deriv (fun x => Psi x (d x)) m < 0 := by
  rw [(along_d hm.le).deriv]
  let z := m * (m + 4) / 2
  have hz : 0 < z := by unfold z; positivity
  have hB := add_pos zero_lt_one hm
  have he : (1 + z) / (1 + m)^2 - 1 = - (m^2 / (2 * (1 + m)^2)) := by
    unfold z
    field_simp
    ring
  have h := Real.log_le_sub_one_of_pos
    (show 0 < (1 + z) / (1 + m)^2 by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, he] at h
  norm_num at h
  have hu : 2 * (z - Real.log (1 + z)) / (m + 4)^2 < m^2 / (2 * (1 + m)^2) := by
    calc
      _ < 2 * (z - 2*z / (z+2)) / (m+4)^2 := by
        apply div_lt_div_of_pos_right _ (by positivity)
        linarith only [Real.lt_log_one_add_of_pos hz]
      _ = m^2 / (2 * (z+2)) := by field_simp; unfold z; ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        unfold z
        nlinarith
  unfold z at h hu
  linarith only [h, hu]

theorem psi_d_neg (hm : 0 < m) (hm1 : m ≤ 1) : Psi m (d m) < 0 := by
  have h : StrictAntiOn (fun x => Psi x (d x)) (Icc 0 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun x hx => (along_d hx.1).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    exact fun _ hx => along_d_neg hx.1 hx.2.le
  have hz : Psi 0 (d 0) = 0 := by simp [Psi, M]
  exact (h ⟨le_rfl, zero_le_one⟩ ⟨hm.le, hm1⟩ hm).trans_eq hz

theorem psi_large_neg (hm : 1 < m) : Psi m (2 / 5) < 0 := by
  have h : StrictAntiOn (fun x => Psi x (2/5)) (Ici 1) := by
    have hd (x : ℝ) (hx : 1 ≤ x) :=
      psi_deriv (zero_le_one.trans hx) (show 0 < (fun _ : ℝ => (2/5:ℝ)) x by norm_num)
        (hasDerivAt_const x (2/5 : ℝ))
    apply strictAntiOn_of_deriv_neg (convex_Ici (1:ℝ))
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    rw [interior_Ici]
    intro x hx
    change 1 < x at hx
    rw [(hd x hx.le).deriv, mul_zero, add_zero, sub_neg]
    have he := Real.log_lt_log (show 0 < 1 + x / (2/5) by linarith)
      (show 1 + x / (2/5) < (1+x)^2 by nlinarith)
    rw [Real.log_pow] at he
    exact_mod_cast he
  have h1 := psi_d_neg (m := 1) zero_lt_one le_rfl
  norm_num [d] at h1
  exact (h (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hm.le) hm).trans h1

/-- Comparing normalized signs by clearing 1−t, without integrating. -/
theorem sign_compare (hm : 0 < m) (htu : t < u) (hu : u < 1) :
    N m t * (1 - u) < N m u * (1 - t) := by
  have h₁ : 0 < m - Real.log (1 + m) := by
    linarith only [Real.log_lt_sub_one_of_pos (show 0 < 1+m by positivity)
      (show 1+m ≠ 1 by linarith)]
  have h₂ : 0 < (1+m) * Real.log (1+m) - m := by
    simpa only [M, div_one, add_comm m 1] using M_pos hm zero_lt_one
  have h₃ := mul_pos (sub_pos.mpr htu) (add_pos
    (mul_pos (mul_pos (sub_pos.mpr (htu.trans hu)) (sub_pos.mpr hu)) h₁) h₂)
  unfold N
  linarith only [h₃]

private theorem log_lower (hm : 0 < m) :
    2 * (m / (m+2)) + 2/3 * (m / (m+2))^3 ≤ Real.log (1 + m) := by
  have h := sum_le_hasSum (Finset.range 2) (fun _ _ => by positivity)
    (Real.hasSum_log_one_add hm.le)
  norm_num [Finset.sum_range_succ] at h
  linarith only [h]

theorem N_d_neg (hm : 0 < m) (hm1 : m ≤ 1) : N m (d m) < 0 := by
  let D := 2*m^3 + 10*m^2 + 8*m - 4
  let P := m^4 + 6*m^3 + 8*m^2 - 4*m
  have he : N m (d m) = (P - D * Real.log (1+m)) / (m+4)^2 := by
    unfold N d P D
    field_simp
    ring
  rw [he]
  apply div_neg_of_neg_of_pos _ (by positivity)
  rcases le_total 0 D with hD | hD
  · have hp : P - D * (2 * (m / (m+2)) + 2/3 * (m / (m+2))^3) =
        m^2 * (3*m^5+20*m^4+40*m^3+20*m^2-40*m-48) / (3*(m+2)^3) := by
      unfold P D
      field_simp
      ring
    have hpoly : 3*m^5 + 20*m^4 + 40*m^3 + 20*m^2 - 40*m - 48 < 0 := by
      have hpow (n : ℕ) := pow_le_pow_of_le_one hm.le hm1 (Nat.succ_le_succ (Nat.zero_le n))
      linarith only [hpow 4, hpow 3, hpow 2, hpow 1, hm1]
    refine (sub_le_sub_left (mul_le_mul_of_nonneg_left (log_lower hm) hD) P).trans_lt ?_
    rw [hp]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hpoly) (by positivity)
  · have hu : Real.log (1+m) ≤ m := by
      linarith only [Real.log_le_sub_one_of_pos (show 0<1+m by positivity)]
    refine (sub_le_sub_left (mul_le_mul_of_nonpos_left hu hD) P).trans_lt ?_
    unfold P D
    linarith only [show 0 < m^3 * (m+4) by positivity]

theorem psi_anti (hm : 0 < m) (ht : 0 < t) (htu : t < u) : Psi m u < Psi m t :=
  sub_lt_sub_right (M_strictAntiOn hm ht (ht.trans htu) htu) _

theorem small_neg (hm : 0 < m) (hm1 : m ≤ 1) (ht : 0 < t) (he : Psi m t = 0) :
    N m t < 0 := by
  have hd : 0 < d m := by unfold d; positivity
  have hd1 : d m < 1 := by unfold d; rw [div_lt_one (by positivity)]; linarith
  have htd : t < d m := by
    by_contra! h
    exact (psi_d_neg hm hm1).not_ge (he ▸ (sub_le_sub
      ((M_strictAntiOn hm).antitoneOn hd ht h) (le_refl (2 * M m 1)) : Psi m t ≤ Psi m (d m)))
  have h := (sign_compare hm htd hd1).trans
    (mul_neg_of_neg_of_pos (N_d_neg hm hm1) (sub_pos.mpr (htd.trans hd1)))
  exact neg_of_mul_neg_left h (sub_nonneg.mpr hd1.le)

theorem large_lt (hm : 1 < m) (ht : 0 < t) (he : Psi m t = 0) : t < 2/5 := by
  by_contra! h
  have hle : Psi m t ≤ Psi m (2/5) := sub_le_sub
    ((M_strictAntiOn (zero_lt_one.trans hm)).antitoneOn (mem_Ioi.mpr (by norm_num)) ht h) le_rfl
  exact (psi_large_neg hm).not_ge (he.ge.trans hle)

/-- The derivative of the noise level at a simultaneous zero. -/
def turn (m t : ℝ) := -(t^2) / (m * (2-t))

theorem slope_zero (hm : 0 < m) (ht : 0 < t) (ht1 : t < 1)
    (hp : Psi m t = 0) (hn : N m t = 0) :
    Real.log (1 + m / t) - 2*Real.log (1+m) + M' m t * turn m t = 0 := by
  have h2 : 0 < 2-t := by linarith
  apply mul_left_cancel₀ (show (m+t) * (m*(2-t)) ≠ 0 by positivity)
  calc
    _ = (m*(2-t) - t^2)*Psi m t - 2*N m t := by
      simp only [N, Psi, M, div_one, M', turn]
      field_simp
      ring
    _ = _ := by rw [hp, hn]; ring

/-- Polynomial numerator after clearing positive factors at a common zero. -/
def poly (m t : ℝ) :=
  (m-1)^2 * (-3*t^3 + 10*t^2 - 12*t + 4) +
  (m-1)*4*(1-2*t-t^2*(1-t)^2) + t*(4-10*t+t^2*(3-t^2))

theorem poly_pos (hm : 1 < m) (ht : 0 < t) (ht' : t < 2/5) : 0 < poly m t := by
  have hw : 0 < 2/5 - t := by linarith
  have h₁ : 0 < -3*t^3 + 10*t^2 - 12*t + 4 := by
    have e : -3*t^3 + 10*t^2 - 12*t + 4 =
        3*(2/5-t)^3 + (32/5)*(2/5-t)^2 + (136/25)*(2/5-t) + 76/125 := by ring
    rw [e]
    positivity
  have ht2 : t^2 < 4/25 := by nlinarith
  have h₂ : 0 < 1-2*t-t^2*(1-t)^2 := by
    have h : (1-t)^2 ≤ 1 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg t), ht', ht2]
  have h₃ : 0 < 4-10*t+t^2*(3-t^2) := by
    have h : 0 < 3-t^2 := by linarith
    linarith only [ht', mul_pos (pow_pos ht 2) h]
  have hm' := sub_pos.mpr hm
  unfold poly
  positivity

def slopeN (m t v : ℝ) :=
  (-v*m + (1-t))*(m-2*Real.log (1+m)) + (1-t)*m*(1-2*(1/(1+m))) +
  ((v*m+t)*Real.log (1+m) + t*m*(1/(1+m))) -
  (2*t*v*(m-Real.log (1+m)) + t^2*(1-1/(1+m)))

theorem N_deriv {f : ℝ → ℝ} {v : ℝ} (hm : 0 < m) (hd : HasDerivAt f v m) :
    HasDerivAt (fun x => N x (f x)) (slopeN m (f m) v) m := by
  have hi := hasDerivAt_id' m
  have hl := (hi.const_add 1).log (by dsimp; positivity)
  have h₁ := (((hd.const_sub 1).mul hi).mul (hi.sub (hl.const_mul 2)))
  have h₂ := (hd.mul hi).mul hl
  have h₃ := (hd.pow 2).mul (hi.sub hl)
  convert (h₁.add h₂).sub h₃ using 1
  · rfl
  · simp only [slopeN, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]
    ring

set_option maxHeartbeats 800000 in
theorem slopeN_pos (hm : 1 < m) (ht : 0 < t) (ht' : t < 2/5)
    (hn : N m t = 0) : 0 < slopeN m t (turn m t) := by
  have hm0 := zero_lt_one.trans hm
  have h₂ : 0 < 2-t := by linarith
  have hD : 0 < 2*m-3*m*t-t^2 := by nlinarith
  let D := m*(m+1)*(2-t)*(2*m-3*m*t-t^2)
  have hpos : 0 < D := by unfold D; positivity
  have he : D * slopeN m t (turn m t) =
      m^2 * poly m t + 2*(m+1)*(3*m*t^2-4*m*t+2*m+t^3)*N m t := by
    unfold slopeN turn D N poly
    field_simp
    ring
  rw [hn, mul_zero, add_zero] at he
  exact pos_of_mul_pos_right (he.trans_gt (mul_pos (pow_pos hm0 2)
    (poly_pos hm ht ht'))) hpos.le

/-- The logarithmic endpoint is defined as the positive inverse of M. -/
def tLog (m : ℝ) := inverseM m (2 * M m 1)

theorem root_exists (hm : 0 < m) :
    ∃ v ∈ Ioi (0:ℝ), M m v = 2*M m 1 := by
  let w := 1 + 2 * M m 1 / m
  let u := m / Real.exp w
  have hM := M_pos hm zero_lt_one
  have hu : 0 < u := div_pos hm (Real.exp_pos w)
  have hL : w < Real.log (1+m/u) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    unfold u
    rw [div_div_cancel₀ hm.ne']
    linarith
  have hw : 0 < w := by unfold w; positivity
  have hU : 2*M m 1 < M m u := by
    have he : m*w = m + 2*M m 1 := by unfold w; field_simp
    unfold M at *
    linarith only [he, mul_lt_mul_of_pos_left hL hm, mul_pos hu (hw.trans hL)]
  have hu1 : u < 1 := by
    apply ((M_strictAntiOn hm).lt_iff_gt (mem_Ioi.mpr zero_lt_one) hu).mp
    exact (show M m 1 < 2 * M m 1 by linarith only [hM]).trans hU
  have hc : ContinuousOn (M m) (Icc u 1) :=
    (M_continuousOn hm).mono fun _ h => hu.trans_le h.1
  obtain ⟨v, hv, he⟩ := intermediate_value_Icc' hu1.le hc
    (show 2*M m 1 ∈ Icc (M m 1) (M m u) from ⟨by linarith, hU.le⟩)
  exact ⟨v,hu.trans_le hv.1,he⟩

theorem tLog_spec (hm : 0 < m) : 0 < tLog m ∧ tLog m < 1 ∧ Psi m (tLog m) = 0 := by
  have ht : 0 < tLog m := Function.invFunOn_mem (root_exists hm)
  have he : M m (tLog m) = 2*M m 1 := Function.invFunOn_eq (root_exists hm)
  refine ⟨ht, ((M_strictAntiOn hm).lt_iff_gt (mem_Ioi.mpr zero_lt_one) ht).mp ?_,
    sub_eq_zero.mpr he⟩
  exact (show M m 1 < 2 * M m 1 by linarith only [M_pos hm zero_lt_one]).trans_eq he.symm

theorem root_eq (hm : 0 < m) (ht : 0 < t) (he : Psi m t = 0) : t = tLog m := by
  apply (M_strictAntiOn hm).injOn ht (tLog_spec hm).1
  exact (sub_eq_zero.mp he).trans (sub_eq_zero.mp (tLog_spec hm).2.2).symm

/-- The implicit derivative follows by testing lines of slightly smaller
and larger slopes. This avoids a differentiability assumption on the root. -/
theorem implicit_deriv (hm : 0 < m) {D : ℝ}
    (hD : Real.log (1+m/tLog m) - 2*Real.log (1+m) + M' m (tLog m)*D = 0) :
    HasDerivAt tLog D m := by
  obtain ⟨ht, _, hp⟩ := tLog_spec hm
  have hneg : M' m (tLog m) < 0 := by
    have hr : 1 < 1+m/tLog m := lt_add_of_pos_right _ (div_pos hm ht)
    unfold M'
    linarith only [Real.log_lt_sub_one_of_pos (zero_lt_one.trans hr) hr.ne']
  let L := fun (r x : ℝ) => tLog m + r * (x-m)
  have hL (r : ℝ) : L r m = tLog m := by simp [L]
  have hd (r : ℝ) : HasDerivAt (L r) r m := by
    simpa only [mul_one] using! ((((hasDerivAt_id' m).sub_const m).const_mul r).const_add (tLog m))
  let F := fun r x => Psi x (L r x)
  have hF (r : ℝ) : HasDerivAt (F r)
      (Real.log (1+m/tLog m) - 2*Real.log (1+m) + M' m (tLog m)*r) m := by
    have h := psi_deriv hm.le (show 0 < L r m by rw [hL]; exact ht) (hd r)
    rw [hL] at h
    exact h
  have hFm (r : ℝ) : F r m = 0 := by unfold F; rw [hL, hp]
  have he (r : ℝ) : ∀ᶠ x in 𝓝[≠] m, 0 < x ∧ 0 < L r x ∧ x ≠ m := by
    have hpos : 0 < L r m := by rw [hL]; exact ht
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hm),
      mem_nhdsWithin_of_mem_nhds ((hd r).continuousAt (lt_mem_nhds hpos)),
      self_mem_nhdsWithin] with x hx hX hn
    exact ⟨hx,hX,hn⟩
  have hcmp (r x : ℝ) (hx : 0 < x) (hX : 0 < L r x) :
      (0 < F r x ↔ L r x < tLog x) ∧ (F r x < 0 ↔ tLog x < L r x) := by
    have hz := (tLog_spec hx).1
    have hm₀ : M x (tLog x) = 2*M x 1 := sub_eq_zero.mp (tLog_spec hx).2.2
    unfold F Psi
    rw [sub_pos, sub_neg, ← hm₀]
    exact ⟨(M_strictAntiOn hx).lt_iff_gt hz hX, (M_strictAntiOn hx).lt_iff_gt hX hz⟩
  rw [hasDerivAt_iff_tendsto_slope, tendsto_order]
  constructor
  · intro r hr
    have hh := (hF r).tendsto_slope.eventually (lt_mem_nhds
      (show 0 < Real.log (1+m/tLog m) - 2*Real.log (1+m) + M' m (tLog m)*r by
        linarith only [hD, mul_lt_mul_of_neg_left hr hneg]))
    filter_upwards [he r, hh] with x hx hs
    obtain ⟨hx, hX, hn⟩ := hx
    change 0 < slope (F r) m x at hs
    rw [slope_def_field, hFm, sub_zero] at hs
    rw [slope_def_field]
    rcases hn.lt_or_gt with hn | hn
    · rw [lt_div_iff_of_neg (sub_neg.mpr hn), zero_mul] at hs
      rw [lt_div_iff_of_neg (sub_neg.mpr hn)]
      have h := (hcmp r x hx hX).2.mp hs
      unfold L at h
      linarith only [h]
    · rw [lt_div_iff₀ (sub_pos.mpr hn), zero_mul] at hs
      rw [lt_div_iff₀ (sub_pos.mpr hn)]
      have h := (hcmp r x hx hX).1.mp hs
      unfold L at h
      linarith only [h]
  · intro r hr
    have hh := (hF r).tendsto_slope.eventually (gt_mem_nhds
      (show Real.log (1+m/tLog m) - 2*Real.log (1+m) + M' m (tLog m)*r < 0 by
        linarith only [hD, mul_lt_mul_of_neg_left hr hneg]))
    filter_upwards [he r, hh] with x hx hs
    obtain ⟨hx, hX, hn⟩ := hx
    change slope (F r) m x < 0 at hs
    rw [slope_def_field, hFm, sub_zero] at hs
    rw [slope_def_field]
    rcases hn.lt_or_gt with hn | hn
    · rw [div_lt_iff_of_neg (sub_neg.mpr hn), zero_mul] at hs
      rw [div_lt_iff_of_neg (sub_neg.mpr hn)]
      have h := (hcmp r x hx hX).1.mp hs
      unfold L at h
      linarith only [h]
    · rw [div_lt_iff₀ (sub_pos.mpr hn), zero_mul] at hs
      rw [div_lt_iff₀ (sub_pos.mpr hn)]
      have h := (hcmp r x hx hX).2.mp hs
      unfold L at h
      linarith only [h]

/-- The scalar sign determining whether a second noise level improves the test. -/
def criterion (m : ℝ) : ℝ := N m (tLog m)

theorem criterion_cont (hm : 0 < m) : ContinuousAt criterion m := by
  have ht := (tLog_spec hm).1
  have hn : M' m (tLog m) < 0 := by
    have hr : 1 < 1+m/tLog m := lt_add_of_pos_right _ (div_pos hm ht)
    unfold M'
    linarith only [Real.log_lt_sub_one_of_pos (zero_lt_one.trans hr) hr.ne']
  let D := -(Real.log (1+m/tLog m) - 2*Real.log (1+m)) / M' m (tLog m)
  have hd : HasDerivAt tLog D m := by
    apply implicit_deriv hm
    unfold D
    rw [mul_div_cancel₀ _ hn.ne, add_neg_cancel]
  exact (N_deriv hm hd).continuousAt

/-- Each zero in the positive half-line is a strictly upward crossing. -/
theorem crossing (hm : 0 < m) (hn : criterion m = 0) :
    ∃ v : ℝ, 0 < v ∧ HasDerivAt criterion v m := by
  obtain ⟨ht, ht1, hp⟩ := tLog_spec hm
  have hlarge : 1 < m := lt_of_not_ge fun h => (small_neg hm h ht hp).ne hn
  have hd := implicit_deriv hm (slope_zero hm ht ht1 hp hn)
  exact ⟨_, slopeN_pos hlarge ht (large_lt hlarge ht hp) hn, N_deriv hm hd⟩

/-- Continuous induction propagates nonnegativity. A further zero would
force strict negativity immediately to its left. -/
theorem propagate (hx : 0 < x) (hxy : x < y) (h : 0 ≤ criterion x) :
    0 < criterion y := by
  let S := criterion ⁻¹' Ici 0
  have hc : ContinuousOn criterion (Icc x y) :=
    fun _ hz => (criterion_cont (hx.trans_le hz.1)).continuousWithinAt
  have hclosed : IsClosed (S ∩ Icc x y) := by
    rw [inter_comm]
    exact hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hsub : Icc x y ⊆ S := by
    apply hclosed.Icc_subset_of_forall_mem_nhdsWithin (show x ∈ S from h)
    rintro z ⟨hz,hxz,_⟩
    have hz0 := hx.trans_le hxz
    change 0 ≤ criterion z at hz
    rcases hz.eq_or_lt with hzero | hpos
    · obtain ⟨v,hv,hd⟩ := crossing hz0 hzero.symm
      have he := (hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE z)).eventually (lt_mem_nhds hv)
      apply eventually_mem_set.mp
      filter_upwards [he, self_mem_nhdsWithin] with u hu hzu
      change 0 < slope criterion z u at hu
      rw [slope_def_field, ← hzero, sub_zero, lt_div_iff₀ (sub_pos.mpr hzu), zero_mul] at hu
      exact hu.le
    · exact mem_nhdsWithin_of_mem_nhds
        ((criterion_cont hz0).preimage_mem_nhds (Ici_mem_nhds hpos))
  have hy : 0 ≤ criterion y := hsub ⟨hxy.le, le_rfl⟩
  apply lt_of_le_of_ne hy
  intro heq
  obtain ⟨v,hv,hd⟩ := crossing (hx.trans hxy) heq.symm
  have he := (hd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE y)).eventually (lt_mem_nhds hv)
  have ha : ∀ᶠ u in 𝓝[<] y, x < u := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hxy)
  obtain ⟨u, hu, hxu, huy⟩ := (he.and (ha.and (eventually_mem_set.mpr self_mem_nhdsWithin))).exists
  change 0 < slope criterion y u at hu
  change u < y at huy
  rw [slope_def_field, ← heq, sub_zero, lt_div_iff_of_neg (sub_neg.mpr huy), zero_mul] at hu
  exact hu.not_ge (hsub ⟨hxu.le, huy.le⟩)

theorem criterion_one_neg : criterion 1 < 0 := by
  obtain ⟨ht, _, hp⟩ := tLog_spec (m := 1) zero_lt_one
  exact small_neg zero_lt_one le_rfl ht hp

theorem criterion_eight_pos : 0 < criterion 8 := by
  have hm : (0:ℝ) < 8 := by norm_num
  obtain ⟨ht, ht1, _⟩ := tLog_spec hm
  have hb : Real.log (1+8) < 4 := by
    rw [show (1:ℝ) + 8 = 3^2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_lt_sub_one_of_pos (show (0:ℝ) < 3 by norm_num) (by norm_num)]
  have hn : 0 < N 8 0 := by unfold N; linarith only [hb]
  have h := sign_compare hm ht ht1
  rw [sub_zero, mul_one] at h
  exact (mul_pos hn (sub_pos.mpr ht1)).trans h

/-- Existence, uniqueness, and orientation of the transition on the
logarithmic boundary. No differentiability or sign hypotheses are required. -/
theorem unique_transition :
    ∃! c : ℝ, 0 < c ∧ criterion c = 0 := by
  obtain ⟨c, hc, hzero⟩ := intermediate_value_Icc (show (1:ℝ) ≤ 8 by norm_num)
    (show ContinuousOn criterion (Icc 1 8) from fun _ hx =>
      (criterion_cont (zero_lt_one.trans_le hx.1)).continuousWithinAt)
    (show (0:ℝ) ∈ Icc (criterion 1) (criterion 8) from ⟨criterion_one_neg.le,
      criterion_eight_pos.le⟩)
  have hc0 := zero_lt_one.trans_le hc.1
  refine ⟨c, ⟨hc0,hzero⟩, ?_⟩
  rintro y ⟨hy,hy0⟩
  rcases lt_trichotomy y c with hl | he | hr
  · exact ((propagate hy hl hy0.ge).ne' hzero).elim
  · exact he
  · exact ((propagate hc0 hr hzero.ge).ne' hy0).elim

theorem sign_change :
    ∃ c : ℝ, 1 < c ∧ c < 8 ∧ criterion c = 0 ∧
      (∀ m : ℝ, 0 < m → m < c → criterion m < 0) ∧
      (∀ m : ℝ, c < m → 0 < criterion m) := by
  obtain ⟨c, ⟨hc,hc0⟩, _⟩ := unique_transition
  have hlow : 1 < c := lt_of_not_ge fun h =>
    (small_neg hc h (tLog_spec hc).1 (tLog_spec hc).2.2).ne hc0
  have hhi : c < 8 := lt_of_not_ge fun h =>
    h.eq_or_lt.elim (fun he => criterion_eight_pos.ne' (he.symm ▸ hc0))
      (fun h₈ => (propagate (by norm_num) h₈ criterion_eight_pos.le).ne' hc0)
  exact ⟨c,hlow,hhi,hc0,fun _ hm hmc => lt_of_not_ge fun h =>
    (propagate hm hmc h).ne' hc0, fun _ hmc => propagate hc hmc hc0.ge⟩

/-- Range reduction about k = 2 or 4 makes three terms and an explicit
remainder sufficient to certify the rational brackets below. -/
private theorem log_near {z k : ℝ} (hk : 0 < k) (hz : k < z) :
    let r := (z-k)/(z+k)
    |1 / 2 * (Real.log z - Real.log k) - (r + r^3/3 + r^5/5)| ≤
      r^7/(1-r^2) := by
  let r := (z-k)/(z+k)
  have hz0 := hk.trans hz
  have hr : 0 < r := div_pos (sub_pos.mpr hz) (by positivity)
  have hr' : r < 1 := (div_lt_one (by positivity : 0 < z+k)).mpr (by linarith)
  have he : (1+r)/(1-r) = z/k := by
    rw [div_eq_div_iff (sub_pos.mpr hr').ne' hk.ne']
    unfold r
    field_simp
    ring
  have h := Real.sum_range_sub_log_div_le (show |r| < 1 by rwa [abs_of_pos hr]) 3
  rw [abs_of_pos hr, he, Real.log_div hz0.ne' hk.ne'] at h
  norm_num [Finset.sum_range_succ] at h
  exact h

set_option maxHeartbeats 800000 in
theorem lower_probe :
    Psi 1.14394 0.374133 < 0 ∧ N 1.14394 0.374133 < 0 := by
  have h₁ := abs_le.mp (log_near (show (0:ℝ)<2 by norm_num)
    (show (2:ℝ)<1+1.14394 by norm_num))
  have h₂ := abs_le.mp (log_near (show (0:ℝ)<4 by norm_num)
    (show (4:ℝ)<1+1.14394/0.374133 by norm_num))
  rw [Real.log_four_eq] at h₂
  norm_num [Psi,M,N] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, Real.log_two_gt_d9, Real.log_two_lt_d9]

set_option maxHeartbeats 800000 in
theorem upper_probe :
    0 < Psi 1.14395 0.374132 ∧ 0 < N 1.14395 0.374132 := by
  have h₁ := abs_le.mp (log_near (show (0:ℝ)<2 by norm_num)
    (show (2:ℝ)<1+1.14395 by norm_num))
  have h₂ := abs_le.mp (log_near (show (0:ℝ)<4 by norm_num)
    (show (4:ℝ)<1+1.14395/0.374132 by norm_num))
  rw [Real.log_four_eq] at h₂
  norm_num [Psi,M,N] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem negative_probe (hm : 0 < m) (ht : 0 < t) (ht1 : t < 1)
    (hp : Psi m t < 0) (hn : N m t < 0) : criterion m < 0 := by
  obtain ⟨hr, hr1, he⟩ := tLog_spec hm
  have hlt : tLog m < t := ((M_strictAntiOn hm).lt_iff_gt ht hr).mp
    ((sub_neg.mp hp).trans_eq (sub_eq_zero.mp he).symm)
  exact neg_of_mul_neg_left ((sign_compare hm hlt ht1).trans
    (mul_neg_of_neg_of_pos hn (sub_pos.mpr hr1))) (sub_nonneg.mpr ht1.le)

theorem positive_probe (hm : 0 < m) (ht : 0 < t) (ht1 : t < 1)
    (hp : 0 < Psi m t) (hn : 0 < N m t) : 0 < criterion m := by
  obtain ⟨hr, hr1, he⟩ := tLog_spec hm
  have hlt : t < tLog m := ((M_strictAntiOn hm).lt_iff_gt hr ht).mp
    ((sub_eq_zero.mp he).trans_lt (sub_pos.mp hp))
  exact pos_of_mul_pos_left ((mul_pos hn (sub_pos.mpr hr1)).trans
    (sign_compare hm hlt hr1)) (sub_nonneg.mpr ht1.le)

/-- Fully certified bracket for the unique sign change. -/
theorem bracket {c : ℝ} (hc : 0 < c) (hzero : criterion c = 0) :
    1.14394 < c ∧ c < 1.14395 := by
  have hl := negative_probe (by norm_num) (by norm_num) (by norm_num)
    lower_probe.1 lower_probe.2
  have hu := positive_probe (by norm_num) (by norm_num) (by norm_num)
    upper_probe.1 upper_probe.2
  constructor
  · by_contra! h
    rcases h.eq_or_lt with rfl | hlt
    · exact hl.ne hzero
    · exact hl.not_ge (propagate hc hlt hzero.ge).le
  · by_contra! h
    rcases h.eq_or_lt with rfl | hlt
    · exact hu.ne' hzero
    · exact (propagate (by norm_num) hlt hu.le).ne' hzero

/-- The second level improves the fixed-m logarithmic threshold exactly to
the right of one critical m. The channel constraints remain inside the test. -/
theorem crossover :
    ∃ c : ℝ, 1.14394 < c ∧ c < 1.14395 ∧ N c (tLog c) = 0 ∧
      ∀ m : ℝ, 0 < m →
        ((∃ r s L₂ : ℝ, tLog m < r ∧ r < 1 ∧ 1 ≤ s ∧ r / (1+m) * (m+s) < 1 ∧
          admissible m (r / (1+m)) s L₂) ↔ c < m) := by
  obtain ⟨c,hc,_,he,hneg,hpos⟩ := sign_change
  obtain ⟨hlo,hhi⟩ := bracket (zero_lt_one.trans hc) he
  refine ⟨c,hlo,hhi,he,?_⟩
  intro m hm
  obtain ⟨ht,ht1,hp⟩ := tLog_spec hm
  rw [Tangent.beyond_iff hm ht ht1 hp]
  refine ⟨fun h => lt_of_not_ge fun hmc => ?_, hpos m⟩
  rcases hmc.eq_or_lt with rfl | hlt
  · exact h.ne' he
  · exact (hneg m hm hlt).not_gt h

end
end TIN.Crossover
