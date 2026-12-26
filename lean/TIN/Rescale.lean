import TIN.Tangent
import TIN.Logarithmic

/-!
# Rescaled comparisons at fixed interference power

We work solely with the real scalar test from the two-level proposition.
We use the same coefficient at both receivers and retain the strict cutoff
on the auxiliary noise power. All logarithms are natural.
-/

namespace TIN.Rescale
noncomputable section

open TIN.TwoLevels TIN.Transition Set
variable {m q r t s θ L K ν : ℝ}

private theorem simple_cont (hq : 0 < q) (hn : 0 < ν) :
    ContinuousOn (fun v : ℝ => (1-v)/(q+ν*v)) (Icc 0 1) := by
  refine ContinuousOn.div (f := fun v : ℝ => 1-v) (g := fun v => q+ν*v)
    (by fun_prop) (by fun_prop) ?_
  intro v hv
  exact (add_pos_of_pos_of_nonneg hq (mul_nonneg hn.le hv.1)).ne'

private theorem simple_integral (hm : 0 < m) (hq : 0 < q) (hs : 0 < s) :
    M m (q*(m+s))/(m*(m/(m+s))) =
      ∫ v : ℝ in 0..1, (1-v)/(q+m/(m+s)*v) := by
  let n := m/(m+s)
  have hn : 0 < n := by unfold n; positivity
  let F (v : ℝ) := ((m+q*(m+s))*Real.log (1+n*v/q)-m*v)/(m*n)
  have hder : ∀ v ∈ uIcc (0:ℝ) 1, HasDerivAt F ((1-v)/(q+n*v)) v := by
    intro v hv
    rw [uIcc_of_le zero_le_one] at hv
    have hv0 := hv.1
    have harg : 0 < 1 + n*v/q := by positivity
    have hi := hasDerivAt_id' v
    have hd := ((((hi.const_mul n).div_const q).const_add 1).log harg.ne').const_mul (m+q*(m+s))
    have hz := (hd.sub (hi.const_mul m)).div_const (m*n)
    convert hz using 1
    unfold n
    field_simp
    ring
  have hcont := (simple_cont hq hn).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) zero_le_one
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont]
  simp only [F, mul_zero, zero_div, add_zero, Real.log_one, sub_zero, mul_one]
  rw [show n / q = m/(q*(m+s)) by unfold n; field_simp]
  rfl

/-- The integral in the rescaling formula, before subtracting the target cost. -/
def kernel (q ν L v : ℝ) := (1-v)*L / ((q+ν*v)*(q+L+ν*v))

/-- Integral representation of the rescaled margin, for either target noise
variance. The last term specializes to a φ(π)/π or φ(ν)/ν. -/
theorem rescale (hm : 0 < m) (hq : 0 < q) (hs : 0 < s) (hθ : 0 < θ) (hL : 0 < L) :
    let n := m / (m+s)
    (m+q*(m+s))*margin m q s θ L / (m*n) =
      (∫ v : ℝ in 0..1, kernel q n L v) - Logarithmic.phi (m/(m+θ))/n := by
  intro n
  have hn : 0 < n := by unfold n; positivity
  have hp : M m θ = m * Logarithmic.phi (m/(m+θ)) := by
    rw [Logarithmic.scaled_phi hm hθ, M, show (m+θ)/θ = 1+m/θ by field_simp; ring]
  rw [scaled_margin hm hq hs, sub_div, sub_div, simple_integral hm hq hs,
    simple_integral hm (add_pos hq hL) hs, hp, mul_div_mul_left _ _ hm.ne']
  rw [← intervalIntegral.integral_sub
    ((simple_cont hq hn).intervalIntegrable_of_Icc zero_le_one)
    ((simple_cont (add_pos hq hL) hn).intervalIntegrable_of_Icc zero_le_one)]
  congr 1
  apply intervalIntegral.integral_congr
  intro v hv
  rw [uIcc_of_le zero_le_one] at hv
  have hv0 := hv.1
  change (1-v)/(q+n*v) - (1-v)/(q+L+n*v) = kernel q n L v
  unfold kernel
  field_simp
  ring


/-- Both target costs in the rescaling formula. Here p is the interference
fraction m/(1+m), written π in the manuscript. -/
theorem target_costs (hm : 0 < m) (hs : 1 ≤ s) :
    let p := m/(1+m)
    let n := m/(m+s)
    n = p / a m s ∧
      Logarithmic.phi (m/(m+1))/n = a m s * Logarithmic.phi p/p ∧
      Logarithmic.phi (m/(m+s))/n = Logarithmic.phi n/n := by
  intro p n
  have hs0 := zero_lt_one.trans_le hs
  have he : n = p / a m s := by unfold n p a; field_simp
  refine ⟨he, ?_, rfl⟩
  rw [add_comm m 1, he, div_div_eq_mul_div]
  exact congrArg (· / p) (mul_comm _ _)

private theorem kernel_cont (hq : 0 < q) (hn : 0 < ν) (hL : 0 < L) :
    ContinuousOn (kernel q ν L) (Icc 0 1) := by
  unfold kernel
  refine ContinuousOn.div (f := fun v : ℝ => (1-v)*L) (g := fun v => (q+ν*v)*(q+L+ν*v))
    (by fun_prop) (by fun_prop) ?_
  intro v hv
  have hv0 := hv.1
  dsimp
  positivity

private theorem kernel_factor_lt {u w : ℝ} (hu : 0 < u) (huw : u < w)
    (hL : 0 < L) (hLK : L ≤ K) :
    L/(w*(w+L)) < K/(u*(u+K)) := by
  have hw := hu.trans huw
  have hK := hL.trans_le hLK
  refine lt_of_lt_of_le (div_lt_div_of_pos_left hL (by positivity)
    (show u*(u+L) < w*(w+L) by gcongr)) ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hLK)]

theorem integral_lt (hq : 0 < q) (hqr : q < r) (hn : 0 < ν)
    (hL : 0 < L) (hLK : L ≤ K) :
    (∫ v : ℝ in 0..1, kernel r ν L v) < ∫ v : ℝ in 0..1, kernel q ν K v := by
  have hfac (v : ℝ) (hv : 0 ≤ v) :=
    kernel_factor_lt (show 0 < q+ν*v by positivity) (add_lt_add_left hqr (ν*v)) hL hLK
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    zero_lt_one (kernel_cont (hq.trans hqr) hn hL) (kernel_cont hq hn (hL.trans_le hLK)) ?_ ?_
  · intro v hv
    have h := mul_le_mul_of_nonneg_left (hfac v hv.1.le).le (sub_nonneg.mpr hv.2)
    simpa only [kernel, ← mul_div_assoc, add_right_comm r L, add_right_comm q K] using h
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    simpa [kernel] using hfac 0 le_rfl

/-- Holding m, s and θ fixed, lowering q strictly improves the sign
of an already nonnegative margin, even when L is increased. -/
theorem margin_strict (hm : 0 < m) (hq : 0 < q) (hqr : q < r)
    (hs : 0 < s) (hθ : 0 < θ) (hL : 0 < L) (hLK : L ≤ K)
    (h : 0 ≤ margin m r s θ L) : 0 < margin m q s θ K := by
  have hn : 0 < m/(m+s) := by positivity
  have hr := hq.trans hqr
  have hz := div_nonneg (mul_nonneg (show 0 ≤ m+r*(m+s) by positivity) h)
    (mul_pos hm hn).le
  rw [rescale hm hr hs hθ hL] at hz
  have hh := hz.trans_lt (sub_lt_sub_right (integral_lt hq hqr hn hL hLK)
    (Logarithmic.phi (m/(m+θ)) / (m/(m+s))))
  rw [← rescale hm hq hs hθ (hL.trans_le hLK), lt_div_iff₀ (mul_pos hm hn),
    zero_mul] at hh
  exact pos_of_mul_pos_right hh (by positivity)

/-- The positive values of t certified by the two-level comparison at fixed m. -/
def region (m : ℝ) : Set ℝ :=
  {t | 0 < t ∧ ∃ s L : ℝ, 1 ≤ s ∧ t/(1+m)*(m+s) < 1 ∧ admissible m (t/(1+m)) s L}

theorem lt_one (hm : 0 < m) (ht : t ∈ region m) : t < 1 := by
  obtain ⟨ht, s, _, hs, hτ, _⟩ := ht
  have h := (mul_le_mul_of_nonneg_left (show 1+m ≤ m+s by linarith)
    (div_pos ht (add_pos zero_lt_one hm)).le).trans_lt hτ
  rwa [div_mul_cancel₀ _ (add_pos zero_lt_one hm).ne'] at h

/-- The same noise level and second coefficient give strictly positive
margins at every smaller positive t. -/
theorem strict_down (hm : 0 < m) (ht : t ∈ region m) (hr : 0 < r) (hrt : r < t) :
    let q := r/(1+m)
    ∃ s L : ℝ, 1 ≤ s ∧ q*(m+s) < 1 ∧ 0 < L ∧ L < 1 ∧
      0 < margin m q s 1 (first (ratio m q) L) ∧ 0 < margin m q s s L := by
  intro q
  obtain ⟨ht, s, L, hs, hτ, hL, hL₁, ha, hb⟩ := ht
  have hB := add_pos zero_lt_one hm
  have hs0 := zero_lt_one.trans_le hs
  have hq : 0 < q := div_pos hr hB
  have hq' : q < t/(1+m) := div_lt_div_of_pos_right hrt hB
  have hx := ratio_gt_one hm (div_pos ht hB) hs hτ
  have hx' : ratio m (t/(1+m)) < ratio m q :=
    div_lt_div_of_pos_left hB (by positivity)
      (add_lt_add_right (mul_lt_mul_of_pos_right hq' hB) m)
  refine ⟨s, L, hs, (mul_lt_mul_of_pos_right hq' (add_pos hm hs0)).trans hτ, hL, hL₁, ?_,
    margin_strict hm hq hq' hs0 hs0 hL le_rfl hb⟩
  apply margin_strict hm hq hq' hs0 zero_lt_one _ _ ha
  · exact mul_pos (sub_pos.mpr hx) (sub_pos.mpr hL₁)
  · exact mul_le_mul_of_nonneg_right (sub_le_sub_right hx'.le 1) (sub_nonneg.mpr hL₁.le)

theorem down (hm : 0 < m) (ht : t ∈ region m) (hr : 0 < r) (hrt : r < t) :
    r ∈ region m := by
  obtain ⟨s, L, hs, hτ, hL, hL₁, ha, hb⟩ := strict_down hm ht hr hrt
  exact ⟨hr, s, L, hs, hτ, hL, hL₁, ha.le, hb.le⟩

/-- The positive logarithmic root exists at every fixed m. -/
theorem log_root (hm : 0 < m) : ∃! t : ℝ, 0 < t ∧ Psi m t = 0 := by
  let y := 2 * M m 1
  have hy : 0 < y := mul_pos (by norm_num) (M_pos hm zero_lt_one)
  let b := (y+m)/m
  have hb : 0 < b := div_pos (add_pos hy hm) hm
  let u := m / Real.exp b
  have hu : 0 < u := div_pos hm (Real.exp_pos _)
  have hlog : b ≤ Real.log (1+m/u) := by
    conv => lhs; rw [← Real.log_exp b]
    exact Real.log_le_log (Real.exp_pos _) (by unfold u; field_simp; linarith)
  have hmu : y ≤ M m u := by
    have he : m*b = y+m := mul_div_cancel₀ _ hm.ne'
    unfold M
    linarith only [he, mul_le_mul_of_nonneg_left hlog (add_pos hm hu).le, mul_pos hu hb]
  have h1 : M m 1 < y := lt_two_mul_self (M_pos hm zero_lt_one)
  have hu₁ : u < 1 := ((M_strictAntiOn hm).lt_iff_gt (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Ioi.mpr hu)).mp (h1.trans_le hmu)
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc' hu₁.le
    ((M_continuousOn hm).mono (show Icc u 1 ⊆ Ioi 0 from fun _ h => hu.trans_le h.1))
    (show y ∈ Icc (M m 1) (M m u) from ⟨h1.le, hmu⟩)
  have ht0 := hu.trans_le ht.1
  refine ⟨t, ⟨ht0, sub_eq_zero.mpr he⟩, ?_⟩
  rintro x ⟨hx, h⟩
  exact (M_strictAntiOn hm).injOn hx ht0 ((sub_eq_zero.mp h).trans he.symm)

theorem mem_of_log_root (hm : 0 < m) (ht : 0 < t) (hPsi : Psi m t = 0) :
    t ∈ region m := by
  have hp : 0 ≤ M m (t/(1+m)*(m+1)) - 2*M m 1 := by
    rw [add_comm m 1, div_mul_cancel₀ _ (add_pos zero_lt_one hm).ne']
    exact hPsi.ge
  obtain ⟨hτ, L, hL⟩ := (one_level_iff hm (div_pos ht (add_pos zero_lt_one hm))).mpr hp
  exact ⟨ht, 1, L, le_rfl, hτ, hL⟩

private abbrev Triple := ℝ × ℝ × ℝ
private def box (m u : ℝ) : Set Triple :=
  Icc u 1 ×ˢ (Icc 1 (1 / (u/(1+m))) ×ˢ Icc 0 1)

private def gain (m : ℝ) (z : Triple) := z.1/(1+m)
private def noise (m : ℝ) (z : Triple) := gain m z * (m+z.2.1)
private def coeff (m : ℝ) (z : Triple) := first (ratio m (gain m z)) z.2.2
private def trial (m u : ℝ) : Set Triple :=
  {z | z ∈ box m u ∧ noise m z ≤ 1}
private def closedTest (m u : ℝ) : Set Triple :=
  {z | (z ∈ trial m u ∧ 0 ≤ margin m (gain m z) z.2.1 1 (coeff m z)) ∧
    0 ≤ margin m (gain m z) z.2.1 z.2.1 z.2.2}

variable {u : ℝ} {z : Triple}

private theorem basic (hm : 0 < m) (hu : 0 < u) (hz : z ∈ trial m u) :
    0 < gain m z ∧ 0 < z.2.1 ∧ 0 ≤ coeff m z := by
  have hq : 0 < gain m z := div_pos (hu.trans_le hz.1.1.1) (add_pos zero_lt_one hm)
  have hs := hz.1.2.1.1
  have ht : gain m z * (m+z.2.1) ≤ 1 := hz.2
  have hx : 1 ≤ ratio m (gain m z) := by
    rw [ratio, le_div_iff₀ (add_pos hm (mul_pos hq (add_pos zero_lt_one hm)))]
    linarith only [ht, mul_le_mul_of_nonneg_left hs hq.le]
  exact ⟨hq, zero_lt_one.trans_le hs, mul_nonneg (sub_nonneg.mpr hx)
    (sub_nonneg.mpr hz.1.2.2.2)⟩

private theorem compact_test (hm : 0 < m) (hu : 0 < u) : IsCompact (closedTest m u) := by
  have hc : IsCompact (box m u) := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have ht : IsClosed (trial m u) :=
    hc.isClosed.isClosed_le (f := noise m) (by unfold noise gain; fun_prop) continuousOn_const
  have hg : ContinuousOn (gain m) (trial m u) := by unfold gain; fun_prop
  have hs : ContinuousOn (fun z : Triple => z.2.1) (trial m u) := by fun_prop
  have hL : ContinuousOn (fun z : Triple => z.2.2) (trial m u) := by fun_prop
  have hR : ContinuousOn (fun z => ratio m (gain m z)) (trial m u) :=
    continuousOn_const.div (continuousOn_const.add (hg.mul continuousOn_const))
      fun _ hz => (add_pos hm (mul_pos (basic hm hu hz).1 (add_pos zero_lt_one hm))).ne'
  have hf : ContinuousOn (coeff m) (trial m u) :=
    (hR.sub continuousOn_const).mul (continuousOn_const.sub hL)
  have hM {f : Triple → ℝ} (hf : ContinuousOn f (trial m u))
      (hp : ∀ z ∈ trial m u, 0 < f z) : ContinuousOn (fun z => M m (f z)) (trial m u) :=
    (M_continuousOn hm).comp hf hp
  have hn : ContinuousOn (noise m) (trial m u) := hg.mul (continuousOn_const.add hs)
  have hp : ∀ z ∈ trial m u, 0 < noise m z :=
    fun _ hz => mul_pos (basic hm hu hz).1 (add_pos hm (basic hm hu hz).2.1)
  have hmargin {f g : Triple → ℝ} (hf : ContinuousOn f (trial m u))
      (hg' : ContinuousOn g (trial m u)) (hf' : ∀ z ∈ trial m u, 0 ≤ f z)
      (hg0 : ∀ z ∈ trial m u, 0 < g z) :
      ContinuousOn (fun z => margin m (gain m z) z.2.1 (g z) (f z)) (trial m u) := by
    have hv := hM ((hg.add hf).mul (continuousOn_const (c := m) |>.add hs))
      (fun z hz => mul_pos (add_pos_of_pos_of_nonneg (basic hm hu hz).1 (hf' z hz))
        (add_pos hm (basic hm hu hz).2.1))
    exact (((hM hn hp).sub hv).sub (hM hg' hg0)).div (continuousOn_const.add hn)
      fun z hz => (add_pos hm (hp z hz)).ne'
  have h1 := hmargin hf (continuousOn_const (c := (1:ℝ)))
    (fun _ hz => (basic hm hu hz).2.2) (fun _ _ => zero_lt_one)
  have h2 := hmargin hL hs (fun _ hz => hz.1.2.2.1) (fun _ hz => (basic hm hu hz).2.1)
  exact hc.of_isClosed_subset
    ((ht.isClosed_le (continuousOn_const (c := (0:ℝ))) h1).isClosed_le
      continuousOn_const (h2.mono fun _ hz => hz.1)) (fun _ hz => hz.1.1.1)

private theorem margin_zero_coeff (hm : 0 < m) (hq : 0 < q)
    (hs : 0 < s) (hθ : 0 < θ) : margin m q s θ 0 < 0 := by
  rw [margin, add_zero, sub_self, zero_sub]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (M_pos hm hθ)) (by positivity)

private theorem test_mem (hm : 0 < m) (hu : 0 < u) (hz : z ∈ closedTest m u) :
    z.1 ∈ region m := by
  obtain ⟨⟨ht, h1⟩, h2⟩ := hz
  obtain ⟨hq, hs, hf⟩ := basic hm hu ht
  have hL : 0 < z.2.2 := lt_of_le_of_ne ht.1.2.2.1 fun he => by
    rw [← he] at h2
    exact (margin_zero_coeff hm hq hs hs).not_ge h2
  have hL1 : z.2.2 < 1 := lt_of_le_of_ne ht.1.2.2.2 fun he => by
    have hc : coeff m z = 0 := by simp [coeff, first, he]
    rw [hc] at h1
    exact (margin_zero_coeff hm hq hs zero_lt_one).not_ge h1
  have hτ : noise m z < 1 := lt_of_le_of_ne ht.2 fun he => by
    change gain m z * (m+z.2.1) = 1 at he
    rw [margin, he, le_div_iff₀ (add_pos hm zero_lt_one), zero_mul] at h1
    linarith only [h1, M_pos hm (mul_pos (add_pos_of_pos_of_nonneg hq hf) (add_pos hm hs))]
  exact ⟨hu.trans_le ht.1.1.1, z.2.1, z.2.2, ht.1.2.1.1, hτ, hL, hL1, h1, h2⟩

private theorem mem_test (hm : 0 < m) (hu : 0 < u) (hut : u ≤ t) (ht : t ∈ region m) :
    ∃ z ∈ closedTest m u, z.1 = t := by
  have ht1 := lt_one hm ht
  obtain ⟨ht, s, L, hs, hτ, hL, hL1, h1, h2⟩ := ht
  have hB := add_pos zero_lt_one hm
  have hs' : s ≤ 1/(u/(1+m)) := by
    rw [le_div_iff₀ (div_pos hu hB), mul_comm]
    exact (mul_le_mul (div_le_div_of_nonneg_right hut hB.le)
      (le_add_of_nonneg_left hm.le) (zero_le_one.trans hs) (div_pos ht hB).le).trans hτ.le
  exact ⟨(t,s,L), ⟨⟨⟨⟨⟨hut,ht1.le⟩, ⟨hs,hs'⟩, hL.le,hL1.le⟩,hτ.le⟩,h1⟩,h2⟩, rfl⟩

/-- Every nonnegative scalar margin is retained under passage to the
maximizer. The closed box adds no feasible boundary coefficient or cutoff. -/
theorem attained (hm : 0 < m) : ∃ T : ℝ, IsGreatest (region m) T := by
  obtain ⟨u, ⟨hu, hΨ⟩, _⟩ := log_root hm
  have hbase := mem_of_log_root hm hu hΨ
  obtain ⟨z, hz, hzu⟩ := mem_test hm hu le_rfl hbase
  obtain ⟨w, hw, hmax⟩ := (compact_test hm hu).exists_isMaxOn ⟨z,hz⟩ continuous_fst.continuousOn
  refine ⟨w.1, test_mem hm hu hw, ?_⟩
  intro r hr
  rcases le_total r u with h | h
  · exact h.trans (hzu ▸ (show z.1 ≤ w.1 from hmax hz))
  obtain ⟨x, hx, hxr⟩ := mem_test hm hu h hr
  exact hxr.symm.trans_le (hmax hx)

/-- The complete fixed-m interval with its positive, attained right endpoint. -/
theorem interval (hm : 0 < m) : ∃ T : ℝ, 0 < T ∧ T < 1 ∧ region m = Ioc 0 T := by
  obtain ⟨T, hT⟩ := attained hm
  refine ⟨T, hT.1.1, lt_one hm hT.1, ?_⟩
  ext r
  constructor
  · exact fun h => ⟨h.1, hT.2 h⟩
  · rintro ⟨hr, hrT⟩
    exact hrT.eq_or_lt.elim (fun he => he.symm ▸ hT.1) (down hm hT.1 hr)

/-- The upper endpoint equals the logarithmic root precisely in the
nonpositive-slope case, and strictly improves it otherwise. -/
theorem transition (hm : 0 < m) (ht : 0 < t) (hΨ : Psi m t = 0) :
    ∃ T : ℝ, region m = Ioc 0 T ∧ t ≤ T ∧ (t = T ↔ N m t ≤ 0) ∧
      (t < T ↔ 0 < N m t) := by
  obtain ⟨T, hT, _, he⟩ := interval hm
  have htop : IsGreatest (region m) T := by
    rw [he]
    exact ⟨⟨hT,le_rfl⟩, fun _ h => h.2⟩
  have htmem := mem_of_log_root hm ht hΨ
  have hle := htop.2 htmem
  have iff₀ := Tangent.endpoint_isGreatest_iff hm ht (lt_one hm htmem) hΨ
  have iff₁ : t = T ↔ N m t ≤ 0 := by
    refine ⟨fun e => iff₀.mp (e.symm ▸ htop), fun h => (iff₀.mpr h).unique htop⟩
  exact ⟨T, he, hle, iff₁, by rw [hle.lt_iff_ne, Ne, iff₁, not_le]⟩

end
end TIN.Rescale

