import TIN.Refinement
import TIN.TwoLevels
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity

/-!
# Appendix C. Cost of the second comparison

The physical powers, variances, coefficients and both margins below are
those of the two-level scalar test. The local uniform expansions and the
localization of the competing choices are explicit analytic hypotheses.
The trial construction, sharp coefficient, passage to the supremum and
stability of every nearly optimal choice are then proved here.
-/

namespace TIN.Cost

open Filter Real TwoLevels
open scoped Topology
noncomputable section

def C : ℝ := Real.exp (1 / 2)
def k : ℝ := Real.exp (-1 / 4)
def Λ (g : ℝ) := Real.log (1 / g)
def r (g : ℝ) := Real.sqrt (g * Λ g)
def h (g : ℝ) := g * r g
def center (g : ℝ) := C - g * (Λ g + 3 / 2)
def d (g P : ℝ) := (g ^ 3 * P - center g) / h g
def trial (g z : ℝ) := (center g + z * h g) / g ^ 3

/-- The appendix variables a and b, divided and multiplied by C respectively. -/
def u (g s : ℝ) := s * r g / C
def v (g L : ℝ) := C * (L / h g)

def Domain (g P s L : ℝ) : Prop :=
  0 < P ∧ 1 ≤ s ∧ g ^ 2 * (g ^ 2 * P + s) < 1 ∧ 0 < L ∧ L < 1

def Feasible (g P s L : ℝ) : Prop :=
  0 < P ∧ 1 ≤ s ∧ g ^ 2 * (g ^ 2 * P + s) < 1 ∧
    admissible (g ^ 2 * P) (g ^ 2) s L

def powers (g : ℝ) := {P : ℝ | ∃ s L, Feasible g P s L}
def P_two (g : ℝ) := sSup (powers g)

/-- The first margin in units 2h/C. -/
def F (g P s L : ℝ) :=
  let m := g ^ 2 * P
  C * margin m (g ^ 2) s 1 (first (ratio m (g ^ 2)) L) / (2 * h g)

/-- The second margin after exponentiation, in units where the cutoff is k² = C/e. -/
def G (g P s L : ℝ) :=
  k ^ 2 * Real.exp (margin (g ^ 2 * P) (g ^ 2) s s L)

theorem C_pos : 0 < C := Real.exp_pos _
theorem k_pos : 0 < k := Real.exp_pos _
theorem k_lt_one : k < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
theorem C_eq : C = Real.sqrt (Real.exp 1) := by
  rw [← Real.sqrt_sq C_pos.le, C, sq, ← Real.exp_add, show (1:ℝ)/2 + 1/2 = 1 by norm_num]

theorem k_sq : k ^ 2 = C / Real.exp 1 := by
  rw [k, C, sq, ← Real.exp_add, ← Real.exp_sub]
  norm_num

/-- The analytic inputs. On each bounded box, the two transformed margins
have a common vanishing absolute error. The second expansion is additive
after exponentiation, so no positive lower bound on u or v is required. -/
def UniformExpansion : Prop :=
  ∀ K : ℝ, 0 < K → ∃ e : ℝ → ℝ, Tendsto e (𝓝[>] 0) (𝓝 0) ∧
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ P s L : ℝ, Domain g P s L →
      |d g P| ≤ K → u g s ≤ K → v g L ≤ K →
      |F g P s L + d g P + (u g s + v g L) / 2| ≤ e g ∧
      |G g P s L - u g s * v g L| ≤ e g

/-- This hypothesis isolates the localization step preceding AM-GM. -/
def Localized : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ P s L : ℝ, Feasible g P s L →
    -2 ≤ d g P → |d g P| ≤ K ∧ u g s ≤ K ∧ v g L ≤ K

private theorem small :
    ∀ᶠ g : ℝ in 𝓝[>] 0, 0 < g ∧ 0 < r g ∧ g ≤ r g ∧ 0 < h g := by
  have hg : Tendsto (fun g : ℝ => g) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  filter_upwards [eventually_mem_nhdsWithin, hg.eventually_lt_const (Real.exp_pos (-1)),
    hg.eventually_lt_const zero_lt_one] with g h₀ h₁ h₂
  change 0 < g at h₀
  have hl : 1 < Λ g := by
    rw [Λ, one_div, Real.log_inv]
    linarith only [(Real.log_lt_iff_lt_exp h₀).mpr h₁]
  have hr : g ≤ r g := Real.le_sqrt_of_sq_le (by
    rw [sq]; exact mul_le_mul_of_nonneg_left (h₂.trans hl).le h₀.le)
  exact ⟨h₀, h₀.trans_le hr, hr, mul_pos h₀ (h₀.trans_le hr)⟩

private theorem limits :
    Tendsto r (𝓝[>] 0) (𝓝 0) ∧ Tendsto h (𝓝[>] 0) (𝓝 0) ∧
      Tendsto center (𝓝[>] 0) (𝓝 C) := by
  have hg : Tendsto (fun g : ℝ => g) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hl : Tendsto (fun g => g * Λ g) (𝓝[>] 0) (𝓝 0) := by
    simpa [Λ, one_div, Real.log_inv, mul_comm] using
      (tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one).neg
  have hr : Tendsto r (𝓝[>] 0) (𝓝 0) := by simpa using! hl.sqrt
  refine ⟨hr, by simpa using! hg.mul hr, ?_⟩
  change Tendsto (fun g => C - g * (Λ g + 3/2)) _ _
  simpa [mul_add] using
    (tendsto_const_nhds (x := C)).sub (hl.add (hg.mul_const (3/2)))

variable {g P s L : ℝ}

theorem feasible_iff (hh : 0 < h g) :
    Feasible g P s L ↔ Domain g P s L ∧ 0 ≤ F g P s L ∧ k ^ 2 ≤ G g P s L := by
  have hk := k_pos
  unfold Feasible admissible Domain F G
  simp only [le_div_iff₀ (show 0 < 2 * h g by positivity), zero_mul,
    mul_nonneg_iff_of_pos_left C_pos, le_mul_iff_one_le_right (sq_pos_of_pos hk),
    Real.one_le_exp_iff]
  tauto

theorem amgm {x y z ε : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : z + (x + y) / 2 ≤ ε) (hp : k ^ 2 - ε ≤ x * y) :
    Real.sqrt (k ^ 2 - ε) ≤ (x + y) / 2 ∧
    z ≤ ε - Real.sqrt (k ^ 2 - ε) ∧
    |(x - y) / 2| ≤ Real.sqrt (((x + y) / 2) ^ 2 - (k ^ 2 - ε)) := by
  have ha : Real.sqrt (k ^ 2 - ε) ≤ (x + y) / 2 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith only [hp, sq_nonneg (x-y)]⟩
  refine ⟨ha, by linarith, Real.abs_le_sqrt ?_⟩
  linarith only [hp]

/-- Every fixed triple of scaled parameters lies inside the physical domain
for small enough g. No assumption about the signs of the margins is used. -/
private theorem trial_domain (z w : ℝ) (hw : 0 < w) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, Domain g (trial g z) (w * C / r g) (w / C * h g) := by
  obtain ⟨hr, hh, hc⟩ := limits
  have hC := C_pos
  have hg : Tendsto (fun g : ℝ => g) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ht : Tendsto (fun g => center g + z * h g) (𝓝[>] 0) (𝓝 C) := by
    simpa using hc.add (hh.const_mul z)
  have hb : Tendsto (fun g => g * (center g + z * h g) + g * (w * C)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hg.mul ht).add (hg.mul_const (w*C))
  filter_upwards [small, hr.eventually_lt_const (mul_pos hw hC), ht.eventually_const_lt hC,
    hb.eventually_lt_const zero_lt_one,
    (hh.const_mul (w / C)).eventually_lt_const (by simp : w / C * 0 < 1)]
    with g ⟨hg',hr',hgr,hh'⟩ hrw ht' hb' hL
  refine ⟨div_pos ht' (by positivity), (one_le_div hr').mpr hrw.le, ?_, by positivity, hL⟩
  rw [mul_add, show g ^ 2 * (g ^ 2 * trial g z) = g * (center g + z * h g) by
    unfold trial; field_simp]
  apply lt_of_le_of_lt _ hb'
  apply add_le_add le_rfl
  rw [← mul_div_assoc, div_le_iff₀ hr', sq]
  calc
    _ = g * (w*C) * g := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hgr (by positivity)

/-- A strict lower bound is realized by increasing both balanced variables
slightly. This follows from the uniform expansions alone. -/
theorem trial_feasible (he : UniformExpansion) {z : ℝ} (hz : z < -k) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, trial g z ∈ powers g := by
  obtain ⟨w, hkw, hwz⟩ := exists_between (show k < -z by linarith)
  have hw := k_pos.trans hkw
  have hC := C_pos
  let K := |z| + w
  obtain ⟨e, he0, hE⟩ := he K (by unfold K; positivity)
  have hgap : 0 < w ^ 2 - k ^ 2 := sub_pos.mpr (pow_lt_pow_left₀ hkw k_pos.le (by decide))
  filter_upwards [small, trial_domain z w hw, hE,
    he0.eventually_lt_const (show 0 < -z - w by linarith), he0.eventually_lt_const hgap]
    with g ⟨hg,hr,_,hh⟩ hdom hex he₁ he₂
  have hd : d g (trial g z) = z := by
    unfold d trial
    rw [mul_div_cancel₀ _ (by positivity), add_sub_cancel_left, mul_div_cancel_right₀ _ hh.ne']
  have hu : u g (w*C/r g) = w := by unfold u; field_simp
  have hv : v g (w/C*h g) = w := by unfold v; field_simp
  have hwK : w ≤ K := le_add_of_nonneg_left (abs_nonneg z)
  obtain ⟨ha,hb⟩ := hex _ _ _ hdom (by rw [hd]; exact le_add_of_nonneg_right hw.le)
    (hu.trans_le hwK) (hv.trans_le hwK)
  rw [hd, hu, hv] at ha
  rw [hu, hv] at hb
  refine ⟨_, _, (feasible_iff hh).mpr ⟨hdom, ?_, ?_⟩⟩
  · linarith only [(abs_le.mp ha).1, he₁]
  · linarith only [(abs_le.mp hb).1, he₂]


/-- Simultaneous estimates for all competing feasible choices. -/
private theorem estimates (he : UniformExpansion) (hl : Localized) :
    ∃ e : ℝ → ℝ, Tendsto e (𝓝[>] 0) (𝓝 0) ∧
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ P s L : ℝ, Feasible g P s L → -2 ≤ d g P →
      let m := (u g s + v g L) / 2
      Real.sqrt (k ^ 2 - e g) ≤ m ∧ m ≤ e g - d g P ∧
        |(u g s - v g L) / 2| ≤ Real.sqrt (m ^ 2 - (k ^ 2 - e g)) := by
  obtain ⟨K,hK,hlocal⟩ := hl
  obtain ⟨e,he0,hE⟩ := he K hK
  refine ⟨e,he0,?_⟩
  filter_upwards [small, hlocal, hE] with g ⟨_,hr,_,hh⟩ hK' hex P s L hf hd
  obtain ⟨hd',hu,hv⟩ := hK' P s L hf hd
  obtain ⟨hdom,hF,hG⟩ := (feasible_iff hh).mp hf
  obtain ⟨h₁,h₂⟩ := hex _ _ _ hdom hd' hu hv
  have hs : 0 < s := zero_lt_one.trans_le hdom.2.1
  have hL : 0 < L := hdom.2.2.2.1
  have hC := C_pos
  have hsum : d g P + (u g s + v g L) / 2 ≤ e g := by
    linarith only [hF, (abs_le.mp h₁).2]
  have hprod : k ^ 2 - e g ≤ u g s * v g L := by
    linarith only [hG, (abs_le.mp h₂).2]
  have ha := amgm (x := u g s) (y := v g L) (by unfold u; positivity)
    (by unfold v; positivity) hsum hprod
  exact ⟨ha.1, by linarith only [hsum], ha.2.2⟩

private theorem d_le_iff {z : ℝ} (hg : 0 < g) (hh : 0 < h g) :
    d g P ≤ z ↔ P ≤ trial g z := by
  rw [d, trial, div_le_iff₀ hh, le_div_iff₀ (pow_pos hg 3), mul_comm P]
  constructor <;> intro h₀ <;> linarith only [h₀]

private theorem trial_le_iff {z : ℝ} (hg : 0 < g) (hh : 0 < h g) :
    trial g z ≤ P ↔ z ≤ d g P := by
  rw [d, trial, le_div_iff₀ hh, div_le_iff₀ (pow_pos hg 3), mul_comm P]
  constructor <;> intro h₀ <;> linarith only [h₀]

private theorem sqrt_limit {e : ℝ → ℝ} (he : Tendsto e (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun g => Real.sqrt (k ^ 2 - e g)) (𝓝[>] 0) (𝓝 k) := by
  have ht := ((tendsto_const_nhds (x := k ^ 2)).sub he).sqrt
  rw [sub_zero, Real.sqrt_sq k_pos.le] at ht
  exact ht

/-- A common upper bound on d for all positive powers passing the test.
In particular the supremum need not be assumed finite. -/
theorem upper_bound (he : UniformExpansion) (hl : Localized) :
    ∃ z : ℝ → ℝ, Tendsto z (𝓝[>] 0) (𝓝 (-k)) ∧
      ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ P ∈ powers g, P ≤ trial g (z g) := by
  obtain ⟨e,he0,hest⟩ := estimates he hl
  let z := fun g => e g - Real.sqrt (k ^ 2 - e g)
  have hz : Tendsto z (𝓝[>] 0) (𝓝 (-k)) := by
    simpa only [zero_sub] using he0.sub (sqrt_limit he0)
  refine ⟨z,hz,?_⟩
  filter_upwards [small, hest, hz.eventually_const_lt (show -2 < -k by linarith [k_lt_one])]
    with g ⟨hg,_,_,hh⟩ hest' hz' P hp
  apply (d_le_iff hg hh).mp
  rcases le_total (d g P) (-2) with hd|hd
  · exact hd.trans hz'.le
  obtain ⟨s,L,hf⟩ := hp
  obtain ⟨h₁,h₂,_⟩ := hest' P s L hf hd
  unfold z
  linarith only [h₁,h₂]

/-- The third-order coefficient of the actual power supremum.
Both analytic inputs remain explicit. -/
theorem third_order (he : UniformExpansion) (hl : Localized) :
    Tendsto (fun g => (g ^ 3 * P_two g - center g) / h g)
      (𝓝[>] 0) (𝓝 (-Real.exp (-1 / 4))) := by
  obtain ⟨z,hz,hup⟩ := upper_bound he hl
  change Tendsto (fun g => d g (P_two g)) _ (𝓝 (-k))
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨b,hab,hb⟩ := exists_between ha
    filter_upwards [small, hup, trial_feasible he hb] with g ⟨hg,_,_,hh⟩ hu hw
    have hbd : BddAbove (powers g) := ⟨trial g (z g), fun _ hmem => hu _ hmem⟩
    exact hab.trans_le ((trial_le_iff hg hh).mp (le_csSup hbd hw))
  · intro a ha
    filter_upwards [small, hup, hz.eventually_lt_const ha,
      trial_feasible he (show -2 < -k by linarith [k_lt_one])]
      with g ⟨hg,_,_,hh⟩ hu hza hw
    exact ((d_le_iff hg hh).mpr (csSup_le ⟨_,hw⟩ hu)).trans_lt hza

/-- At near equality the mean converges to k and the half-difference
converges to zero. This is the stability step in the AM-GM argument. -/
private theorem stability {x y z e : ℝ → ℝ}
    (he : Tendsto e (𝓝[>] 0) (𝓝 0)) (hz : Tendsto z (𝓝[>] 0) (𝓝 (-k)))
    (hest : ∀ᶠ g : ℝ in 𝓝[>] 0,
      let m := (x g + y g) / 2
      Real.sqrt (k ^ 2 - e g) ≤ m ∧ m ≤ e g - z g ∧
      |(x g - y g) / 2| ≤ Real.sqrt (m ^ 2 - (k ^ 2 - e g))) :
    Tendsto x (𝓝[>] 0) (𝓝 k) ∧ Tendsto y (𝓝[>] 0) (𝓝 k) := by
  let m := fun g => (x g + y g) / 2
  let Δ := fun g => (x g - y g) / 2
  have hm : Tendsto m (𝓝[>] 0) (𝓝 k) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (sqrt_limit he)
      (by simpa using he.sub hz : Tendsto (fun g => e g - z g) (𝓝[>] 0) (𝓝 k))
      (hest.mono fun _ h => h.1) (hest.mono fun _ h => h.2.1)
  have ht : Tendsto (fun g => Real.sqrt ((m g)^2 - (k^2 - e g))) (𝓝[>] 0) (𝓝 0) := by
    have hb := ((hm.pow 2).sub ((tendsto_const_nhds (x := k^2)).sub he)).sqrt
    rw [sub_zero, sub_self, Real.sqrt_zero] at hb
    exact hb
  have hΔ : Tendsto Δ (𝓝[>] 0) (𝓝 0) := by
    have hneg := ht.neg
    rw [neg_zero] at hneg
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg ht
      (hest.mono fun _ h => (abs_le.mp h.2.2).1) (hest.mono fun _ h => (abs_le.mp h.2.2).2)
  have hx := hm.add hΔ
  have hy := hm.sub hΔ
  rw [add_zero] at hx
  rw [sub_zero] at hy
  constructor
  · exact hx.congr' (Eventually.of_forall fun g => by unfold m Δ; ring)
  · exact hy.congr' (Eventually.of_forall fun g => by unfold m Δ; ring)

/-- Every feasible choice with g³(P_two − P) = o(h) has the same two
limiting scaled parameters. No assumption that a maximum is attained. -/
theorem optimizer_limits (he : UniformExpansion) (hl : Localized)
    (P s L : ℝ → ℝ)
    (hf : ∀ᶠ g : ℝ in 𝓝[>] 0, Feasible g (P g) (s g) (L g))
    (hgap : Tendsto (fun g => g ^ 3 * (P_two g - P g) / h g) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun g => s g * Real.sqrt (g * Λ g)) (𝓝[>] 0) (𝓝 (Real.exp (1/4))) ∧
    Tendsto (fun g => L g / h g) (𝓝[>] 0) (𝓝 (Real.exp (-3/4))) := by
  obtain ⟨e,he0,hest⟩ := estimates he hl
  have hd : Tendsto (fun g => d g (P g)) (𝓝[>] 0) (𝓝 (-k)) := by
    have ht := (third_order he hl).sub hgap
    rw [sub_zero] at ht
    refine ht.congr' (Eventually.of_forall fun g => ?_)
    unfold d
    ring
  have hmin := hd.eventually_const_lt (show -2 < -k by linarith [k_lt_one])
  have hxy := stability (x := fun g => u g (s g)) (y := fun g => v g (L g)) he0 hd
    (by
      filter_upwards [hf, hmin, hest] with g hfg hmg heg
      exact heg _ _ _ hfg hmg.le)
  have ha := hxy.1.mul_const C
  have hb := hxy.2.div_const C
  have h₁ : k * C = Real.exp (1/4) := by rw [k, C, ← Real.exp_add]; norm_num
  have h₂ : k / C = Real.exp (-3/4) := by rw [k, C, ← Real.exp_sub]; norm_num
  rw [h₁] at ha
  rw [h₂] at hb
  constructor
  · exact ha.congr' (Eventually.of_forall fun _ => div_mul_cancel₀ _ C_pos.ne')
  · exact hb.congr' (Eventually.of_forall fun _ => mul_div_cancel_left₀ _ C_pos.ne')


/-- The gain in scaled power uses the proved logarithmic expansion.
Only the two analytic inputs specific to the second comparison remain. -/
theorem half_gain (he : UniformExpansion) (hl : Localized) :
    Tendsto (fun g => g^2 * (P_two g - Asymptotic.P_W g)) (𝓝[>] 0) (𝓝 (1/2)) := by
  have ht : Tendsto (fun g : ℝ => g^2 * (Refinement.Λ g)^2 * g⁻¹)
      (𝓝[>] 0) (𝓝 0) := by
    have ht' := (tendsto_log_mul_rpow_nhdsGT_zero (show (0:ℝ) < 1/2 by norm_num)).pow 2
    rw [zero_pow (by decide : 2 ≠ 0)] at ht'
    refine ht'.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with g hg
    change 0 < g at hg
    rw [Refinement.Λ, one_div g, Real.log_inv, neg_sq, mul_pow, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt hg.le]
    field_simp
  have hW := (Refinement.logarithmic_expansion.mul
    (Asymptotics.isBigO_refl (fun g : ℝ => g⁻¹) (𝓝[>] 0))).trans_tendsto ht
  have hgain := (((third_order he hl).mul limits.1).sub hW).add
    (tendsto_const_nhds (x := (1:ℝ)/2))
  rw [mul_zero, sub_zero, zero_add] at hgain
  refine hgain.congr' ?_
  filter_upwards [small] with g ⟨hg,hr,_,_⟩
  rw [center, C_eq, Refinement.C, Refinement.Λ, Λ, h]
  field_simp
  ring

end
end TIN.Cost
