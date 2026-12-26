import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Variational sufficiency for a finite input

The base measure may be Lebesgue measure in arbitrary dimension. All densities
are real-valued, and all logarithms are natural. A competitor may vanish.
The reference densities and the proposed optimizer are positive almost
everywhere. The Gaussian application takes the centered statistics
`z i j y = y j - x i j`, output reference `R`, conditional references `G i`,
and weights `a` and `a*k`. The mixture weights `α i` are positive.
For probabilities they sum to one. Only equality of the two mixture masses
is needed in the proof.

`excess` splits the cost under explicit integrability of the individual
divergences. `minimizes` compares finite costs without any additional
integrability of their cross terms. `gaussian_tilt_minimizes` applies the
comparison to the explicit family for any parameters meeting the moment
constraints.
-/

namespace TIN.Variational

open MeasureTheory Real
noncomputable section

variable {Ω ι κ : Type*} [MeasurableSpace Ω]

/-- The log contribution of a density. At zero mass it is zero. -/
def term (p q : ℝ) : ℝ := p * log (p / q)

/-- Real-valued relative entropy for integrable log contributions. -/
def kl (μ : Measure Ω) (p q : Ω → ℝ) : ℝ := ∫ y, term (p y) (q y) ∂μ

theorem term_lower {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    p - q ≤ term p q := by
  rcases hp.eq_or_lt with h | h
  · simp [← h, term, hq.le]
  unfold term
  have hl := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hq h)) hp
  rw [mul_sub, mul_div_cancel₀ _ h.ne', mul_one, log_div hq.ne' h.ne'] at hl
  rw [log_div h.ne' hq.ne']
  linarith

/-- The identity also holds when the competing density vanishes. -/
theorem term_split {p q r : ℝ} (hq : 0 < q) (hr : 0 < r) :
    term p q = term p r + p * log (r / q) := by
  by_cases hp : p = 0
  · simp [hp, term]
  unfold term
  rw [log_div hp hq.ne', log_div hp hr.ne', log_div hr.ne' hq.ne']
  ring

/-- Gibbs' inequality, including densities with zero sets. Equal total
mass suffices. -/
theorem kl_nonneg {μ : Measure Ω} {p q : Ω → ℝ}
    (hp : ∀ᵐ y ∂μ, 0 ≤ p y) (hq : ∀ᵐ y ∂μ, 0 < q y)
    (ip : Integrable p μ) (iq : Integrable q μ)
    (hm : (∫ y, p y ∂μ) = ∫ y, q y ∂μ)
    (it : Integrable (fun y => term (p y) (q y)) μ) : 0 ≤ kl μ p q := by
  have h := integral_mono_ae (ip.sub iq) it (by
    filter_upwards [hp, hq] with y hy hy'
    exact term_lower hy hy')
  rwa [integral_sub' ip iq, hm, sub_self] at h

variable [Fintype ι] [Fintype κ]

/-- The output density from a finite mixture of conditional densities. -/
def mix (α : ι → ℝ) (p : ι → Ω → ℝ) (y : Ω) := ∑ i, α i * p i y

/-- Mass one with prescribed first moments, expressed using centered
statistics. Integrability is imposed before asserting an integral value. -/
structure Feasible (μ : Measure Ω) (z : ι → κ → Ω → ℝ) (p : ι → Ω → ℝ) : Prop where
  nonneg : ∀ᵐ y ∂μ, ∀ i, 0 ≤ p i y
  int : ∀ i, Integrable (p i) μ
  mass : ∀ i, (∫ y, p i y ∂μ) = 1
  intMom : ∀ i j, Integrable (fun y => z i j y * p i y) μ
  mom : ∀ i j, (∫ y, z i j y * p i y ∂μ) = 0

/-- Finiteness of all likelihood integrals in the weighted objective. -/
structure FiniteCost (μ : Measure Ω) (α : ι → ℝ) (p : ι → Ω → ℝ)
    (R : Ω → ℝ) (G : ι → Ω → ℝ) : Prop where
  out : Integrable (fun y => term (mix α p y) (R y)) μ
  cond : ∀ i, Integrable (fun y => term (p i y) (G i y)) μ

/-- The two weights of the paper are `a` and `a*k`. -/
def cost (μ : Measure Ω) (α : ι → ℝ) (a k : ℝ) (p : ι → Ω → ℝ)
    (R : Ω → ℝ) (G : ι → Ω → ℝ) :=
  a * kl μ (mix α p) R + a * k * ∑ i, α i * kl μ (p i) (G i)

def density (α : ι → ℝ) (a k : ℝ) (p : ι → Ω → ℝ)
    (R : Ω → ℝ) (G : ι → Ω → ℝ) (y : Ω) :=
  a * term (mix α p y) (R y) + a * k * ∑ i, α i * term (p i y) (G i y)

variable {μ : Measure Ω} {α : ι → ℝ} {a k : ℝ} {z : ι → κ → Ω → ℝ}
    {p v G : ι → Ω → ℝ} {R : Ω → ℝ} {c : ι → ℝ} {θ : ι → κ → ℝ}

theorem FiniteCost.integral (h : FiniteCost μ α p R G) (a k : ℝ) :
    Integrable (density α a k p R G) μ ∧
    (∫ y, density α a k p R G y ∂μ) = cost μ α a k p R G := by
  have hi (i : ι) := (h.cond i).const_mul (α i)
  have hs := integrable_finsetSum Finset.univ (fun i _ => hi i)
  refine ⟨(h.out.const_mul a).add (hs.const_mul (a * k)), ?_⟩
  unfold density
  rw [integral_add (h.out.const_mul a) (hs.const_mul (a * k)), integral_const_mul,
    integral_const_mul, integral_finsetSum Finset.univ (fun i _ => hi i)]
  simp only [integral_const_mul, cost, kl]

/-- Density of the integrated affine term. -/
def affineTerm (α : ι → ℝ) (a : ℝ) (z : ι → κ → Ω → ℝ)
    (c : ι → ℝ) (θ : ι → κ → ℝ) (p : ι → Ω → ℝ) (y : Ω) :=
  a * ∑ i, α i * (c i * p i y + ∑ j, θ i j * (z i j y * p i y))

theorem Feasible.integral_affine (h : Feasible μ z p) (α c : ι → ℝ) (a : ℝ)
    (θ : ι → κ → ℝ) :
    Integrable (affineTerm α a z c θ p) μ ∧
    (∫ y, affineTerm α a z c θ p y ∂μ) = a * ∑ i, α i * c i := by
  have hi (i : ι) (j : κ) := (h.intMom i j).const_mul (θ i j)
  have hj (i : ι) := integrable_finsetSum Finset.univ (fun j _ => hi i j)
  have hr (i : ι) : Integrable (fun y =>
      α i * (c i * p i y + ∑ j, θ i j * (z i j y * p i y))) μ :=
    (((h.int i).const_mul (c i)).add (hj i)).const_mul (α i)
  refine ⟨(integrable_finsetSum Finset.univ (fun i _ => hr i)).const_mul a, ?_⟩
  unfold affineTerm
  rw [integral_const_mul, integral_finsetSum Finset.univ (fun i _ => hr i)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_add ((h.int i).const_mul (c i)) (hj i),
    integral_const_mul, integral_finsetSum Finset.univ (fun j _ => hi i j)]
  simp [integral_const_mul, h.mass, h.mom]

/-- At the proposed family `v`, the combined log likelihood is affine.
The constant `c i` is its value at the prescribed conditional mean. -/
def AffineScore (μ : Measure Ω) (α : ι → ℝ) (k : ℝ) (v : ι → Ω → ℝ)
    (R : Ω → ℝ) (G : ι → Ω → ℝ) (z : ι → κ → Ω → ℝ)
    (c : ι → ℝ) (θ : ι → κ → ℝ) : Prop :=
  ∀ᵐ y ∂μ, 0 < R y ∧ ∀ i, 0 < G i y ∧ 0 < v i y ∧
    log (mix α v y / R y) + k * log (v i y / G i y) = c i + ∑ j, θ i j * z i j y

variable [Nonempty ι]

omit [MeasurableSpace Ω] in
theorem mix_pos (hα : ∀ i, 0 < α i) {y : Ω} (hv : ∀ i, 0 < v i y) :
    0 < mix α v y :=
  Finset.sum_pos (fun i _ => mul_pos (hα i) (hv i)) Finset.univ_nonempty

/-- Pointwise splitting combines the two changes of reference *before*
integration, so no separate integrability of the two cross terms is needed. -/
theorem AffineScore.split (h : AffineScore μ α k v R G z c θ)
    (hα : ∀ i, 0 < α i) (a : ℝ) (p : ι → Ω → ℝ) :
    ∀ᵐ y ∂μ, density α a k p R G y =
      affineTerm α a z c θ p y + density α a k p (mix α v) v y := by
  filter_upwards [h] with y hy
  have hm := mix_pos (v := v) (y := y) hα (fun i => (hy.2 i).2.1)
  have hs : mix α p y * log (mix α v y / R y) +
        k * ∑ i, α i * term (p i y) (G i y) =
      (∑ i, α i * (c i * p i y + ∑ j, θ i j * (z i j y * p i y))) +
        k * ∑ i, α i * term (p i y) (v i y) := by
    rw [show mix α p y = ∑ i, α i * p i y from rfl, Finset.sum_mul,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨hG, hv, he⟩ := hy.2 i
    rw [term_split (p := p i y) hG hv, show log (mix α v y / R y) =
      c i + (∑ j, θ i j * z i j y) - k * log (v i y / G i y) by linarith only [he]]
    have hz : (∑ j, θ i j * (z i j y * p i y)) = (∑ j, θ i j * z i j y) * p i y := by
      rw [Finset.sum_mul]
      simp only [mul_assoc]
    rw [hz]
    ring
  unfold density affineTerm
  rw [term_split (p := mix α p y) hy.1 hm]
  linarith only [congrArg (fun b => a * b) hs]

/-- The exact excess formula. The final cost contains the two divergences
relative to the proposed optimizer. -/
theorem excess (hα : ∀ i, 0 < α i)
    (h : AffineScore μ α k v R G z c θ) (hp : Feasible μ z p)
    (hcost : FiniteCost μ α p R G) (hex : FiniteCost μ α p (mix α v) v) (a : ℝ) :
    cost μ α a k p R G =
      a * (∑ i, α i * c i) + cost μ α a k p (mix α v) v := by
  obtain ⟨ia, ea⟩ := hp.integral_affine α c a θ
  obtain ⟨ie, ee⟩ := hex.integral a k
  rw [← (hcost.integral a k).2, integral_congr_ae (h.split hα a p),
    integral_add ia ie, ea, ee]

/-- At the proposed family the excess vanishes. -/
theorem attained_value (hα : ∀ i, 0 < α i)
    (h : AffineScore μ α k v R G z c θ) (hv : Feasible μ z v)
    (hcost : FiniteCost μ α v R G) (a : ℝ) :
    cost μ α a k v R G = a * ∑ i, α i * c i := by
  have self (b : ℝ) : term b b = 0 := by
    by_cases hb : b = 0
    · simp [term, hb]
    simp [term, hb]
  have hi : FiniteCost μ α v (mix α v) v := by
    constructor
    · simp [self]
    intro i
    simp [self]
  rw [excess hα h hv hcost hi]
  simp [cost, kl, self]

omit [Fintype κ] [Nonempty ι] in
theorem Feasible.integral_mix (h : Feasible μ z p) (α : ι → ℝ) :
    Integrable (mix α p) μ ∧ (∫ y, mix α p y ∂μ) = ∑ i, α i := by
  have hi (i : ι) := (h.int i).const_mul (α i)
  refine ⟨integrable_finsetSum Finset.univ (fun i _ => hi i), ?_⟩
  unfold mix
  rw [integral_finsetSum Finset.univ (fun i _ => hi i)]
  simp [integral_const_mul, h.mass]

omit [MeasurableSpace Ω] in
theorem density_lower (hα : ∀ i, 0 < α i) (ha : 0 ≤ a) (hk : 0 ≤ k)
    {y : Ω} (hp : ∀ i, 0 ≤ p i y) (hv : ∀ i, 0 < v i y) :
    (a + a * k) * (mix α p y - mix α v y) ≤ density α a k p (mix α v) v y := by
  have hm : 0 ≤ mix α p y :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hα i).le (hp i)
  rw [add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left (term_lower hm (mix_pos hα hv)) ha)
    (mul_le_mul_of_nonneg_left ?_ (mul_nonneg ha hk))
  unfold mix
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (term_lower (hp i) (hv i)) (hα i).le

/-- The proposed family minimizes the weighted relative entropy over
all feasible competitors of finite cost. For this inequality we need no
extra finiteness assumption on divergences relative to the optimizer.
The integrated lower bound on the excess is the difference of two equal
mixture masses. -/
theorem minimizes (hα : ∀ i, 0 < α i) (ha : 0 ≤ a) (hk : 0 ≤ k)
    (h : AffineScore μ α k v R G z c θ)
    (hv : Feasible μ z v) (hvcost : FiniteCost μ α v R G)
    (hp : Feasible μ z p) (hpcost : FiniteCost μ α p R G) :
    cost μ α a k v R G ≤ cost μ α a k p R G := by
  obtain ⟨ia, ea⟩ := hp.integral_affine α c a θ
  obtain ⟨ip, ep⟩ := hp.integral_mix α
  obtain ⟨iv, ev⟩ := hv.integral_mix α
  obtain ⟨id, ed⟩ := hpcost.integral a k
  have hi : Integrable (fun y => (a + a*k) * (mix α p y - mix α v y)) μ :=
    (ip.sub iv).const_mul _
  have hbound := integral_mono_ae (ia.add hi) id (by
    filter_upwards [h, hp.nonneg, h.split hα a p] with y hy hpy he
    rw [he]
    exact add_le_add le_rfl (density_lower hα ha hk hpy (fun i => (hy.2 i).2.1)))
  rw [integral_add' ia hi, ea, integral_const_mul, integral_sub ip iv, ep, ev,
    sub_self, mul_zero, add_zero, ed] at hbound
  rwa [attained_value hα h hv hvcost a]

/-! ## Construction of the affine score

Write a Gaussian density as `exp (C - r * ∑ j, y j ^ 2)`, with
`r = 1/(2R)` and log normalizer `C`. We use the constructor with both
references and with the common intermediate variance.
-/

/-- The inverse-variance identity defining the intermediate Gaussian. -/
theorem precision_identity {R t : ℝ} (hR : 0 < R) (ht : 0 < t) (hk : 0 < k) :
    let v₀ := (1 + k) / (1 / R + k / t)
    (1 + k) * (1 / (2 * v₀)) = 1 / (2 * R) + k * (1 / (2 * t)) := by
  dsimp
  have hsum : 0 < 1 / R + k / t := add_pos (one_div_pos.mpr hR) (div_pos hk ht)
  have h1 := add_pos zero_lt_one hk
  field_simp

/-- Log Gaussian shape with arbitrary log normalizer. -/
def quad (C r : ℝ) (y : κ → ℝ) := C - r * ∑ j, y j ^ 2

/-- The quadratic terms cancel after switching both references to the
common variance. The remaining constant and linear terms are explicit. -/
theorem change_reference {r t b : ℝ} (hb : (1 + k) * b = r + k * t)
    (C D E : ℝ) (x y : κ → ℝ) :
    quad E b y - quad C r y +
        k * (quad E b y - quad D t (fun j => y j - x j)) =
      E - C + k * (E - D) - k * t * (∑ j, x j ^ 2) +
        ∑ j, (-2 * k * t * x j) * (y j - x j) := by
  have h : (∑ j, (y j - x j) ^ 2) =
      (∑ j, y j ^ 2) - (∑ j, x j ^ 2) - 2 * ∑ j, x j * (y j - x j) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h' : (∑ j, (-2 * k * t * x j) * (y j - x j)) =
      (-2 * k * t) * ∑ j, x j * (y j - x j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  unfold quad
  rw [h, h', show r = (1 + k) * b - k * t by linarith]
  ring

/-- The trial family of exponential tilts in the paper.
`V` is the common Gaussian density and `ℓ i` the affine exponent. -/
def tilt (α : ι → ℝ) (k : ℝ) (V : Ω → ℝ) (ℓ : ι → Ω → ℝ) (i : ι) (y : Ω) :=
  V y * exp (ℓ i y) * (∑ j, α j * exp (ℓ j y)) ^ (k / (1 + k) - 1)

omit [MeasurableSpace Ω] in
theorem tilt_formula (hα : ∀ i, 0 < α i) (hk : 0 < k)
    {V : Ω → ℝ} (ℓ : ι → Ω → ℝ) {y : Ω} (hV : 0 < V y) :
    let S := ∑ j, α j * exp (ℓ j y)
    let v := tilt α k V ℓ
    mix α v y = V y * S ^ (k / (1 + k)) ∧
      0 < mix α v y ∧ ∀ i, 0 < v i y ∧
        log (mix α v y / V y) + k * log (v i y / V y) = k * ℓ i y := by
  intro S v
  have hS : 0 < S :=
    Finset.sum_pos (fun i _ => mul_pos (hα i) (exp_pos _)) Finset.univ_nonempty
  let w := k / (1 + k)
  have hm : mix α v y = V y * S ^ w := by
    calc
      _ = V y * S * S ^ (w - 1) := by
        change (∑ i, α i * (V y * exp (ℓ i y) * S ^ (w - 1))) =
          V y * (∑ i, α i * exp (ℓ i y)) * S ^ (w - 1)
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by
        have he := Real.rpow_add hS 1 (w - 1)
        rw [show 1 + (w - 1) = w by ring, Real.rpow_one] at he
        rw [mul_assoc, ← he]
  refine ⟨hm, hm.symm ▸ mul_pos hV (rpow_pos_of_pos hS w), ?_⟩
  intro i
  have he := exp_pos (ℓ i y)
  have hW := rpow_pos_of_pos hS (w - 1)
  refine ⟨mul_pos (mul_pos hV he) hW, ?_⟩
  rw [hm]
  change log (V y * S ^ w / V y) + k * log (V y * exp (ℓ i y) * S ^ (w - 1) / V y) = _
  rw [mul_div_cancel_left₀ _ hV.ne', mul_assoc, mul_div_cancel_left₀ _ hV.ne',
    log_mul he.ne' hW.ne', log_exp, log_rpow hS, log_rpow hS]
  have hw : w + k * (w - 1) = 0 := by
    unfold w
    have h1 := add_pos zero_lt_one hk
    field_simp
    ring
  linarith only [congrArg (fun a => a * log S) hw]

/-- The Gaussian tilt has an affine combined log likelihood. Here
`r, t, b` are the coefficients of the three squared norms, i.e. half
the corresponding inverse variances. `C, D, E` are log normalizers. -/
theorem tilt_affine (μ : Measure Ω) (hα : ∀ i, 0 < α i) (hk : 0 < k)
    {r t b : ℝ} (hb : (1 + k) * b = r + k * t) (C D E : ℝ)
    (Y : Ω → κ → ℝ) (x : ι → κ → ℝ) (β : ι → ℝ) (θ : ι → κ → ℝ) :
    let z := fun i j y => Y y j - x i j
    let R := fun y => exp (quad C r (Y y))
    let G := fun i y => exp (quad D t (fun j => z i j y))
    let V := fun y => exp (quad E b (Y y))
    let ℓ := fun i y => β i + ∑ j, θ i j * z i j y
    let c := fun i => k * β i + (E - C + k * (E - D) - k * t * ∑ j, x i j ^ 2)
    let d := fun i j => k * θ i j - 2 * k * t * x i j
    AffineScore μ α k (tilt α k V ℓ) R G z c d := by
  intro z R G V ℓ c d
  filter_upwards with y
  have hV : 0 < V y := exp_pos _
  obtain ⟨_, hm, hi⟩ := tilt_formula hα hk ℓ hV
  have hR : 0 < R y := exp_pos _
  refine ⟨hR, fun i => ?_⟩
  obtain ⟨hv, he⟩ := hi i
  have hG : 0 < G i y := exp_pos _
  refine ⟨hG, hv, ?_⟩
  rw [log_div hm.ne' hV.ne', log_div hv.ne' hV.ne'] at he
  rw [log_div hm.ne' hR.ne', log_div hv.ne' hG.ne']
  have hd : (∑ j, d i j * z i j y) =
      k * (∑ j, θ i j * z i j y) +
        ∑ j, (-2 * k * t * x i j) * (Y y j - x i j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by dsimp [d, z]; ring
  rw [hd]
  rw [show log (R y) = quad C r (Y y) from log_exp _,
    show log (G i y) = quad D t (fun j => Y y j - x i j) from log_exp _]
  rw [show log (V y) = quad E b (Y y) from log_exp _] at he
  dsimp only [ℓ] at he
  dsimp only [c]
  linarith only [he, change_reference hb C D E (x i) (Y y)]

/-- Applying the variational comparison to the Gaussian family.
The existence of coefficients enforcing the mass and moment constraints
and the tail estimates for finite cost are separate analytical steps. -/
theorem gaussian_tilt_minimizes (μ : Measure Ω) (hα : ∀ i, 0 < α i)
    (ha : 0 ≤ a) (hk : 0 < k) {R t : ℝ} (hR : 0 < R) (ht : 0 < t)
    (C D E : ℝ) (Y : Ω → κ → ℝ) (x : ι → κ → ℝ)
    (β : ι → ℝ) (θ : ι → κ → ℝ) :
    let v₀ := (1 + k) / (1 / R + k / t)
    let z := fun i j y => Y y j - x i j
    let F := fun y => exp (quad C (1 / (2 * R)) (Y y))
    let G := fun i y => exp (quad D (1 / (2 * t)) (fun j => z i j y))
    let V := fun y => exp (quad E (1 / (2 * v₀)) (Y y))
    let ℓ := fun i y => β i + ∑ j, θ i j * z i j y
    let v := tilt α k V ℓ
    Feasible μ z v → FiniteCost μ α v F G →
      ∀ p, Feasible μ z p → FiniteCost μ α p F G →
        cost μ α a k v F G ≤ cost μ α a k p F G := by
  intro v₀ z F G V ℓ v hv hf p hp hfp
  exact minimizes hα ha hk.le
    (tilt_affine μ hα hk (precision_identity hR ht hk) C D E Y x β θ) hv hf hp hfp

end
end TIN.Variational
