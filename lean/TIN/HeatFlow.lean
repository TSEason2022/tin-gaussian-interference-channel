import TIN.Heat
import TIN.FiniteCost
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Relative heat flow for densities in finite dimension

The spatial integration by parts is on the full Euclidean space. Local
domination and integrability are kept separate from the heat equation.
The entropy is the density functional used in the variational argument.
-/

namespace TIN.HeatFlow

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace

noncomputable section

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Density, first and unmixed second spatial derivatives in a fixed basis. -/
structure Jet (ι E : Type*) where
  p : ℝ → E → ℝ
  dx : ℝ → ι → E → ℝ
  dxx : ℝ → ι → E → ℝ

/-- Classical heat equation on positive times. No KL identity is assumed. -/
structure HeatEquation (B : OrthonormalBasis ι ℝ E) (P : Jet ι E) : Prop where
  positive : ∀ s, 0 < s → ∀ x, 0 < P.p s x
  first : ∀ s, 0 < s → ∀ i x, HasLineDerivAt ℝ (P.p s) (P.dx s i x) x (B i)
  second : ∀ s, 0 < s → ∀ i x, HasLineDerivAt ℝ (P.dx s i) (P.dxx s i x) x (B i)
  time : ∀ s, 0 < s → ∀ x, HasDerivAt (fun t => P.p t x) ((∑ i, P.dxx s i x) / 2) s

variable {P Q : Jet ι E} {B : OrthonormalBasis ι ℝ E} {s v : ℝ}

/-- Coordinate of the logarithmic gradient of p/q. -/
def score (P Q : Jet ι E) (s : ℝ) (i : ι) (x : E) :=
  P.dx s i x / P.p s x - Q.dx s i x / Q.p s x

def flux (P Q : Jet ι E) (s : ℝ) (i : ι) (x : E) :=
  (1 + Real.log (P.p s x / Q.p s x)) * P.dx s i x - P.p s x / Q.p s x * Q.dx s i x

def change (P Q : Jet ι E) (s : ℝ) (i : ι) (x : E) :=
  P.p s x / Q.p s x * Q.dxx s i x - (1 + Real.log (P.p s x / Q.p s x)) * P.dxx s i x

def fluxDeriv (P Q : Jet ι E) (s : ℝ) (i : ι) (x : E) :=
  P.p s x * score P Q s i x ^ 2 - change P Q s i x

def rate (P Q : Jet ι E) (s : ℝ) (x : E) := ∑ i, change P Q s i x

def integrand (P Q : Jet ι E) (s : ℝ) (x : E) :=
  -2 * Variational.term (P.p s x) (Q.p s x)

private theorem time_algebra {p q p' q' : ℝ} (hp : 0 < p) (hq : 0 < q) :
    -2 * (p' / 2 * Real.log (p / q) +
      p * (((p' / 2 * q - p * (q' / 2)) / q ^ 2) / (p / q))) =
      p / q * q' - (1 + Real.log (p / q)) * p' := by
  field_simp
  ring

theorem time_deriv (hp : HeatEquation B P) (hq : HeatEquation B Q)
    (hs : 0 < s) (x : E) :
    HasDerivAt (fun t => integrand P Q t x) (rate P Q s x) s := by
  have h₁ := hp.positive s hs x
  have h₂ := hq.positive s hs x
  have hd := hp.time s hs x
  have he := hq.time s hs x
  have h := (hd.mul ((hd.div he h₂.ne').log (div_pos h₁ h₂).ne')).const_mul (-2)
  simp only [Pi.div_apply, time_algebra h₁ h₂] at h
  unfold rate change
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  exact h

private theorem flux_algebra {p q p' q' p'' q'' : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (p' * q - p * q') / q ^ 2 / (p / q) * p' + (1 + Real.log (p / q)) * p'' -
      ((p' * q - p * q') / q ^ 2 * q' + p / q * q'') =
      p * (p' / p - q' / q) ^ 2 -
        (p / q * q'' - (1 + Real.log (p / q)) * p'') := by
  field_simp
  ring

theorem flux_deriv (hp : HeatEquation B P) (hq : HeatEquation B Q)
    (hs : 0 < s) (i : ι) (x : E) :
    HasLineDerivAt ℝ (flux P Q s i) (fluxDeriv P Q s i x) x (B i) := by
  have hp₁ := hp.first s hs i x
  have hp₂ := hp.second s hs i x
  have hq₁ := hq.first s hs i x
  have hq₂ := hq.second s hs i x
  unfold HasLineDerivAt at *
  have h₁ := hp.positive s hs x
  have h₂ := hq.positive s hs x
  have hd := hp₁.div hq₁ (by simpa using h₂.ne')
  have hl := hd.log (by simpa using (div_pos h₁ h₂).ne')
  have he := ((hl.const_add 1).mul hp₂).sub (hd.mul hq₂)
  simp only [Pi.div_apply, zero_smul, add_zero, flux_algebra h₁ h₂] at he
  exact he

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem integral_partial {f g : E → ℝ} {w : E}
    (hf : Integrable f) (hg : Integrable g)
    (hd : ∀ x, HasLineDerivAt ℝ f (g x) x w) : (∫ x, g x) = 0 := by
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := volume) (B := ContinuousLinearMap.mul ℝ ℝ)
    (f := fun _ : E => (1 : ℝ)) (f' := fun _ => 0) (g := f) (g' := g) (v := w)
    (by simp)
    (by simpa using hg) (by simpa using hf)
    (fun _ _ => hasDerivAt_const (0 : ℝ) (1 : ℝ)) (fun x _ => hd x)
  simpa using h

def fisher (P Q : Jet ι E) (s : ℝ) :=
  ∫ x, P.p s x * ∑ i, score P Q s i x ^ 2

/-- Integrated divergence vanishes. The only boundary conditions are
integrability of the flux and its directional derivative. -/
theorem rate_eq_fisher (hp : HeatEquation B P) (hq : HeatEquation B Q)
    (hs : 0 < s) (hr : Integrable (rate P Q s))
    (hj : ∀ i, Integrable (flux P Q s i)) (hd : ∀ i, Integrable (fluxDeriv P Q s i)) :
    (∫ x, rate P Q s x) = fisher P Q s := by
  have hz (i : ι) := integral_partial (hj i) (hd i) (flux_deriv hp hq hs i)
  have he (x : E) : P.p s x * ∑ i, score P Q s i x ^ 2 =
      rate P Q s x + ∑ i, fluxDeriv P Q s i x := by
    unfold fluxDeriv rate
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
    ring
  unfold fisher
  simp_rw [he]
  rw [integral_add hr (integrable_finsetSum _ (fun i _ => hd i)),
    integral_finsetSum _ (fun i _ => hd i)]
  simp [hz]



/-- Local domination of the time derivative and integrable boundary
terms. These estimates precede differentiation of the entropy. -/
structure Regular (P Q : Jet ι E) : Prop where
  entropy : ∀ s, 0 ≤ s → Integrable (fun x => Variational.term (P.p s x) (Q.p s x))
  measurable : ∀ s, 0 < s → AEStronglyMeasurable (rate P Q s) volume
  domination : ∀ s, 0 < s → ∃ U ∈ 𝓝 s, ∃ g : E → ℝ, Integrable g ∧
    ∀ᵐ x ∂volume, ∀ t ∈ U, ‖rate P Q t x‖ ≤ g x
  current : ∀ s, 0 < s → ∀ i, Integrable (flux P Q s i)
  spatial : ∀ s, 0 < s → ∀ i, Integrable (fluxDeriv P Q s i)

def energy (P Q : Jet ι E) (s : ℝ) := ∫ x, integrand P Q s x

omit [Fintype ι] in
theorem energy_eq (P Q : Jet ι E) (s : ℝ) :
    energy P Q s = -(2 * Variational.kl volume (P.p s) (Q.p s)) := by
  unfold energy integrand Variational.kl
  rw [integral_const_mul, neg_mul]

/-- Relative de Bruijn identity on the positive half-line. -/
theorem deBruijn (hp : HeatEquation B P) (hq : HeatEquation B Q)
    (h : Regular P Q) (hs : 0 < s) :
    HasDerivAt (energy P Q) (fisher P Q s) s := by
  obtain ⟨U, hU, g, hg, hbound⟩ := h.domination s hs
  have hmeas : ∀ᶠ t in 𝓝 s, AEStronglyMeasurable (integrand P Q t) volume := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    exact ((h.entropy t (le_of_lt ht)).const_mul (-2 : ℝ)).aestronglyMeasurable
  have hint : Integrable (integrand P Q s) := (h.entropy s hs.le).const_mul (-2 : ℝ)
  have hb : ∀ᵐ x ∂volume, ∀ t ∈ U ∩ Ioi 0, ‖rate P Q t x‖ ≤ g x :=
    hbound.mono fun _ hx t ht => hx t ht.1
  obtain ⟨hi, hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := integrand P Q) (F' := rate P Q) (inter_mem hU (Ioi_mem_nhds hs))
    hmeas hint (h.measurable s hs) hb hg
    (ae_of_all _ fun x _ ht => time_deriv hp hq ht.2 x)
  rw [rate_eq_fisher hp hq hs hi (h.current s hs) (h.spatial s hs)] at hd
  exact hd

/-- At time zero the criterion only uses pointwise convergence and one
integrable envelope. At infinity the coupling estimate is of order 1/s. -/
structure Ends (P Q : Jet ι E) : Prop where
  initial : ∀ᵐ x ∂volume, ContinuousWithinAt (fun s => integrand P Q s x) (Ici 0) 0
  near : ∃ g : E → ℝ, Integrable g ∧
    ∀ᶠ s in 𝓝[Ici (0 : ℝ)] 0, ∀ᵐ x ∂volume, ‖integrand P Q s x‖ ≤ g x
  tail : ∃ C : ℝ, ∀ᶠ s in atTop, |Variational.kl volume (P.p s) (Q.p s)| ≤ C / s

theorem zero_continuous (h : Regular P Q) (he : Ends P Q) :
    ContinuousWithinAt (energy P Q) (Ici 0) 0 := by
  obtain ⟨g, hg, hb⟩ := he.near
  refine continuousWithinAt_of_dominated (F := integrand P Q) ?_ hb hg he.initial
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact ((h.entropy s hs).const_mul (-2 : ℝ)).aestronglyMeasurable

omit [Fintype ι] in
theorem limit_zero (he : Ends P Q) : Tendsto (energy P Q) atTop (𝓝 0) := by
  obtain ⟨C, hc⟩ := he.tail
  have h : Tendsto (fun s => Variational.kl volume (P.p s) (Q.p s)) atTop (𝓝 0) := by
    have ht : Tendsto (fun s : ℝ => C / s) atTop (𝓝 0) := tendsto_id.const_div_atTop C
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using ht.neg :
      Tendsto (fun s : ℝ => -(C / s)) atTop (𝓝 0)) ht
    · exact hc.mono fun _ hs => (abs_le.mp hs).1
    · exact hc.mono fun _ hs => (abs_le.mp hs).2
  simp_rw [show energy P Q = (fun s => -(2 * Variational.kl volume (P.p s) (Q.p s))) by
    funext x; exact energy_eq P Q x]
  simpa using (h.const_mul 2).neg

def squareMean (P : Jet ι E) (A : ℝ → ι → E → ℝ) (s : ℝ) :=
  ∫ x, P.p s x * ∑ i, A s i x ^ 2

/-- Pass from the smoothed relative score to the predicted initial
score. The conditional prediction formula is supplied coordinatewise. -/
theorem flow_of_limits (hp : HeatEquation B P) (hq : HeatEquation B Q)
    (h : Regular P Q) (hc : ContinuousWithinAt (energy P Q) (Ici 0) 0)
    (hl : Tendsto (energy P Q) atTop (𝓝 0)) (v : ℝ) (A : ℝ → ι → E → ℝ)
    (hpred : ∀ s, 0 < s → ∀ᵐ x ∂volume,
      ∀ i, score P Q s i x = v / (v + s) * A s i x) :
    Heat.Flow v (Variational.kl volume (P.p 0) (Q.p 0)) (squareMean P A) := by
  have hn (s : ℝ) (hs : 0 < s) : 0 ≤ squareMean P A s :=
    integral_nonneg fun x => mul_nonneg (hp.positive s hs x).le
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine ⟨hn, energy P Q, energy_eq P Q 0, hc, ?_, hl⟩
  intro s hs
  have hr : fisher P Q s = Heat.kernel v s * squareMean P A s := by
    unfold fisher squareMean Heat.kernel
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hpred s hs] with x hx
    simp only [hx, mul_pow, ← Finset.mul_sum]
    ring
  rw [← hr]
  exact deBruijn hp hq h hs



/-! ## The actual Gaussian heat kernels -/

section Gaussian

omit [Fintype ι] [MeasurableSpace E] [BorelSpace E] in
/-- Normalized Lebesgue density. -/
def gaussian (v : ℝ) (x : E) :=
  Real.exp (-((Module.finrank ℝ E : ℝ) / 2) * Real.log (2 * Real.pi * v) - ‖x‖ ^ 2 / (2 * v))

omit [Fintype ι] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem gaussian_pos (v : ℝ) (x : E) : 0 < gaussian v x := Real.exp_pos _

omit [Fintype ι] in
theorem white_density (hv : 0 < v) :
    KernelDPI.white E v = (volume : Measure E).withDensity
      (fun x => ENNReal.ofReal (gaussian v x)) := by
  rw [EntropyKL.white_withDensity hv]
  congr 1
  funext x
  unfold gaussian EntropyKL.quadratic
  have h : 0 < 2 * Real.pi * v := by positivity
  rw [Real.rpow_def_of_pos h, ← Real.exp_sub]
  congr 2
  ring

/-- Heat kernel at a given center, started with variance v. -/
def normal (B : OrthonormalBasis ι ℝ E) (v : ℝ) (c : E) : Jet ι E where
  p s x := gaussian (v + s) (x - c)
  dx s i x := (-⟪x - c, B i⟫ / (v + s)) * gaussian (v + s) (x - c)
  dxx s i x := (⟪x - c, B i⟫ ^ 2 / (v + s) ^ 2 - 1 / (v + s)) * gaussian (v + s) (x - c)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem normal_first (B : OrthonormalBasis ι ℝ E) (v s : ℝ) (c : E) (i : ι) (x : E) :
    HasLineDerivAt ℝ ((normal B v c).p s) ((normal B v c).dx s i x) x (B i) := by
  have hl := (((hasDerivAt_id' (0 : ℝ)).smul_const (B i)).const_add x).sub_const c
  have h := ((hl.norm_sq.div_const (2 * (v + s))).const_sub
    (-((Module.finrank ℝ E : ℝ) / 2) * Real.log (2 * Real.pi * (v + s)))).exp
  simp only [zero_smul, one_smul, add_zero] at h
  unfold HasLineDerivAt
  dsimp only [normal, gaussian]
  convert h using 1
  rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  ring

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem normal_second (B : OrthonormalBasis ι ℝ E) (v s : ℝ) (c : E) (i : ι) (x : E) :
    HasLineDerivAt ℝ ((normal B v c).dx s i) ((normal B v c).dxx s i x) x (B i) := by
  have hl := (((hasDerivAt_id' (0 : ℝ)).smul_const (B i)).const_add x).sub_const c
  have h₁ := ((hl.inner ℝ (hasDerivAt_const (0 : ℝ) (B i))).neg.div_const (v + s))
  have h₂ := normal_first B v s c i x
  unfold HasLineDerivAt at *
  have h := h₁.mul h₂
  simp only [zero_smul, one_smul, add_zero, inner_zero_right, zero_add,
    real_inner_self_eq_norm_sq, B.orthonormal.norm_eq_one, one_pow, Pi.neg_apply] at h
  dsimp only [normal] at h ⊢
  convert h using 1
  rw [← div_pow]
  ring

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem normal_laplacian (B : OrthonormalBasis ι ℝ E) (v s : ℝ) (c x : E) :
    (∑ i, (normal B v c).dxx s i x) =
    (‖x - c‖ ^ 2 / (v + s) ^ 2 - (Module.finrank ℝ E : ℝ) / (v + s)) *
      gaussian (v + s) (x - c) := by
  have hsum : ∑ i, ⟪x - c, B i⟫ ^ 2 = ‖x - c‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← B.sum_inner_mul_inner]
    exact Finset.sum_congr rfl fun i _ => by rw [sq, real_inner_comm (B i) (x - c)]
  dsimp only [normal]
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_div, hsum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Module.finrank_eq_card_basis B.toBasis]
  ring

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem normal_equation (B : OrthonormalBasis ι ℝ E) (hv : 0 ≤ v) (c : E) :
    HeatEquation B (normal B v c) := by
  refine ⟨fun s _ x => gaussian_pos _ _, fun s _ => normal_first B v s c,
    fun s _ => normal_second B v s c, ?_⟩
  intro s hs x
  have ht : 0 < v + s := by positivity
  have ht' : 0 < 2 * Real.pi * (v + s) := by positivity
  have h₁ := (hasDerivAt_id' s).const_add v
  have h₂ := ((h₁.const_mul (2 * Real.pi)).log ht'.ne').const_mul
    (-((Module.finrank ℝ E : ℝ) / 2))
  have h₃ := (hasDerivAt_const s (‖x - c‖ ^ 2)).div (h₁.const_mul 2)
    (show 2 * (v + s) ≠ 0 by positivity)
  have h := (h₂.sub h₃).exp
  simp only [Pi.div_apply, Pi.sub_apply] at h
  rw [normal_laplacian]
  dsimp only [normal, gaussian]
  convert h using 1
  field_simp
  ring
end Gaussian



section Start

omit [Fintype ι] in
/-- Relative densities against the Gaussian used in the stationary
problem give the same entropy as their Lebesgue densities. -/
theorem initial_kl {w : ℝ} (hw : 0 < w) (p q : E → ℝ) :
    Variational.kl volume (fun x => gaussian w x * p x) (fun x => gaussian w x * q x) =
      Variational.kl (KernelDPI.white E w) p q := by
  unfold Variational.kl
  have hg : Measurable (fun x : E => gaussian w x) := by unfold gaussian; fun_prop
  rw [white_density hw, integral_withDensity_eq_integral_toReal_smul
    hg.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (gaussian_pos _ _).le, smul_eq_mul]
  unfold Variational.term
  rw [mul_div_mul_left _ _ (gaussian_pos _ _).ne', mul_assoc]

variable {J : Type*} [Fintype J]

/-- Averaging heat identities over the finitely many conditioned
input values recovers the identity for the conditional noise cost. -/
theorem average_flow {D : J → ℝ} {A : J → ℝ → ℝ}
    (α : J → ℝ) (hα : ∀ j, 0 ≤ α j) (h : ∀ j, Heat.Flow v (D j) (A j)) :
    Heat.Flow v (∑ j, α j * D j) (fun s => ∑ j, α j * A j s) := by
  classical
  choose f he hc hd hl using fun j => (h j).2
  refine ⟨fun s hs => Finset.sum_nonneg fun j _ => mul_nonneg (hα j) ((h j).1 s hs),
    fun t => ∑ j, α j * f j t, ?_, ?_, ?_, ?_⟩
  · simp_rw [he]
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  · exact tendsto_finsetSum _ fun j _ => (hc j).tendsto.const_mul _
  · intro s hs
    have hx := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => (hd j s hs).const_mul (α j))
    rw [Finset.mul_sum]
    convert hx using 1
    exact Finset.sum_congr rfl fun j _ => by ring
  · have hlim := tendsto_finsetSum (f := fun j s => α j * f j s)
      Finset.univ (fun j _ => (hl j).const_mul (α j))
    simpa using hlim
end Start


/-! ## Gaussian convolution applied to a positive integrable density -/

section Convolution

open scoped BigOperators

variable {f : E → ℝ}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem gaussian_le (hs : 0 < s) (x : E) :
    gaussian s x ≤ gaussian s (0 : E) := by
  unfold gaussian
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_zero, Real.exp_le_exp]
  exact sub_le_self _ (by positivity)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem gaussian_quad_le (hs : 0 < s) (x : E) :
    ‖x‖ ^ 2 * gaussian s x ≤ 2 * s * gaussian s (0 : E) := by
  have hr : ‖x‖ ^ 2 / (2 * s) ≤ Real.exp (‖x‖ ^ 2 / (2 * s)) :=
    le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _)
  have h := (div_le_iff₀ (by positivity : 0 < 2 * s)).mp hr
  have hx : gaussian s x = gaussian s (0 : E) / Real.exp (‖x‖ ^ 2 / (2 * s)) := by
    unfold gaussian
    simp [Real.exp_sub]
  rw [hx, ← mul_div_assoc, div_le_iff₀ (Real.exp_pos _)]
  linarith only [mul_le_mul_of_nonneg_right h (gaussian_pos s (0 : E)).le]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem normal_bounds (B : OrthonormalBasis ι ℝ E) (hs : 0 < s) (i : ι) (y x : E) :
    ‖(normal B 0 y).dx s i x‖ ≤ (1 + 2 * s) * gaussian s (0 : E) / s ∧
    ‖(normal B 0 y).dxx s i x‖ ≤ 3 * gaussian s (0 : E) / s := by
  have hc : |⟪x - y, B i⟫| ≤ ‖x - y‖ := by
    simpa [B.orthonormal.norm_eq_one i] using abs_real_inner_le_norm (x - y) (B i)
  have hsq : ⟪x - y, B i⟫ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) hc 2
  have hg := gaussian_pos s (x - y)
  have hq := gaussian_quad_le hs (x - y)
  have hb := gaussian_le hs (x - y)
  have he := (mul_le_mul_of_nonneg_right hsq hg.le).trans hq
  dsimp only [normal]
  rw [zero_add, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_div, abs_neg,
    abs_of_pos hs, abs_of_pos hg, abs_mul, abs_of_pos hg]
  constructor
  · rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hs.le
    have hh : |⟪x - y, B i⟫| ≤ 1 + ‖x - y‖ ^ 2 := by
      linarith only [hc, sq_nonneg (‖x - y‖ - 1), norm_nonneg (x - y)]
    linarith only [mul_le_mul_of_nonneg_right hh hg.le, hq, hb]
  · apply (mul_le_mul_of_nonneg_right (abs_sub _ _) hg.le).trans
    rw [abs_of_nonneg (by positivity : 0 ≤ ⟪x - y, B i⟫ ^ 2 / s ^ 2),
      abs_of_nonneg (by positivity : 0 ≤ 1 / s)]
    field_simp
    linarith only [he, mul_le_mul_of_nonneg_right hb hs.le]

/-- Densities remain relative to Lebesgue measure. At s=0 we use the
initial density, not an evaluation of a degenerate Gaussian kernel. -/
def smooth (B : OrthonormalBasis ι ℝ E) (f : E → ℝ) : Jet ι E where
  p s x := if s = 0 then f x else ∫ y, f y * (normal B 0 y).p s x
  dx s i x := ∫ y, f y * (normal B 0 y).dx s i x
  dxx s i x := ∫ y, f y * (normal B 0 y).dxx s i x

private theorem weighted_integrable (hf : Integrable f) {g : E → ℝ}
    (hg : Measurable g) {C : ℝ} (hb : ∀ y, ‖g y‖ ≤ C) :
    Integrable (fun y => f y * g y) :=
  (hf.norm.mul_const C).mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (ae_of_all _ fun y => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb y) (norm_nonneg _))

/-- Local differentiation under a finite density, with a bound uniform
in the center of the Gaussian. -/
private theorem under_integral (hf : Integrable f) {g d : ℝ → E → ℝ}
    {C : ℝ} (h0 : ∀ y, ‖g s y‖ ≤ C)
    (hg : ∀ᶠ r in 𝓝 s, Measurable (g r)) (hd : Measurable (d s))
    {L : ℝ → ℝ} (hl : ContinuousAt L s) (U : Set ℝ) (hu : U ∈ 𝓝 s)
    (hbound : ∀ r ∈ U, ∀ y, ‖d r y‖ ≤ L r)
    (hder : ∀ r ∈ U, ∀ y, HasDerivAt (fun u => g u y) (d r y) r) :
    HasDerivAt (fun r => ∫ y, f y * g r y) (∫ y, f y * d s y) s := by
  have hv : {r | L r < L s + 1} ∈ 𝓝 s :=
    hl.eventually_lt continuousAt_const (lt_add_one _)
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t y => f y * g t y) (F' := fun t y => f y * d t y)
    (inter_mem hu hv)
    (hg.mono fun t ht => hf.aestronglyMeasurable.mul ht.aestronglyMeasurable)
    (weighted_integrable hf (hg.self_of_nhds) h0)
    (hf.aestronglyMeasurable.mul hd.aestronglyMeasurable)
    _ (hf.norm.mul_const (L s + 1)) _).2
  · exact ae_of_all _ fun y t ht => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((hbound t ht.1 y).trans (le_of_lt ht.2)) (norm_nonneg _)
  · exact ae_of_all _ fun y t ht => (hder t ht.1 y).const_mul _


omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem line_shift {g : E → ℝ} {x e : E} {r d : ℝ}
    (hh : HasLineDerivAt ℝ g d (x + r • e) e) :
    HasDerivAt (fun t => g (x + t • e)) d r := by
  unfold HasLineDerivAt at hh
  have hh' : HasDerivAt (fun t => g (x + r • e + t • e)) d (r - r) := by
    rw [sub_self]; exact hh
  have h := hh'.comp r (h := fun t => t - r) ((hasDerivAt_id' r).sub_const r)
  simp only [Function.comp_def, sub_smul, add_assoc, add_sub_cancel, mul_one] at h
  exact h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem deriv_bounds (B : OrthonormalBasis ι ℝ E) (hs : 0 < s) (y x : E) :
    ‖(∑ i, (normal B 0 y).dxx s i x) / 2‖ ≤
      ((Fintype.card ι : ℝ) * (3 * gaussian s (0 : E) / s)) / 2 := by
  rw [norm_div, Real.norm_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (norm_sum_le _ _).trans
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => (normal_bounds B hs i y x).2

private theorem density_integrable (hf : Integrable f) (B : OrthonormalBasis ι ℝ E)
    (hs : 0 < s) (x : E) :
    Integrable (fun y => f y * (normal B 0 y).p s x) := by
  apply weighted_integrable (g := fun y => (normal B 0 y).p s x)
    hf (by dsimp [normal, gaussian]; fun_prop) (C := gaussian s (0 : E))
  intro y
  simpa [normal, Real.norm_of_nonneg (gaussian_pos s (x - y)).le] using gaussian_le hs (x - y)

theorem smooth_positive (hf : Integrable f) (hp : ∀ y, 0 < f y)
    (B : OrthonormalBasis ι ℝ E) (hs : 0 < s) (x : E) :
    0 < (smooth B f).p s x := by
  dsimp only [smooth]
  rw [ite_eq_right hs.ne']
  have hpos (y : E) : 0 < f y * (normal B 0 y).p s x :=
    mul_pos (hp y) (gaussian_pos _ _)
  rw [integral_pos_iff_support_of_nonneg (fun y => (hpos y).le)
    (density_integrable hf B hs x)]
  have he : Function.support (fun y => f y * (normal B 0 y).p s x) = univ :=
    Set.eq_univ_of_forall fun y => (hpos y).ne'
  rw [he]
  exact isOpen_univ.measure_pos volume univ_nonempty

theorem smooth_first (hf : Integrable f) (B : OrthonormalBasis ι ℝ E)
    (hs : 0 < s) (i : ι) (x : E) :
    HasLineDerivAt ℝ ((smooth B f).p s) ((smooth B f).dx s i x) x (B i) := by
  let g := fun r : ℝ => fun y => (normal B 0 y).p s (x + r • B i)
  let d := fun r : ℝ => fun y => (normal B 0 y).dx s i (x + r • B i)
  have h0 (y : E) : ‖g 0 y‖ ≤ gaussian s (0 : E) := by
    simpa [g, normal, Real.norm_of_nonneg (gaussian_pos s (x - y)).le] using gaussian_le hs (x - y)
  have h := under_integral (s := 0) (g := g) (d := d) (L := fun _ =>
      (1 + 2 * s) * gaussian s (0 : E) / s) hf h0
    (Eventually.of_forall fun _ => by dsimp [g, normal, gaussian]; fun_prop)
    (by dsimp [d, normal, gaussian]; fun_prop) continuousAt_const univ univ_mem
    (fun r _ y => (normal_bounds B hs i y (x + r • B i)).1)
    (fun r _ y => line_shift (normal_first B 0 s y i (x + r • B i)))
  simpa only [HasLineDerivAt, smooth, ite_eq_right hs.ne', g, d, zero_smul, add_zero] using h

theorem smooth_second (hf : Integrable f) (B : OrthonormalBasis ι ℝ E)
    (hs : 0 < s) (i : ι) (x : E) :
    HasLineDerivAt ℝ ((smooth B f).dx s i) ((smooth B f).dxx s i x) x (B i) := by
  let g := fun r : ℝ => fun y => (normal B 0 y).dx s i (x + r • B i)
  let d := fun r : ℝ => fun y => (normal B 0 y).dxx s i (x + r • B i)
  have h0 (y : E) : ‖g 0 y‖ ≤ (1 + 2 * s) * gaussian s (0 : E) / s :=
    (normal_bounds B hs i y _).1
  have h := under_integral (s := 0) (g := g) (d := d)
    (L := fun _ => 3 * gaussian s (0 : E) / s) hf h0
    (Eventually.of_forall fun _ => by dsimp [g, normal, gaussian]; fun_prop)
    (by dsimp [d, normal, gaussian]; fun_prop) continuousAt_const univ univ_mem
    (fun r _ y => (normal_bounds B hs i y (x + r • B i)).2)
    (fun r _ y => line_shift (normal_second B 0 s y i (x + r • B i)))
  simpa only [HasLineDerivAt, smooth, g, d, zero_smul, add_zero] using h

theorem smooth_time (hf : Integrable f) (B : OrthonormalBasis ι ℝ E)
    (hs : 0 < s) (x : E) :
    HasDerivAt (fun t => (smooth B f).p t x)
      ((∑ i, (smooth B f).dxx s i x) / 2) s := by
  let g := fun r : ℝ => fun y => (normal B 0 y).p r x
  let d := fun r : ℝ => fun y => (∑ i, (normal B 0 y).dxx r i x) / 2
  let L := fun r : ℝ => ((Fintype.card ι : ℝ) * (3 * gaussian r (0 : E) / r)) / 2
  have hl : ContinuousAt L s := by
    unfold L gaussian
    fun_prop (disch := positivity)
  have h0 (y : E) : ‖g s y‖ ≤ gaussian s (0 : E) := by
    simpa [g, normal, Real.norm_of_nonneg (gaussian_pos s (x - y)).le] using gaussian_le hs (x - y)
  have h := under_integral (s := s) (g := g) (d := d) hf h0
    (Eventually.of_forall fun _ => by dsimp [g, normal, gaussian]; fun_prop)
    (by dsimp [d, normal, gaussian]; fun_prop) hl (Ioi 0) (Ioi_mem_nhds hs)
    (fun _ hr y => deriv_bounds B hr y x)
    (fun _ hr y => (normal_equation B le_rfl y).time _ hr x)
  have hi (i : ι) : Integrable (fun y => f y * (normal B 0 y).dxx s i x) := by
    exact weighted_integrable (g := fun y => (normal B 0 y).dxx s i x) hf
      (by dsimp [normal, gaussian]; fun_prop) (fun y => (normal_bounds B hs i y x).2)
  have hd : (∫ y, f y * d s y) = (∑ i, (smooth B f).dxx s i x) / 2 := by
    unfold d
    simp_rw [← mul_div_assoc, Finset.mul_sum]
    rw [integral_div, integral_finsetSum _ (fun i _ => hi i)]
    rfl
  rw [hd] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hs] with t ht
  exact ite_eq_right (ne_of_gt ht)

/-- Every positive Lebesgue density of finite mass yields a classical
solution for strictly positive times. No derivative of f is needed. -/
theorem smooth_equation (hf : Integrable f) (hp : ∀ y, 0 < f y)
    (B : OrthonormalBasis ι ℝ E) : HeatEquation B (smooth B f) :=
  ⟨fun _ hs => smooth_positive hf hp B hs, fun _ hs => smooth_first hf B hs,
    fun _ hs => smooth_second hf B hs, fun _ hs => smooth_time hf B hs⟩

end Convolution

theorem flow (hp : HeatEquation B P) (hq : HeatEquation B Q)
    (h : Regular P Q) (he : Ends P Q) (v : ℝ) (A : ℝ → ι → E → ℝ)
    (hpred : ∀ s, 0 < s → ∀ᵐ x ∂volume,
      ∀ i, score P Q s i x = v / (v + s) * A s i x) :
    Heat.Flow v (Variational.kl volume (P.p 0) (Q.p 0)) (squareMean P A) :=
  flow_of_limits hp hq h (zero_continuous h he) (limit_zero he) v A hpred



/-! ## Posterior relative score -/

section Prediction

variable {f : E → ℝ} {df : ι → E → ℝ}

/-- Bayes integral for the predicted initial relative score, component i.
The observation equals the initial variable plus white Gaussian noise. -/
def prediction (B : OrthonormalBasis ι ℝ E) (f : E → ℝ) (df : ι → E → ℝ)
    (v : ℝ) (c : E) (s : ℝ) (i : ι) (x : E) : ℝ :=
  (∫ y, f y * (normal B 0 y).p s x * (df i y / f y + ⟪y - c, B i⟫ / v)) /
    (smooth B f).p s x

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem center_deriv (B : OrthonormalBasis ι ℝ E) (i : ι) (x y : E) (s : ℝ) :
    HasLineDerivAt ℝ (fun z => (normal B 0 z).p s x)
      (-(normal B 0 y).dx s i x) y (B i) := by
  have hs : (fun z => (normal B 0 z).p s x) = (normal B 0 x).p s := by
    funext z
    dsimp only [normal, gaussian]
    rw [norm_sub_rev x z]
  rw [hs]
  convert normal_first B 0 s x i y using 1
  dsimp only [normal, gaussian]
  rw [norm_sub_rev x y, inner_sub_left, inner_sub_left]
  ring

private theorem first_integrable (hf : Integrable f) (B : OrthonormalBasis ι ℝ E)
    (hs : 0 < s) (i : ι) (x : E) :
    Integrable (fun y => f y * (normal B 0 y).dx s i x) :=
  weighted_integrable (g := fun y => (normal B 0 y).dx s i x) hf
    (by dsimp [normal, gaussian]; fun_prop) (fun y => (normal_bounds B hs i y x).1)

/-- Differentiating the original density or the heat kernel produces
the same derivative of the convolution. -/
theorem move_gradient {i : ι} (hf : Integrable f) (hd : Integrable (df i))
    (hf' : ∀ y, HasLineDerivAt ℝ f (df i y) y (B i))
    (hs : 0 < s) (x : E) :
    (∫ y, df i y * (normal B 0 y).p s x) = (smooth B f).dx s i x := by
  have hi := density_integrable hd B hs x
  have hj := first_integrable hf B hs i x
  have hz := integral_partial (w := B i) (density_integrable hf B hs x) (hi.sub hj)
  simp only [Pi.sub_apply] at hz
  rw [integral_sub hi hj, sub_eq_zero] at hz
  apply hz
  intro y
  have hp := hf' y
  have hq := center_deriv B i x y s
  unfold HasLineDerivAt at *
  have hpq := hp.mul hq
  simp only [zero_smul, add_zero, mul_neg, ← sub_eq_add_neg] at hpq
  exact hpq

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem pred_integrand (hf : ∀ y, 0 < f y) (B : OrthonormalBasis ι ℝ E)
    (df : ι → E → ℝ) (hv : 0 < v) (hs : 0 < s) (c : E) (i : ι) (x y : E) :
    f y * (normal B 0 y).p s x * (df i y / f y + ⟪y - c, B i⟫ / v) =
      df i y * (normal B 0 y).p s x + s / v * (f y * (normal B 0 y).dx s i x) +
      ⟪x - c, B i⟫ / v * (f y * (normal B 0 y).p s x) := by
  have hy := hf y
  dsimp only [normal]
  rw [zero_add, inner_sub_left, inner_sub_left, inner_sub_left]
  field_simp
  ring

theorem score_prediction (hf : Integrable f) (hp : ∀ y, 0 < f y)
    (hd : ∀ i, Integrable (df i)) (hf' : ∀ i y, HasLineDerivAt ℝ f (df i y) y (B i))
    (hv : 0 < v) (hs : 0 < s) (c : E) (i : ι) (x : E) :
    score (smooth B f) (normal B v c) s i x =
      v / (v + s) * prediction B f df v c s i x := by
  have hj := first_integrable hf B hs i x
  have hi := density_integrable hf B hs x
  have hd' := density_integrable (hd i) B hs x
  have hp' := smooth_positive hf hp B hs x
  have hg := gaussian_pos (v + s) (x - c)
  have hmass : (∫ y, f y * (normal B 0 y).p s x) = (smooth B f).p s x :=
    (ite_eq_right hs.ne').symm
  unfold prediction
  simp_rw [pred_integrand hp B df hv hs c i x]
  have hh : Integrable (fun y => df i y * (normal B 0 y).p s x +
      s / v * (f y * (normal B 0 y).dx s i x)) := hd'.add (hj.const_mul (s / v))
  rw [integral_add hh (hi.const_mul (⟪x - c, B i⟫ / v)),
    integral_add hd' (hj.const_mul (s / v)), integral_const_mul, integral_const_mul,
    move_gradient hf (hd i) (hf' i) hs, hmass]
  change _ = v / (v + s) * (((smooth B f).dx s i x + s / v * (smooth B f).dx s i x +
    ⟪x - c, B i⟫ / v * (smooth B f).p s x) / (smooth B f).p s x)
  unfold score
  dsimp only [normal]
  field_simp
  ring

end Prediction



/-! ## The finite-support optimizer -/

section Optimizer
variable {w : ℝ} {r : E → ℝ}

omit [Fintype ι] in
theorem integrable_density (hw : 0 < w) (hi : Integrable r (KernelDPI.white E w)) :
    Integrable (fun x => gaussian w x * r x) := by
  have hg : Measurable (fun x : E => gaussian w x) := by unfold gaussian; fun_prop
  rw [white_density hw, integrable_withDensity_iff_integrable_smul'
    hg.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hi
  simpa only [fun y : E => ENNReal.toReal_ofReal (gaussian_pos w y).le, smul_eq_mul] using hi

/-- The conditional Gaussian reference expressed relative to white variance w. -/
def ref (w v : ℝ) (c y : E) :=
  Real.exp (FiniteCost.logRatio E w v + 1 / (2 * w) * ‖y‖ ^ 2 - 1 / (2 * v) * ‖y - c‖ ^ 2)

omit [Fintype ι] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem ref_eq (hw : 0 < w) (hv : 0 < v) (c y : E) :
    gaussian w y * ref w v c y = gaussian v (y - c) := by
  unfold gaussian ref FiniteCost.logRatio
  rw [Real.log_rpow (by positivity), Real.log_rpow (by positivity), ← Real.exp_add]
  congr 1
  ring

omit [Fintype ι] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem ref_zero (w v : ℝ) :
    ref w v (0 : E) = Stationary.outRef w v (FiniteCost.logRatio E w v) := by
  funext y
  unfold ref Stationary.outRef
  rw [sub_zero]
  congr 1
  ring

/-- Only domination of the entropy and flux, and the two end conditions
remain to be checked for each density. The score prediction is proved. -/
structure Analytic (B : OrthonormalBasis ι ℝ E) (f : E → ℝ) (v : ℝ) (c : E) : Prop where
  regular : Regular (smooth B f) (normal B v c)
  start : ContinuousWithinAt (energy (smooth B f) (normal B v c)) (Ici 0) 0
  finish : Tendsto (energy (smooth B f) (normal B v c)) atTop (𝓝 0)

def predictedNorm (B : OrthonormalBasis ι ℝ E) (f : E → ℝ) (df : ι → E → ℝ) (v : ℝ) (c : E) :=
  squareMean (smooth B f) (prediction B f df v c)

/-- Apply the heat identity to the actual Gaussian change of base in
the finite-dimensional variational functional. -/
theorem relative_flow (hw : 0 < w) (hv : 0 < v) (c : E)
    (hi : Integrable r (KernelDPI.white E w)) (hp : ∀ x, 0 < r x)
    {df : ι → E → ℝ} (hd : ∀ i, Integrable (df i))
    (hf' : ∀ i y, HasLineDerivAt ℝ (fun x => gaussian w x * r x) (df i y) y (B i))
    (han : Analytic B (fun x => gaussian w x * r x) v c) :
    Heat.Flow v (Variational.kl (KernelDPI.white E w) r (ref w v c))
      (predictedNorm B (fun x => gaussian w x * r x) df v c) := by
  have hf := integrable_density hw hi
  have hpos (x : E) := mul_pos (gaussian_pos w x) (hp x)
  have heq : (normal B v c).p 0 = fun y => gaussian w y * ref w v c y := by
    funext y; dsimp only [normal]; rw [ref_eq hw hv, add_zero]
  have h := flow_of_limits (smooth_equation hf hpos B) (normal_equation B hv.le c)
    han.regular han.start han.finish v (prediction B _ df v c)
    (fun _ hs => ae_of_all _ fun y i => score_prediction hf hpos hd hf' hv hs c i y)
  rw [heq, show (smooth B (fun x => gaussian w x * r x)).p 0 = fun x => gaussian w x * r x
    by funext x; simp [smooth], initial_kl hw] at h
  exact h

variable {J : Type*} [Fintype J] {α : J → ℝ} {x : J → E} {ω : ℝ} {p : Coercive.Params J E}

/-- The actual Lebesgue density of a stationary mixture component. -/
def row (w : ℝ) (α : J → ℝ) (x : J → E) (ω : ℝ) (p : Coercive.Params J E) (j : J) (y : E) :=
  gaussian w y * Stationary.density α x ω p j y

def output (w : ℝ) (α : J → ℝ) (x : J → E) (ω : ℝ) (p : Coercive.Params J E) (y : E) :=
  gaussian w y * Variational.mix α (Stationary.density α x ω p) y

/-- Heat identities for both the mixture and the average conditional
noise term of the same finite-support optimizer. -/
theorem stationary_flows (hw : 0 < w) (hα : ∀ j, 0 < α j) (ha : ∑ j, α j = 1)
    (hω : 0 < ω) (hω₁ : ω ≤ 1)
    (hp : ∀ z, Coercive.objective α x w ω p ≤ Coercive.objective α x w ω z)
    {R t : ℝ} (hR : 0 < R) (ht : 0 < t)
    {du : ι → E → ℝ} {dr : J → ι → E → ℝ}
    (hiu : ∀ i, Integrable (du i)) (hir : ∀ j i, Integrable (dr j i))
    (hdu : ∀ i y, HasLineDerivAt ℝ (output w α x ω p) (du i y) y (B i))
    (hdr : ∀ j i y, HasLineDerivAt ℝ (row w α x ω p j) (dr j i y) y (B i))
    (ho : Analytic B (output w α x ω p) R 0)
    (hc : ∀ j, Analytic B (row w α x ω p j) t (x j)) :
    Heat.Flow R (Variational.kl (KernelDPI.white E w)
      (Variational.mix α (Stationary.density α x ω p))
      (Stationary.outRef w R (FiniteCost.logRatio E w R)))
      (predictedNorm B (output w α x ω p) du R 0) ∧
    Heat.Flow t (∑ j, α j * Variational.kl (KernelDPI.white E w)
      (Stationary.density α x ω p j)
      (Stationary.condRef x w t (FiniteCost.logRatio E w t) j))
      (fun s => ∑ j, α j * predictedNorm B (row w α x ω p j) (dr j) t (x j) s) := by
  have hm := Stationary.mass hα ha hω hω₁ hp
  have : Nonempty J := by by_contra! he; simp at ha
  constructor
  · have hi : Integrable (Variational.mix α (Stationary.density α x ω p))
        (KernelDPI.white E w) :=
      integrable_finsetSum _ fun j _ => (hm j).2.1.const_mul (α j)
    rw [← ref_zero]
    exact relative_flow hw hR 0 hi
      (fun y => Variational.mix_pos hα (fun j => (hm j).1 y)) hiu hdu ho
  · apply average_flow α (fun i => (hα i).le)
    intro j
    exact relative_flow hw ht (x j) (hm j).2.1 (hm j).1 (hir j) (hdr j) (hc j)

end Optimizer



section DensityGradient

open ProbabilityTheory

variable {w : ℝ} {r : E → ℝ}

/-- Derivative of the Lebesgue density expressed through the density
r with respect to the white Gaussian base. -/
def densityGradient (B : OrthonormalBasis ι ℝ E) (w : ℝ) (r : E → ℝ) (i : ι) (y : E) : ℝ :=
  gaussian w y * (lineDeriv ℝ r y (B i) - ⟪B i, y⟫ / w * r y)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem densityGradient_score (B : OrthonormalBasis ι ℝ E) (w : ℝ)
    {r : E → ℝ} (hr : ∀ y, 0 < r y) (i : ι) (y : E) :
    densityGradient B w r i y / (gaussian w y * r y) =
      lineDeriv ℝ r y (B i) / r y - ⟪B i, y⟫ / w := by
  unfold densityGradient
  rw [mul_div_mul_left _ _ (gaussian_pos w y).ne', sub_div, mul_div_cancel_right₀ _ (hr y).ne']

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem densityGradient_hasLineDerivAt (B : OrthonormalBasis ι ℝ E) (w : ℝ)
    (i : ι) (y : E) (hd : LineDifferentiableAt ℝ r y (B i)) :
    HasLineDerivAt ℝ (fun x => gaussian w x * r x) (densityGradient B w r i y) y (B i) := by
  have hn := normal_first B 0 w (0 : E) i y
  have hr := hd.hasLineDerivAt
  unfold HasLineDerivAt at *
  have h := hn.mul hr
  simp only [normal, zero_smul, add_zero, zero_add, sub_zero] at h
  convert h using 1
  unfold densityGradient
  rw [real_inner_comm y (B i)]
  ring

theorem densityGradient_integrable (B : OrthonormalBasis ι ℝ E)
    (hw : 0 < w) (hr : MemLp r 2 (KernelDPI.white E w)) (i : ι)
    (hd : Integrable (fun y => lineDeriv ℝ r y (B i)) (KernelDPI.white E w)) :
    Integrable (densityGradient B w r i) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : IsGaussian (KernelDPI.white E w) :=
    isGaussian_map (μ := stdGaussian E) (Real.sqrt w • ContinuousLinearMap.id ℝ E)
  have hid := IsGaussian.memLp_id (KernelDPI.white E w) 2 (by simp)
  have hc : MemLp (fun y => ⟪B i, y⟫) 2 (KernelDPI.white E w) := by
    apply hid.norm.mono' (by fun_prop)
    apply ae_of_all
    intro y
    simpa [Real.norm_eq_abs, B.orthonormal.norm_eq_one i] using abs_real_inner_le_norm (B i) y
  have hi : Integrable (fun y => lineDeriv ℝ r y (B i) - ⟪B i, y⟫ / w * r y)
      (KernelDPI.white E w) := by
    simp only [div_eq_mul_inv]
    exact hd.sub ((hc.mul_const w⁻¹).integrable_mul hr)
  exact integrable_density hw hi

end DensityGradient



section Canonical
variable {J : Type*} [Fintype J] {α : J → ℝ} {x : J → E} {ω w : ℝ}
  {p : Coercive.Params J E}

/-- The finite output and conditional heat identities with all
densities, gradients and predicted scores specified. Spatial
derivatives of the initial Gaussian-relative densities are supplied
in the white reference measure. -/
theorem canonical_flows (hw : 0 < w) (hα : ∀ j, 0 < α j) (ha : ∑ j, α j = 1)
    (hω : 0 < ω) (hω₁ : ω ≤ 1)
    (hp : ∀ z, Coercive.objective α x w ω p ≤ Coercive.objective α x w ω z)
    {R t : ℝ} (hR : 0 < R) (ht : 0 < t)
    (ho : Analytic B (output w α x ω p) R 0)
    (hc : ∀ j, Analytic B (row w α x ω p j) t (x j))
    (hd : ∀ j i y, LineDifferentiableAt ℝ (Stationary.density α x ω p j) y (B i))
    (hi : ∀ j i, Integrable (fun y => lineDeriv ℝ (Stationary.density α x ω p j) y (B i))
      (KernelDPI.white E w)) :
    let r := Stationary.density α x ω p
    let u := Variational.mix α r
    Heat.Flow R (Variational.kl (KernelDPI.white E w)
      u (Stationary.outRef w R (FiniteCost.logRatio E w R)))
      (predictedNorm B (output w α x ω p) (densityGradient B w u) R 0) ∧
    Heat.Flow t (∑ j, α j * Variational.kl (KernelDPI.white E w) (r j)
      (Stationary.condRef x w t (FiniteCost.logRatio E w t) j))
      (fun s => ∑ j, α j * predictedNorm B (row w α x ω p j)
        (densityGradient B w (r j)) t (x j) s) := by
  intro r u
  have hder (i : ι) (y : E) : HasLineDerivAt ℝ u
      (∑ j, α j * lineDeriv ℝ (r j) y (B i)) y (B i) := by
    unfold HasLineDerivAt
    exact HasDerivAt.fun_sum (A := fun j t => α j * r j (y + t • B i))
      (fun j _ => ((hd j i y).hasLineDerivAt : HasDerivAt
        (fun t : ℝ => r j (y + t • B i)) _ (0 : ℝ)).const_mul (α j))
  have hiu (i : ι) : Integrable (fun y => lineDeriv ℝ u y (B i)) (KernelDPI.white E w) := by
    simp_rw [fun y => (hder i y).lineDeriv]
    exact integrable_finsetSum _ fun j _ => (hi j i).const_mul (α j)
  refine stationary_flows hw hα ha hω hω₁ hp hR ht
    (du := densityGradient B w u) (dr := fun j => densityGradient B w (r j))
    ?_ ?_ ?_ ?_ ho hc
  · exact fun i => densityGradient_integrable B hw
      (FiniteCost.mix_memLp_two hα ha hω.le x w p) i (hiu i)
  · exact fun j i => densityGradient_integrable B hw
      (FiniteCost.component_memLp_two hα ha hω.le x w p j) i (hi j i)
  · exact fun i y => densityGradient_hasLineDerivAt B w i y (hder i y).lineDifferentiableAt
  · exact fun j i y => densityGradient_hasLineDerivAt B w i y (hd j i y)

end Canonical

end

end TIN.HeatFlow


