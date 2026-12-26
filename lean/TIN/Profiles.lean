import TIN.Interpolation
import TIN.PathIntegral
import Mathlib.Analysis.Calculus.FDeriv.Extend
import TIN.MeasureTails
import TIN.Scaling
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Affine edge averages and the upper tails in the path comparison

Time is uniform on the closed real unit interval. We push it forward by the
level along an edge, in either orientation, allowing constant edges. We keep
the atom at a threshold exactly as in the paper. The scalar profile is a
real function, used with the input entropy derivative in the application.
The edge identities are purely measure-theoretic. The final two applications
use the matrix calculus and terminal comparisons specified in ChannelRows
and the sample correspondences from TIN.Interpolation. Their conclusions
are sum-deficit inequalities for positive gains under those hypotheses.
No statement here identifies a particular entropy law with the abstract
curves or proves an operational coding theorem.
-/

namespace TIN.Profiles

open MeasureTheory Set Filter
open TIN.Scaling TIN.MeasureTails
open scoped ENNReal

noncomputable section

/-- The affine level traversed on a single edge. -/
def level (u v t : ℝ) : ℝ := (1 - t) * u + t * v

theorem level_measurable (u v : ℝ) : Measurable (level u v) :=
  ((measurable_const.sub measurable_id).mul_const u).add (measurable_id.mul_const v)

/-- Both endpoints belong to a closed interval, so the entire path stays in it. -/
theorem level_mem {u v a b t : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b)
    (ht : t ∈ Icc (0 : ℝ) 1) : level u v t ∈ Icc a b := by
  have hm := sub_nonneg.mpr ht.2
  constructor
  · calc
      a = (1-t)*a + t*a := by ring
      _ ≤ level u v t := add_le_add (mul_le_mul_of_nonneg_left hu.1 hm)
        (mul_le_mul_of_nonneg_left hv.1 ht.1)
  · calc
      level u v t ≤ (1-t)*b + t*b := add_le_add (mul_le_mul_of_nonneg_left hu.2 hm)
        (mul_le_mul_of_nonneg_left hv.2 ht.1)
      _ = b := by ring

/-- Probability law of the affine level for a uniformly chosen time. -/
def bar (u v : ℝ) : Measure ℝ :=
  Measure.map (level u v) (volume.restrict (Icc 0 1))

instance bar_probability (u v : ℝ) : IsProbabilityMeasure (bar u v) where
  measure_univ := by
    rw [bar, Measure.map_apply (level_measurable u v) MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Real.volume_Icc]
    simp

theorem bar_const (u : ℝ) : bar u u = Measure.dirac u := by
  have h : level u u = fun _ => u := by
    funext t
    unfold level
    ring
  rw [bar, h, Measure.map_const, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, Real.volume_Icc]
  simp

theorem bar_mem {u v a b : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    ∀ᵐ y ∂bar u v, y ∈ Icc a b := by
  apply (ae_map_iff (level_measurable u v).aemeasurable measurableSet_Icc).2
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact level_mem hu hv ht

/-- Fraction of the time at or above a given threshold. We compute the
preimage on the unit interval, keeping the two orientations separate. -/
theorem bar_tail (x u v : ℝ) : (bar u v).real (Ici x) = theta x u v := by
  rw [bar, measureReal_def, Measure.map_apply (level_measurable u v) measurableSet_Ici,
    Measure.restrict_apply ((level_measurable u v) measurableSet_Ici), ← measureReal_def]
  unfold theta
  have h (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : level u v t ∈ Icc (min u v) (max u v) :=
    level_mem ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩ ht
  split
  next hx =>
    have he : level u v ⁻¹' Ici x ∩ Icc 0 1 = Icc 0 1 := by
      ext t
      exact ⟨fun p => p.2, fun ht => ⟨hx.trans (h t ht).1, ht⟩⟩
    rw [he, Real.volume_real_Icc]
    norm_num
  next hx =>
    split
    next hx' =>
      have he : level u v ⁻¹' Ici x ∩ Icc 0 1 = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro t ht
        exact hx'.not_ge (le_trans (show x ≤ level u v t from ht.1) (h t ht.2).2)
      simp [he]
    next hx' =>
      rcases le_total u v with huv | hvu
      · rw [min_eq_left huv, max_eq_right huv] at *
        have hp : 0 < v - u := by linarith
        have ha : 0 ≤ (x-u)/(v-u) := div_nonneg (by linarith) hp.le
        have hb : (x-u)/(v-u) ≤ 1 := (div_le_iff₀ hp).2 (by linarith)
        have he : level u v ⁻¹' Ici x ∩ Icc 0 1 = Icc ((x-u)/(v-u)) 1 := by
          ext t
          simp only [mem_inter_iff, mem_preimage, mem_Ici, mem_Icc, level]
          have hi : x ≤ (1-t)*u + t*v ↔ (x-u)/(v-u) ≤ t := by
            rw [div_le_iff₀ hp]
            constructor <;> intro <;> linarith
          rw [hi]
          exact ⟨fun a => ⟨a.1,a.2.2⟩, fun a => ⟨a.1, ha.trans a.1, a.2⟩⟩
        rw [he, Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr hb)]
        field_simp
        ring
      · rw [min_eq_right hvu, max_eq_left hvu] at *
        have hp : 0 < u - v := by linarith
        have ha : 0 ≤ (u-x)/(u-v) := div_nonneg (by linarith) hp.le
        have hb : (u-x)/(u-v) ≤ 1 := (div_le_iff₀ hp).2 (by linarith)
        have he : level u v ⁻¹' Ici x ∩ Icc 0 1 = Icc 0 ((u-x)/(u-v)) := by
          ext t
          simp only [mem_inter_iff, mem_preimage, mem_Ici, mem_Icc, level]
          have hi : x ≤ (1-t)*u + t*v ↔ t ≤ (u-x)/(u-v) := by
            rw [le_div_iff₀ hp]
            constructor <;> intro <;> linarith
          rw [hi]
          exact ⟨fun a => ⟨a.2.1,a.1⟩, fun a => ⟨a.2, a.1, a.2.trans hb⟩⟩
        rw [he, Real.volume_real_Icc, sub_zero, max_eq_left ha]

/-- The average of a real scalar profile along the unit-time edge. -/
def average (f : ℝ → ℝ) (u v : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, f (level u v t)

/-- The integral identity requires measurability only for the pushforward law. -/
theorem bar_integral {f : ℝ → ℝ} {u v : ℝ} (hf : AEStronglyMeasurable f (bar u v)) :
    (∫ y, f y ∂bar u v) = average f u v := by
  rw [bar] at hf ⊢
  rw [integral_map (level_measurable u v).aemeasurable hf, average,
    intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

/-- The paper's defining integral for Θ, including a constant edge at the threshold. -/
theorem theta_integral (x u v : ℝ) :
    (∫ t in (0 : ℝ)..1, if x ≤ (1-t)*u+t*v then (1 : ℝ) else 0) =
    theta x u v := by
  have hf : AEStronglyMeasurable ((Ici x).indicator (1 : ℝ → ℝ)) (bar u v) :=
    (measurable_const.indicator measurableSet_Ici).aestronglyMeasurable
  rw [← bar_tail, ← integral_indicator_one measurableSet_Ici, bar_integral hf]
  simp [average, indicator, level]

variable {u v c : ℝ}

/-- A unit mass on the affine segment in the observation variable. The
real endpoints are in the common closed cutoff interval, with no order
assumption. The negative part is zero. -/
def edgeKernel (hu : u ∈ Icc 0 c) (hv : v ∈ Icc 0 c) : Kernel c where
  pos := bar u v
  neg := 0
  pos_finite := inferInstance
  neg_finite := inferInstance
  pos_le := ae_restrict_of_ae ((bar_mem hu hv).mono fun _ hy => hy.2)
  neg_le := by simp

theorem edgeKernel_tail (hu : u ∈ Icc 0 c) (hv : v ∈ Icc 0 c) (hc : c < 1)
    (x : ℝ) : (edgeKernel hu hv).tail x = theta x u v := by
  have h : ∀ᵐ y ∂bar u v, y ∈ Iio (1 : ℝ) :=
    (bar_mem hu hv).mono fun _ hy => hy.2.trans_lt hc
  rw [Kernel.tail, ← bar_tail]
  change (bar u v).real (Ico x 1) - (0 : Measure ℝ).real (Ico x 1) = _
  have he := measureReal_restrict_apply (μ := bar u v) (s := Iio 1) (t := Ici x) measurableSet_Ici
  rw [Measure.restrict_eq_self_of_ae_mem h] at he
  have hs : Ici x ∩ Iio 1 = Ico x 1 := rfl
  rw [hs] at he
  simp [he]

theorem edgeKernel_pair (hu : u ∈ Icc 0 c) (hv : v ∈ Icc 0 c) (hc : c < 1)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Ico 0 1)) :
    (edgeKernel hu hv).pair f = average f u v := by
  have h : ∀ᵐ y ∂bar u v, y ∈ Ico (0 : ℝ) 1 :=
    (bar_mem hu hv).mono fun _ hy => ⟨hy.1,hy.2.trans_lt hc⟩
  have ha := hf.aestronglyMeasurable (μ := bar u v) measurableSet_Ico
  rw [Measure.restrict_eq_self_of_ae_mem h] at ha
  change (∫ y in Ico 0 1, f y ∂bar u v) - (∫ y in Ico 0 1, f y ∂(0 : Measure ℝ)) = _
  simp only [Measure.restrict_eq_self_of_ae_mem h, Measure.restrict_zero, integral_zero_measure,
    sub_zero, bar_integral ha]

/-- Chain rule in the edge average when the observation coordinate is π times
the normalized level. -/
theorem average_scale (f : ℝ → ℝ) (π u v : ℝ) :
    average (fun z => π * f (π*z)) u v = π * average f (π*u) (π*v) := by
  have h (t : ℝ) : π * level u v t = level (π*u) (π*v) t := by
    unfold level
    ring
  simp only [average, h, intervalIntegral.integral_const_mul]

/-- The integral representation, with integrability retained so that
signed combinations and finite sums can be formed safely. -/
def Represents (ν : Measure ℝ) (c b : ℝ) (T : ℝ → ℝ) : Prop :=
  Integrable T (ν.restrict (Ioc 0 c)) ∧ b = ∫ t in Ioc 0 c, T t ∂ν

variable {ν : Measure ℝ} {a b : ℝ} {A B : ℝ → ℝ}

theorem Represents.add (h : Represents ν c a A) (g : Represents ν c b B) :
    Represents ν c (a+b) (fun t => A t + B t) :=
  ⟨h.1.add g.1, by rw [integral_add h.1 g.1, h.2, g.2]⟩

theorem Represents.sub (h : Represents ν c a A) (g : Represents ν c b B) :
    Represents ν c (a-b) (fun t => A t - B t) :=
  ⟨h.1.sub g.1, by rw [integral_sub h.1 g.1, h.2, g.2]⟩

theorem Represents.mul (h : Represents ν c a A) (w : ℝ) :
    Represents ν c (w*a) (fun t => w*A t) :=
  ⟨h.1.const_mul w, by rw [integral_const_mul, h.2]⟩

theorem Represents.sum {ι : Type*} [Fintype ι] {b : ι → ℝ} {T : ι → ℝ → ℝ}
    (h : ∀ i, Represents ν c (b i) (T i)) :
    Represents ν c (∑ i, b i) (fun t => ∑ i, T i t) := by
  refine ⟨integrable_finsetSum _ fun i _ => (h i).1, ?_⟩
  rw [integral_finsetSum _ fun i _ => (h i).1]
  exact Finset.sum_congr rfl fun i _ => (h i).2

theorem Represents.congr (h : Represents ν c a A)
    (hAB : ∀ t ∈ Ioc 0 c, A t = B t) : Represents ν c a B := by
  have he : A =ᵐ[ν.restrict (Ioc 0 c)] B := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hAB t ht
  exact ⟨h.1.congr he, h.2.trans (integral_congr_ae he)⟩

variable {f : ℝ → ℝ} {π : ℝ}

/-- Scaled version of the Fubini representation on each edge.
Here f is the derivative in observation units and π is the strength
of the disturbance observation, so the path profile is z ↦ π f(πz). -/
theorem average_represents (hc : c < 1) (hπ : 0 < π)
    (hu : π*u ∈ Icc 0 c) (hv : π*v ∈ Icc 0 c) (hf : ContinuousOn f (Ico 0 1))
    (hν : ν (Ioc 0 c) ≠ ∞) (hF : ∀ η ∈ Icc 0 c, f η = ν.real (Ioc 0 η)) :
    Represents ν c (average (fun z => π * f (π*z)) u v)
      (fun τ => π * theta (τ / π) u v) := by
  have hr : Represents ν c ((edgeKernel hu hv).pair f) (edgeKernel hu hv).tail :=
    (edgeKernel hu hv).pair_eq_integral_tail hν hF
  rw [edgeKernel_pair hu hv hc hf] at hr
  rw [average_scale]
  exact (hr.mul π).congr fun τ _ => by rw [edgeKernel_tail hu hv hc, theta_scale hπ]

/-- The primitive term t ⋅ ⟨f(0 → t)⟩, allowing a zero endpoint. -/
theorem average_from_zero (f : ℝ → ℝ) (a : ℝ) :
    a * average f 0 a = ∫ t in (0 : ℝ)..a, f t := by
  by_cases ha : a = 0
  · simp [ha]
  simp only [average, level, mul_zero, zero_add,
    intervalIntegral.integral_comp_mul_right f ha, one_mul, zero_mul, smul_eq_mul]
  rw [mul_inv_cancel_left₀ ha]

theorem theta_from_zero {t a : ℝ} (ht : 0 < t) (ha : 0 ≤ a) :
    a * theta t 0 a = max (a-t) 0 := by
  rw [theta, min_eq_left ha, max_eq_right ha, ite_eq_right ht.not_ge, sub_zero]
  split
  next h => rw [max_eq_right (sub_nonpos.mpr h.le), mul_zero]
  next h =>
    have hta := le_of_not_gt h
    rw [max_eq_left (sub_nonneg.mpr hta), mul_div_cancel₀ _ (ht.trans_le hta).ne']

/-- Scalar deficit assumptions in the original observation variable.
The derivative at zero is supplied as the continuous right extension. -/
structure Curve where
  D : ℝ → ℝ
  slope : ℝ → ℝ
  D_zero : D 0 = 0
  slope_zero : slope 0 = 0
  cont : ContinuousOn D (Ico 0 1)
  slope_cont : ContinuousOn slope (Ico 0 1)
  mono : MonotoneOn slope (Ico 0 1)
  deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt D (slope t) t

/-- Slope in the normalized coordinate of the path. -/
def Curve.scaled (F : Curve) (π z : ℝ) : ℝ := π * F.slope (π*z)

theorem Curve.primitive (F : Curve) (ha : a ∈ Ico 0 1) :
    (∫ t in (0 : ℝ)..a, F.slope t) = F.D a := by
  have hsub : Icc 0 a ⊆ Ico (0 : ℝ) 1 := Icc_subset_Ico_right ha.2
  have hint : IntervalIntegrable F.slope volume 0 a := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ha.1]
    exact F.slope_cont.mono hsub
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.1 (F.cont.mono hsub)
    (fun t ht => F.deriv t ⟨ht.1, ht.2.trans ha.2⟩) hint, F.D_zero, sub_zero]

theorem Curve.ramp (F : Curve) (hc : c ∈ Ico 0 1) (hπ : 0 < π)
    (ha : π*a ∈ Icc 0 c) (hν : ν (Ioc 0 c) ≠ ∞)
    (hF : ∀ η ∈ Icc 0 c, F.slope η = ν.real (Ioc 0 η)) :
    Represents ν c (F.D (π*a)) (fun τ => π * max (a-τ/π) 0) := by
  have hzero : π*0 ∈ Icc 0 c := by rw [mul_zero]; exact ⟨le_rfl, hc.1⟩
  have hr := (average_represents hc.2 hπ hzero ha F.slope_cont hν hF).mul a
  rw [average_scale, mul_zero, ← mul_assoc, mul_comm a π, average_from_zero,
    F.primitive (Icc_subset_Ico_right hc.2 ha)] at hr
  exact hr.congr fun t ht => by
    rw [mul_left_comm a π, theta_from_zero (div_pos ht.1 hπ)
      (nonneg_of_mul_nonneg_right ha.1 hπ)]

variable {N L : ℕ}

/-- Common scalar cutoff conditions on the own-input column of a path. -/
def OwnRange (p : Path N) (π c : ℝ) : Prop :=
  π * p.a₀ ∈ Icc 0 c ∧ ∀ k,
    π * (p.edge k).d₀ ∈ Icc 0 c ∧ π * (p.edge k).d₁ ∈ Icc 0 c

/-- Common scalar cutoff conditions on the interfering-input column. -/
def CrossRange (p : Path N) (π c : ℝ) : Prop :=
  π * p.c₀ ∈ Icc 0 c ∧ ∀ k,
    π * (p.edge k).s₀ ∈ Icc 0 c ∧ π * (p.edge k).s₁ ∈ Icc 0 c ∧
    π * (p.edge k).u₀ ∈ Icc 0 c ∧ π * (p.edge k).u₁ ∈ Icc 0 c

/-- The own-input part of the edge bound after subtracting the outgoing deficit. -/
def own (F : Curve) (π : ℝ) (p : Path N) : ℝ :=
  F.D (π*p.a₀) - F.D π + ∑ k,
    (p.edge k).da * average (F.scaled π) (p.edge k).d₀ (p.edge k).d₁

/-- The interfering-input part of the edge bound, including the upper correction. -/
def cross (F : Curve) (π : ℝ) (p : Path N) : ℝ :=
  F.D (π*p.c₀) + ∑ k,
    ((p.edge k).W * average (F.scaled π) (p.edge k).s₀ (p.edge k).s₁ -
     (p.edge k).K * average (F.scaled π) (p.edge k).u₀ (p.edge k).u₁)

/-- The path tail A integrates to the own-input part, including the negative
ramp from subtracting the outgoing deficit. -/
theorem own_represents (F : Curve) (hc : c ∈ Ico 0 1) (hπ : 0 < π) (hp : π ≤ c)
    {p : Path N} (hr : OwnRange p π c) (hν : ν (Ioc 0 c) ≠ ∞)
    (hF : ∀ η ∈ Icc 0 c, F.slope η = ν.real (Ioc 0 η)) :
    Represents ν c (own F π p) (fun τ => π * p.A (τ/π)) := by
  have h₀ := F.ramp hc hπ hr.1 hν hF
  have h₁ := F.ramp hc hπ (a := 1) (by rw [mul_one]; exact ⟨hπ.le, hp⟩) hν hF
  rw [mul_one] at h₁
  have he (k : Fin N) := (average_represents hc.2 hπ (hr.2 k).1 (hr.2 k).2
    F.slope_cont hν hF).mul (p.edge k).da
  refine ((h₀.sub h₁).add (Represents.sum he)).congr ?_
  intro t _
  simp only [Path.A, Edge.aTerm, mul_sub, mul_add, Finset.mul_sum,
    mul_left_comm π]

/-- The path tail C integrates to the interfering-input part. -/
theorem cross_represents (F : Curve) (hc : c ∈ Ico 0 1) (hπ : 0 < π)
    {p : Path N} (hr : CrossRange p π c) (hν : ν (Ioc 0 c) ≠ ∞)
    (hF : ∀ η ∈ Icc 0 c, F.slope η = ν.real (Ioc 0 η)) :
    Represents ν c (cross F π p) (fun τ => π * p.C (τ/π)) := by
  have h₀ := F.ramp hc hπ hr.1 hν hF
  have he (k : Fin N) := ((average_represents hc.2 hπ (hr.2 k).1 (hr.2 k).2.1
    F.slope_cont hν hF).mul (p.edge k).W).sub
    ((average_represents hc.2 hπ (hr.2 k).2.2.1 (hr.2 k).2.2.2
      F.slope_cont hν hF).mul (p.edge k).K)
  refine (h₀.add (Represents.sum he)).congr ?_
  intro t _
  simp only [Path.C, Edge.cTerm, mul_sub, mul_add, Finset.mul_sum,
    mul_left_comm π]

variable {N' L' : ℕ}

/-- The column of one transmitter combines its own terms at one receiver
and cross terms at the other. The two mixtures may have different sizes.
This is the scalar conclusion obtained directly from (61), with the
cutoff expressed in the original observation coordinate. -/
theorem column_nonneg (F : Curve) (hc : c ∈ Ico 0 1) (hπ : 0 < π) (hp : π ≤ c)
    (m : Mixture L N) (n : Mixture L' N') (hm : m.Bounded) (hn : n.Bounded)
    (ha : ∀ i, OwnRange (m.path i) π c) (hb : ∀ i, CrossRange (n.path i) π c)
    (ht : ∀ ξ ∈ Ioc (0 : ℝ) 1, 0 ≤ m.A ξ + n.C ξ) :
    0 ≤ (∑ i, m.weight i * own F π (m.path i)) +
        (∑ i, n.weight i * cross F π (n.path i)) := by
  obtain ⟨ν, hν, hF⟩ := exists_initial_mass hc F.mono F.slope_cont F.slope_zero
  have ra := Represents.sum fun i => (own_represents F hc hπ hp (ha i) hν hF).mul (m.weight i)
  have rb := Represents.sum fun i => (cross_represents F hc hπ (hb i) hν hF).mul (n.weight i)
  have hr := ra.add rb
  rw [hr.2]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
  have h : 0 ≤ m.A (τ/π) + n.C (τ/π) := by
    rcases le_or_gt (τ/π) 1 with hx | hx
    · exact ht _ ⟨div_pos hτ.1 hπ,hx⟩
    · rw [Mixture.C_above hn hx, add_zero]
      exact Mixture.A_above hm hx
  simpa only [Pi.zero_apply, Mixture.A, Mixture.C, mul_add, Finset.mul_sum, mul_left_comm π] using
    mul_nonneg hπ.le h

/-- The full right hand side of the path inequality (59), before subtracting
the outgoing deficit. F is the intended input and G the interferer. -/
def pathBound (F G : Curve) (π ρ : ℝ) (p : Path N) : ℝ :=
  F.D (π*p.a₀) + G.D (ρ*p.c₀) + ∑ k,
    ((p.edge k).da * average (F.scaled π) (p.edge k).d₀ (p.edge k).d₁ +
     (p.edge k).W * average (G.scaled ρ) (p.edge k).s₀ (p.edge k).s₁ -
     (p.edge k).K * average (G.scaled ρ) (p.edge k).u₀ (p.edge k).u₁)

theorem pathBound_split (F G : Curve) (π ρ : ℝ) (p : Path N) :
    pathBound F G π ρ p - F.D π = own F π p + cross G ρ p := by
  simp only [pathBound, own, cross, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

theorem mixture_le (F G : Curve) (π ρ : ℝ) (m : Mixture L N) {E : ℝ}
    (h : ∀ i, pathBound F G π ρ (m.path i) ≤ E) :
    (∑ i, m.weight i * own F π (m.path i)) +
    (∑ i, m.weight i * cross G ρ (m.path i)) ≤ E - F.D π := by
  rw [← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ i, m.weight i * (E - F.D π) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_add, ← pathBound_split]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right (h i) _) (m.nonneg i)
    _ = _ := by rw [← Finset.sum_mul, m.normalized, one_mul]

/-- From the two real path inequalities (59) and the finite-mixture test
(61) to the sum-deficit inequality. No symmetry of the two receivers or
their comparison lists is required. The observation cutoffs only control
the scalar levels. Deriving (59) from a matrix observation is separate. -/
theorem sum_deficit_of_paths (F G : Curve) {π₁ π₂ E₁ E₂ : ℝ}
    (hc : c ∈ Ico 0 1) (h₁ : 0 < π₁) (h₂ : 0 < π₂) (p₁ : π₁ ≤ c) (p₂ : π₂ ≤ c)
    (m : Mixture L N) (n : Mixture L' N') (hm : m.Bounded) (hn : n.Bounded)
    (ma : ∀ i, OwnRange (m.path i) π₁ c) (mb : ∀ i, CrossRange (m.path i) π₂ c)
    (na : ∀ i, OwnRange (n.path i) π₂ c) (nb : ∀ i, CrossRange (n.path i) π₁ c)
    (he₁ : ∀ i, pathBound F G π₁ π₂ (m.path i) ≤ E₁)
    (he₂ : ∀ i, pathBound G F π₂ π₁ (n.path i) ≤ E₂)
    (ht₁ : ∀ ξ ∈ Ioc (0 : ℝ) 1, 0 ≤ m.A ξ + n.C ξ)
    (ht₂ : ∀ ξ ∈ Ioc (0 : ℝ) 1, 0 ≤ n.A ξ + m.C ξ) :
    F.D π₁ + G.D π₂ ≤ E₁ + E₂ := by
  have cm := column_nonneg F hc h₁ p₁ m n hm hn ma nb ht₁
  have cn := column_nonneg G hc h₂ p₂ n m hn hm na mb ht₂
  linarith only [cm, cn, mixture_le F G π₁ π₂ m he₁, mixture_le G F π₂ π₁ n he₂]


open Topology
/-! ## Identifying the averages in the matrix path comparison -/

/-- The normalized deficit whose derivative is used in the edge integrals. -/
def Curve.normalized (F : Curve) (π ξ : ℝ) := F.D (π*ξ)

theorem Curve.right (F : Curve) {t : ℝ} (ht : t ∈ Ico 0 1) :
    HasDerivWithinAt F.D (F.slope t) (Ici 0) t := by
  rcases ht.1.eq_or_lt with h | h
  · subst t
    have hs : Ioo (0 : ℝ) 1 ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT zero_lt_one
    apply hasDerivWithinAt_Ici_of_tendsto_deriv
      (fun z hz => (F.deriv z hz).differentiableAt.differentiableWithinAt)
      ((F.cont 0 ht).mono Ioo_subset_Ico_self) hs
    have htend := ((F.slope_cont 0 ht).mono Ioo_subset_Ico_self).tendsto
    rw [nhdsWithin_Ioo_eq_nhdsGT zero_lt_one] at htend
    refine htend.congr' ?_
    filter_upwards [hs] with z hz
    exact (F.deriv z hz).deriv.symm
  · exact (F.deriv t ⟨h,ht.2⟩).hasDerivWithinAt

/-- Chain rule on the nonnegative ray, including the right derivative at zero. -/
theorem Curve.scaled_eq_profile (F : Curve) (hπ : 0 < π) {t : ℝ} (ht : π*t ∈ Ico 0 1) :
    F.scaled π t = PathIntegral.profile (F.normalized π) t := by
  have h : HasDerivWithinAt (fun z => π*z) π (Ici 0) t := by
    simpa only [mul_one, id_eq] using (hasDerivWithinAt_id t (Ici (0 : ℝ))).const_mul π
  have hmap : MapsTo (fun z => π*z) (Ici 0) (Ici 0) := fun _ hz => mul_nonneg hπ.le hz
  have ht0 : t ∈ Ici (0 : ℝ) := nonneg_of_mul_nonneg_right ht.1 hπ
  exact ((F.right ht).scomp t h hmap).derivWithin (uniqueDiffOn_Ici _ _ ht0) |>.symm

theorem Curve.average_eq (F : Curve) (hc : c < 1) (hπ : 0 < π)
    (hu : π*u ∈ Icc 0 c) (hv : π*v ∈ Icc 0 c) :
    average (F.scaled π) u v =
    PathIntegral.average (PathIntegral.profile (F.normalized π)) u v := by
  unfold average PathIntegral.average
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro t ht
  apply F.scaled_eq_profile hπ
  have he : π * level u v t = level (π*u) (π*v) t := by unfold level; ring
  rw [he]
  exact Icc_subset_Ico_right hc (level_mem hu hv ht)

theorem pathBound_eq_payoff (F G : Curve) {π₁ π₂ : ℝ} (hc : c < 1)
    (h₁ : 0 < π₁) (h₂ : 0 < π₂) (p : Path N) (ha : OwnRange p π₁ c)
    (hb : CrossRange p π₂ c) :
    pathBound F G π₁ π₂ p =
      PathIntegral.pathPayoff (F.normalized π₁) (G.normalized π₂) p := by
  unfold pathBound PathIntegral.pathPayoff
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => ?_)
  rw [F.average_eq hc h₁ (ha.2 i).1 (ha.2 i).2,
    G.average_eq hc h₂ (hb.2 i).1 (hb.2 i).2.1,
    G.average_eq hc h₂ (hb.2 i).2.2.1 (hb.2 i).2.2.2]
  rfl

theorem mixture_payoff_eq (F G : Curve) {π₁ π₂ : ℝ} (hc : c < 1)
    (h₁ : 0 < π₁) (h₂ : 0 < π₂) (m : Mixture L N)
    (ha : ∀ i, OwnRange (m.path i) π₁ c) (hb : ∀ i, CrossRange (m.path i) π₂ c) :
    PathIntegral.mixturePayoff (F.normalized π₁) (G.normalized π₂) m - F.D π₁ =
    (∑ i, m.weight i * own F π₁ (m.path i)) +
    (∑ i, m.weight i * cross G π₂ (m.path i)) := by
  have hsum : (∑ i, m.weight i * F.D π₁) = F.D π₁ := by
    rw [← Finset.sum_mul, m.normalized, one_mul]
  unfold PathIntegral.mixturePayoff
  rw [← hsum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← pathBound_eq_payoff F G hc h₁ h₂ _ (ha i) (hb i), ← mul_sub, pathBound_split, mul_add]

/-! ## The decoded path libraries -/

section Decoded

variable {C : PathData.Corner} {p : PathData.Path} {κ : ℝ}
open TIN.PathCheck (phys vertex ValidPath phys_nonneg)

/-- Every decoded first diagonal is at most the terminal first diagonal.
This uses all edge inequalities in the integer certificate. -/
theorem diag_le_x (hp : ValidPath C p) {k : ℕ} (hk : k ≤ 66) :
    phys C (vertex C p.rows k).a ≤ phys C C.x := by
  have h (j : ℕ) (hj : k ≤ j) (hj' : j ≤ 66) :
      phys C (vertex C p.rows k).a ≤ phys C (vertex C p.rows j).a := by
    induction j, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ i _ ih =>
      exact (ih (Nat.le_of_succ_le hj')).trans (hp.edges i hj').strict.le
  have h66 := h 66 hk le_rfl
  rw [hp.endpoint] at h66
  exact h66

theorem decoded_own (hp : ValidPath C p) (hπ : 0 < π)
    (hmax : π * phys C C.x ≤ c) :
    OwnRange ((TIN.Mixture.decodePath C p).scale κ) π c := by
  have ha {k : ℕ} (hk : k ≤ 66) (n : ℕ) (hn : phys C n ≤ phys C (vertex C p.rows k).a) :
      π * phys C n ∈ Icc 0 c :=
    ⟨mul_nonneg hπ.le (phys_nonneg _ _),
      (mul_le_mul_of_nonneg_left (hn.trans (diag_le_x hp hk)) hπ.le).trans hmax⟩
  have hd (k : ℕ) (hk : k ≤ 66) : π * phys C (vertex C p.rows k).d ∈ Icc 0 c :=
    ha hk _ (sub_nonneg.mp (TIN.Edges.psd_iff_minors.mp (hp.nodes k hk).bounds.lower).1)
  exact ⟨ha (Nat.zero_le 66) _ le_rfl,
    fun k => ⟨hd k.val k.isLt.le, hd (k.val+1) k.isLt⟩⟩

theorem decoded_cross (hp : ValidPath C p) (hπ : 0 < π)
    (hmax : π ≤ c) (hk : κ ∈ Icc (0 : ℝ) 1) :
    CrossRange ((TIN.Mixture.decodePath C p).scale κ) π c := by
  have h (n : ℕ) (hn : phys C n ≤ 1) : π * (κ * phys C n) ∈ Icc 0 c :=
    ⟨mul_nonneg hπ.le (mul_nonneg hk.1 (phys_nonneg _ _)),
      (mul_le_of_le_one_right hπ.le
        ((mul_le_of_le_one_right hk.1 hn).trans hk.2)).trans hmax⟩
  have hb := TIN.Mixture.path_bounded hp
  refine ⟨h _ hb.1, ?_⟩
  intro i
  obtain ⟨_, hs, hs', hu, hu'⟩ := hb.2 i
  exact ⟨h _ hs, h _ hs', h _ hu, h _ hu'⟩

theorem decoded_bounded (hp : ValidPath C p) (hk : κ ∈ Icc (0 : ℝ) 1) :
    ((TIN.Mixture.decodePath C p).scale κ).Bounded := by
  have h (t : ℝ) (ht : t ≤ 1) : κ*t ≤ 1 := (mul_le_of_le_one_right hk.1 ht).trans hk.2
  have hb := TIN.Mixture.path_bounded hp
  refine ⟨h _ hb.1, ?_⟩
  intro i
  obtain ⟨hd, hs, hs', hu, hu'⟩ := hb.2 i
  exact ⟨hd, h _ hs, h _ hs', h _ hu, h _ hu'⟩

end Decoded

/-- The joint matrix calculus for the indicated normalized input curves,
diagonal identity and terminal comparison to the physical deficit E.
These are the remaining analytic inputs to the decoded receiver proof. -/
def Receiver (F G : Curve) (π₁ π₂ κ : ℝ) (C : PathData.Corner) (E : ℝ) : Prop :=
  ∃ (J : ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ → PathIntegral.Gradient),
    PathIntegral.Calculus (1/π₁) (1/π₂) J D
      (PathIntegral.profile (F.normalized π₁)) (PathIntegral.profile (G.normalized π₂)) ∧
    (∀ x ∈ Ico 0 (1/π₁), ∀ y ∈ Ico 0 (1/π₂),
      J x 0 y = F.normalized π₁ x + G.normalized π₂ y) ∧
    PathIntegral.scaledEndpoint J C κ ≤ E

variable {C : PathData.Corner} {total : ℕ} {ps : List PathData.Path}
  {π₁ π₂ κ₁ κ₂ δ E₁ E₂ : ℝ}

theorem Receiver.bound {F G : Curve} (h : Receiver F G π₁ π₂ κ₁ C E₁)
    (hm : PathCheck.Mixture C total ps) (hk : κ₁ ∈ Icc (0 : ℝ) 1)
    (hl : PathCheck.phys C C.L ≤ 1/π₁) :
    PathIntegral.mixturePayoff (F.normalized π₁) (G.normalized π₂)
      ((TIN.Mixture.fromLibrary hm).scale κ₁) ≤ E₁ := by
  obtain ⟨J, D, hcal, hdiag, he⟩ := h
  exact (PathIntegral.mixture_bound hm hk hl hcal hdiag).trans he

/-- A pair of decoded matrix comparisons and nonnegative physical columns
give the sum-deficit inequality. The two different receiver scalings are
carried through the same integer library. -/
theorem library_deficit (F G : Curve) (hm : PathCheck.Mixture C total ps)
    (hc : c ∈ Ico 0 1) (h₁ : 0 < π₁) (h₂ : 0 < π₂)
    (p₁ : π₁ ≤ c) (p₂ : π₂ ≤ c)
    (hx₁ : π₁ * PathCheck.phys C C.x ≤ c) (hx₂ : π₂ * PathCheck.phys C C.x ≤ c)
    (hk₁ : κ₁ ∈ Icc (0 : ℝ) 1) (hk₂ : κ₂ ∈ Icc (0 : ℝ) 1)
    (hl₁ : PathCheck.phys C C.L ≤ 1/π₁) (hl₂ : PathCheck.phys C C.L ≤ 1/π₂)
    (hcol : BothColumns (TIN.Mixture.fromLibrary hm) δ κ₁ κ₂)
    (hr₁ : Receiver F G π₁ π₂ κ₁ C E₁) (hr₂ : Receiver G F π₂ π₁ κ₂ C E₂) :
    F.D π₁ + G.D π₂ ≤ E₁ + E₂ := by
  let m := (TIN.Mixture.fromLibrary hm).scale κ₁
  let n := (TIN.Mixture.fromLibrary hm).scale κ₂
  have hp (i : Fin 15) := hm.paths _ (ps.get_mem (i.cast hm.size.symm))
  have bm : m.Bounded := fun i => decoded_bounded (hp i) hk₁
  have bn : n.Bounded := fun i => decoded_bounded (hp i) hk₂
  have ma (i : Fin 15) : OwnRange (m.path i) π₁ c := decoded_own (hp i) h₁ hx₁
  have mb (i : Fin 15) : CrossRange (m.path i) π₂ c := decoded_cross (hp i) h₂ p₂ hk₁
  have na (i : Fin 15) : OwnRange (n.path i) π₂ c := decoded_own (hp i) h₂ hx₂
  have nb (i : Fin 15) : CrossRange (n.path i) π₁ c := decoded_cross (hp i) h₁ p₁ hk₂
  have cm := column_nonneg F hc h₁ p₁ m n bm bn ma nb (fun t ht => (hcol t ht.1).1.1)
  have cn := column_nonneg G hc h₂ p₂ n m bn bm na mb (fun t ht => (hcol t ht.1).2.1)
  have ha := mixture_payoff_eq F G hc.2 h₁ h₂ m ma mb
  have hb := mixture_payoff_eq G F hc.2 h₂ h₁ n na nb
  have em : PathIntegral.mixturePayoff (F.normalized π₁) (G.normalized π₂) m ≤ E₁ :=
    hr₁.bound hm hk₁ hl₁
  have en : PathIntegral.mixturePayoff (G.normalized π₂) (F.normalized π₁) n ≤ E₂ :=
    hr₂.bound hm hk₂ hl₂
  linarith only [ha, hb, em, en, cm, cn]

variable {P₀ g₀ P₁ P₂ q₁ q₂ : ℝ}

/-- The two physical receiver comparisons. Each argument π comes from the
outgoing gain of its transmitter, while κ is indexed by the receiver. -/
def ChannelRows (C : PathData.Corner) (g₀ P₁ P₂ q₁ q₂ : ℝ)
    (F G : Curve) (E₁ E₂ : ℝ) : Prop :=
  Receiver F G (fraction (q₁*P₁)) (fraction (q₂*P₂)) (kappa g₀ P₁ q₁ P₂ q₂) C E₁ ∧
  Receiver G F (fraction (q₂*P₂)) (fraction (q₁*P₁)) (kappa g₀ P₂ q₂ P₁ q₁) C E₂

/-- Only positive outgoing gains are used here. The Z-channel alternatives
in Transfer require their separate single-user argument. -/
theorem transfer_deficit (F G : Curve) (hm : PathCheck.Mixture C total ps)
    (htr : Transfer (TIN.Mixture.fromLibrary hm) δ P₀ g₀ P₁ P₂ q₁ q₂)
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hl : PathCheck.phys C C.L = 1/fraction (P₀*g₀^2))
    (hx : 1 < PathCheck.phys C C.x)
    (hcut : fraction (P₀*g₀^2) * PathCheck.phys C C.x < 1)
    (hr : ChannelRows C g₀ P₁ P₂ q₁ q₂ F G E₁ E₂) :
    F.D (fraction (q₁*P₁)) + G.D (fraction (q₂*P₂)) ≤ E₁ + E₂ := by
  rcases htr with h | h | ⟨_, _, e₁, e₂, hcol⟩
  · exact (hq₁.ne' h.1).elim
  · exact (hq₂.ne' h.1).elim
  obtain ⟨hk₁, hu₁, h₁, hp₁, hL₁, _⟩ := e₁
  obtain ⟨hk₂, hu₂, h₂, hp₂, hL₂, _⟩ := e₂
  have hπ := h₁.trans_le hp₁
  have hc := le_mul_of_one_le_right hπ.le hx.le
  exact library_deficit F G hm ⟨hπ.le.trans hc,hcut⟩ h₁ h₂
    (hp₁.trans hc) (hp₂.trans hc)
    (mul_le_mul_of_nonneg_right hp₁ (zero_le_one.trans hx.le))
    (mul_le_mul_of_nonneg_right hp₂ (zero_le_one.trans hx.le))
    ⟨hk₁.le,hu₁⟩ ⟨hk₂.le,hu₂⟩ (hl.le.trans hL₁) (hl.le.trans hL₂)
    hcol hr.1 hr.2

/-- First physical box: the certificate sample correspondence, the two
matrix calculus packages in ChannelRows, and positive gains suffice.
The path averages, scalar Fubini argument, cutoff and all finite geometry
have been discharged. -/
theorem deficit5813 (F G : Curve) (hs : Interpolation.Samples5813)
    (hb : Box 1 0.5813 P₁ P₂ q₁ q₂) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hr : ChannelRows PathData.corner5813 0.5813 P₁ P₂ q₁ q₂ F G E₁ E₂) :
    F.D (fraction (q₁*P₁)) + G.D (fraction (q₂*P₂)) ≤ E₁ + E₂ := by
  refine transfer_deficit F G PathCheck.mixture5813 (Interpolation.transfer5813 hs hb)
    hq₁ hq₂ ?_ ?_ ?_ hr
  all_goals norm_num [PathCheck.phys, PathData.corner5813, PathCheck.unitDen,
    PathCheck.grid, fraction]

/-- Second physical box, with the same analytic assumptions, using its
own library and transfer theorem. -/
theorem deficit3821 (F G : Curve) (hs : Interpolation.Samples3821)
    (hb : Box 10 0.3821 P₁ P₂ q₁ q₂) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hr : ChannelRows PathData.corner3821 0.3821 P₁ P₂ q₁ q₂ F G E₁ E₂) :
    F.D (fraction (q₁*P₁)) + G.D (fraction (q₂*P₂)) ≤ E₁ + E₂ := by
  refine transfer_deficit F G PathCheck.mixture3821 (Interpolation.transfer3821 hs hb)
    hq₁ hq₂ ?_ ?_ ?_ hr
  all_goals norm_num [PathCheck.phys, PathData.corner3821, PathCheck.unitDen,
    PathCheck.grid, fraction]

end

end TIN.Profiles
