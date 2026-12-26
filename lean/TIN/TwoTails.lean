import TIN.KernelEndpoint
import TIN.PhysicalTwo

/-!
# Exact tail cancellation for the two noise levels

The two receiver comparisons use opposite signed densities on the same
initial interval. We compute their pairings with the physical derivative
profiles and prove that every threshold has zero aggregate mass.
-/

namespace TIN.TwoTails
noncomputable section

open Set MeasureTheory ProbabilityTheory
open Deficits EntropyKL KernelDPI KernelCapacity CapacityTail KernelEndpoint
open TwoLevels TwoComparison
open PhysicalCode (Space)

variable {m q s g P L₂ : ℝ} {n k : ℕ}

/-- Common signed density magnitude after averaging the two comparisons. -/
def density (m q s : ℝ) := alpha (ratio m q) * ((m+s) / R m q 1)

theorem strength (hm : 0 < m) (hs : 0 < s) : m / (m+s) ∈ Ico (0:ℝ) 1 :=
  ⟨(div_pos hm (add_pos hm hs)).le, (div_lt_one (add_pos hm hs)).mpr
    (lt_add_of_pos_right _ hs)⟩

/-- At each receiver the diagonal column has density d, and the other
column has density −d, up to the auxiliary signal fraction. -/
def kernels {v : ℝ} (hv : v ∈ Ico (0:ℝ) 1) (d : ℝ)
    (i : Fin 2) (_ : Unit) (r : Fin 2) : MeasureTails.Kernel v :=
  bar ⟨hv.1, le_rfl⟩ (if i = r then d else -d)

theorem zero_tails {v : ℝ} (hv : v ∈ Ico (0:ℝ) 1) (d : ℝ)
    (r : Fin 2) {t : ℝ} (ht : 0 ≤ t) :
    (∑ i, ∑ l, (kernels hv d i l r).tail t) = 0 := by
  fin_cases r <;> simp [Fin.sum_univ_two, kernels, tail_bar hv.2 (show v ∈ Icc 0 v from ⟨hv.1, le_rfl⟩) _ ht]

theorem feasible {v : ℝ} (hv : v ∈ Ico (0:ℝ) 1) (d : ℝ) :
    Feasible (L := fun _ => Unit) (kernels hv d) (fun _ _ => 1) := by
  refine ⟨hv, fun _ _ => zero_le_one, fun _ => by simp, ?_⟩
  intro r t ht
  simpa only [one_mul] using (zero_tails hv d r ht.1.le).ge

/-- The physical derivative integrated up to the auxiliary strength is
the KL cost of the observation at noise level s, for either sign of g. -/
theorem integral_input {p : Fin k → ℝ} {x : Fin k → Space n}
    (hn : 0 < n) (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    (hx : Centered (MatrixKL.law p x) P) (hP : 0 < P) (hq : 0 < q)
    (hg : g^2 = q) (hs : 0 < s) :
    let m := q * P
    (∫ t in (0:ℝ)..m/(m+s), slope (MatrixKL.law p x) P t) =
      PhysicalTwo.input (MatrixKL.law p x) g m (m/(m+s)) := by
  intro m
  have : Nonempty (Fin k) := by by_contra! he; simp at h1
  have := MatrixKL.law_prob hp h1 x
  have hm : 0 < m := mul_pos hq hP
  let a := g / Real.sqrt s
  have ha : a^2 = q / s := by rw [div_pow, hg, Real.sq_sqrt hs.le]
  have hpow : a^2 * P = m/s := by rw [ha, div_mul_eq_mul_div]
  have he : Scaling.fraction (a^2 * P) = m/(m+s) := by
    rw [Scaling.fraction, hpow]
    field_simp
    ring
  have hd := deficit_fraction hp h1 hx hP (g := a) rfl
  rw [he, hpow] at hd
  have : IsProbabilityMeasure (noisy a (MatrixKL.law p x)) := by unfold noisy; infer_instance
  have hc := hx.noisy a
  rw [hpow] at hc
  have hle : noisy a (MatrixKL.law p x) ≤ volume := by
    unfold noisy
    exact conv_le_volume _ stdGaussian_le_volume
  have hv : 0 < 1 + m/s := by positivity
  have hkl := (klDiv_matched hv (hc.matched hv hle)).2
  rw [finrank_euclideanSpace_fin] at hkl
  rw [integral_slope hn hp h1 hx hP (strength hm hs), hd,
    PhysicalTwo.normalized_input _ g hm hs, entropy_stdGaussian, finrank_euclideanSpace_fin]
  exact hkl.symm

variable {c : Channel} {g₁ g₂ : ℝ}

/-- The two-level comparison gives precisely the two signed kernels
required by the operational tail theorem on finite input distributions. -/
theorem finite_rows (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    (hP : 0 < c.P₁) (hq : 0 < c.q₁) (hP' : c.P₂ = c.P₁) (hq' : c.q₂ = c.q₁)
    (hs : 1 ≤ s) (ht : c.q₁ * (c.q₁ * c.P₁ + s) < 1)
    (ha : admissible (c.q₁ * c.P₁) c.q₁ s L₂) :
    FiniteRows (L := fun _ => Unit) c g₁ g₂
      (kernels (strength (mul_pos hq hP) (zero_lt_one.trans_le hs))
        (density (c.q₁ * c.P₁) c.q₁ s)) := by
  intro n hn k l _ _ p r x y hp hp1 hr hr1 hx hy
  have := MatrixKL.law_prob hp hp1 x
  have := MatrixKL.law_prob hr hr1 y
  have : IsProbabilityMeasure (noisy g₁ (MatrixKL.law p x)) := by unfold noisy; infer_instance
  have : IsProbabilityMeasure (noisy g₂ (MatrixKL.law r y)) := by unfold noisy; infer_instance
  obtain ⟨hY₁, hY₂, hV₁, hV₂⟩ := channel_matched hg₁ hg₂ hx hy
  have hd := block_deficits (c := c) hY₁ hY₂ hV₁ hV₂
  rw [finrank_euclideanSpace_fin] at hd
  rw [hP'] at hy
  rw [hq'] at hg₂
  have hm := mul_pos hq hP
  have hs₀ := zero_lt_one.trans_le hs
  have hv := strength hm hs₀
  obtain ⟨U₁, h₁⟩ := PhysicalTwo.receiver hn hp hp1 hr hr1 hx hy hg₁ hg₂ hP hq hs
  obtain ⟨U₂, h₂⟩ := PhysicalTwo.receiver hn hr hr1 hp hp1 hy hx hg₂ hg₁ hP hq hs
  have hfirst := h₁.cancel hm hq hs ht ha
  have hsecond := h₂.cancel hm hq hs ht ha
  have hf := integral_input hn hp hp1 hx hP hq hg₁ hs₀
  have hh := integral_input hn hr hr1 hy hP hq hg₂ hs₀
  dsimp only at hf hh
  intro i _
  rw [Fin.sum_univ_two]
  have hbar := pair_bar hv.2 (show c.q₁*c.P₁/(c.q₁*c.P₁+s) ∈
    Icc 0 (c.q₁*c.P₁/(c.q₁*c.P₁+s)) from ⟨hv.1, le_rfl⟩)
  fin_cases i
  · simp [gap, kernels, column, hbar, hP', hf, hh, channelBlock, hd.1, hd.2.2.1,
      Channel.S₁, Channel.B₁, Channel.B₂, hq']
    unfold density
    have h := hfirst.1.trans hfirst.2
    unfold G at h
    linarith only [h]
  · simp [gap, kernels, column, hbar, hP', hf, hh, channelBlock, hd.2.1, hd.2.2.2,
      Channel.S₂, Channel.B₁, Channel.B₂, hq']
    unfold density
    have h := hsecond.1.trans hsecond.2
    unfold G at h
    linarith only [h]

/-- Inclusion of the two-level test in the kernel program. The one
comparison at each receiver is the prescribed average of the two levels.
Each column has zero tail, a stronger conclusion than feasibility. -/
theorem embedding (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    (hP : 0 < c.P₁) (hq : 0 < c.q₁) (hP' : c.P₂ = c.P₁) (hq' : c.q₂ = c.q₁)
    (hs : 1 ≤ s) (ht : c.q₁ * (c.q₁ * c.P₁ + s) < 1)
    (ha : admissible (c.q₁ * c.P₁) c.q₁ s L₂) :
    let m := c.q₁ * c.P₁
    let K := kernels (strength (mul_pos hq hP) (zero_lt_one.trans_le hs)) (density m c.q₁ s)
    FiniteRows (L := fun _ => Unit) c g₁ g₂ K ∧
    Feasible (L := fun _ => Unit) K (fun _ _ => 1) ∧
    ∀ r, ∀ t ∈ Ioo (0:ℝ) 1, (∑ i, ∑ l, (K i l r).tail t) = 0 :=
  ⟨finite_rows hg₁ hg₂ hP hq hP' hq' hs ht ha, feasible _ _,
    fun r _ ht => zero_tails _ _ r ht.1.le⟩

end
end TIN.TwoTails
