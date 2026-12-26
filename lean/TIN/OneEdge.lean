import TIN.GeneralPath

/-!
# The chord as a single edge of the matrix comparison

The lower input level runs from one down to zero. The upper interference
level runs in the other direction. Their respective averages are the two
disturbance deficits. The remaining term is a constant level at zero.
-/

namespace TIN.OneEdge
noncomputable section
open Set MeasureTheory ProbabilityTheory PathIntegral Scaling Deficits EntropyKL
open Profiles (Curve)
open PhysicalCode (Space)

variable {m t π ρ : ℝ}

/-- The two endpoints. Only the indices 0 and 1 are used. -/
def vertex (x y : ℝ) : ℕ → Vertex
  | 0 => ⟨1, 0, 0, 1, 0, 0⟩
  | _ + 1 => ⟨x, Real.sqrt (x*y), y, 0, 0, 1⟩

theorem geometry (hm : 0 < m) (ht : 0 < t) (ht₁ : t < 1) :
    let x := (1 + m) / (m + t)
    let y := t / (m + t)
    let z := vertex x y
    (∀ k ≤ 1, Admissible (1 / fraction m) (z k)) ∧
    (∀ k < 1, (z k).a < (z (k+1)).a) ∧
    Edges.K (x - 1) (Real.sqrt (x*y)) y = t / (1 - t) := by
  intro x y z
  let p := m / (m + t)
  have hp : p < 1 := (div_lt_one (add_pos hm ht)).mpr (lt_add_of_pos_right _ ht)
  have hr : 0 < fraction m := by unfold fraction; positivity
  have hrp : fraction m < p := by
    unfold fraction p
    exact div_lt_div_of_pos_left hm (add_pos hm ht) (by linarith)
  have he : p / fraction m = x := by unfold x p fraction; field_simp
  have hy : 1 - p = y := by unfold y p; field_simp; ring
  have h := Edges.one_edge_geometry hr hrp hp
  dsimp only at h
  rw [he, hy] at h
  obtain ⟨hx, hl, h₀, h₁, _, hk⟩ := h
  refine ⟨?_, ?_, hk.trans (Edges.one_edge_coefficient hm ht ht₁).2⟩
  · intro k hle
    interval_cases k
    · exact ⟨h₀, hx.trans hl, zero_le_one, le_rfl, zero_le_one⟩
    · exact ⟨h₁, hl, le_rfl, le_rfl, le_rfl⟩
  intro k hlt
  interval_cases k
  exact hx

theorem unit_average (F : Curve) (hπ : 0 < π) (hπ' : π < 1) :
    average (profile (F.normalized π)) 0 1 = F.D π := by
  have h₀ : π * 0 ∈ Icc 0 π := by simpa using hπ.le
  have h₁ : π * 1 ∈ Icc 0 π := by simpa using hπ.le
  rw [← F.average_eq hπ' hπ h₀ h₁]
  change Profiles.average (fun z => π * F.slope (π * z)) 0 1 = _
  rw [Profiles.average_scale, mul_zero, mul_one,
    Profiles.average_from_zero, F.primitive ⟨hπ.le, hπ'⟩]

theorem reverse_average (f : ℝ → ℝ) : average f 1 0 = average f 0 1 := by
  simp only [PathIntegral.average, Edges.mix, mul_one, mul_zero, add_zero, zero_add,
    intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]

theorem zero_average (G : Curve) (hρ : 0 < ρ) :
    average (profile (G.normalized ρ)) 0 0 = 0 := by
  have h₀ : ρ * 0 ∈ Ico (0:ℝ) 1 := by simp
  simp only [PathIntegral.average, Edges.mix, mul_zero, add_zero, ← G.scaled_eq_profile hρ h₀,
    Curve.scaled, G.slope_zero]
  simp

/-- Exact evaluation of the complete right hand side of Proposition 4. -/
theorem evaluate (F G : Curve) (hm : 0 < m) (ht : 0 < t) (ht₁ : t < 1)
    (hρ : 0 < ρ) (hρ' : ρ < 1) :
    let x := (1 + m) / (m + t)
    let y := t / (m + t)
    GeneralPath.bound F G (fraction m) ρ (vertex x y) 1 =
      x * F.D (fraction m) - t / (1-t) * G.D ρ := by
  intro x y
  have hπ : 0 < fraction m := by unfold fraction; positivity
  have hπ' : fraction m < 1 :=
    (div_lt_one (add_pos one_pos hm)).mpr (lt_add_of_pos_left _ one_pos)
  have hk : Edges.K (x - 1) (Real.sqrt (x*y)) y = t / (1-t) :=
    (geometry hm ht ht₁).2.2
  simp only [GeneralPath.bound, Finset.sum_range_one, cost, combine, vertex, sub_zero,
    reverse_average, unit_average F hπ hπ', unit_average G hρ hρ', zero_average G hρ, hk]
  simp only [Curve.normalized, mul_one, mul_zero, G.D_zero]
  ring

variable {n : ℕ} {c : Channel} {g₁ g₂ : ℝ}
    {μ ν : Measure (Space n)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Proposition 4 on the two explicit vertices recovers the chord comparison.
The two gains can have either sign. No finite support hypothesis is needed. -/
theorem chord (hg₁ : g₁^2 = c.q₁) (hg₂ : g₂^2 = c.q₂)
    (hP : 0 < c.P₁) (hq : 0 < c.q₁) (hQ : 0 < c.P₂) (hr : 0 < c.q₂)
    (ht₁ : c.q₁ * c.B₁ < 1) (hn : 0 < n) (hx : Centered μ c.P₁) (hy : Centered ν c.P₂) :
    let e := channelBlock μ ν g₁ g₂
    let m := c.q₁ * c.P₁
    let t := c.q₁ * c.B₁
    (1 + m) / (m + t) * F₁ c n e - t / (1 - t) * F₂ c n e ≤ E₁ c n e := by
  intro e m t
  let F := GeneralCurve.curve hn hP hx
  let G := GeneralCurve.curve hn hQ hy
  let x := (1 + m) / (m + t)
  let y := t / (m + t)
  let z := vertex x y
  have hm : 0 < m := mul_pos hq hP
  have ht : 0 < t := mul_pos hq c.B₁_pos
  have hρ : 0 < fraction (c.q₂*c.P₂) := by unfold fraction; positivity
  have hρ' : fraction (c.q₂*c.P₂) < 1 :=
    (div_lt_one (by positivity : 0 < 1 + c.q₂ * c.P₂)).mpr (lt_add_of_pos_left _ one_pos)
  have hf : F.D (fraction (c.q₁*c.P₁)) = F₁ c n e := GeneralCurve.value_fraction hP hx hg₁
  have hh : G.D (fraction (c.q₂*c.P₂)) = F₂ c n e := GeneralCurve.value_fraction hQ hy hg₂
  have hterm : x = 1 / (fraction m + rho c.P₁ c.q₁ c.P₂ c.q₂) := by
    change (1 + m) / (m + t) = 1 / (m/(1+m) + t/(1+m))
    rw [← add_div, one_div, inv_div]
  have hc : y = rho c.P₁ c.q₁ c.P₂ c.q₂ * x := by
    change t / (m + t) = t/(1+m) * ((1+m)/(m+t))
    field_simp
  obtain ⟨hz, ha, _⟩ := geometry hm ht ht₁
  have h := GeneralPath.of_curves (F := F) (G := G) hn hP hq hQ hr hg₂ hx hy rfl rfl z 1
    hz ha rfl (show 0 < x by unfold x; positivity) hterm.le hc rfl
  rw [← hf, ← hh]
  exact (evaluate F G hm ht ht₁ hρ hρ').symm.le.trans h

end
end TIN.OneEdge
