import TIN.Theorems

/-!
# Consequences of the two projections

The triangle criterion follows from the closed quarter disk. A sufficient
test containing the weighted comparisons has exactly their universal and
existential projections. The proof includes the coordinate axes.
-/

namespace TIN.ProjectionConsequences

open Deficits Encoding Operational Regions TimeDivision

noncomputable section

variable {a b : Bool} {u v q t P Q : ℝ} {C : Property}

/-- The same projection formulas hold on the whole closed first quadrant.
On the axes both regions reduce to the closed unit segments. -/
theorem classification (a b : Bool) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (Every (Model.Optimal (sumCapacity a b)) u v ↔ Disk u v) ∧
    (SomeChannel (Model.Optimal (sumCapacity a b)) u v ↔ Possible u v) ∧
    (Every (ByRows (family a b)) u v ↔ Disk u v) ∧
    (SomeChannel (ByRows (family a b)) u v ↔ Possible u v) := by
  by_cases h : u = 0 ∨ v = 0
  · obtain ⟨ha,hs,wa,ws⟩ := Theorems.axis a b hu hv h
    obtain ⟨he,hd⟩ := Regions.axes hu hv h
    have hp := hd.symm.trans he.symm
    exact ⟨ha.trans hd.symm,hs.trans hp,wa.trans hd.symm,ws.trans hp⟩
  · push Not at h
    have hu' := hu.lt_of_ne h.1.symm
    have hv' := hv.lt_of_ne h.2.symm
    obtain ⟨ha,hs,wa,ws⟩ := Theorems.theorem_one a b hu' hv'
    have he := (possible_pos hu' hv').symm
    exact ⟨ha,hs.trans he,wa,ws.trans he⟩

/-- Equation (4), including either zero cross gain and equality at the boundary. -/
theorem triangle (a b : Bool) (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u + v ≤ 1) :
    Every (Model.Optimal (sumCapacity a b)) u v ∧ Every (ByRows (family a b)) u v := by
  have hd : Disk u v := by
    unfold Disk
    nlinarith only [mul_nonneg hu hv, mul_nonneg (sub_nonneg.mpr h)
      (add_nonneg zero_le_one (add_nonneg hu hv))]
  have hc := classification a b hu hv
  exact ⟨hc.1.mpr hd,hc.2.2.1.mpr hd⟩

private theorem sign {g r : ℝ} (h : g ^ 2 = r) : ∃ s : Bool, gain s r = g := by
  subst r
  rcases le_total 0 g with hg | hg
  · exact ⟨false, by simp [gain, Real.sqrt_sq hg]⟩
  · exact ⟨true, by simp [gain, Real.sqrt_sq_eq_abs, abs_of_nonpos hg]⟩

/-- The triangle hypothesis in signed physical channel coordinates. -/
theorem triangle_physical {c : Channel} {g₁ g₂ : ℝ}
    (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    (hp : 0 < c.P₁) (hq : 0 < c.P₂) (h : |g₁| * c.B₁ + |g₂| * c.B₂ ≤ 1) :
    sSup (ratesFor c g₁ g₂) = c.rate := by
  obtain ⟨a,ha⟩ := sign hg₁
  obtain ⟨b,hb⟩ := sign hg₂
  have hc : Compatible (|g₁| * c.B₁) (|g₂| * c.B₂) c.q₁ c.q₂ c.P₁ c.P₂ :=
    ⟨c.hq₁,c.hq₂,hp,hq,by rw [← hg₁, Real.sqrt_sq_eq_abs]; rfl,
      by rw [← hg₂, Real.sqrt_sq_eq_abs]; rfl⟩
  have hh := (triangle a b (mul_nonneg (abs_nonneg _) c.B₁_pos.le)
    (mul_nonneg (abs_nonneg _) c.B₂_pos.le) h).1 hc
  unfold Model.Optimal sumCapacity capacity at hh
  rw [physical a b c,ha,hb] at hh
  exact hh

/-- Conditions on the proposed test are imposed only on physical channels. -/
structure Intermediate (a b : Bool) (C : Property) : Prop where
  covers : ∀ ⦃u v q t P Q⦄, Compatible u v q t P Q → ByRows (family a b) q t P Q → C q t P Q
  sound : ∀ ⦃u v q t P Q⦄, Compatible u v q t P Q → C q t P Q →
    Model.Optimal (sumCapacity a b) q t P Q

/-- Both boundaries in Figure 1 are invariant under every sufficient
extension of the weighted comparison test. -/
theorem same_boundaries (hc : Intermediate a b C) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (Every C u v ↔ Disk u v) ∧ (SomeChannel C u v ↔ Possible u v) := by
  obtain ⟨ha,hs,wa,ws⟩ := classification a b hu hv
  constructor
  · exact ⟨fun h => ha.mp fun _ _ _ _ x => hc.sound x (h x),
      fun hd _ _ _ _ x => hc.covers x (wa.mpr hd x)⟩
  · constructor
    · rintro ⟨q,t,P,Q,x,h⟩
      exact hs.mp ⟨q,t,P,Q,x,hc.sound x h⟩
    · intro hp
      obtain ⟨q,t,P,Q,x,h⟩ := ws.mpr hp
      exact ⟨q,t,P,Q,x,hc.covers x h⟩

/-- At a newly certified channel both reduced coordinates are positive.
The channel is TIN-optimal, but another channel with the very same
reduced pair has strictly larger sum capacity than its TIN rate. -/
theorem improvement_only_mixed (hc : Intermediate a b C)
    (h : Compatible u v q t P Q) (hpass : C q t P Q) (hnew : ¬ ByRows (family a b) q t P Q) :
    0 < u ∧ 0 < v ∧ 1 < u ^ 2 + v ^ 2 ∧
    (min u v < 1 ∨ max u v < Real.sqrt (Real.exp 1)) ∧
    sumCapacity a b q t P Q = tinRate q t P Q ∧
    SomeChannel (fun r s X Y => tinRate r s X Y < sumCapacity a b r s X Y) u v := by
  have hu : 0 ≤ u := by
    rw [← h.red₁]
    exact mul_nonneg (Real.sqrt_nonneg _) (add_nonneg zero_le_one (mul_nonneg h.hq₂ h.hP₂.le))
  have hv : 0 ≤ v := by
    rw [← h.red₂]
    exact mul_nonneg (Real.sqrt_nonneg _) (add_nonneg zero_le_one (mul_nonneg h.hq₁ h.hP₁.le))
  have hd : ¬ Disk u v := fun hd => hnew ((classification a b hu hv).2.2.1.mpr hd h)
  have hp := (same_boundaries hc hu hv).2.mp ⟨q,t,P,Q,h,hpass⟩
  obtain ⟨hu',hv',hs⟩ := hp.resolve_left hd
  exact ⟨hu',hv',not_le.mp hd,hs,hc.sound h hpass,Operational.outside_disk a b hu hv (not_le.mp hd)⟩

end
end TIN.ProjectionConsequences
