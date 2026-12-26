import TIN.Operational
import TIN.CodeAchieve

/-!
# Operational consequences with both coding directions proved

The signs are chosen independently. Neither the impossibility results
nor the axis equivalences appeal to the interpolating family of Appendix A.
-/

namespace TIN.Operational
open Deficits Encoding PhysicalCode TimeDivision Regions
open Filter
open scoped Topology
noncomputable section

variable {c : Channel} {g₁ g₂ u v q t P Q : ℝ}

theorem actual_laws (hg₁ : g₁^2 = c.q₁) (hg₂ : g₂^2 = c.q₂)
    (hp : 0 < c.P₁) (hq : 0 < c.P₂) (h : Paths c g₁ g₂) :
    Laws c (experiment c g₁ g₂) :=
  RateBound.of_paths hg₁ hg₂ h (CodeAchieve.sharing hg₁ hg₂ hp hq)

theorem achieves_tin (hg₁ : g₁^2 = c.q₁) (hg₂ : g₂^2 = c.q₂)
    (hp : 0 < c.P₁) (hq : 0 < c.P₂) :
    c.rate ≤ sSup (ratesFor c g₁ g₂) := by
  have h := CodeAchieve.sharing hg₁ hg₂ hp hq (1/2) c.P₁ c.P₂ c.P₁ c.P₂ (by norm_num) (by norm_num)
    c.hp₁ c.hp₂ c.hp₁ c.hp₂ (by ring) (by ring)
  rw [← add_mul, add_sub_cancel, one_mul] at h
  exact Model.upper (RateBound.physical_capacity hg₁ hg₂) h

theorem axis_capacity (hg₁ : g₁^2 = c.q₁) (hg₂ : g₂^2 = c.q₂)
    (hp : 0 < c.P₁) (hq : 0 < c.P₂) (hz : c.q₁ = 0 ∨ c.q₂ = 0)
    (hw : c.q₁ + c.q₂ ≤ 1) : sSup (ratesFor c g₁ g₂) = c.rate :=
  le_antisymm (RateBound.axis_capacity_le hg₁ hg₂ hz hw)
    (achieves_tin hg₁ hg₂ hp hq)

theorem axes (a b : Bool) (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : u = 0 ∨ v = 0) :
    (Every (Model.Optimal (sumCapacity a b)) u v ↔ max u v ≤ 1) ∧
    (SomeChannel (Model.Optimal (sumCapacity a b)) u v ↔ max u v ≤ 1) ∧
    (Every (ByRows (family a b)) u v ↔ max u v ≤ 1) ∧
    (SomeChannel (ByRows (family a b)) u v ↔ max u v ≤ 1) :=
  Encoding.axis hu hv hz (axis_pair a b hz fun _ _ _ _ hc =>
    CodeAchieve.sharing (gain_sq a hc.hq₁) (gain_sq b hc.hq₂) hc.hP₁ hc.hP₂)

theorem strict (a b : Bool) (hc : Compatible u v q t P Q)
    (hi : Support.Improvable q t P Q) :
    tinRate q t P Q < sumCapacity a b q t P Q := by
  let d := Model.channel hc
  have hey := strict_of_sharing (c := d) (gain_sq a hc.hq₁) (gain_sq b hc.hq₂)
    (CodeAchieve.sharing (gain_sq a hc.hq₁) (gain_sq b hc.hq₂) hc.hP₁ hc.hP₂) hi
  unfold sumCapacity capacity
  rw [show family a b q t P Q = experiment d (gain a q) (gain b t) from physical a b d]
  exact hey

theorem outside_disk (a b : Bool) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hout : 1 < u^2 + v^2) :
    SomeChannel (fun q t P Q => tinRate q t P Q < sumCapacity a b q t P Q) u v := by
  obtain ⟨q,t,P,Q,hc,hi⟩ := (Projection.disk_dichotomy hu hv).2 (not_le.mpr hout)
  exact ⟨q,t,P,Q,hc,strict a b hc hi⟩

theorem exclusion (a b : Bool) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hout : ¬ Possible u v) :
    Every (fun q t P Q => tinRate q t P Q < sumCapacity a b q t P Q) u v :=
  fun _ _ _ _ hc => strict a b hc (Projection.excluded_improvement hu hv hout hc)

/-- The operational necessary condition for symmetric powers needs no
comparison principle for general inputs. -/
theorem gaussian_necessary (a b : Bool) (g : ℝ) :
    Symmetric.optimalPowers (sumCapacity a b) g ⊆ Threshold.gaussianPowers g := by
  rintro P ⟨hP, he⟩
  let d := Symmetric.channel g P hP
  refine ⟨hP, (Threshold.J_iff_not_improvable hP (sq_nonneg g)).mpr ?_⟩
  intro hi
  have hi' := strict_of_sharing (c := d) (gain_sq a d.hq₁) (gain_sq b d.hq₂)
    (CodeAchieve.sharing (gain_sq a d.hq₁) (gain_sq b d.hq₂) hP hP) hi
  have hh : sumCapacity a b d.q₁ d.q₂ d.P₁ d.P₂ = d.rate :=
    he.trans (Symmetric.rate_eq g hP).symm
  unfold sumCapacity capacity at hh
  rw [physical a b d] at hh
  exact hi'.ne' hh

theorem bounds_one (hg₁ : g₁^2 = c.q₁) (hg₂ : g₂^2 = c.q₂)
    (hp : 0 < c.P₁) (hq : 0 < c.P₂)
    (hb : Scaling.Box 1 0.5813 c.P₁ c.P₂ c.q₁ c.q₂)
    (hd : ∀ n e, 0 < n → Full c g₁ g₂ n e → Boxes.BlockData c n e PathData.corner5813 0.5813) :
    sSup (ratesFor c g₁ g₂) = c.rate :=
  capacity_of_sharing hg₁ hg₂ (CodeAchieve.sharing hg₁ hg₂ hp hq) fun n e hn he =>
    Boxes.block_one CertifiedTails.entries5813 hb (hd n e hn he)

theorem bounds_ten (hg₁ : g₁^2 = c.q₁) (hg₂ : g₂^2 = c.q₂)
    (hp : 0 < c.P₁) (hq : 0 < c.P₂)
    (hb : Scaling.Box 10 0.3821 c.P₁ c.P₂ c.q₁ c.q₂)
    (hd : ∀ n e, 0 < n → Full c g₁ g₂ n e → Boxes.BlockData c n e PathData.corner3821 0.3821) :
    sSup (ratesFor c g₁ g₂) = c.rate :=
  capacity_of_sharing hg₁ hg₂ (CodeAchieve.sharing hg₁ hg₂ hp hq) fun n e hn he =>
    Boxes.block_ten CertifiedTails.entries3821 hb (hd n e hn he)

end
end TIN.Operational
