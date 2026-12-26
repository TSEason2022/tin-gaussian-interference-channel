import TIN.RateBound
import TIN.CertifiedTails
import TIN.PhysicalDiagonal

/-!
# The operational model with arbitrary signs

The two signs can be chosen independently. Capacity is a supremum over
finite deterministic two-user codes with measurable decisions. The block
entropy class, the decoder and the input budgets all refer to the same law.
-/
namespace TIN.Operational
open Deficits Encoding PhysicalCode TimeDivision Regions
noncomputable section

def gain (negative : Bool) (q : ℝ) : ℝ :=
  if negative then -Real.sqrt q else Real.sqrt q

theorem gain_sq (s : Bool) {q : ℝ} (hq : 0 ≤ q) : gain s q ^ 2 = q := by
  cases s <;> simp [gain, Real.sq_sqrt hq]

/-- The max operations merely extend the signature to negative power or
squared-gain arguments, never used in a channel theorem. -/
def family (a b : Bool) : Family := fun q t P Q =>
  experiment ⟨max P 0, max Q 0, max q 0, max t 0, le_max_right .., le_max_right ..,
      le_max_right .., le_max_right ..⟩ (gain a q) (gain b t)

def sumCapacity (a b : Bool) : Model.Bound := capacity (family a b)

variable {c : Channel} {u v q t P Q g₁ g₂ : ℝ}

theorem physical (a b : Bool) (c : Channel) :
    family a b c.q₁ c.q₂ c.P₁ c.P₂ =
      experiment c (gain a c.q₁) (gain b c.q₂) := by
  unfold family
  simp only [max_eq_left c.hp₁, max_eq_left c.hp₂, max_eq_left c.hq₁, max_eq_left c.hq₂]

theorem capacity_is_lub (a b : Bool) (c : Channel) :
    IsLUB (rates (experiment c (gain a c.q₁) (gain b c.q₂)) c.P₁ c.P₂)
      (sumCapacity a b c.q₁ c.q₂ c.P₁ c.P₂) := by
  unfold sumCapacity capacity
  rw [physical a b c]
  exact RateBound.physical_capacity (gain_sq a c.hq₁) (gain_sq b c.hq₂)

theorem axis_paths (c : Channel) (g₁ g₂ : ℝ) (hz : c.q₁ = 0 ∨ c.q₂ = 0) :
    Paths c g₁ g₂ := by
  intro n hn μ ν hμ hν hq ht
  exact (hz.elim hq.ne' ht.ne').elim

def ratesFor (c : Channel) (g₁ g₂ : ℝ) :=
  rates (experiment c g₁ g₂) c.P₁ c.P₂

/-- A strict two-mode gain precludes TIN optimality independently of any
regularity or entropy-comparison theory. -/
theorem strict_of_sharing (hg₁ : g₁^2 = c.q₁) (hg₂ : g₂^2 = c.q₂)
    (hs : Model.Sharing c (ratesFor c g₁ g₂))
    (hi : Support.Improvable c.q₁ c.q₂ c.P₁ c.P₂) :
    c.rate < sSup (ratesFor c g₁ g₂) := by
  obtain ⟨a,x,y,s,t,ha,hb,hx,hy,hs',ht,hp,hq,hi⟩ := hi
  have h := Model.upper (RateBound.physical_capacity hg₁ hg₂)
    (hs a x y s t ha hb hx hy hs' ht hp hq)
  simp only [Support.twiceRate_eq] at hi
  change tinRate c.q₁ c.q₂ c.P₁ c.P₂ < sSup (rates (experiment c g₁ g₂) c.P₁ c.P₂)
  linarith only [h,hi]

theorem capacity_of_sharing (hg₁ : g₁^2 = c.q₁) (hg₂ : g₂^2 = c.q₂)
    (hs : Model.Sharing c (ratesFor c g₁ g₂))
    (hu : ∀ n e, 0 < n → Full c g₁ g₂ n e → e.sumI ≤ n * c.rate) :
    sSup (ratesFor c g₁ g₂) = c.rate := by
  have h := hs (1/2) c.P₁ c.P₂ c.P₁ c.P₂ (by norm_num) (by norm_num)
    c.hp₁ c.hp₂ c.hp₁ c.hp₂ (by ring) (by ring)
  rw [← add_mul, add_sub_cancel, one_mul] at h
  have hl := RateBound.physical_capacity hg₁ hg₂
  exact le_antisymm (hl.2 (RateBound.full_upper hg₁ hg₂ hu)) (Model.upper hl h)

/-- An axis fibre needs no positive-gain interpolation. -/
theorem axis_pair (a b : Bool) (hz : u = 0 ∨ v = 0)
    (hs : ∀ ⦃q t P Q⦄ (hc : Compatible u v q t P Q),
      Model.Sharing (Model.channel hc) (ratesFor (Model.channel hc) (gain a q) (gain b t))) :
    OnPair (family a b) u v := by
  intro q t P Q hc
  let d := Model.channel hc
  have hz' : d.q₁ = 0 ∨ d.q₂ = 0 :=
    hz.imp (zero_gain_iff hc).mp (zero_gain_iff (swap hc)).mp
  rw [show family a b q t P Q = experiment d (gain a q) (gain b t) from physical a b d]
  exact RateBound.of_paths (gain_sq a hc.hq₁) (gain_sq b hc.hq₂)
    (axis_paths d _ _ hz') (hs hc)

end
end TIN.Operational
