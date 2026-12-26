import TIN.Profiles
import TIN.GridCoverage
import TIN.Model

/-!
# Corollary 1 in the rate-set model

The positive-gain branch consumes the explicit path calculus for every full
block and the numerical entry bounds for that library. It requires no
weighted scalar comparison. In the axis branch we only use the corresponding
one-sided entropy identities and inequalities. No Gaussian coding law is
postulated as a Lean axiom.
-/

namespace TIN.Boxes

open Deficits Scaling Profiles

variable {c : Channel} {n : ℕ} {e : Block} {C : ℝ}

/-- The prerequisites at a block. At positive gains these identify the two
deficits with the two scalar observation profiles and provide the derivative
and endpoint data on the scaled matrix paths. -/
structure BlockData (c : Channel) (n : ℕ) (e : Block) (lib : PathData.Corner) (g : ℝ) : Prop where
  first : c.q₁ = 0 → c.q₂ < 1 → F₁ c n e = 0 ∧ 0 ≤ E₁ c n e ∧ F₂ c n e ≤ E₂ c n e
  second : c.q₂ = 0 → c.q₁ < 1 → F₂ c n e = 0 ∧ 0 ≤ E₂ c n e ∧ F₁ c n e ≤ E₁ c n e
  both : 0 < c.q₁ → 0 < c.q₂ → ∃ F G : Curve,
    F.D (fraction (c.q₁*c.P₁)) = F₁ c n e ∧ G.D (fraction (c.q₂*c.P₂)) = F₂ c n e ∧
    ChannelRows lib g c.P₁ c.P₂ c.q₁ c.q₂ F G (E₁ c n e) (E₂ c n e)

private theorem block {lib : PathData.Corner} {g P δ : ℝ} {m : Mixture 15 66}
    (tr : Transfer m δ P g c.P₁ c.P₂ c.q₁ c.q₂)
    (data : BlockData c n e lib g)
    (rows : ∀ F G : Curve, 0 < c.q₁ → 0 < c.q₂ →
      ChannelRows lib g c.P₁ c.P₂ c.q₁ c.q₂ F G (E₁ c n e) (E₂ c n e) →
      F.D (fraction (c.q₁*c.P₁)) + G.D (fraction (c.q₂*c.P₂)) ≤ E₁ c n e + E₂ c n e) :
    e.sumI ≤ n * c.rate := by
  rw [sum_bound_iff]
  rcases tr with ⟨hz,hl⟩|⟨hz,hl⟩|⟨hp,hq,_⟩
  · obtain ⟨h₁,h₂,h₃⟩ := data.first hz hl
    linarith
  · obtain ⟨h₁,h₂,h₃⟩ := data.second hz hl
    linarith
  · obtain ⟨F,G,hF,hG,hr⟩ := data.both hp hq
    linarith only [hF,hG,rows F G hp hq hr]

theorem block_one (h : GridCoverage.Entries5813)
    (hb : Box 1 0.5813 c.P₁ c.P₂ c.q₁ c.q₂)
    (data : BlockData c n e PathData.corner5813 0.5813) : e.sumI ≤ n * c.rate :=
  block (GridCoverage.transfer5813 h hb) data fun F G =>
    deficit5813 F G (GridCoverage.samples5813 h) hb

theorem block_ten (h : GridCoverage.Entries3821)
    (hb : Box 10 0.3821 c.P₁ c.P₂ c.q₁ c.q₂)
    (data : BlockData c n e PathData.corner3821 0.3821) : e.sumI ≤ n * c.rate :=
  block (GridCoverage.transfer3821 h hb) data fun F G =>
    deficit3821 F G (GridCoverage.samples3821 h) hb

/-- Only padding, code support and achievability are required once every
full-power block is bounded. -/
structure Coding (c : Channel) (C : ℝ) where
  admissible : ℕ → Block → Prop
  full : ℕ → Block → Prop
  rates : Set ℝ
  pad : Padding c admissible full
  codes : ∀ R ∈ rates, Supported admissible R
  capacity : IsLUB rates C
  tin : Model.Approached rates c.rate

theorem Coding.eq (d : Coding c C)
    (hu : ∀ n e, 0 < n → d.full n e → e.sumI ≤ n * c.rate) : C = c.rate :=
  le_antisymm (d.capacity.2 fun R hR =>
    supported_bound c (full_power_reduction c d.pad hu) (d.codes R hR))
    (Model.upper d.capacity d.tin)

/-- Conditional rate equality throughout the first box of (62). -/
theorem capacity_one (d : Coding c C) (h : GridCoverage.Entries5813)
    (hb : Box 1 0.5813 c.P₁ c.P₂ c.q₁ c.q₂)
    (hd : ∀ n e, 0 < n → d.full n e → BlockData c n e PathData.corner5813 0.5813) :
    C = c.rate := d.eq fun n e hn he => block_one h hb (hd n e hn he)

/-- Conditional rate equality throughout the second box of (62). -/
theorem capacity_ten (d : Coding c C) (h : GridCoverage.Entries3821)
    (hb : Box 10 0.3821 c.P₁ c.P₂ c.q₁ c.q₂)
    (hd : ∀ n e, 0 < n → d.full n e → BlockData c n e PathData.corner3821 0.3821) :
    C = c.rate := d.eq fun n e hn he => block_ten h hb (hd n e hn he)

end TIN.Boxes
