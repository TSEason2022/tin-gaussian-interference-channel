import TIN.RampEntries
import TIN.RampTables
import TIN.Boxes

/-!
# The two concrete mixtures on their entire asymmetric boxes

All ordinates and abscissas in the lower certificates are discharged by the
kernel, with no numerical assumptions. Only the final capacity applications
need probabilistic hypotheses.
-/

namespace TIN.CertifiedTails
open PathData PathCheck RampData GridCoverage Mixture Scaling
noncomputable section

set_option maxRecDepth 32768 in
theorem entries5813 : Entries5813 := by
  have he := lower_entries mixture5813 (by decide +kernel) (by decide)
    KnotData.rows5813 KnotData.zeroA5813 KnotData.zeroCp5813 KnotData.zeroCm5813
    (fun own => by
      cases own
      · exact column_sound cross5813
      · exact column_sound own5813)
  have hu : ((999999999999 : ℕ) : ℝ) * 10 ^ 40 = TIN.Corner.unit5813 := by
    norm_num [TIN.Corner.unit5813]
  rw [hu] at he
  exact he

theorem margin5813 :
    0.000038 < sInf (cornerValues m5813.A m5813.C) :=
  strict5813 entries5813

theorem asymmetric5813 {P₁ P₂ q₁ q₂ : ℝ} (hb : Box 1 0.5813 P₁ P₂ q₁ q₂) :
    Transfer m5813 0.000038 1 0.5813 P₁ P₂ q₁ q₂ :=
  transfer5813 entries5813 hb

set_option maxRecDepth 32768 in
theorem entries3821 : Entries3821 := by
  have he := lower_entries mixture3821 (by decide +kernel) (by decide)
    KnotData.rows3821 KnotData.zeroA3821 KnotData.zeroCp3821 KnotData.zeroCm3821
    (fun own => by
      cases own
      · exact column_sound cross3821
      · exact column_sound own3821)
  have hu : ((999999999998 : ℕ) : ℝ) * 10 ^ 40 = TIN.Corner.unit3821 := by
    norm_num [TIN.Corner.unit3821]
  rw [hu] at he
  exact he

theorem margin3821 :
    0.000026 < sInf (cornerValues m3821.A m3821.C) :=
  strict3821 entries3821

theorem asymmetric3821 {P₁ P₂ q₁ q₂ : ℝ} (hb : Box 10 0.3821 P₁ P₂ q₁ q₂) :
    Transfer m3821 0.000026 10 0.3821 P₁ P₂ q₁ q₂ :=
  transfer3821 entries3821 hb

variable {c : Deficits.Channel} {C : ℝ}

theorem capacity_one (d : Boxes.Coding c C)
    (hb : Box 1 0.5813 c.P₁ c.P₂ c.q₁ c.q₂)
    (hd : ∀ n e, 0 < n → d.full n e → Boxes.BlockData c n e corner5813 0.5813) :
    C = c.rate := Boxes.capacity_one d entries5813 hb hd

theorem capacity_ten (d : Boxes.Coding c C)
    (hb : Box 10 0.3821 c.P₁ c.P₂ c.q₁ c.q₂)
    (hd : ∀ n e, 0 < n → d.full n e → Boxes.BlockData c n e corner3821 0.3821) :
    C = c.rate := Boxes.capacity_ten d entries3821 hb hd
end
end TIN.CertifiedTails
