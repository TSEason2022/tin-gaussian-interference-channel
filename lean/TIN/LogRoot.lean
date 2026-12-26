import TIN.Gaussian

/-!
# Positive power threshold for the logarithmic test

We analyze F itself at a fixed squared gain q in (0,1/2).
Its second derivative changes sign when 2qBS crosses one.
This gives a direct proof of the unique positive root in Section IV
and the sign of the margin on both sides of this root.
-/

namespace TIN.Gaussian

noncomputable section

variable {P q : ℝ}

/-- First derivative of F with respect to power, with the gain held fixed. -/
def Fprime (P q : ℝ) : ℝ :=
  q*((1+q)*Real.log (S P q / B P q) + (B P q)⁻¹ - 2*Real.log (B P q) - 1)

theorem F_deriv (hP : 0 ≤ P) (hq : 0 ≤ q) :
    HasDerivAt (fun x => F x q) (Fprime P q) P := by
  have hb : 0 < B P q := by unfold B; positivity
  have hs : 0 < S P q := add_pos_of_nonneg_of_pos hP hb
  have hi := hasDerivAt_id' P
  have hB : HasDerivAt (fun x => B x q) q P := by
    simpa [B] using (hi.const_mul q).const_add 1
  have hS : HasDerivAt (fun x => S x q) (1+q) P := hi.add hB
  have hL := (hS.div hB hb.ne').log (div_pos hs hb).ne'
  convert ((((hS.const_mul q).mul hL).sub
    ((hB.const_mul 2).mul (hB.log hb.ne'))).add hB).sub_const 1 using 1
  · rfl
  simp only [Fprime, Pi.div_apply]
  field_simp
  unfold S B
  ring

/-- The sign of the second derivative changes once, at 2qBS=1. -/
theorem F_second_deriv (hP : 0 ≤ P) (hq : 0 ≤ q) :
    HasDerivAt (fun x => Fprime x q) (q*(1-2*q*B P q*S P q) / (B P q^2*S P q)) P := by
  have hb : 0 < B P q := by unfold B; positivity
  have hs : 0 < S P q := add_pos_of_nonneg_of_pos hP hb
  have hi := hasDerivAt_id' P
  have hB : HasDerivAt (fun x => B x q) q P := by
    simpa [B] using (hi.const_mul q).const_add 1
  have hS : HasDerivAt (fun x => S x q) (1+q) P := hi.add hB
  have hL := (hS.div hB hb.ne').log (div_pos hs hb).ne'
  convert (((((hL.const_mul (1+q)).add (hB.inv hb.ne')).sub
    ((hB.log hb.ne').const_mul 2)).sub_const 1).const_mul q) using 1
  · rfl
  simp only [Pi.div_apply]
  field_simp
  unfold S B
  ring

/-- Apply first to F' and then to F. -/
private theorem positive_root_of_peak {f g : ℝ → ℝ} {c L : ℝ}
    (hf0 : f 0 = 0) (hd : ∀ x, 0 ≤ x → HasDerivAt f (g x) x)
    (hc : 0 < c) (h1 : ∀ x, 0 < x → x < c → 0 < g x)
    (h2 : ∀ x, c < x → g x < 0) (hL : 0 < L) (hneg : f L < 0) :
    ∃ r : ℝ, 0 < r ∧ f r = 0 ∧
      (∀ x, 0 < x → x < r → 0 < f x) ∧ (∀ x, r < x → f x < 0) := by
  have hcont : ContinuousOn f (Set.Ici 0) :=
    fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have hinc : StrictMonoOn f (Set.Icc 0 c) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hcont.mono (fun _ h => h.1))
    intro x hx
    rw [interior_Icc] at hx
    rw [(hd x hx.1.le).deriv]
    exact h1 x hx.1 hx.2
  have hdec : StrictAntiOn f (Set.Ici c) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _) (hcont.mono (Set.Ici_subset_Ici.mpr hc.le))
    intro x hx
    rw [interior_Ici] at hx
    rw [(hd x (hc.trans (show c < x from hx)).le).deriv]
    exact h2 x hx
  have hearly : ∀ x : ℝ, 0 < x → x ≤ c → 0 < f x := by
    intro x hx hxc
    rw [← hf0]
    exact hinc ⟨le_rfl,hc.le⟩ ⟨hx.le,hxc⟩ hx
  have hcL : c ≤ L := le_of_not_gt fun h => (hearly L hL h.le).not_ge hneg.le
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hcL
    (hcont.mono (show Set.Icc c L ⊆ Set.Ici 0 from fun _ h => hc.le.trans h.1))
    (show (0:ℝ) ∈ Set.Icc (f L) (f c) from ⟨hneg.le,(hearly c hc le_rfl).le⟩)
  refine ⟨r, hc.trans_le hr.1, hr0, ?_, ?_⟩
  · intro x hx hxr
    rcases le_total x c with h | h
    · exact hearly x hx h
    · exact hr0 ▸ hdec h hr.1 hxr
  · intro x hrx
    exact hr0 ▸ hdec hr.1 (hr.1.trans hrx.le) hrx


/-- The curvature changes sign exactly once on the positive half-line. -/
private theorem curvature_change (hq : 0 < q) (hq' : q < 1/2) :
    ∃ c : ℝ, 0 < c ∧ (∀ x : ℝ, 0 < x → x < c → 2*q*B x q*S x q < 1) ∧
      (∀ x : ℝ, c < x → 1 < 2*q*B x q*S x q) := by
  let k := fun x => 2*q*B x q*S x q
  have hmono : StrictMonoOn k (Set.Ici 0) := by
    intro x hx y hy hxy
    have hx' : 0 ≤ x := hx
    have hy' : 0 ≤ y := hy
    have hb : B x q < B y q := by unfold B; gcongr
    have hs : S x q < S y q := add_lt_add hxy hb
    have hbx : 0 < B x q := by unfold B; positivity
    have hsy : 0 < S y q := by unfold S B; positivity
    exact (mul_lt_mul_of_pos_left hs (show 0 < 2*q*B x q by positivity)).trans
      (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hb (by positivity)) hsy)
  have h0 : k 0 < 1 := by
    simp only [k, B, S, mul_zero, add_zero, zero_add, mul_one]
    linarith only [hq']
  let L := 1/q
  have hL : 0 < L := by unfold L; positivity
  have hkL : 1 < k L := by
    unfold k S B L
    field_simp
    linarith
  have hcont : ContinuousOn k (Set.Icc 0 L) := by unfold k S B; fun_prop
  obtain ⟨c,hc,he⟩ := intermediate_value_Icc hL.le hcont (show (1:ℝ) ∈ Set.Icc (k 0) (k L)
    from ⟨h0.le, hkL.le⟩)
  have hcp : 0 < c := lt_of_le_of_ne hc.1 (by intro e; rw [← e] at he; exact h0.ne he)
  refine ⟨c,hcp,?_,?_⟩
  · intro x hx hxc
    exact (hmono hx.le hc.1 hxc).trans_eq he
  · intro x hcx
    exact he.symm.trans_lt (hmono hc.1 (hc.1.trans hcx.le) hcx)

/-- A unique positive root of the logarithmic test, with strict signs
on both sides (and a separate, trivial zero at power zero). -/
theorem F_threshold (hq : 0 < q) (hq' : q < 1/2) :
    ∃ r : ℝ, 0 < r ∧ F r q = 0 ∧
      (∀ P : ℝ, 0 < P → P < r → 0 < F P q) ∧ (∀ P : ℝ, r < P → F P q < 0) := by
  have h0 : F 0 q = 0 := by simp [F, S, B]
  have h0' : Fprime 0 q = 0 := by simp [Fprime, S, B]
  let L := 1/q^2
  have hL : 0 < L := by unfold L; positivity
  have hneg : F L q < 0 := by
    by_contra! h
    have ht := t_lt_half hL hq h
    have he : q * B L q = q+1 := by unfold L B; field_simp
    linarith only [he,ht,hq]
  have hcont : ContinuousOn (fun x => F x q) (Set.Icc 0 L) :=
    fun _ hx => (F_deriv hx.1 hq.le).continuousAt.continuousWithinAt
  obtain ⟨u, hu, he⟩ := exists_hasDerivAt_eq_slope (fun x => F x q) (fun x => Fprime x q)
    hL hcont (fun _ hx => F_deriv hx.1.le hq.le)
  have hnu : Fprime u q < 0 := by
    rw [he, h0, sub_zero, sub_zero]
    exact div_neg_of_neg_of_pos hneg hL
  obtain ⟨c,hc,h1,h2⟩ := curvature_change hq hq'
  let k := fun x => q*(1-2*q*B x q*S x q)/(B x q^2*S x q)
  have hinc : ∀ x, 0 < x → x < c → 0 < k x := by
    intro x hx hxc
    exact div_pos (mul_pos hq (sub_pos.mpr (h1 x hx hxc))) (by unfold S B; positivity)
  have hdec : ∀ x, c < x → k x < 0 := by
    intro x hcx
    have hx := hc.trans hcx
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hq (sub_neg.mpr (h2 x hcx)))
      (by unfold S B; positivity)
  obtain ⟨r,hr,_,hi,hd⟩ := positive_root_of_peak (f := fun x => Fprime x q) (g := k)
    h0' (fun _ hx => F_second_deriv hx hq.le) hc hinc hdec hu.1 hnu
  exact positive_root_of_peak (f := fun x => F x q) (g := fun x => Fprime x q)
    h0 (fun _ hx => F_deriv hx hq.le) hr hi hd hL hneg

theorem F_unique_positive_root (hq : 0 < q) (hq' : q < 1/2) :
    ∃! r : ℝ, 0 < r ∧ F r q = 0 := by
  obtain ⟨r, hr, h0, hpos, hneg⟩ := F_threshold hq hq'
  refine ⟨r, ⟨hr, h0⟩, ?_⟩
  rintro x ⟨hx, he⟩
  rcases lt_trichotomy x r with h | h | h
  · exact False.elim ((hpos x hx h).ne' he)
  · exact h
  · exact False.elim ((hneg x h).ne he)

end
end TIN.Gaussian
