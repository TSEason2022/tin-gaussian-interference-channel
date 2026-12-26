import TIN.AppendixC

/-!
# Rigidity of nearly optimal two-level comparisons

The index of a comparison is independent of its gain. In particular, a
sequence may visit the same gain repeatedly with different witnesses.
The uniform estimates in Appendix C apply to each such choice.
-/

namespace TIN.Cost

open Filter Asymptotics
open scoped Topology
noncomputable section

variable {ι : Type*} {l : Filter ι} {g P s L : ι → ℝ}

/-- Stability of the arithmetic-geometric mean bound along any family
converging to the optimal third-order coefficient. -/
private theorem scaled_parameters
    (hg : Tendsto g l (𝓝[>] 0))
    (hf : ∀ᶠ i in l, Feasible (g i) (P i) (s i) (L i))
    (hd : Tendsto (fun i => d (g i) (P i)) l (𝓝 (-k))) :
    Tendsto (fun i => u (g i) (s i)) l (𝓝 k) ∧
    Tendsto (fun i => v (g i) (L i)) l (𝓝 k) := by
  obtain ⟨K,hK,hlocal⟩ := localized
  obtain ⟨e,he,hE⟩ := uniform_expansion K hK
  let x := fun i => u (g i) (s i)
  let y := fun i => v (g i) (L i)
  let m := fun i => (x i + y i) / 2
  let Δ := fun i => (x i - y i) / 2
  have hmin := hd.eventually_const_lt (show -2 < -k by linarith [k_lt_one])
  have hest : ∀ᶠ i in l, Real.sqrt (k^2 - e (g i)) ≤ m i ∧
      m i ≤ e (g i) - d (g i) (P i) ∧
      |Δ i| ≤ Real.sqrt (m i ^ 2 - (k^2 - e (g i))) := by
    filter_upwards [hf, hmin, hg.eventually scale_pos_sq, hg.eventually hlocal, hg.eventually hE]
      with i hi hdi ⟨hgi,_,hri,_⟩ hbox hbound
    obtain ⟨hd',hu,hv⟩ := hbox _ _ _ hi hdi.le
    have hh : 0 < h (g i) := mul_pos hgi hri
    obtain ⟨hdom,hF,hG⟩ := (feasible_iff hh).mp hi
    obtain ⟨h₁,h₂⟩ := hbound _ _ _ hdom hd' hu hv
    have hs : 0 < s i := zero_lt_one.trans_le hdom.2.1
    have hL : 0 < L i := hdom.2.2.2.1
    have hC := C_pos
    have hsum : d (g i) (P i) + (x i + y i) / 2 ≤ e (g i) := by
      unfold x y
      linarith only [hF, (abs_le.mp h₁).2]
    have hprod : k^2 - e (g i) ≤ x i * y i := by
      unfold x y
      linarith only [hG, (abs_le.mp h₂).2]
    have ha := amgm (x := x i) (y := y i) (by unfold x u; positivity)
      (by unfold y v; positivity) hsum hprod
    exact ⟨ha.1, by unfold m; linarith only [hsum], ha.2.2⟩
  have he' : Tendsto (fun i => e (g i)) l (𝓝 0) := he.comp hg
  have hprod := (tendsto_const_nhds (x := k^2)).sub he'
  rw [sub_zero] at hprod
  have hlo := hprod.sqrt
  rw [Real.sqrt_sq k_pos.le] at hlo
  have hup := he'.sub hd
  rw [zero_sub, neg_neg] at hup
  have hm : Tendsto m l (𝓝 k) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup
      (hest.mono fun _ h => h.1) (hest.mono fun _ h => h.2.1)
  have ht := ((hm.pow 2).sub hprod).sqrt
  rw [sub_self, Real.sqrt_zero] at ht
  have hneg := ht.neg
  rw [neg_zero] at hneg
  have hΔ : Tendsto Δ l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg ht
      (hest.mono fun _ h => (abs_le.mp h.2.2).1) (hest.mono fun _ h => (abs_le.mp h.2.2).2)
  have hx := hm.add hΔ
  have hy := hm.sub hΔ
  rw [add_zero] at hx
  rw [sub_zero] at hy
  constructor
  · exact hx.congr' (Eventually.of_forall fun i => by unfold m Δ x y; ring)
  · exact hy.congr' (Eventually.of_forall fun i => by unfold m Δ x y; ring)

/-- Every nearly optimal feasible family has the same rescaled second
noise variance and the same rescaled second coefficient. -/
theorem parameters_near_optimum_filter
    (hg : Tendsto g l (𝓝[>] 0))
    (hf : ∀ᶠ i in l, Feasible (g i) (P i) (s i) (L i))
    (hgap : (fun i => g i ^ 3 * (P_two (g i) - P i)) =o[l] (fun i => h (g i))) :
    Tendsto (fun i => s i * Real.sqrt (g i * Λ (g i))) l (𝓝 (Real.exp (1/4))) ∧
    Tendsto (fun i => L i / h (g i)) l (𝓝 (Real.exp (-3/4))) := by
  have hd : Tendsto (fun i => d (g i) (P i)) l (𝓝 (-k)) := by
    have ht := (two_level_expansion.comp hg).sub hgap.tendsto_div_nhds_zero
    rw [sub_zero] at ht
    refine ht.congr' (Eventually.of_forall fun i => ?_)
    dsimp [Function.comp, d]
    ring
  obtain ⟨hx,hy⟩ := scaled_parameters hg hf hd
  have ha := hx.mul_const C
  have hb := hy.div_const C
  rw [show k * C = Real.exp (1/4) by rw [k, C, ← Real.exp_add]; norm_num] at ha
  rw [show k / C = Real.exp (-3/4) by rw [k, C, ← Real.exp_sub]; norm_num] at hb
  constructor
  · exact ha.congr' (Eventually.of_forall fun _ => div_mul_cancel₀ _ C_pos.ne')
  · exact hb.congr' (Eventually.of_forall fun _ => mul_div_cancel_left₀ _ C_pos.ne')

/-- Equality to third order forces both AM-GM balance and saturation
of the second margin. Here a = s √(g Λ) and b = L / h. -/
theorem balance_near_optimum
    (hg : Tendsto g l (𝓝[>] 0))
    (hf : ∀ᶠ i in l, Feasible (g i) (P i) (s i) (L i))
    (hgap : (fun i => g i ^ 3 * (P_two (g i) - P i)) =o[l] (fun i => h (g i))) :
    let a := fun i => s i * Real.sqrt (g i * Λ (g i))
    let b := fun i => L i / h (g i)
    Tendsto (fun i => b i - a i / C^2) l (𝓝 0) ∧
    Tendsto (fun i => a i * b i) l (𝓝 (C / Real.exp 1)) := by
  obtain ⟨ha,hb⟩ := parameters_near_optimum_filter hg hf hgap
  have hr := hb.sub (ha.div_const (C^2))
  have hp := ha.mul hb
  have h₁ : Real.exp (1/4) / C^2 = Real.exp (-3/4) := by
    rw [C, sq, ← Real.exp_add, ← Real.exp_sub]
    norm_num
  have h₂ : Real.exp (1/4) * Real.exp (-3/4) = C / Real.exp 1 := by
    rw [C, ← Real.exp_add, ← Real.exp_sub]
    norm_num
  rw [h₁, sub_self] at hr
  rw [h₂] at hp
  exact ⟨hr,hp⟩

/-- The last display of Appendix C, including arbitrary repeated gains. -/
theorem parameters_near_optimum_sequence (g P s L : ℕ → ℝ)
    (hg : Tendsto g atTop (𝓝[>] 0))
    (hf : ∀ᶠ i in atTop, Feasible (g i) (P i) (s i) (L i))
    (hgap : (fun i => g i ^ 3 * (P_two (g i) - P i)) =o[atTop] (fun i => h (g i))) :
    Tendsto (fun i => s i * Real.sqrt (g i * Λ (g i))) atTop (𝓝 (Real.exp (1/4))) ∧
    Tendsto (fun i => L i / h (g i)) atTop (𝓝 (Real.exp (-3/4))) :=
  parameters_near_optimum_filter hg hf hgap

end
end TIN.Cost
