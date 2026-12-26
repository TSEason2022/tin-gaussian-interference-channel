import TIN.EntropyKL
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Full-power reduction for independent centered Gaussian channel inputs

Work with arbitrary centered input laws of finite second moment, including
singular ones. A product law followed by an orthogonal identification of
the two blocks gives independent concatenation. Characteristic functions
identify the four resulting observation laws, and their differential
entropies add by the product density formula. Iterate with one independent
scalar Gaussian pair to attain both power budgets exactly.
-/

open MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal RealInnerProductSpace

namespace TIN.Padding

open Deficits EntropyKL KernelDPI

noncomputable section

section Product

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G]

variable (u : WithLp 2 (E × F) ≃ₗᵢ[ℝ] G)

/-- Identify two independent blocks with one Euclidean block. -/
def join (μ : Measure E) (ν : Measure F) : Measure G :=
  (μ.prod ν).map (fun p => u (toLp 2 p))

variable {μ : Measure E} {ν : Measure F} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

instance join_prob : IsProbabilityMeasure (join u μ ν) := by
  unfold join
  infer_instance

private theorem density_join (hμ : μ ≪ volume) (hν : ν ≪ volume) :
    ∀ᵐ z ∂(volume : Measure E).prod (volume : Measure F),
      density (join u μ ν) (u (toLp 2 z)) = density μ z.1 * density ν z.2 := by
  let e := (MeasurableEquiv.toLp 2 (E × F)).trans u.toMeasurableEquiv
  have hp : MeasurePreserving e ((volume : Measure E).prod volume) volume :=
    (volume_preserving_symm_measurableEquiv_toLp_prod E F).symm.trans
      (LinearIsometryEquiv.measurePreserving u)
  have he := e.measurableEmbedding.rnDeriv_map (μ.prod ν) ((volume : Measure E).prod volume)
  rw [hp.map_eq] at he
  have hd := prod_withDensity (μ := (volume : Measure E)) (ν := (volume : Measure F))
    (Measure.measurable_rnDeriv μ volume) (Measure.measurable_rnDeriv ν volume)
  rw [Measure.withDensity_rnDeriv_eq _ _ hμ, Measure.withDensity_rnDeriv_eq _ _ hν] at hd
  have hr : (μ.prod ν).rnDeriv ((volume : Measure E).prod volume) =ᵐ[(volume : Measure E).prod volume]
      (fun z => μ.rnDeriv volume z.1 * ν.rnDeriv volume z.2) := by
    rw [hd]
    exact Measure.rnDeriv_withDensity _ (by fun_prop)
  filter_upwards [he.trans hr] with z hz
  exact (congrArg ENNReal.toReal hz).trans ENNReal.toReal_mul

private theorem log_factor (x y : ℝ) :
    x*y * Real.log (x*y) = x * Real.log x * y + x * (y * Real.log y) := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  rw [Real.log_mul hx hy]
  ring

/-- Entropy additivity for the independent, volume-preserving concatenation.
Only the absolute continuity and entropy integrability fields are used. -/
theorem entropy_join {s t : ℝ} (hμ : Matched μ s) (hν : Matched ν t) :
    entropy (join u μ ν) = entropy μ + entropy ν := by
  let e := (MeasurableEquiv.toLp 2 (E × F)).trans u.toMeasurableEquiv
  have hp : MeasurePreserving e ((volume : Measure E).prod volume) volume :=
    (volume_preserving_symm_measurableEquiv_toLp_prod E F).symm.trans
      (LinearIsometryEquiv.measurePreserving u)
  have hdμ : Integrable (density μ) volume := Measure.integrable_toReal_rnDeriv
  have hdν : Integrable (density ν) volume := Measure.integrable_toReal_rnDeriv
  have hμ1 : ∫ x, density μ x = 1 := by
    unfold density
    rw [Measure.integral_toReal_rnDeriv hμ.ac]
    simp
  have hν1 : ∫ x, density ν x = 1 := by
    unfold density
    rw [Measure.integral_toReal_rnDeriv hν.ac]
    simp
  unfold entropy
  rw [← hp.integral_comp' (fun x => density (join u μ ν) x * Real.log (density (join u μ ν) x))]
  rw [← neg_add]
  congr 1
  calc
    _ = ∫ z : E × F, (density μ z.1 * Real.log (density μ z.1)) * density ν z.2 +
          density μ z.1 * (density ν z.2 * Real.log (density ν z.2))
          ∂(volume : Measure E).prod volume := by
      apply integral_congr_ae
      filter_upwards [density_join u hμ.ac hν.ac] with z hz
      change density (join u μ ν) (u (toLp 2 z)) * Real.log (density (join u μ ν) (u (toLp 2 z))) = _
      rw [hz, log_factor]
    _ = _ := by
      rw [integral_add (hμ.entropy_int.mul_prod hdν) (hdμ.mul_prod hν.entropy_int),
        integral_prod_mul (fun x => density μ x * Real.log (density μ x)) (density ν),
        integral_prod_mul (density μ) (fun y => density ν y * Real.log (density ν y)), hμ1, hν1, one_mul, mul_one]

/-- Factorization in orthogonal coordinates, valid also for singular inputs. -/
theorem charFun_join (t : WithLp 2 (E × F)) :
    charFun (join u μ ν) (u t) = charFun μ (ofLp t).1 * charFun ν (ofLp t).2 := by
  rw [← charFun_prod t, join, charFun_apply, charFun_apply, integral_map (by fun_prop)
    (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  simp only [u.inner_map_map]

theorem join_std :
    join u (stdGaussian E) (stdGaussian F) = stdGaussian G := by
  have : CompleteSpace G := FiniteDimensional.completeSpace ℝ G
  apply Measure.ext_of_charFun
  funext x
  obtain ⟨t,rfl⟩ := u.surjective x
  rw [charFun_join, charFun_stdGaussian, charFun_stdGaussian, charFun_stdGaussian,
    ← Complex.exp_add, u.norm_map, ← Complex.ofReal_pow ‖t‖, prod_norm_sq_eq_of_L2]
  push_cast
  congr 1
  change -(‖t.fst‖ : ℂ)^2 / 2 + -(‖t.snd‖ : ℂ)^2 / 2 = _
  ring

theorem join_conv {μ' : Measure E} {ν' : Measure F}
    [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν'] :
    join u μ ν ∗ join u μ' ν' = join u (μ ∗ μ') (ν ∗ ν') := by
  have : CompleteSpace G := FiniteDimensional.completeSpace ℝ G
  apply Measure.ext_of_charFun
  funext x
  obtain ⟨t,rfl⟩ := u.surjective x
  rw [charFun_conv, charFun_join, charFun_join, charFun_join, charFun_conv, charFun_conv]
  ring

/-- The incoming disturbance splits into independent disturbances of the two blocks. -/
theorem noisy_join (g : ℝ) :
    noisy g (join u μ ν) = join u (noisy g μ) (noisy g ν) := by
  have hs : (join u μ ν).map (g • ·) =
      join u (μ.map (g • ·)) (ν.map (g • ·)) := by
    have : CompleteSpace G := FiniteDimensional.completeSpace ℝ G
    apply Measure.ext_of_charFun
    funext x
    obtain ⟨t,rfl⟩ := u.surjective x
    rw [charFun_map_smul, ← map_smul, charFun_join, charFun_join,
      charFun_map_smul, charFun_map_smul]
    rfl
  unfold noisy
  rw [hs, ← join_std u, join_conv]

/-- Orthogonality makes the two total energies add exactly. -/
theorem centered_join {p q r : ℝ} (hμ : Centered μ p) (hν : Centered ν q)
    (hr : Module.finrank ℝ E * p + Module.finrank ℝ F * q = Module.finrank ℝ G * r) :
    Centered (join u μ ν) r := by
  let L : (E × F) →L[ℝ] G := u.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (prodContinuousLinearEquiv 2 ℝ E F).symm.toContinuousLinearMap
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have : CompleteSpace G := FiniteDimensional.completeSpace ℝ G
  have hi := (hμ.first.comp_fst ν).prodMk (hν.first.comp_snd μ)
  unfold join
  constructor
  · rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    exact L.integrable_comp hi
  · rw [integral_map (by fun_prop) (by fun_prop)]
    change (∫ p : E × F, L (p.1,p.2) ∂μ.prod ν) = 0
    rw [L.integral_comp_comm hi, integral_pair (hμ.first.comp_fst ν) (hν.first.comp_snd μ),
      integral_fun_fst (fun x : E => x), integral_fun_snd (fun x : F => x), hμ.mean, hν.mean]
    simp only [smul_zero]
    exact L.map_zero
  · rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    simp only [Function.comp_def, u.norm_map, prod_norm_sq_eq_of_L2]
    exact (hμ.second.comp_fst ν).add (hν.second.comp_snd μ)
  · rw [integral_map (by fun_prop) (by fun_prop)]
    simp only [u.norm_map, prod_norm_sq_eq_of_L2]
    change (∫ z : E × F, ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ∂μ.prod ν) = _
    rw [integral_add (hμ.second.comp_fst ν) (hν.second.comp_snd μ),
      integral_fun_fst (fun x : E => ‖x‖ ^ 2), integral_fun_snd (fun x : F => ‖x‖ ^ 2),
      hμ.power, hν.power]
    simpa using hr

/-- Coordinatewise addition of the five entropies. -/
def plus (a b : Block) : Block :=
  ⟨a.hZ + b.hZ, a.hY₁ + b.hY₁, a.hY₂ + b.hY₂, a.hV₁ + b.hV₁, a.hV₂ + b.hV₂⟩

variable {μ' : Measure E} {ν' : Measure F} [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν']

/-- Apply product additivity to the two actual outputs and two disturbances. -/
theorem channelBlock_join {c d : Channel} {g₁ g₂ : ℝ}
    (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    (hd₁ : g₁ ^ 2 = d.q₁) (hd₂ : g₂ ^ 2 = d.q₂)
    (hμ : Centered μ c.P₁) (hμ' : Centered μ' c.P₂)
    (hν : Centered ν d.P₁) (hν' : Centered ν' d.P₂) :
    channelBlock (join u μ ν) (join u μ' ν') g₁ g₂ =
      plus (channelBlock μ μ' g₁ g₂) (channelBlock ν ν' g₁ g₂) := by
  have : IsProbabilityMeasure (noisy g₂ μ') := by unfold noisy; infer_instance
  have : IsProbabilityMeasure (noisy g₁ μ) := by unfold noisy; infer_instance
  have : IsProbabilityMeasure (noisy g₂ ν') := by unfold noisy; infer_instance
  have : IsProbabilityMeasure (noisy g₁ ν) := by unfold noisy; infer_instance
  obtain ⟨hy₁, hy₂, hv₁, hv₂⟩ := channel_matched hg₁ hg₂ hμ hμ'
  obtain ⟨hy₁', hy₂', hv₁', hv₂'⟩ := channel_matched hd₁ hd₂ hν hν'
  have hE : Matched (stdGaussian E) 1 := by rw [← white_one]; exact white_matched one_pos
  have hF : Matched (stdGaussian F) 1 := by rw [← white_one]; exact white_matched one_pos
  unfold channelBlock block plus
  rw [noisy_join, noisy_join, join_conv, join_conv, ← join_std u,
    entropy_join u hE hF, entropy_join u hy₁ hy₁', entropy_join u hy₂ hy₂',
    entropy_join u hv₁ hv₁', entropy_join u hv₂ hv₂']

end Product

section Gaussian

variable {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A zero padding power is allowed. The noise still has positive variance. -/
theorem centered_white {p : ℝ} (hp : 0 ≤ p) : Centered (white E p) p := by
  simpa only [white, Real.sq_sqrt hp, mul_one] using
    (stdGaussian_centered (E := E)).scale (Real.sqrt p)

theorem white_conv {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    white E p ∗ white E q = white E (p + q) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_conv, charFun_white hp, charFun_white hq, charFun_white (add_nonneg hp hq),
    ← Complex.exp_add, Complex.ofReal_add]
  congr 1
  ring

theorem noisy_white {p : ℝ} (hp : 0 ≤ p) (g : ℝ) :
    noisy g (white E p) = white E (1 + g ^ 2 * p) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  unfold noisy
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_conv, charFun_map_smul, charFun_white hp, charFun_stdGaussian,
    charFun_white (by positivity), ← Complex.exp_add, norm_smul, Real.norm_eq_abs,
    ← Complex.ofReal_pow (|g| * ‖t‖), mul_pow, sq_abs]
  push_cast
  congr 1
  ring

end Gaussian

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Centered input laws satisfying the two average power constraints. -/
def Admissible (c : Channel) (g₁ g₂ : ℝ) (n : ℕ) (e : Block) : Prop :=
  ∃ (μ ν : ProbabilityMeasure (Space n)) (P Q : ℝ),
    0 ≤ P ∧ P ≤ c.P₁ ∧ 0 ≤ Q ∧ Q ≤ c.P₂ ∧
    Centered (μ : Measure (Space n)) P ∧ Centered (ν : Measure (Space n)) Q ∧
    e = channelBlock (μ : Measure (Space n)) (ν : Measure (Space n)) g₁ g₂

/-- The corresponding full-power class. -/
def Full (c : Channel) (g₁ g₂ : ℝ) (n : ℕ) (e : Block) : Prop :=
  ∃ (μ ν : ProbabilityMeasure (Space n)),
    Centered (μ : Measure (Space n)) c.P₁ ∧ Centered (ν : Measure (Space n)) c.P₂ ∧
    e = channelBlock (μ : Measure (Space n)) (ν : Measure (Space n)) g₁ g₂

variable {c d r : Channel} {g₁ g₂ : ℝ} {n k : ℕ} {e f : Block}

/-- An arbitrary common orthogonal identification preserves white noise,
the gain maps, energies and entropies. -/
def concatenate (n k : ℕ) :
    WithLp 2 (Space n × Space k) ≃ₗᵢ[ℝ] Space (n + k) :=
  let h : Module.finrank ℝ (WithLp 2 (Space n × Space k)) = n + k := by
    rw [(prodContinuousLinearEquiv 2 ℝ (Space n) (Space k)).toLinearEquiv.finrank_eq,
      Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  ((stdOrthonormalBasis ℝ (WithLp 2 (Space n × Space k))).reindex (finCongr h)).repr

/-- Realize the added entropy block whenever the total energies add up. -/
theorem Full.add (h : Full c g₁ g₂ n e) (h' : Full d g₁ g₂ k f)
    (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    (hd₁ : g₁ ^ 2 = d.q₁) (hd₂ : g₂ ^ 2 = d.q₂)
    (hr₁ : n * c.P₁ + k * d.P₁ = ((n + k : ℕ) : ℝ) * r.P₁)
    (hr₂ : n * c.P₂ + k * d.P₂ = ((n + k : ℕ) : ℝ) * r.P₂) :
    Full r g₁ g₂ (n + k) (plus e f) := by
  obtain ⟨μ,μ',hμ,hμ',rfl⟩ := h
  obtain ⟨ν,ν',hν,hν',rfl⟩ := h'
  let u := concatenate n k
  refine ⟨⟨join u μ ν, inferInstance⟩, ⟨join u μ' ν', inferInstance⟩, ?_, ?_,
    (channelBlock_join u hg₁ hg₂ hd₁ hd₂ hμ hμ' hν hν').symm⟩
  · exact centered_join u hμ hν (by simpa only [Space, finrank_euclideanSpace_fin] using hr₁)
  · exact centered_join u hμ' hν' (by simpa only [Space, finrank_euclideanSpace_fin] using hr₂)

/-- A scalar Gaussian block in nats. -/
def scalar (a : Channel) : Block :=
  let z := standardEntropy 1
  ⟨z, z + Real.log a.S₁ / 2, z + Real.log a.S₂ / 2,
      z + Real.log a.B₁ / 2, z + Real.log a.B₂ / 2⟩

theorem scalar_full (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂) :
    Full c g₁ g₂ 1 (scalar c) := by
  refine ⟨⟨white (Space 1) c.P₁, inferInstance⟩, ⟨white (Space 1) c.P₂, inferInstance⟩,
    centered_white c.hp₁, centered_white c.hp₂, ?_⟩
  have hv₁ : noisy g₂ (white (Space 1) c.P₂) = white (Space 1) c.B₁ := by
    rw [noisy_white c.hp₂, hg₂]; rfl
  have hv₂ : noisy g₁ (white (Space 1) c.P₁) = white (Space 1) c.B₂ := by
    rw [noisy_white c.hp₁, hg₁]; rfl
  have hw (v : ℝ) (hv : 0 < v) :
      entropy (white (Space 1) v) = standardEntropy 1 + Real.log v / 2 := by
    rw [entropy_white hv, Real.log_sqrt hv.le]
    simp only [Space, finrank_euclideanSpace_fin, Nat.cast_one, one_mul]
  change scalar c = channelBlock (white (Space 1) c.P₁) (white (Space 1) c.P₂) g₁ g₂
  rw [channelBlock, hv₁, hv₂, white_conv c.hp₁ c.B₁_pos.le, white_conv c.hp₂ c.B₂_pos.le]
  change scalar c = block (white (Space 1) c.S₁) (white (Space 1) c.S₂)
    (white (Space 1) c.B₁) (white (Space 1) c.B₂)
  rw [block, entropy_stdGaussian, hw _ c.S₁_pos, hw _ c.S₂_pos, hw _ c.B₁_pos, hw _ c.B₂_pos]
  simp only [scalar, Space, finrank_euclideanSpace_fin]

def copies (m : ℕ) (a : Block) : Block :=
  ⟨m*a.hZ, m*a.hY₁, m*a.hY₂, m*a.hV₁, m*a.hV₂⟩

/-- Independent repetition multiplies all five entropies by m while
preserving both average powers. -/
theorem Full.repeat (h : Full c g₁ g₂ n e)
    (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂) (m : ℕ) (hm : 0 < m) :
    Full c g₁ g₂ (m*n) (copies m e) := by
  induction m, hm using Nat.le_induction with
  | base =>
    have he : copies 1 e = e := by simp [copies]
    change Full c g₁ g₂ (1*n) (copies 1 e)
    rwa [one_mul, he]
  | succ m _ ih =>
    have he : copies (m+1) e = plus (copies m e) e := by simp [copies, plus, add_mul]
    rw [Nat.succ_mul, he]
    exact ih.add h hg₁ hg₂ hg₁ hg₂ (by rw [Nat.cast_add, add_mul]) (by rw [Nat.cast_add, add_mul])

/-- The padding premise from Deficits now follows for the actual laws of
the two centered inputs. No closure or entropy hypotheses are required. -/
theorem padding (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂) :
    Deficits.Padding c (Admissible c g₁ g₂) (Full c g₁ g₂) := by
  intro n e _ h
  obtain ⟨μ,ν,p,q,hp,hp',hq,hq',hμ,hν,he⟩ := h
  let d : Channel := ⟨p,q,c.q₁,c.q₂,hp,hq,c.hq₁,c.hq₂⟩
  have hd : Full d g₁ g₂ n e := ⟨μ,ν,hμ,hν,he⟩
  have ha := mul_le_mul_of_nonneg_left hp' (Nat.cast_nonneg (α := ℝ) n)
  have hb := mul_le_mul_of_nonneg_left hq' (Nat.cast_nonneg (α := ℝ) n)
  refine ⟨n*p, n*q, standardEntropy 1, by positivity, by positivity, ha, hb, ?_⟩
  intro m hm
  let a := paddingChannel c n m ha hb
  have hs : Full a g₁ g₂ 1 (scalar a) := scalar_full hg₁ hg₂
  refine (hd.repeat hg₁ hg₂ m hm).add hs hg₁ hg₂ hg₁ hg₂ ?_ ?_
  · rw [Nat.cast_mul, mul_assoc, Nat.cast_one, one_mul]
    exact energy_balance n m c.P₁ (n*p)
  · rw [Nat.cast_mul, mul_assoc, Nat.cast_one, one_mul]
    exact energy_balance n m c.P₂ (n*q)

end
end TIN.Padding
