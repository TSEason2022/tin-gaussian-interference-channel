import TIN.GeneralPath
import TIN.KernelCapacity

/-!
# Physical entropy coordinates for the scalar and matrix path formulas

For arbitrary centered laws the deficit of the standardized observation
agrees with the scalar value used in the matrix proof. The equality of
derivatives includes the right derivative at zero. At the unattenuated
rank-one endpoint the joint deficit of finite inputs is exactly the
physical output deficit.
-/

namespace TIN.DeficitIdentity

open Set Filter MeasureTheory ProbabilityTheory
open PhysicalCode (Space)
open KernelCapacity EntropyKL KernelDPI ScalarNormalize
open scoped Topology

noncomputable section

variable {n : ℕ} {P Q η : ℝ}
    {μ ν : Measure (Space n)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Equality on the half-open strength interval. No regularity of an
input density is needed. -/
theorem deficit_eq_value (hx : Centered μ P) (hP : 0 < P) (hη : η ∈ Ico (0:ℝ) 1) :
    deficit μ P η = value μ P η := by
  have ht := sub_pos.mpr hη.2
  have hr : 0 ≤ ScalarMMSE.snr η := div_nonneg hη.1 ht.le
  have hs : 1 + ScalarMMSE.snr η = (1-η)⁻¹ := by
    rw [ScalarMMSE.snr]
    field_simp
    ring
  rw [deficit_rescale hx hP hη, value, hs, Real.log_inv, Real.sqrt_div hr,
    div_eq_mul_inv _ (Real.sqrt P), gain, neg_mul, mul_neg]

/-- Local agreement on the nonnegative ray transfers derivatives at
every strength below the singular endpoint. -/
theorem profile_congr {f j : ℝ → ℝ} {a : ℝ} (he : EqOn f j (Ico 0 a)) :
    EqOn (PathIntegral.profile f) (PathIntegral.profile j) (Ico 0 a) := by
  intro t ht
  have h : f =ᶠ[𝓝[Ici 0] t] j := by
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds ht.2)] with x hx hx'
    exact he ⟨hx, hx'⟩
  exact h.derivWithin_eq_of_mem ht.1

theorem slope_eq_profile (hx : Centered μ P) (hP : 0 < P) :
    EqOn (slope μ P) (PathIntegral.profile (value μ P)) (Ico 0 1) :=
  profile_congr (fun _ hη => deficit_eq_value hx hP hη)

theorem slope_eq (hn : 0 < n) (hx : Centered μ P) (hP : 0 < P) :
    EqOn (slope μ P) (GeneralCurve.curve hn hP hx).slope (Ico 0 1) :=
  (slope_eq_profile hx hP).trans (GeneralCurve.profile_eq hn hP hx)

/-- The derivative in the kernel statement is continuous, nondecreasing,
and starts at zero for arbitrary centered inputs. -/
theorem regularity (hn : 0 < n) (hx : Centered μ P) (hP : 0 < P) :
    slope μ P 0 = 0 ∧ ContinuousOn (slope μ P) (Ico 0 1) ∧
    MonotoneOn (slope μ P) (Ico 0 1) := by
  let F := GeneralCurve.curve hn hP hx
  have he := slope_eq hn hx hP
  refine ⟨(he (show (0:ℝ) ∈ Ico 0 1 from ⟨le_rfl, zero_lt_one⟩)).trans F.slope_zero,
    F.slope_cont.congr he, ?_⟩
  intro a ha b hb hab
  rw [he ha, he hb]
  exact F.mono ha hb hab

theorem deficit_fraction (hP : 0 < P) (hx : Centered μ P) {q g : ℝ} (hg : g^2 = q) :
    deficit μ P (Scaling.fraction (q*P)) =
      entropy (stdGaussian (Space n)) - Deficits.h n (entropy (noisy g μ)) (1+q*P) := by
  have hq : 0 ≤ q := hg ▸ sq_nonneg g
  rw [deficit_eq_value hx hP (fraction_mem hP hq)]
  exact GeneralCurve.value_fraction hP hx hg

section Paths

open Scaling PathIntegral

private theorem scaled {L : ℝ} (hx : Centered μ P) (hP : 0 < P) (hL : 0 < L) :
    EqOn (fun a => deficit μ P (L*a)) (fun a => value μ P (L*a)) (Ico 0 (1/L)) :=
  fun _ ha => deficit_eq_value hx hP (param_mem hL ha)

private theorem average_congr {f j : ℝ → ℝ} {a x y : ℝ}
    (he : EqOn f j (Ico 0 a)) (hx : x ∈ Ico 0 a) (hy : y ∈ Ico 0 a) :
    average (profile f) x y = average (profile j) x y := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro t ht
  exact profile_congr he ((convex_Ico (𝕜 := ℝ) 0 a) hx hy (sub_nonneg.mpr ht.2)
    ht.1 (sub_add_cancel 1 t))

/-- Proposition 4 with the functions defined directly by the entropy
of standardized Gaussian observations, for arbitrary centered laws. -/
theorem proposition4 {q r g : ℝ} (hn : 0 < n) (hP : 0 < P) (hq : 0 < q)
    (hQ : 0 < Q) (hr : 0 < r) (hg : g^2 = r) (hx : Centered μ P) (hy : Centered ν Q)
    (z : ℕ → Vertex) (N : ℕ)
    (hz : ∀ k ≤ N, Admissible (1/fraction (q*P)) (z k))
    (ha : ∀ k < N, (z k).a < (z (k+1)).a) (hb : (z 0).b = 0)
    (ht1 : 0 < (z N).a) (ht2 : (z N).a ≤ 1/(fraction (q*P) + rho P q Q r))
    (htc : (z N).c = rho P q Q r*(z N).a) (htb : (z N).b = Real.sqrt ((z N).a*(z N).c)) :
    let f := fun t => deficit μ P (fraction (q*P)*t)
    let j := fun t => deficit ν Q (fraction (r*Q)*t)
    f (z 0).a + j (z 0).c +
      (∑ k ∈ Finset.range N, cost (profile f) (profile j) (z k) (z (k+1))) ≤
      entropy (stdGaussian (Space n)) - Deficits.h n (entropy (μ ∗ noisy g ν)) (P+(1+r*Q)) := by
  intro f j
  let F := fun t => value μ P (fraction (q*P)*t)
  let J := fun t => value ν Q (fraction (r*Q)*t)
  have hL : 0 < fraction (q*P) := by unfold fraction; positivity
  have hR : 0 < fraction (r*Q) := by unfold fraction; positivity
  have hR' : 1 < 1 / fraction (r*Q) :=
    (one_lt_div hR).mpr (fraction_mem hQ hr.le).2
  have hf : EqOn f F (Ico 0 (1/fraction (q*P))) := scaled hx hP hL
  have hj : EqOn j J (Ico 0 (1/fraction (r*Q))) := scaled hy hQ hR
  have h₀ := hz 0 (Nat.zero_le N)
  obtain ⟨h₁,h₂,_⟩ := Edges.psd_iff_minors.mp h₀.psd
  have hu := sub_nonneg.mp (Edges.psd_iff_minors.mp h₀.bounds.upper).2.1
  refine le_trans ?_ (GeneralPath.proposition4 hn hP hq hQ hr hg hx hy
    z N hz ha hb ht1 ht2 htc htb)
  apply le_of_eq
  refine congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (hf ⟨h₁,h₀.first⟩) (hj ⟨h₂,(hu.trans h₀.upper).trans_lt hR'⟩))
    (Finset.sum_congr rfl ?_)
  intro k hk
  have hk' := Finset.mem_range.mp hk
  obtain ⟨hd,hs,ht⟩ := (hz k hk'.le).levels hR'
  obtain ⟨hd',hs',ht'⟩ := (hz (k+1) hk').levels hR'
  rw [cost, cost, average_congr hf hd hd', average_congr hj hs hs', average_congr hj ht ht']

end Paths

section Endpoint

open Matrix Gram Scaling MatrixDiagonal

/-- At the largest allowed endpoint the attenuation in the scalar
informative block is exactly one. -/
private theorem no_attenuation {q r : ℝ} (hP : 0 < P) (hq : 0 < q)
    (hQ : 0 < Q) (hr : 0 < r) :
    let S := P + (1+r*Q)
    let a := 1/(fraction (q*P) + rho P q Q r)
    let c := rho P q Q r*a
    let D : Mat2 := !![fraction (q*P),0;0,fraction (r*Q)]
    let M : Mat2 := !![a,Real.sqrt (a*c);Real.sqrt (a*c),c]
    ∃ u v : ℝ, u * Real.sqrt (q/(1+q*P)) = 1 ∧ v / Real.sqrt (1+r*Q) = 1 ∧
      gram D M = !![u^2,u*v;u*v,v^2] ∧ reference D (gram D M) = Real.log S := by
  intro S a c D M
  have hS : 0 < S := by unfold S; positivity
  have ha : 0 < a := by unfold a fraction rho; positivity
  have hc : 0 < c := by unfold c rho; positivity
  obtain ⟨d,u,v,hd,_,hu,hv,hG,hD⟩ := RankOne.endpoint hP hq hQ hr ha le_rfl
  have hg : gram D M = S • M := by
    let w : Fin 2 → ℝ := ![Real.sqrt a, Real.sqrt c]
    have he : vecMulVec w w = M := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [w, M, Real.sqrt_mul ha.le, Real.mul_self_sqrt ha.le,
          Real.mul_self_sqrt hc.le, vecMulVec, mul_comm]
    rw [← he]
    exact (RankOne.full_endpoint hP hq hQ hr.le).2
  have hu₂ : u^2 = S*a := by
    have hj := congrArg (fun A : Mat2 => A 0 0) (hG.symm.trans hg)
    exact hj
  have han : a = (1+q*P)/(q*S) := by
    unfold a fraction rho S
    rw [← add_div, ← mul_add, one_div_div]
  have hd₂ : d^2 = 1 := by
    rw [← hu, mul_pow, hu₂, Real.sq_sqrt (by positivity), han]
    field_simp
  have hd₁ : d = 1 := by nlinarith
  rw [hd₁] at hu hv hD
  rw [one_pow, one_mul, add_sub_cancel] at hD
  exact ⟨u,v,hu,hv,hG,hD⟩

/-- The full endpoint of the finite-input joint observation recovers the
actual output entropy exactly. Independence is implemented by the product
weights, and the incoming gain is signed. -/
theorem full_endpoint {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    {p : ι → ℝ} {w : κ → ℝ}
    (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    (hw : ∀ j, 0 < w j) (h2 : ∑ j, w j = 1) (x : ι → Space n) (y : κ → Space n)
    {q r g : ℝ} (hP : 0 < P) (hq : 0 < q) (hQ : 0 < Q) (hr : 0 < r) (hg : g^2 = r) :
    let a := 1/(fraction (q*P) + rho P q Q r)
    let c := rho P q Q r*a
    MatrixContinuity.joint !![fraction (q*P),0;0,fraction (r*Q)] (weights p w)
      (points (fun i => Real.sqrt (q/(1+q*P)) • x i)
        (fun j => (g / Real.sqrt (1+r*Q)) • y j)) a (Real.sqrt (a*c)) c =
      entropy (stdGaussian (Space n)) -
        Deficits.h n (entropy (MatrixKL.law p x ∗ noisy g (MatrixKL.law w y))) (P+(1+g^2*Q)) := by
  intro a c
  rw [hg]
  have := MatrixKL.law_prob hp h1 x
  have := MatrixKL.law_prob hw h2 y
  let T := points (fun i => Real.sqrt (q/(1+q*P)) • x i)
    (fun j => (g / Real.sqrt (1+r*Q)) • y j)
  let z := fun ij : ι × κ => x ij.1 + g • y ij.2
  obtain ⟨u,v,hu,hv,hG,hD⟩ := no_attenuation hP hq hQ hr
  have hv' : v * (g / Real.sqrt (1+r*Q)) = g := by
    calc
      _ = (v / Real.sqrt (1+r*Q)) * g := by ring
      _ = g := by rw [hv, one_mul]
  have he : MatrixTerminal.row u v T = z := by
    funext ij
    ext k
    simp [MatrixTerminal.row, T, z, points, ← mul_assoc, hu, hv']
  have hl : MatrixKL.law (weights p w) z =
      MatrixKL.law p x ∗ (MatrixKL.law w y).map (fun t => g • t) := by
    rw [MatrixKL.map_law w y (measurable_const_smul g)]
    exact MatrixProductLaw.add p w x (fun j => g • y j)
      (fun i => (hp i).le) (fun j => (hw j).le)
  have hi := MatrixTerminal.rank_information (weights_pos hp hw) u v T
  dsimp only at hi
  have hS : 0 < P + (1+r*Q) := by positivity
  rw [MatrixContinuity.joint, Gram.deficit, hD, hG, hi, he,
    MatrixKL.information_eq_entropy (weights_pos hp hw) (weights_sum h1 h2), hl,
    Measure.conv_assoc, Deficits.h, Real.log_sqrt hS.le, noisy]
  ring

end Endpoint


end
end TIN.DeficitIdentity
