import TIN.CertifiedTails
import TIN.MatrixCurve
import TIN.FinitePadding
import TIN.CodeAchieve
import TIN.MatrixDiagonal
import TIN.RankOne
import TIN.MatrixMono
import TIN.MatrixTerminal
import TIN.Operational

/-!
# Matrix paths for the physical two-user channel

We evaluate the two paths on independent finite priors. Both receivers use
the same scalar deficit for a given transmitter. In the joint observation
the desired input uses a positive gain and the interference retains its sign.
-/

namespace TIN.MatrixBoxes

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open Deficits EntropyKL PhysicalCode Scaling Profiles PathIntegral
open scoped Topology

section Diagonal

variable {A B : ℝ}

private theorem scale_mem (hA : 0 < A) {a : ℝ} (ha : a ∈ Ico 0 (1/A)) :
    A * a ∈ Ico 0 1 :=
  ⟨mul_nonneg hA.le ha.1, by rw [mul_comm]; exact (lt_div_iff₀ hA).mp ha.2⟩

theorem profile_continuous (F : Curve) (hA : 0 < A) :
    ContinuousOn (profile (F.normalized A)) (Ico 0 (1/A)) := by
  have hs : ContinuousOn (F.scaled A) (Ico 0 (1/A)) :=
    continuousOn_const.mul (F.slope_cont.comp
      (continuous_const.mul continuous_id).continuousOn (fun _ ht => scale_mem hA ht))
  exact hs.congr fun _ ht => (F.scaled_eq_profile hA (scale_mem hA ht)).symm

theorem profile_deriv (F : Curve) (hA : 0 < A) {a : ℝ} (ha : a ∈ Ioo 0 (1/A)) :
    HasDerivAt (F.normalized A) (profile (F.normalized A) a) a := by
  have h := scale_mem hA (Ioo_subset_Ico_self ha)
  rw [← F.scaled_eq_profile hA h]
  have hd : HasDerivAt (fun t => A*t) A a := by
    simpa only [mul_one, id_eq] using (hasDerivAt_id a).const_mul A
  rw [Curve.scaled, mul_comm A (F.slope _)]
  exact (F.deriv (A*a) ⟨mul_pos hA ha.1, h.2⟩).comp a hd

private theorem pd_diag {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Edges.PD a 0 b := by
  intro x y h
  simp only [mul_zero, zero_mul, add_zero]
  rcases h with h|h
  · exact add_pos_of_pos_of_nonneg (mul_pos ha (sq_pos_of_ne_zero h)) (by positivity)
  · exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos hb (sq_pos_of_ne_zero h))

/-- The two coordinate derivatives on the diagonal are forced by
separability of the value, leaving only the off-diagonal entry to check. -/
theorem diagonal {J : ℝ → ℝ → ℝ → ℝ} {D : ℝ → ℝ → ℝ → Gradient}
    {F G : Curve} (hA : 0 < A) (hB : 0 < B)
    (chain : ∀ {a b c : ℝ → ℝ} {u da db dc : ℝ}, interior (1/A) (1/B) (a u) (b u) (c u) →
      HasDerivAt a da u → HasDerivAt b db u → HasDerivAt c dc u →
      let g := D (a u) (b u) (c u)
      HasDerivAt (fun t => J (a t) (b t) (c t)) (da*g.a + 2*db*g.b + dc*g.c) u)
    (split : ∀ x ∈ Ico 0 (1/A), ∀ y ∈ Ico 0 (1/B),
      J x 0 y = F.normalized A x + G.normalized B y)
    {x y : ℝ} (hx : x ∈ Ioo 0 (1/A)) (hy : y ∈ Ioo 0 (1/B))
    (hb : (D x 0 y).b = 0) :
    D x 0 y = ⟨profile (F.normalized A) x, 0, profile (G.normalized B) y⟩ := by
  have hi : interior (1/A) (1/B) x 0 y :=
    ⟨pd_diag hx.1 hy.1, by rw [neg_zero]; exact pd_diag (sub_pos.mpr hx.2) (sub_pos.mpr hy.2)⟩
  have hx' : HasDerivAt (fun t => J t 0 y) (D x 0 y).a x := by
    simpa using chain (a := id) (b := fun _ => 0) (c := fun _ => y) (u := x)
      hi (hasDerivAt_id x) (hasDerivAt_const _ _) (hasDerivAt_const _ _)
  have hy' : HasDerivAt (fun t => J x 0 t) (D x 0 y).c y := by
    simpa using chain (a := fun _ => x) (b := fun _ => 0) (c := id) (u := y)
      hi (hasDerivAt_const _ _) (hasDerivAt_const _ _) (hasDerivAt_id y)
  have ha := hx'.unique (((profile_deriv F hA hx).add_const (G.normalized B y)).congr_of_eventuallyEq
    (show (fun t => J t 0 y) =ᶠ[𝓝 x] (fun t => F.normalized A t + G.normalized B y) from
      Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) fun t ht =>
        split t (Ioo_subset_Ico_self ht) y (Ioo_subset_Ico_self hy)))
  have hc := hy'.unique (((profile_deriv G hB hy).const_add (F.normalized A x)).congr_of_eventuallyEq
    (show (fun t => J x 0 t) =ᶠ[𝓝 y] (fun t => F.normalized A x + G.normalized B t) from
      Filter.mem_of_superset (Ioo_mem_nhds hy.1 hy.2) fun t ht =>
        split x (Ioo_subset_Ico_self hx) t (Ioo_subset_Ico_self ht)))
  change Gradient.mk (D x 0 y).a (D x 0 y).b (D x 0 y).c = _
  rw [ha, hb, hc]
end Diagonal

section Finite

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {n : ℕ} {p : ι → ℝ} {q : κ → ℝ}
    {x : ι → Space n} {y : κ → Space n} {P Q : ℝ}

private theorem prod_power (h : ∑ i, p i * ‖x i‖^2 = (n:ℝ)*P) (hq : ∑ j, q j = 1) :
    (∑ u : ι × κ, p u.1 * q u.2 * ∑ j, x u.1 j * x u.1 j) = (n:ℝ)*P := by
  rw [← h, Fintype.sum_prod_type]
  simp only [← sq, ← EuclideanSpace.real_norm_sq_eq, ← Finset.sum_mul,
    ← Finset.mul_sum, hq, mul_one]

private theorem prod_cross (h : ∑ i, p i • x i = 0) (q : κ → ℝ) (y : κ → Space n) :
    (∑ u : ι × κ, p u.1 * q u.2 * ∑ j, x u.1 j * y u.2 j) = 0 := by
  have hx (j : Fin n) : (∑ i, p i * (x i j)) = 0 := by
    simpa using congrArg (fun z : Space n => z j) h
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k _
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  simp_rw [show ∀ i, p i * q k * (x i j * y k j) = (p i * x i j) * (q k * y k j) from
    fun i => by ring]
  rw [← Finset.sum_mul, hx, zero_mul]

open MatrixDiagonal

private theorem discrete_moments (hp : ∀ i, 0 < p i) (hx : Centered (MatrixKL.law p x) P) :
    (∑ i, p i • x i = 0) ∧ (∑ i, p i * ‖x i‖^2 = (n:ℝ) * P) := by
  have hm := hx.mean
  have hw := hx.power
  rw [ScalarNormalize.integral_law hp] at hm hw
  exact ⟨hm, by simpa only [smul_eq_mul, finrank_euclideanSpace, Fintype.card_fin] using hw⟩

/-- Only the four block traces are fixed. The coordinates inside either
block need not be independent, uncorrelated or of equal power. -/
theorem traces (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    (hq : ∀ j, 0 < q j) (h2 : ∑ j, q j = 1)
    (hx : Centered (MatrixKL.law p x) P) (hy : Centered (MatrixKL.law q y) Q) :
    ∀ k l : Fin 2, (∑ i, weights p q i * ∑ j, points x y i (k,j) * points x y i (l,j)) =
      (n:ℝ) * (show Gram.Mat2 from !![P,0;0,Q]) k l := by
  obtain ⟨hxm, hxw⟩ := discrete_moments hp hx
  obtain ⟨_, hyw⟩ := discrete_moments hq hy
  intro k l
  fin_cases k <;> fin_cases l <;> simp [points, weights]
  · exact prod_power hxw h2
  · exact prod_cross hxm q y
  · simpa only [mul_comm] using prod_cross hxm q y
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    simpa only [Fintype.sum_prod_type, mul_comm] using prod_power hyw h1

private theorem scaled_centered (hx : Centered (MatrixKL.law p x) P) (u : ℝ)
    {A : ℝ} (hu : u^2 * P = A) :
    Centered (MatrixKL.law p (fun i => u • x i)) A := by
  have h := hx.scale u
  rw [MatrixKL.map_law p x (measurable_const_smul _), hu] at h
  exact h

variable [Nonempty ι] [Nonempty κ] {A B : ℝ} {F G : Curve}

/-- The joint value and gradient for two arbitrary independent finite inputs.
The power-matched coordinates may be any signed normalizations of the
original observations giving the indicated scalar profiles. -/
theorem calculus (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    (hq : ∀ j, 0 < q j) (h2 : ∑ j, q j = 1)
    (hA : 0 < A) (hB : 0 < B) (hA' : A < 1) (hB' : B < 1)
    (hx : Centered (MatrixKL.law p x) A) (hy : Centered (MatrixKL.law q y) B)
    (hf : ∀ a ∈ Ico 0 (1/A), ScalarNormalize.raw A p x a = F.normalized A a)
    (hg : ∀ c ∈ Ico 0 (1/B), ScalarNormalize.raw B q y c = G.normalized B c) :
    let J := MatrixContinuity.joint !![A,0;0,B] (weights p q) (points x y)
    let D := MatrixCurve.gradient !![A,0;0,B] (weights p q) (points x y)
    Calculus (1/A) (1/B) J D (profile (F.normalized A)) (profile (G.normalized B)) ∧
      ∀ a ∈ Ico 0 (1/A), ∀ c ∈ Ico 0 (1/B),
        J a 0 c = F.normalized A a + G.normalized B c := by
  intro J D
  have split : ∀ a ∈ Ico 0 (1/A), ∀ c ∈ Ico 0 (1/B),
      J a 0 c = F.normalized A a + G.normalized B c := by
    intro a ha c hc
    exact (MatrixDiagonal.diag hp h1 hq h2 x y hA hB ha hc).trans
      (congrArg₂ (· + ·) (hf a ha) (hg c hc))
  have hP := power_pd hA hB
  have hi := power_inv hA hB
  have hw := weights_pos hp hq
  have hs := weights_sum h1 h2
  refine ⟨⟨(one_lt_div hA).mpr hA', (one_lt_div hB).mpr hB',
    profile_continuous F hA, profile_continuous G hB,
    MatrixCurve.chain hP hi hw hs (points x y),
    MatrixMono.mono hP hi hw hs (points x y) (traces hp h1 hq h2 hx hy), ?_,
    MatrixContinuity.boundary hP hi hw hs (points x y)⟩, split⟩
  intro a c ha hc
  exact diagonal (D := D) hA hB (MatrixCurve.chain hP hi hw hs (points x y))
    split ha hc (offdiag p q x y hA hB ha hc)

open KernelDPI
variable {q₀ r g : ℝ}

/-- At each receiver the joint observation interpolates between the
two scalar profiles and all attenuated physical outputs. -/
theorem observation (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    (hq : ∀ j, 0 < q j) (h2 : ∑ j, q j = 1)
    (hP : 0 < P) (hr₁ : 0 < q₀) (hQ : 0 < Q) (hr : 0 < r) (hgain : g^2 = r)
    (hx : Centered (MatrixKL.law p x) P) (hy : Centered (MatrixKL.law q y) Q)
    (hf : ∀ d : ℝ, d^2 * P = fraction (q₀*P) → ∀ a ∈ Ico 0 (1/fraction (q₀*P)),
      ScalarNormalize.raw (fraction (q₀*P)) p (fun i => d • x i) a =
        F.normalized (fraction (q₀*P)) a)
    (hg : ∀ d : ℝ, d^2 * Q = fraction (r*Q) → ∀ a ∈ Ico 0 (1/fraction (r*Q)),
      ScalarNormalize.raw (fraction (r*Q)) q (fun i => d • y i) a =
        G.normalized (fraction (r*Q)) a) :
    let A := fraction (q₀*P)
    let B := fraction (r*Q)
    ∃ (J : ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ → Gradient),
      Calculus (1/A) (1/B) J D (profile (F.normalized A)) (profile (G.normalized B)) ∧
      (∀ a ∈ Ico 0 (1/A), ∀ c ∈ Ico 0 (1/B),
        J a 0 c = F.normalized A a + G.normalized B c) ∧
      ∀ a : ℝ, 0 < a → a ≤ 1/(A + rho P q₀ Q r) →
        J a (Real.sqrt (a*(rho P q₀ Q r*a))) (rho P q₀ Q r*a) ≤
          entropy (stdGaussian (Space n)) -
            Deficits.h n (entropy (MatrixKL.law p x ∗ noisy g (MatrixKL.law q y))) (P+(1+r*Q)) := by
  intro A B
  have hA : 0 < A := by unfold A fraction; positivity
  have hB : 0 < B := by unfold B fraction; positivity
  have hA' : A < 1 := (div_lt_one (by positivity : 0 < 1+q₀*P)).mpr
    (lt_add_of_pos_left _ one_pos)
  have hB' : B < 1 := (div_lt_one (by positivity : 0 < 1+r*Q)).mpr
    (lt_add_of_pos_left _ one_pos)
  let u := Real.sqrt (q₀/(1+q₀*P))
  let v := g / Real.sqrt (1+r*Q)
  have hu : u^2 * P = A := by
    rw [show u^2 = q₀ / (1+q₀*P) from Real.sq_sqrt (by positivity), div_mul_eq_mul_div]
    rfl
  have hv : v^2 * Q = B := by
    rw [show v^2 = g^2 / Real.sqrt (1+r*Q)^2 from div_pow _ _ _, hgain,
      Real.sq_sqrt (by positivity), div_mul_eq_mul_div]
    rfl
  obtain ⟨hc, hs⟩ := calculus hp h1 hq h2 hA hB hA' hB'
    (scaled_centered hx u hu) (scaled_centered hy v hv) (hf u hu) (hg v hv)
  exact ⟨_, _, hc, hs, fun _ ha hax =>
    MatrixTerminal.terminal hp h1 hq h2 x y hP hr₁ hQ hr hgain hx hy ha hax⟩

/-- Proposition 4 for arbitrary finite positive priors and any number of
edges. The scalar curves are identified on the entire half-open interval,
so their right derivatives are available even at zero. -/
theorem finite_path (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    (hq : ∀ j, 0 < q j) (h2 : ∑ j, q j = 1) (x : ι → Space n) (y : κ → Space n)
    (hn : 0 < n) (hP : 0 < P) (hr₁ : 0 < q₀) (hQ : 0 < Q) (hr : 0 < r) (hgain : g^2 = r)
    (hx : Centered (MatrixKL.law p x) P) (hy : Centered (MatrixKL.law q y) Q)
    (z : ℕ → Vertex) (N : ℕ) (hz : ∀ k ≤ N, PathIntegral.Admissible (1/fraction (q₀*P)) (z k))
    (ha : ∀ k < N, (z k).a < (z (k+1)).a) (hb : (z 0).b = 0)
    (ht1 : 0 < (z N).a) (ht2 : (z N).a ≤ 1/(fraction (q₀*P) + rho P q₀ Q r))
    (htc : (z N).c = rho P q₀ Q r*(z N).a) (htb : (z N).b = Real.sqrt ((z N).a*(z N).c)) :
    ∃ F G : Curve,
      (∀ η ∈ Ico 0 1, F.D η = ScalarNormalize.value (MatrixKL.law p x) P η) ∧
      (∀ η ∈ Ico 0 1, G.D η = ScalarNormalize.value (MatrixKL.law q y) Q η) ∧
      let f := F.normalized (fraction (q₀*P))
      let l := G.normalized (fraction (r*Q))
      f (z 0).a + l (z 0).c +
        (∑ k ∈ Finset.range N, cost (profile f) (profile l) (z k) (z (k+1))) ≤
        entropy (stdGaussian (Space n)) -
          Deficits.h n (entropy (MatrixKL.law p x ∗ noisy g (MatrixKL.law q y))) (P+(1+r*Q)) := by
  obtain ⟨F, hF, hf⟩ := ScalarNormalize.curve_entropy hp h1 hn x hP hx
  obtain ⟨G, hG, hg⟩ := ScalarNormalize.curve_entropy hq h2 hn y hQ hy
  obtain ⟨J, D, hc, hs, ht⟩ := observation hp h1 hq h2 hP hr₁ hQ hr hgain hx hy
    (hf (fraction (q₀*P)) (by unfold fraction; positivity))
    (hg (fraction (r*Q)) (by unfold fraction; positivity))
  refine ⟨F, G, hF, hG, proposition4 hc z N hz ha hb hs ?_⟩
  rw [htb, htc]
  exact ht _ ht1 ht2

open PathCheck

variable {C : PathData.Corner} {P₀ g₀ : ℝ}

/-- Supply the calculus, diagonal value and scaled terminal comparison
required by the checked path libraries for one receiver. -/
theorem receiver (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    (hq : ∀ j, 0 < q j) (h2 : ∑ j, q j = 1)
    (hP : 0 < P) (hr₁ : 0 < q₀) (hQ : 0 < Q) (hr : 0 < r) (hgain : g^2 = r)
    (hx : Centered (MatrixKL.law p x) P) (hy : Centered (MatrixKL.law q y) Q)
    (hf : ∀ d : ℝ, d^2 * P = fraction (q₀*P) → ∀ a ∈ Ico 0 (1/fraction (q₀*P)),
      ScalarNormalize.raw (fraction (q₀*P)) p (fun i => d • x i) a =
        F.normalized (fraction (q₀*P)) a)
    (hg : ∀ d : ℝ, d^2 * Q = fraction (r*Q) → ∀ a ∈ Ico 0 (1/fraction (r*Q)),
      ScalarNormalize.raw (fraction (r*Q)) q (fun i => d • y i) a =
        G.normalized (fraction (r*Q)) a)
    (he : Endpoint P₀ g₀ P q₀ Q r)
    (hcx : phys C C.x = 1 / (fraction (P₀ * g₀^2) + g₀^2))
    (hcy : phys C C.y = g₀^2 * phys C C.x) :
    Profiles.Receiver F G (fraction (q₀*P)) (fraction (r*Q)) (kappa g₀ P q₀ Q r) C
      (entropy (stdGaussian (Space n)) -
        Deficits.h n (entropy (MatrixKL.law p x ∗ noisy g (MatrixKL.law q y))) (P+(1+r*Q))) := by
  obtain ⟨J, D, hc, hs, ht⟩ := observation hp h1 hq h2 hP hr₁ hQ hr hgain hx hy hf hg
  refine ⟨J, D, hc, hs, ?_⟩
  rw [RankOne.scaling he hcx hcy J]
  apply ht
  · rw [hcx]
    exact he.2.2.2.2.2.1
  · rw [hcx]
    exact he.2.2.2.2.2.2.1

end Finite

open PathCheck

variable {c : Channel} {g₁ g₂ P₀ g₀ : ℝ} {C : PathData.Corner}

/-- Both rows use exactly the same scalar curve for each transmitter.
On an axis only the one-sided Gaussian degradation argument is used. -/
theorem block_data (hg₁ : g₁^2 = c.q₁) (hg₂ : g₂^2 = c.q₂)
    (hb : Box P₀ g₀ c.P₁ c.P₂ c.q₁ c.q₂) (hg₀ : 0 < g₀)
    (hcx : phys C C.x = 1 / (fraction (P₀ * g₀^2) + g₀^2))
    (hcy : phys C C.y = g₀^2 * phys C C.x)
    (n : ℕ) (e : Block) (hn : 0 < n) (hfull : FinitePadding.Full c g₁ g₂ n e) :
    Boxes.BlockData c n e C g₀ := by
  obtain ⟨m, k, hm, hk, p, q, x, y, hp, h1, hq, h2, hx, hy, rfl⟩ := hfull
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have := MatrixKL.law_prob hp h1 x
  have := MatrixKL.law_prob hq h2 y
  have axis (hz : c.q₁ = 0 ∨ c.q₂ = 0) :
      Chord.BlockFacts c n (channelBlock (MatrixKL.law p x) (MatrixKL.law q y) g₁ g₂) := by
    have hc : PositiveComparisons c (MatrixKL.law p x) (MatrixKL.law q y) g₁ g₂ :=
      fun h₁ h₂ => (hz.elim h₁.ne' h₂.ne').elim
    simpa only [Space, finrank_euclideanSpace, Fintype.card_fin] using
      centered_block_facts hg₁ hg₂ hx hy hc
  refine ⟨fun hz ht => (axis (.inl hz)).axis₁ hz ht.le,
    fun hz ht => (axis (.inr hz)).axis₂ hz ht.le, ?_⟩
  intro hq₁ hq₂
  obtain ⟨F, hF, hf⟩ := ScalarNormalize.normalize hp h1 hn x hb.power₁ hq₁ hg₁ hx
  obtain ⟨G, hG, hg⟩ := ScalarNormalize.normalize hq h2 hn y hb.power₂ hq₂ hg₂ hy
  have he₁ := endpoint_of_box hg₀ hb.power₁ hq₁ hb.power₂ hb.gain₂ hb.mass₁ hb.rho₁
  have he₂ := endpoint_of_box hg₀ hb.power₂ hq₂ hb.power₁ hb.gain₁ hb.mass₂ hb.rho₂
  exact ⟨F, G, hF, hG,
    receiver hp h1 hq h2 hb.power₁ hq₁ hb.power₂ hq₂ hg₂ hx hy hf hg he₁ hcx hcy,
    receiver hq h2 hp h1 hb.power₂ hq₂ hb.power₁ hq₁ hg₁ hy hx hg hf he₂ hcx hcy⟩

theorem full_one (hg₁ : g₁^2 = c.q₁) (hg₂ : g₂^2 = c.q₂)
    (hb : Box 1 0.5813 c.P₁ c.P₂ c.q₁ c.q₂)
    (n : ℕ) (e : Block) (hn : 0 < n) (hfull : FinitePadding.Full c g₁ g₂ n e) :
    e.sumI ≤ n * c.rate :=
  Boxes.block_one CertifiedTails.entries5813 hb
    (block_data hg₁ hg₂ hb (by norm_num) RankOne.corner5813_x RankOne.corner5813_y n e hn hfull)

theorem full_ten (hg₁ : g₁^2 = c.q₁) (hg₂ : g₂^2 = c.q₂)
    (hb : Box 10 0.3821 c.P₁ c.P₂ c.q₁ c.q₂)
    (n : ℕ) (e : Block) (hn : 0 < n) (hfull : FinitePadding.Full c g₁ g₂ n e) :
    e.sumI ≤ n * c.rate :=
  Boxes.block_ten CertifiedTails.entries3821 hb
    (block_data hg₁ hg₂ hb (by norm_num) RankOne.corner3821_x RankOne.corner3821_y n e hn hfull)

/-- The capacity upper bound uses only finite priors, including the auxiliary
binary padding coordinate. The lower bound uses the physical code construction. -/
theorem capacity_of_finite (hg₁ : g₁^2 = c.q₁) (hg₂ : g₂^2 = c.q₂)
    (hp : 0 < c.P₁) (hq : 0 < c.P₂)
    (hu : ∀ n e, 0 < n → FinitePadding.Full c g₁ g₂ n e → e.sumI ≤ n * c.rate) :
    sSup (Operational.ratesFor c g₁ g₂) = c.rate := by
  have h := CodeAchieve.sharing hg₁ hg₂ hp hq (1/2) c.P₁ c.P₂ c.P₁ c.P₂
    (by norm_num) (by norm_num) c.hp₁ c.hp₂ c.hp₁ c.hp₂ (by ring) (by ring)
  rw [← add_mul, add_sub_cancel, one_mul] at h
  exact le_antisymm (FinitePadding.capacity_le hg₁ hg₂ hu)
    (Model.upper (RateBound.physical_capacity hg₁ hg₂) h)

/-- Corollary 1, first asymmetric box, for either sign of each physical gain. -/
theorem capacity_one (hg₁ : g₁^2 = c.q₁) (hg₂ : g₂^2 = c.q₂)
    (hb : Box 1 0.5813 c.P₁ c.P₂ c.q₁ c.q₂) :
    sSup (Operational.ratesFor c g₁ g₂) = c.rate :=
  capacity_of_finite hg₁ hg₂ hb.power₁ hb.power₂ (full_one hg₁ hg₂ hb)

/-- Corollary 1, second asymmetric box, for either sign of each physical gain. -/
theorem capacity_ten (hg₁ : g₁^2 = c.q₁) (hg₂ : g₂^2 = c.q₂)
    (hb : Box 10 0.3821 c.P₁ c.P₂ c.q₁ c.q₂) :
    sSup (Operational.ratesFor c g₁ g₂) = c.rate :=
  capacity_of_finite hg₁ hg₂ hb.power₁ hb.power₂ (full_ten hg₁ hg₂ hb)

open Operational

variable {P Q q r : ℝ}

/-- First box in the four-parameter capacity notation of the paper. -/
theorem corollary_one (a b : Bool) (hb : Box 1 0.5813 P Q q r) :
    sumCapacity a b q r P Q = TimeDivision.tinRate q r P Q := by
  let d : Channel := ⟨P, Q, q, r, hb.power₁.le, hb.power₂.le, hb.gain₁, hb.gain₂⟩
  change sumCapacity a b d.q₁ d.q₂ d.P₁ d.P₂ = d.rate
  unfold sumCapacity Encoding.capacity
  rw [physical a b d]
  exact capacity_one (gain_sq a d.hq₁) (gain_sq b d.hq₂) hb

/-- Second box in the four-parameter capacity notation of the paper. -/
theorem corollary_ten (a b : Bool) (hb : Box 10 0.3821 P Q q r) :
    sumCapacity a b q r P Q = TimeDivision.tinRate q r P Q := by
  let d : Channel := ⟨P, Q, q, r, hb.power₁.le, hb.power₂.le, hb.gain₁, hb.gain₂⟩
  change sumCapacity a b d.q₁ d.q₂ d.P₁ d.P₂ = d.rate
  unfold sumCapacity Encoding.capacity
  rw [physical a b d]
  exact capacity_ten (gain_sq a d.hq₁) (gain_sq b d.hq₂) hb

end
end TIN.MatrixBoxes
