import TIN.GeneralPath

/-!
# The two-column path criterion for a physical Gaussian interference channel

The two receivers may use different finite lists, and each path may have
its own length. All geometric conditions concern just the vertices and
the channel parameters. The two tail inequalities then imply the full
sum-deficit inequality and operational TIN optimality.
-/

namespace TIN.GeneralMixture

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open Deficits EntropyKL PhysicalCode KernelDPI Scaling Profiles MeasureTails
open GeneralPath PathIntegral

/-- A weighted collection at one receiver, with desired power P, outgoing
squared gain q, interfering power Q and incoming squared gain r. -/
structure Library (P q Q r : ℝ) (L : ℕ) where
  length : Fin L → ℕ
  vertex : Fin L → ℕ → Vertex
  weight : Fin L → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  normalized : ∑ i, weight i = 1
  nodes : ∀ i, ∀ k ≤ length i, Admissible (1/fraction (q*P)) (vertex i k)
  strict : ∀ i, ∀ k < length i, (vertex i k).a < (vertex i (k+1)).a
  diagonal : ∀ i, (vertex i 0).b = 0
  positive : ∀ i, 0 < (vertex i (length i)).a
  terminal : ∀ i, (vertex i (length i)).a ≤ 1/(fraction (q*P) + rho P q Q r)
  ratio : ∀ i, (vertex i (length i)).c = rho P q Q r*(vertex i (length i)).a
  rank_one : ∀ i, let w := vertex i (length i); w.b = Real.sqrt (w.a*w.c)

variable {P q Q r c : ℝ} {L M n : ℕ} {μ ν : Measure (Space n)}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private theorem fraction_lt {x : ℝ} (hx : 0 < x) : fraction x < 1 := by
  rw [fraction, div_lt_iff₀ (by positivity), one_mul]
  linarith

namespace Library

variable (m : Library P q Q r L)

def path (i : Fin L) := encode (m.vertex i) (m.length i)

def A (ξ : ℝ) := ∑ i, m.weight i * (m.path i).A ξ

def C (ξ : ℝ) := ∑ i, m.weight i * (m.path i).C ξ

theorem bounded (i : Fin L) : (m.path i).Bounded :=
  bounded_encode (m.nodes i) (m.strict i)

theorem A_above {ξ : ℝ} (h : 1 < ξ) : 0 ≤ m.A ξ :=
  Finset.sum_nonneg fun i _ => mul_nonneg (m.nonneg i) (Path.A_above (m.bounded i) h)

theorem C_above {ξ : ℝ} (h : 1 < ξ) : m.C ξ = 0 :=
  Finset.sum_eq_zero fun i _ => by rw [Path.C_above (m.bounded i) h, mul_zero]

/-- The contribution to the desired input after subtracting its outgoing deficit. -/
def ownSum (F : Curve) :=
  ∑ i, m.weight i * own F (fraction (q*P)) (m.path i)

/-- Contribution to the interfering input. -/
def crossSum (G : Curve) :=
  ∑ i, m.weight i * cross G (fraction (r*Q)) (m.path i)

/-- Apply the tail test for a single transmitter. The compact cutoff only
has to cover that transmitter's two sets of levels. -/
theorem column (w : Library Q r P q M) (F : Curve) (hP : 0 < P) (hq : 0 < q)
    (hQ : 0 < Q) (hr : 0 < r) (ht : ∀ ξ ∈ Ioc (0:ℝ) 1, 0 ≤ m.A ξ + w.C ξ) :
    0 ≤ m.ownSum F + w.crossSum F := by
  let π := fraction (q*P)
  let x := 1/(π + rho P q Q r)
  have hπ : 0 < π := by unfold π fraction; positivity
  have hπ' : π < 1 := fraction_lt (mul_pos hq hP)
  have hρ : 0 < rho P q Q r := by unfold rho; positivity
  have hx : π*x < 1 := by
    unfold x
    rw [← mul_div_assoc, mul_one,
      div_lt_iff₀ (by positivity), one_mul]
    exact lt_add_of_pos_right _ hρ
  let cut := max π (π*x)
  have hc : cut ∈ Ico (0:ℝ) 1 :=
    ⟨hπ.le.trans (le_max_left _ _), max_lt hπ' hx⟩
  have ha (i : Fin L) : OwnRange (m.path i) π cut :=
    own_encode (m.nodes i) (m.strict i) hπ
      ((mul_le_mul_of_nonneg_left (m.terminal i) hπ.le).trans (le_max_right _ _))
  have hb (i : Fin M) : CrossRange (w.path i) π cut :=
    cross_encode (w.nodes i) hπ (le_max_left _ _)
  obtain ⟨σ,hσ,hF⟩ := exists_initial_mass hc F.mono F.slope_cont F.slope_zero
  have ra := Represents.sum fun i =>
    (own_represents F hc hπ (le_max_left _ _) (ha i) hσ hF).mul (m.weight i)
  have rb := Represents.sum fun i =>
    (cross_represents F hc hπ (hb i) hσ hF).mul (w.weight i)
  unfold ownSum crossSum
  rw [(ra.add rb).2]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
  have h : 0 ≤ m.A (τ/π) + w.C (τ/π) := by
    rcases le_or_gt (τ/π) 1 with h | h
    · exact ht _ ⟨div_pos hτ.1 hπ,h⟩
    · rw [w.C_above h, add_zero]
      exact m.A_above h
  simpa only [Pi.zero_apply,A,C,mul_add,Finset.mul_sum,mul_left_comm π] using
    mul_nonneg hπ.le h

/-- Average the path inequality at one receiver with its own weights. -/
theorem row {gain : ℝ} (hn : 0 < n) (hP : 0 < P) (hq : 0 < q) (hQ : 0 < Q)
    (hr : 0 < r) (hg : gain^2 = r) (hx : Centered μ P) (hy : Centered ν Q)
    {F G : Curve} (hF : F.D = ScalarNormalize.value μ P) (hG : G.D = ScalarNormalize.value ν Q) :
    m.ownSum F + m.crossSum G ≤
      (entropy (stdGaussian (Space n)) - Deficits.h n (entropy (μ ∗ noisy gain ν)) (P+(1+r*Q))) -
      F.D (fraction (q*P)) := by
  let π := fraction (q*P)
  let ρ := fraction (r*Q)
  let E := entropy (stdGaussian (Space n)) - Deficits.h n (entropy (μ ∗ noisy gain ν)) (P+(1+r*Q))
  have hπ : 0 < π := by unfold π fraction; positivity
  have hρ : 0 < ρ := by unfold ρ fraction; positivity
  have he (i : Fin L) : pathBound F G π ρ (m.path i) ≤ E := by
    rw [path, pathBound_encode F G (m.nodes i) (m.strict i) hπ hρ (fraction_lt (mul_pos hr hQ))]
    exact of_curves hn hP hq hQ hr hg hx hy hF hG _ _ (m.nodes i) (m.strict i)
      (m.diagonal i) (m.positive i) (m.terminal i) (m.ratio i) (m.rank_one i)
  unfold ownSum crossSum
  rw [← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ i, m.weight i * (E - F.D π) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_add, ← pathBound_split]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right (he i) _) (m.nonneg i)
    _ = _ := by rw [← Finset.sum_mul, m.normalized, one_mul]

end Library

/-- The path mixture test, in the normalized coordinate of each transmitter. -/
def Test (m : Library P q Q r L) (w : Library Q r P q M) : Prop :=
  (∀ ξ ∈ Ioc (0:ℝ) 1, 0 ≤ m.A ξ + w.C ξ) ∧
  (∀ ξ ∈ Ioc (0:ℝ) 1, 0 ≤ w.A ξ + m.C ξ)

variable {d : Channel} {g₁ g₂ : ℝ} {m : Library d.P₁ d.q₁ d.P₂ d.q₂ L}
    {w : Library d.P₂ d.q₂ d.P₁ d.q₁ M}

/-- The physical deficit inequality for every pair of independent input laws. -/
theorem sum_deficit (hg₁ : g₁^2 = d.q₁) (hg₂ : g₂^2 = d.q₂)
    (hP : 0 < d.P₁) (hq : 0 < d.q₁) (hQ : 0 < d.P₂) (hr : 0 < d.q₂)
    (ht : Test m w) (hn : 0 < n) (hx : Centered μ d.P₁) (hy : Centered ν d.P₂) :
    let e := channelBlock μ ν g₁ g₂
    F₁ d n e + F₂ d n e ≤ E₁ d n e + E₂ d n e := by
  let F := GeneralCurve.curve hn hP hx
  let G := GeneralCurve.curve hn hQ hy
  let e := channelBlock μ ν g₁ g₂
  have hF : F.D = ScalarNormalize.value μ d.P₁ := rfl
  have hG : G.D = ScalarNormalize.value ν d.P₂ := rfl
  have hf : F.D (fraction (d.q₁*d.P₁)) = F₁ d n e := GeneralCurve.value_fraction hP hx hg₁
  have hh : G.D (fraction (d.q₂*d.P₂)) = F₂ d n e := GeneralCurve.value_fraction hQ hy hg₂
  have h₁ : m.ownSum F + m.crossSum G ≤ E₁ d n e - F₁ d n e := by
    rw [← hf]
    exact m.row hn hP hq hQ hr hg₂ hx hy hF hG
  have h₂ : w.ownSum G + w.crossSum F ≤ E₂ d n e - F₂ d n e := by
    rw [← hh]
    exact w.row hn hQ hr hP hq hg₁ hy hx hG hF
  change F₁ d n e + F₂ d n e ≤ E₁ d n e + E₂ d n e
  linarith only [h₁,h₂,m.column w F hP hq hQ hr ht.1,w.column m G hQ hr hP hq ht.2]

theorem block_bound (hg₁ : g₁^2 = d.q₁) (hg₂ : g₂^2 = d.q₂)
    (hP : 0 < d.P₁) (hq : 0 < d.q₁) (hQ : 0 < d.P₂) (hr : 0 < d.q₂)
    (ht : Test m w) (hn : 0 < n) (hx : Centered μ d.P₁) (hy : Centered ν d.P₂) :
    (channelBlock μ ν g₁ g₂).sumI ≤ n * d.rate := by
  apply (sum_bound_iff d n _).mpr
  have hs := sum_deficit hg₁ hg₂ hP hq hQ hr ht hn hx hy
  dsimp only at hs
  linarith only [hs]

/-- For either sign of both gains, the two normalized tail inequalities
imply operational sum capacity. The converse uses the exact-power bound
on the finite padded codebook. -/
theorem capacity (hg₁ : g₁^2 = d.q₁) (hg₂ : g₂^2 = d.q₂)
    (hP : 0 < d.P₁) (hq : 0 < d.q₁) (hQ : 0 < d.P₂) (hr : 0 < d.q₂)
    (ht : Test m w) :
    sSup (Operational.ratesFor d g₁ g₂) = d.rate := by
  apply MatrixBoxes.capacity_of_finite hg₁ hg₂ hP hQ
  intro n e hn hfull
  obtain ⟨i,j,_,_,p,q,x,y,hp,h1,hq',h2,hx,hy,rfl⟩ := hfull
  have := MatrixKL.law_prob hp h1 x
  have := MatrixKL.law_prob hq' h2 y
  exact block_bound hg₁ hg₂ hP hq hQ hr ht hn hx hy

open Operational

/-- The criterion in the four channel parameters and two signs of the paper. -/
theorem optimal {m : Library P q Q r L} {w : Library Q r P q M} (a b : Bool)
    (hP : 0 < P) (hq : 0 < q) (hQ : 0 < Q) (hr : 0 < r) (ht : Test m w) :
    sumCapacity a b q r P Q = TimeDivision.tinRate q r P Q := by
  let d : Channel := ⟨P,Q,q,r,hP.le,hQ.le,hq.le,hr.le⟩
  change sumCapacity a b d.q₁ d.q₂ d.P₁ d.P₂ = d.rate
  unfold sumCapacity Encoding.capacity
  rw [physical a b d]
  exact capacity (gain_sq a d.hq₁) (gain_sq b d.hq₂) hP hq hQ hr ht

end
end TIN.GeneralMixture


