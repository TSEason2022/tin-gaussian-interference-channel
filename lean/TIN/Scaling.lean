import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# From a symmetric corner to an asymmetric region

Appendix D, equations (58), (60)–(62), (93), (95). We use the real-valued
closed form of the fraction of an affine segment above a threshold. Edge
data store the square of the off-diagonal increment. A receiver rescales
this square and its second diagonal coordinate by the same factor.

The infimum bound (95) is a hypothesis on the given finite mixture. The
results transport it to both input columns throughout (62). Verifying a
particular data file, deriving the path inequalities from matrix observations,
and the information-theoretic converse are separate tasks.
-/

namespace TIN.Scaling

noncomputable section

/-- The two scalar inequalities tested in (93), combined as in (95). -/
def cornerValues (A C : ℝ → ℝ) : Set ℝ :=
  {z | ∃ x v : ℝ, 0 < x ∧ x ≤ v ∧ v ≤ 1 ∧
      z = min (A x) (A x + x / v * C v)}

variable {δ x κ : ℝ}

section

variable {A C : ℝ → ℝ}

/-- A positive bound on the infimum in (95) gives both pointwise bounds.
The real infimum cannot be the default value for an unbounded set. -/
theorem corner_pointwise (hδ : 0 ≤ δ) (h95 : δ < sInf (cornerValues A C))
    {v : ℝ} (hx : 0 < x) (hxv : x ≤ v) (hv : v ≤ 1) :
    δ < A x ∧ δ < A x + x / v * C v := by
  have hb : BddBelow (cornerValues A C) := by
    by_contra hn
    rw [Real.sInf_of_not_bddBelow hn] at h95
    exact h95.not_ge hδ
  exact lt_min_iff.mp (lt_of_lt_of_le h95 (csInf_le hb ⟨x, v, hx, hxv, hv, rfl⟩))

/-- When the other receiver scales by κ, its threshold is x/κ.
If this exceeds one, only A contributes. Equality at one stays in (93). -/
theorem scaled_margin (hδ : 0 ≤ δ) (h95 : δ < sInf (cornerValues A C))
    (hc : ∀ v, 1 < v → C v = 0) (hk : 0 < κ) (hk1 : κ ≤ 1)
    (hx : 0 < x) (hx1 : x ≤ 1) :
    δ < A x + κ * C (x / κ) := by
  have horder : x ≤ x / κ := (le_div_iff₀ hk).2 (mul_le_of_le_one_right hx.le hk1)
  rcases le_or_gt (x / κ) 1 with hv | hv
  · have h := (corner_pointwise hδ h95 hx horder hv).2
    rwa [div_div_eq_mul_div, mul_div_cancel_left₀ _ hx.ne'] at h
  · rw [hc _ hv, mul_zero, add_zero]
    exact (corner_pointwise hδ h95 hx le_rfl hx1).1

end

/-- Closed form of Θₓ(u,v) in (60). At a constant level, the entire mass
counts at the threshold itself. -/
def theta (x u v : ℝ) : ℝ :=
  if x ≤ min u v then 1 else
  if max u v < x then 0 else (max u v - x) / (max u v - min u v)

theorem theta_nonneg (x u v : ℝ) : 0 ≤ theta x u v := by
  unfold theta
  split
  · exact zero_le_one
  split
  · exact le_rfl
  next h =>
    exact div_nonneg (sub_nonneg.mpr (le_of_not_gt h))
      (sub_nonneg.mpr ((min_le_left u v).trans (le_max_left u v)))

theorem theta_vanish {u v : ℝ} (hx : 1 < x) (hu : u ≤ 1) (hv : v ≤ 1) :
    theta x u v = 0 := by
  have h : max u v < x := lt_of_le_of_lt (max_le hu hv) hx
  have h' : min u v < x := lt_of_le_of_lt ((min_le_left u v).trans hu) hx
  simp only [theta, h'.not_ge, h, ↓reduceIte]

theorem theta_scale (hk : 0 < κ) (x u v : ℝ) :
    theta x (κ * u) (κ * v) = theta (x / κ) u v := by
  simp only [theta, ← mul_min_of_nonneg u v hk.le, ← mul_max_of_nonneg u v hk.le,
      div_le_iff₀ hk, lt_div_iff₀ hk, mul_comm (min u v) κ, mul_comm (max u v) κ]
  split
  · rfl
  split
  · rfl
  rw [← mul_div_mul_left (max u v - x / κ) (max u v - min u v) hk.ne',
    mul_sub, mul_div_cancel₀ _ hk.ne', mul_sub]

/-- Data used by the two tail formulas on one edge, with db2 = (Δb)². -/
structure Edge where
  da : ℝ
  db2 : ℝ
  dc : ℝ
  d₀ : ℝ
  d₁ : ℝ
  s₀ : ℝ
  s₁ : ℝ
  u₀ : ℝ
  u₁ : ℝ

def Edge.scale (e : Edge) (κ : ℝ) : Edge :=
  { e with db2 := κ * e.db2, dc := κ * e.dc,
           s₀ := κ * e.s₀, s₁ := κ * e.s₁, u₀ := κ * e.u₀, u₁ := κ * e.u₁ }

def Edge.K (e : Edge) : ℝ := max (e.db2 / e.da - e.dc) 0
def Edge.W (e : Edge) : ℝ := e.dc + e.K
def Edge.aTerm (e : Edge) (x : ℝ) : ℝ := e.da * theta x e.d₀ e.d₁
def Edge.cTerm (e : Edge) (x : ℝ) : ℝ :=
  e.W * theta x e.s₀ e.s₁ - e.K * theta x e.u₀ e.u₁

theorem Edge.K_scale (e : Edge) (hk : 0 ≤ κ) :
    (e.scale κ).K = κ * e.K := by
  simp only [K, scale, mul_max_of_nonneg _ _ hk, mul_zero, mul_sub, mul_div_assoc]

theorem Edge.W_scale (e : Edge) (hk : 0 ≤ κ) :
    (e.scale κ).W = κ * e.W := by
  rw [W, W, K_scale e hk, mul_add]
  rfl

theorem Edge.cTerm_scale (e : Edge) (hk : 0 < κ) (x : ℝ) :
    (e.scale κ).cTerm x = κ * e.cTerm (x / κ) := by
  rw [cTerm, cTerm, K_scale e hk.le, W_scale e hk.le]
  simp only [scale, theta_scale hk, mul_sub, mul_assoc]


/-- The part of the path data used in (60). -/
structure Path (N : ℕ) where
  a₀ : ℝ
  c₀ : ℝ
  edge : Fin N → Edge

variable {N L : ℕ}

/-- Consequences of (57) needed to control tails above one. -/
def Path.Bounded (p : Path N) : Prop :=
  p.c₀ ≤ 1 ∧ ∀ k, 0 < (p.edge k).da ∧
    (p.edge k).s₀ ≤ 1 ∧ (p.edge k).s₁ ≤ 1 ∧ (p.edge k).u₀ ≤ 1 ∧ (p.edge k).u₁ ≤ 1

def Path.scale (p : Path N) (κ : ℝ) : Path N :=
  {p with c₀ := κ * p.c₀, edge := fun k => (p.edge k).scale κ}

def Path.A (p : Path N) (x : ℝ) : ℝ :=
  max (p.a₀ - x) 0 - max (1 - x) 0 + ∑ k, (p.edge k).aTerm x

def Path.C (p : Path N) (x : ℝ) : ℝ :=
  max (p.c₀ - x) 0 + ∑ k, (p.edge k).cTerm x

theorem Path.A_above {p : Path N} (hp : p.Bounded) (hx : 1 < x) : 0 ≤ p.A x := by
  rw [A, max_eq_right (sub_nonpos.mpr hx.le), sub_zero]
  exact add_nonneg (le_max_right _ _) (Finset.sum_nonneg fun k _ =>
    mul_nonneg (hp.2 k).1.le (theta_nonneg _ _ _))

theorem Path.C_above {p : Path N} (hp : p.Bounded) (hx : 1 < x) : p.C x = 0 := by
  rw [C, max_eq_right (sub_nonpos.mpr (hp.1.trans hx.le)), zero_add]
  apply Finset.sum_eq_zero
  intro k _
  obtain ⟨_, hs₀, hs₁, hu₀, hu₁⟩ := hp.2 k
  rw [Edge.cTerm, theta_vanish hx hs₀ hs₁, theta_vanish hx hu₀ hu₁,
    mul_zero, mul_zero, sub_zero]

theorem Path.A_scale (p : Path N) (κ x : ℝ) : (p.scale κ).A x = p.A x := rfl

theorem Path.C_scale (p : Path N) (hk : 0 < κ) (x : ℝ) :
    (p.scale κ).C x = κ * p.C (x / κ) := by
  simp only [C, scale, Edge.cTerm_scale _ hk, mul_add, Finset.mul_sum,
    mul_max_of_nonneg _ _ hk.le, mul_sub, mul_div_cancel₀ _ hk.ne', mul_zero]

/-- At a corner the same probability vector is used at both receivers. -/
structure Mixture (L N : ℕ) where
  path : Fin L → Path N
  weight : Fin L → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  normalized : ∑ i, weight i = 1

def Mixture.Bounded (m : Mixture L N) : Prop := ∀ i, (m.path i).Bounded

def Mixture.scale (m : Mixture L N) (κ : ℝ) : Mixture L N :=
  {m with path := fun i => (m.path i).scale κ}

def Mixture.A (m : Mixture L N) (x : ℝ) : ℝ :=
  ∑ i, m.weight i * (m.path i).A x

def Mixture.C (m : Mixture L N) (x : ℝ) : ℝ :=
  ∑ i, m.weight i * (m.path i).C x

variable {m : Mixture L N}

theorem Mixture.A_above (hm : m.Bounded) (hx : 1 < x) : 0 ≤ m.A x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (m.nonneg i) (Path.A_above (hm i) hx)

theorem Mixture.C_above (hm : m.Bounded) (hx : 1 < x) : m.C x = 0 :=
  Finset.sum_eq_zero fun i _ => by rw [Path.C_above (hm i) hx, mul_zero]

theorem Mixture.A_scale (m : Mixture L N) (κ x : ℝ) :
    (m.scale κ).A x = m.A x := rfl

theorem Mixture.C_scale (m : Mixture L N) (hk : 0 < κ) (x : ℝ) :
    (m.scale κ).C x = κ * m.C (x / κ) := by
  simp only [C, scale, Path.C_scale _ hk, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

/-- The normalized tail of input i uses A at receiver i and C at receiver j. -/
def column (m : Mixture L N) (κi κj x : ℝ) : ℝ :=
  (m.scale κi).A x + (m.scale κj).C x

/-- Undo the change of units in (61). The scale πᵢ belongs to the input
column, while the second path term still comes from the other receiver. -/
def physicalTail (m : Mixture L N) (πi κi κj τ : ℝ) : ℝ :=
  πi * column m κi κj (τ / πi)

/-- The strict corner margin survives up to and including x = 1.
For larger x the column remains nonnegative. -/
theorem column_bound (hm : m.Bounded) (hδ : 0 ≤ δ)
    (h95 : δ < sInf (cornerValues m.A m.C))
    (κi : ℝ) {κj : ℝ} (hk : 0 < κj) (hk1 : κj ≤ 1) (hx : 0 < x) :
    0 ≤ column m κi κj x ∧ (x ≤ 1 → δ < column m κi κj x) := by
  rw [column, Mixture.A_scale, Mixture.C_scale m hk]
  rcases le_or_gt x 1 with h | h
  · have hstrict := scaled_margin hδ h95 (fun _ ht => Mixture.C_above hm ht) hk hk1 hx h
    exact ⟨hδ.trans hstrict.le, fun _ => hstrict⟩
  · have h' : 1 < x / κj :=
      h.trans_le ((le_div_iff₀ hk).2 (mul_le_of_le_one_right hx.le hk1))
    rw [Mixture.C_above hm h', mul_zero, add_zero]
    exact ⟨Mixture.A_above hm h, fun hx1 => False.elim (h.not_ge hx1)⟩


/-- Interference fraction πᵢ at the opposite receiver, with z = qᵢPᵢ. -/
def fraction (z : ℝ) : ℝ := z / (1 + z)

/-- Local arguments are the power and outgoing squared gain for i, then for j. -/
def rho (P q Q r : ℝ) : ℝ := q * (1 + r * Q) / (1 + q * P)

def kappa (g P q Q r : ℝ) : ℝ := rho P q Q r / g ^ 2

/-- The four inequalities (62), with the power and gain domains. -/
structure Box (P₀ g₀ P₁ P₂ q₁ q₂ : ℝ) : Prop where
  power₁ : 0 < P₁
  power₂ : 0 < P₂
  gain₁ : 0 ≤ q₁
  gain₂ : 0 ≤ q₂
  mass₁ : q₁ * P₁ ≤ P₀ * g₀ ^ 2
  mass₂ : q₂ * P₂ ≤ P₀ * g₀ ^ 2
  rho₁ : rho P₁ q₁ P₂ q₂ ≤ g₀ ^ 2
  rho₂ : rho P₂ q₂ P₁ q₁ ≤ g₀ ^ 2

theorem fraction_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    fraction a ≤ fraction b := by
  rw [fraction, fraction, div_le_div_iff₀
    (add_pos_of_pos_of_nonneg one_pos ha)
    (add_pos_of_pos_of_nonneg one_pos (ha.trans hab))]
  linarith

variable {P₀ g₀ P₁ P₂ q₁ q₂ P q Q r : ℝ}

/-- Endpoint and diagonal restrictions for one receiver in the positive-gain case.
The corner diagonal is (x*, g₀² x*), and xᵢ = 1/(πᵢ+ρᵢ). -/
def Endpoint (P₀ g₀ P q Q r : ℝ) : Prop :=
  let p := fraction (q * P)
  let p₀ := fraction (P₀ * g₀ ^ 2)
  let a := 1 / (p₀ + g₀ ^ 2)
  let k := kappa g₀ P q Q r
  0 < k ∧ k ≤ 1 ∧ 0 < p ∧ p ≤ p₀ ∧ 1 / p₀ ≤ 1 / p ∧
    0 < a ∧ a ≤ 1 / (p + rho P q Q r) ∧ k * (g₀ ^ 2 * a) = rho P q Q r * a

theorem endpoint_of_box (hg : 0 < g₀) (hp : 0 < P) (hq : 0 < q)
    (hQ : 0 < Q) (hr : 0 ≤ r) (hz : q * P ≤ P₀ * g₀ ^ 2)
    (hρ : rho P q Q r ≤ g₀ ^ 2) : Endpoint P₀ g₀ P q Q r := by
  have ha := mul_pos hq hp
  have hb := add_pos one_pos ha
  have hc : 0 < rho P q Q r :=
    div_pos (mul_pos hq (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hr hQ.le))) hb
  have hd : 0 < fraction (q * P) := div_pos ha hb
  have he := fraction_mono ha.le hz
  have hf := pow_pos hg 2
  refine ⟨div_pos hc hf, (div_le_one hf).2 hρ, hd, he, one_div_le_one_div_of_le hd he,
    one_div_pos.mpr (add_pos (hd.trans_le he) hf),
    one_div_le_one_div_of_le (add_pos hd hc) (add_le_add he hρ), ?_⟩
  rw [kappa, ← mul_assoc, div_mul_cancel₀ _ hf.ne']

/-- If the other transmitter has zero outgoing gain, then Bⱼ = 1.
The strict corner inequality implies q < 1 without dividing by a zero gain. -/
theorem axis_lt_one (hcorner : fraction (P₀ * g₀ ^ 2) + g₀ ^ 2 < 1)
    (hp : 0 < P) (hq : 0 ≤ q) (hr : r = 0)
    (hz : q * P ≤ P₀ * g₀ ^ 2) (hρ : rho P q Q r ≤ g₀ ^ 2) : q < 1 := by
  have ha := mul_nonneg hq hp.le
  have h := lt_of_le_of_lt (add_le_add (fraction_mono ha hz) hρ) hcorner
  rw [fraction, rho, hr, zero_mul, add_zero, mul_one, ← add_div,
    div_lt_iff₀ (add_pos_of_pos_of_nonneg one_pos ha), one_mul] at h
  linarith

/-- The two receiver factors have opposite roles in the two columns.
The second conjunct in each column gives (61) with strict margin δ. -/
def BothColumns (m : Mixture L N) (δ κ₁ κ₂ : ℝ) : Prop :=
  ∀ x : ℝ, 0 < x →
    (0 ≤ column m κ₁ κ₂ x ∧ (x ≤ 1 → δ < column m κ₁ κ₂ x)) ∧
    (0 ≤ column m κ₂ κ₁ x ∧ (x ≤ 1 → δ < column m κ₂ κ₁ x))

/-- In physical coordinates both columns are nonnegative for every
threshold in (0,1). The strict bound πᵢ δ holds through τ = πᵢ. -/
theorem BothColumns.physical {κ₁ κ₂ π₁ π₂ τ : ℝ}
    (h : BothColumns m δ κ₁ κ₂) (hp₁ : 0 < π₁) (hp₂ : 0 < π₂)
    (ht : 0 < τ) :
    (0 ≤ physicalTail m π₁ κ₁ κ₂ τ ∧ (τ ≤ π₁ → π₁ * δ < physicalTail m π₁ κ₁ κ₂ τ)) ∧
    (0 ≤ physicalTail m π₂ κ₂ κ₁ τ ∧ (τ ≤ π₂ → π₂ * δ < physicalTail m π₂ κ₂ κ₁ τ)) := by
  have h₁ := (h _ (div_pos ht hp₁)).1
  have h₂ := (h _ (div_pos ht hp₂)).2
  exact ⟨⟨mul_nonneg hp₁.le h₁.1, fun ht₁ =>
    mul_lt_mul_of_pos_left (h₁.2 ((div_le_one hp₁).2 ht₁)) hp₁⟩,
    ⟨mul_nonneg hp₂.le h₂.1, fun ht₂ =>
    mul_lt_mul_of_pos_left (h₂.2 ((div_le_one hp₂).2 ht₂)) hp₂⟩⟩

/-- Either the channel is on a weak Z axis, or both receiver scalings are
valid and the two column bounds hold for the transformed path mixtures. -/
def Transfer (m : Mixture L N) (δ P₀ g₀ P₁ P₂ q₁ q₂ : ℝ) : Prop :=
  (q₁ = 0 ∧ q₂ < 1) ∨ (q₂ = 0 ∧ q₁ < 1) ∨
    (0 < q₁ ∧ 0 < q₂ ∧ Endpoint P₀ g₀ P₁ q₁ P₂ q₂ ∧ Endpoint P₀ g₀ P₂ q₂ P₁ q₁ ∧
      BothColumns m δ (kappa g₀ P₁ q₁ P₂ q₂) (kappa g₀ P₂ q₂ P₁ q₁))

/-- Transport (95) to both columns of every positive-gain channel in (62),
with separate algebraic Z-channel conclusions on the two axes. -/
theorem box_transfer (hm : m.Bounded) (hδ : 0 ≤ δ)
    (h95 : δ < sInf (cornerValues m.A m.C)) (hg : 0 < g₀)
    (hcorner : fraction (P₀ * g₀ ^ 2) + g₀ ^ 2 < 1)
    (hb : Box P₀ g₀ P₁ P₂ q₁ q₂) :
    Transfer m δ P₀ g₀ P₁ P₂ q₁ q₂ := by
  rcases hb.gain₁.eq_or_lt with h | h₁
  · exact Or.inl ⟨h.symm, axis_lt_one hcorner hb.power₂ hb.gain₂ h.symm hb.mass₂ hb.rho₂⟩
  rcases hb.gain₂.eq_or_lt with h | h₂
  · exact Or.inr (Or.inl ⟨h.symm, axis_lt_one hcorner hb.power₁ hb.gain₁ h.symm hb.mass₁ hb.rho₁⟩)
  have e₁ := endpoint_of_box hg hb.power₁ h₁ hb.power₂ hb.gain₂ hb.mass₁ hb.rho₁
  have e₂ := endpoint_of_box hg hb.power₂ h₂ hb.power₁ hb.gain₁ hb.mass₂ hb.rho₂
  refine Or.inr (Or.inr ⟨h₁, h₂, e₁, e₂, ?_⟩)
  intro x hx
  exact ⟨column_bound hm hδ h95 _ e₂.1 e₂.2.1 hx, column_bound hm hδ h95 _ e₁.1 e₁.2.1 hx⟩

/-- First region in Corollary 1, with the strict 0.000038 bound of (95). -/
theorem box_one (hm : m.Bounded) (h95 : 0.000038 < sInf (cornerValues m.A m.C))
    (hb : Box 1 0.5813 P₁ P₂ q₁ q₂) :
    Transfer m 0.000038 1 0.5813 P₁ P₂ q₁ q₂ :=
  box_transfer hm (by norm_num) h95 (by norm_num) (by norm_num [fraction]) hb

/-- Second region in Corollary 1, with the strict 0.000026 bound of (95). -/
theorem box_ten (hm : m.Bounded) (h95 : 0.000026 < sInf (cornerValues m.A m.C))
    (hb : Box 10 0.3821 P₁ P₂ q₁ q₂) :
    Transfer m 0.000026 10 0.3821 P₁ P₂ q₁ q₂ :=
  box_transfer hm (by norm_num) h95 (by norm_num) (by norm_num [fraction]) hb

end

end TIN.Scaling
