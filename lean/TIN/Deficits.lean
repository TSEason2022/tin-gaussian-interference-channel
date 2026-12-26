import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Entropy deficits and the conditional TIN converse

Equations (11)–(13) use finite differential entropies in nats. A block records
the five raw entropy values before scaling. The interpretation as a real Gaussian
interference channel uses independent input vectors, independent white Gaussian
noises and the standard entropy formulas for translation and scaling. We prove
the algebra of those formulas, the power-padding reduction and the limit of the
Fano bounds. The law-level facts (including Gaussian maximal entropy, entropy
additivity for independent repetitions, and Fano with data processing) enter
through explicit hypotheses. This file does not derive them from probability laws.
-/

namespace TIN.Deficits

noncomputable section

open Filter Topology

/-- Per-user powers and squared outgoing cross gains. Zero powers are allowed
for the auxiliary scalar channel used in the padding argument. -/
structure Channel where
  P₁ : ℝ
  P₂ : ℝ
  q₁ : ℝ
  q₂ : ℝ
  hp₁ : 0 ≤ P₁
  hp₂ : 0 ≤ P₂
  hq₁ : 0 ≤ q₁
  hq₂ : 0 ≤ q₂

namespace Channel

variable (c : Channel)

def B₁ := 1 + c.q₂ * c.P₂
def B₂ := 1 + c.q₁ * c.P₁
def S₁ := c.P₁ + c.B₁
def S₂ := c.P₂ + c.B₂

theorem B₁_pos : 0 < c.B₁ :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg c.hq₂ c.hp₂)
theorem B₂_pos : 0 < c.B₂ :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg c.hq₁ c.hp₁)
theorem S₁_pos : 0 < c.S₁ := add_pos_of_nonneg_of_pos c.hp₁ c.B₁_pos
theorem S₂_pos : 0 < c.S₂ := add_pos_of_nonneg_of_pos c.hp₂ c.B₂_pos

/-- Equation (3), in nats per channel use. -/
def rate := Real.log (c.S₁ / c.B₁) / 2 + Real.log (c.S₂ / c.B₂) / 2

theorem rate_nonneg : 0 ≤ c.rate := by
  have aux {P B : ℝ} (hp : 0 ≤ P) (hb : 0 < B) :
      0 ≤ Real.log ((P + B) / B) / 2 := by
    apply div_nonneg _ (by norm_num)
    apply Real.log_nonneg
    rw [le_div_iff₀ hb, one_mul]
    exact le_add_of_nonneg_left hp
  exact add_nonneg (aux c.hp₁ c.B₁_pos) (aux c.hp₂ c.B₂_pos)

end Channel

/-- Entropies of a standard Gaussian vector, the two outputs and the two
disturbances, in receiver order. -/
structure Block where
  hZ : ℝ
  hY₁ : ℝ
  hY₂ : ℝ
  hV₁ : ℝ
  hV₂ : ℝ

/-- Entropy of a block with raw entropy H after division by the square root
of the reference power v. The channel powers used below are strictly positive. -/
def h (n : ℕ) (H v : ℝ) := H - n * Real.log (Real.sqrt v)

/-- Mutual information formula for an additive channel with independent
disturbance. The two arguments are the unscaled output and disturbance entropies. -/
def I (hY hV : ℝ) := hY - hV

def Block.sumI (e : Block) := I e.hY₁ e.hV₁ + I e.hY₂ e.hV₂

variable (c : Channel) (n : ℕ) (e : Block)

/-- Equation (11). The disturbance deficit indexed by transmitter 1 is taken
at receiver 2, and conversely for transmitter 2. -/
def E₁ := e.hZ - h n e.hY₁ c.S₁
def E₂ := e.hZ - h n e.hY₂ c.S₂
def F₁ := e.hZ - h n e.hV₂ c.B₂
def F₂ := e.hZ - h n e.hV₁ c.B₁

/-- The gap at one receiver, using only the two log identities. -/
theorem receiver_gap (z y v : ℝ) {S B : ℝ} (hS : 0 < S) (hB : 0 < B) :
    n * (Real.log (S / B) / 2) - I y v = (z - h n y S) - (z - h n v B) := by
  unfold I h
  rw [Real.log_div hS.ne' hB.ne', Real.log_sqrt hS.le, Real.log_sqrt hB.le]
  ring

/-- Equation (12), grouped first by receiver. -/
theorem receiver_identity :
    n * c.rate - e.sumI = (E₁ c n e - F₂ c n e) + (E₂ c n e - F₁ c n e) := by
  unfold Channel.rate Block.sumI E₁ E₂ F₁ F₂
  rw [← receiver_gap n e.hZ e.hY₁ e.hV₁ c.S₁_pos c.B₁_pos,
      ← receiver_gap n e.hZ e.hY₂ e.hV₂ c.S₂_pos c.B₂_pos]
  ring

/-- Equation (12), grouped by transmitter. -/
theorem sum_identity :
    n * c.rate - e.sumI = (E₁ c n e - F₁ c n e) + (E₂ c n e - F₂ c n e) := by
  rw [receiver_identity]
  ring

/-- An exact sign test, valid for an arbitrary block of raw entropies. -/
theorem sum_bound_iff :
    e.sumI ≤ n * c.rate ↔ 0 ≤ (E₁ c n e - F₁ c n e) + (E₂ c n e - F₂ c n e) := by
  rw [← sum_identity, sub_nonneg]

/-- The two receiver inequalities and coefficient constraints of (13). -/
def Rows (a₁ a₂ b₁ b₂ : ℝ) : Prop :=
  a₁ * F₁ c n e ≤ E₁ c n e + b₁ * F₂ c n e ∧
  a₂ * F₂ c n e ≤ E₂ c n e + b₂ * F₁ c n e ∧
  1 + b₂ ≤ a₁ ∧ 1 + b₁ ≤ a₂

/-- Only the two disturbance deficits require a sign assumption. The weights
themselves may have either sign. -/
theorem weighted_bound {a₁ a₂ b₁ b₂ : ℝ}
    (hf₁ : 0 ≤ F₁ c n e) (hf₂ : 0 ≤ F₂ c n e)
    (rows : Rows c n e a₁ a₂ b₁ b₂) : e.sumI ≤ n * c.rate := by
  obtain ⟨r₁, r₂, ha₁, ha₂⟩ := rows
  apply (sum_bound_iff c n e).mpr
  linarith only [r₁, r₂, mul_le_mul_of_nonneg_right ha₁ hf₁,
    mul_le_mul_of_nonneg_right ha₂ hf₂]

/-- When q₁ = 0, the weak Z-channel degradation uses an independent Gaussian
of variance 1 - q₂. The noise and output reference variances transform correctly. -/
theorem axis_variances (h₁ : c.q₁ = 0) (h₂ : c.q₂ ≤ 1) :
    0 ≤ 1 - c.q₂ ∧ c.q₂ * c.B₂ + (1 - c.q₂) = 1 ∧
    c.q₂ * c.S₂ + (1 - c.q₂) = c.B₁ := by
  refine ⟨sub_nonneg.mpr h₂, ?_, ?_⟩
  · simp [Channel.B₂, h₁]
  · simp only [Channel.S₂, Channel.B₂, Channel.B₁, h₁]
    ring

/-- Conditional axis case. A noise-only disturbance at receiver 2 gives
F₁ = 0. Assume the Gaussian maximum-entropy bound for Y₁ and the normalized
entropy comparison from data processing for the degradation Y₂ to V₁. -/
theorem axis_bound (h₁ : c.q₁ = 0) (noise : e.hV₂ = e.hZ)
    (maximum : h n e.hY₁ c.S₁ ≤ e.hZ)
    (dpi : h n e.hY₂ c.S₂ ≤ h n e.hV₁ c.B₁) :
    Rows c n e 1 1 0 0 ∧ e.sumI ≤ n * c.rate := by
  have zero : F₁ c n e = 0 := by simp [F₁, h, Channel.B₂, h₁, noise]
  have left : F₁ c n e ≤ E₁ c n e := zero.le.trans (sub_nonneg.mpr maximum)
  have right : F₂ c n e ≤ E₂ c n e := sub_le_sub_left dpi e.hZ
  constructor
  · simpa [Rows] using And.intro left right
  · exact (sum_bound_iff c n e).mpr (add_nonneg (sub_nonneg.mpr left) (sub_nonneg.mpr right))

/-! ## Centering and padding with one Gaussian coordinate -/

/-- Energy of the appended coordinate after m repetitions of a centered
length-n input with total energy A and per-coordinate constraint P. -/
def extra (n m : ℕ) (P A : ℝ) := P + m * (n * P - A)

theorem extra_nonneg (m : ℕ) {P A : ℝ} (hp : 0 ≤ P) (ha : A ≤ n * P) :
    0 ≤ extra n m P A :=
  add_nonneg hp (mul_nonneg (Nat.cast_nonneg m) (sub_nonneg.mpr ha))

theorem energy_balance (m : ℕ) (P A : ℝ) :
    m * A + extra n m P A = ((m * n + 1 : ℕ) : ℝ) * P := by
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  unfold extra
  ring

/-- The appended scalar channel uses the original gains. -/
def paddingChannel (m : ℕ) {A₁ A₂ : ℝ}
    (ha₁ : A₁ ≤ n * c.P₁) (ha₂ : A₂ ≤ n * c.P₂) : Channel where
  P₁ := extra n m c.P₁ A₁
  P₂ := extra n m c.P₂ A₂
  q₁ := c.q₁
  q₂ := c.q₂
  hp₁ := extra_nonneg n m c.hp₁ ha₁
  hp₂ := extra_nonneg n m c.hp₂ ha₂
  hq₁ := c.hq₁
  hq₂ := c.hq₂

/-- Entropy values for m independent repetitions and one independent scalar
Gaussian pair with channel parameters g. Here z is the standard scalar Gaussian
entropy. Its value cancels in both information differences. -/
def appendGaussian (m : ℕ) (g : Channel) (z : ℝ) : Block where
  hZ := m * e.hZ + z
  hY₁ := m * e.hY₁ + (z + Real.log g.S₁ / 2)
  hY₂ := m * e.hY₂ + (z + Real.log g.S₂ / 2)
  hV₁ := m * e.hV₁ + (z + Real.log g.B₁ / 2)
  hV₂ := m * e.hV₂ + (z + Real.log g.B₂ / 2)

theorem append_information (m : ℕ) (g : Channel) (z : ℝ) :
    (appendGaussian e m g z).sumI = m * e.sumI + g.rate := by
  unfold Block.sumI I appendGaussian Channel.rate
  rw [Real.log_div g.S₁_pos.ne' g.B₁_pos.ne', Real.log_div g.S₂_pos.ne' g.B₂_pos.ne']
  ring

/-- Law-level closure needed for the first footnote of the comparison section.
For each admissible entropy block, centering leaves the entropy values unchanged.
Its centered energies A₁,A₂ permit the displayed product construction to be
classified as centered and full-power for every positive repetition count. -/
def Padding (admissible full : ℕ → Block → Prop) : Prop :=
  ∀ n e, 0 < n → admissible n e →
    ∃ A₁ A₂ z : ℝ, 0 ≤ A₁ ∧ 0 ≤ A₂ ∧
      ∃ (ha₁ : A₁ ≤ n * c.P₁) (ha₂ : A₂ ≤ n * c.P₂), ∀ m : ℕ, 0 < m →
        full (m * n + 1) (appendGaussian e m (paddingChannel c n m ha₁ ha₂) z)

/-- An upper bound for all centered full-power inputs yields the same bound
for all admissible inputs under the stated entropy-level closure. -/
theorem full_power_reduction {admissible full : ℕ → Block → Prop}
    (pad : Padding c admissible full)
    (upper : ∀ n e, 0 < n → full n e → e.sumI ≤ n * c.rate) :
    ∀ n e, 0 < n → admissible n e → e.sumI ≤ n * c.rate := by
  intro n e hn he
  obtain ⟨A₁, A₂, z, _, _, ha₁, ha₂, valid⟩ := pad n e hn he
  have lim : Tendsto (fun m : ℕ => n * c.rate + c.rate / (m : ℝ)) atTop
      (𝓝 (n * c.rate)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (n : ℝ) * c.rate)).add
        (tendsto_natCast_atTop_atTop.const_div_atTop c.rate)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds lim
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hu := upper _ _ (Nat.succ_pos _) (valid m hm)
  rw [append_information, Nat.cast_succ, Nat.cast_mul] at hu
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  change e.sumI ≤ n * c.rate + c.rate / (m : ℝ)
  rw [← sub_le_iff_le_add', le_div_iff₀ hm']
  linarith only [hu, (paddingChannel c n m ha₁ ha₂).rate_nonneg]

/-! ## The coding limit -/

/-- Numerical data of a two-user block code. The error probability bounds
each receiver's average error probability. -/
structure Code where
  length : ℕ
  messages₁ : ℕ
  messages₂ : ℕ
  error : ℝ
  block : Block
  length_pos : 0 < length
  size₁_pos : 0 < messages₁
  size₂_pos : 0 < messages₂
  error_mem : error ∈ Set.Icc (0 : ℝ) 1

/-- Actual sum rate for the code, in nats per use. -/
def Code.rate (w : Code) :=
  (Real.log w.messages₁ + Real.log w.messages₂) / w.length

/-- The two single-receiver bounds obtained by Fano and data processing.
These are hypotheses on a code, prior to the TIN sum-rate comparison. -/
def Code.fano (w : Code) : Prop :=
  (1 - w.error) * Real.log w.messages₁ ≤ I w.block.hY₁ w.block.hV₁ + Real.log 2 ∧
  (1 - w.error) * Real.log w.messages₂ ≤ I w.block.hY₂ w.block.hV₂ + Real.log 2

theorem fano_block (w : Code) (hf : w.fano) (hu : w.block.sumI ≤ w.length * c.rate) :
    (1 - w.error) * w.rate ≤ c.rate + 2 * Real.log 2 / w.length := by
  have hn : 0 < (w.length : ℝ) := Nat.cast_pos.mpr w.length_pos
  unfold Code.rate
  rw [← mul_div_assoc, div_le_iff₀ hn, add_mul, div_mul_cancel₀ _ hn.ne']
  unfold Block.sumI at hu
  linarith only [hf.1, hf.2, hu]

/-- An arbitrary sequence of growing block lengths is allowed. Assuming the
per-user Fano estimates and a uniform information bound, any limit of sum rates
along codes of vanishing error is at most the Gaussian TIN sum rate. -/
theorem fano_converse {admissible : ℕ → Block → Prop}
    (upper : ∀ n e, 0 < n → admissible n e → e.sumI ≤ n * c.rate)
    (w : ℕ → Code) (hw : ∀ k, admissible (w k).length (w k).block)
    (hf : ∀ k, (w k).fano) (hlen : Tendsto (fun k => (w k).length) atTop atTop)
    (herr : Tendsto (fun k => (w k).error) atTop (𝓝 0)) {R : ℝ}
    (hr : Tendsto (fun k => (w k).rate) atTop (𝓝 R)) : R ≤ c.rate := by
  have hlen' : Tendsto (fun k => ((w k).length : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hlen
  have hL := ((tendsto_const_nhds (x := (1 : ℝ))).sub herr).mul hr
  have hU := (tendsto_const_nhds (x := c.rate)).add
    (hlen'.const_div_atTop (2 * Real.log 2))
  have h := le_of_tendsto_of_tendsto hL hU (Eventually.of_forall fun k =>
    fano_block c (w k) (hf k) (upper _ _ (w k).length_pos (hw k)))
  simpa only [sub_zero, one_mul, add_zero] using h

/-- Conditional converse from (13). A single set of weights works for all
centered full-power blocks at all lengths. Nonnegativity of the disturbance
deficits, closure under padding, and the coding assumptions are explicit. -/
theorem weighted_converse {admissible full : ℕ → Block → Prop}
    (pad : Padding c admissible full)
    (positive : ∀ n e, 0 < n → full n e → 0 ≤ F₁ c n e ∧ 0 ≤ F₂ c n e)
    {a₁ a₂ b₁ b₂ : ℝ}
    (rows : ∀ n e, 0 < n → full n e → Rows c n e a₁ a₂ b₁ b₂)
    (w : ℕ → Code) (hw : ∀ k, admissible (w k).length (w k).block)
    (hf : ∀ k, (w k).fano) (hlen : Tendsto (fun k => (w k).length) atTop atTop)
    (herr : Tendsto (fun k => (w k).error) atTop (𝓝 0)) {R : ℝ}
    (hr : Tendsto (fun k => (w k).rate) atTop (𝓝 R)) : R ≤ c.rate := by
  apply fano_converse c _ w hw hf hlen herr hr
  apply full_power_reduction c pad
  intro n e hn he
  obtain ⟨hf₁, hf₂⟩ := positive n e hn he
  exact weighted_bound c n e hf₁ hf₂ (rows n e hn he)

/-- A rate R is supported by a sequence if for each positive ε the sum rates
eventually exceed or equal R - ε. The rates need not converge. Each code must
satisfy the individual Fano bounds for its admissible entropy block. -/
def Supported (admissible : ℕ → Block → Prop) (R : ℝ) : Prop :=
  ∃ w : ℕ → Code, (∀ k, admissible (w k).length (w k).block) ∧
    (∀ k, (w k).fano) ∧ Tendsto (fun k => (w k).length) atTop atTop ∧
    Tendsto (fun k => (w k).error) atTop (𝓝 0) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, R - ε ≤ (w k).rate

/-- Converse allowing a lower limit in the definition of an achievable sum rate. -/
theorem supported_bound {admissible : ℕ → Block → Prop}
    (upper : ∀ n e, 0 < n → admissible n e → e.sumI ≤ n * c.rate)
    {R : ℝ} (hs : Supported admissible R) : R ≤ c.rate := by
  obtain ⟨w, hw, hf, hlen, herr, hr⟩ := hs
  have hlen' : Tendsto (fun k => ((w k).length : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hlen
  have hU := (tendsto_const_nhds (x := c.rate)).add
    (hlen'.const_div_atTop (2 * Real.log 2))
  apply le_of_forall_pos_le_add
  intro ε hε
  have hL := ((tendsto_const_nhds (x := (1 : ℝ))).sub herr).mul
    (tendsto_const_nhds (x := R - ε))
  have h := le_of_tendsto_of_tendsto hL hU ((hr ε hε).mono fun k hk =>
    (mul_le_mul_of_nonneg_left hk (sub_nonneg.mpr (w k).error_mem.2)).trans
      (fano_block c (w k) (hf k) (upper _ _ (w k).length_pos (hw k))))
  simpa only [sub_zero, one_mul, add_zero, sub_le_iff_le_add] using h

/-- Conditional upper bound on the supremum C of the achievable sum rates.
Each such rate must admit codes with the numerical properties in Supported.
The lower bound by Gaussian random coding is separate. -/
theorem weighted_capacity_bound {admissible full : ℕ → Block → Prop}
    (pad : Padding c admissible full)
    (positive : ∀ n e, 0 < n → full n e → 0 ≤ F₁ c n e ∧ 0 ≤ F₂ c n e)
    {a₁ a₂ b₁ b₂ : ℝ}
    (rows : ∀ n e, 0 < n → full n e → Rows c n e a₁ a₂ b₁ b₂)
    {rates : Set ℝ} {C : ℝ} (capacity : IsLUB rates C)
    (codes : ∀ R ∈ rates, Supported admissible R) : C ≤ c.rate := by
  apply capacity.2
  intro R hR
  apply supported_bound c _ (codes R hR)
  apply full_power_reduction c pad
  intro n e hn he
  obtain ⟨hf₁, hf₂⟩ := positive n e hn he
  exact weighted_bound c n e hf₁ hf₂ (rows n e hn he)

end

end TIN.Deficits
