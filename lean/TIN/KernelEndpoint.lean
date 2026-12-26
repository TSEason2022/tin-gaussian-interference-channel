import TIN.KernelCapacity
import TIN.PhysicalDiagonal

/-!
# Endpoint comparisons in the signed-kernel program

A coefficient on an endpoint deficit has constant density on the initial
interval ending at the signal fraction. In a symmetric collection the two
receivers can share the same weights. Outside the weighted region every
valid endpoint alternative then has a strictly negative combined tail below
the common signal fraction, so all endpoint alternatives can be dropped.
-/

namespace TIN.KernelEndpoint
noncomputable section

open MeasureTheory Set MeasureTails CapacityTail Deficits
open scoped ENNReal

variable {u p p₁ p₂ : ℝ}

/-- Constant signed density d from zero up to p. Endpoints have zero
Lebesgue mass, as in the bar convention of the finite linear program. -/
def bar (hp : p ∈ Icc 0 u) (d : ℝ) : Kernel u :=
  KernelLP.kernel [(d, .bar 0 p le_rfl hp.1 hp.2)]

theorem tail_bar (hu : u < 1) (hp : p ∈ Icc 0 u) (d : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (bar hp d).tail t = d * max (p - t) 0 := by
  unfold bar Kernel.tail
  rw [KernelLP.mass_cons]
  have hz : (KernelLP.kernel ([] : KernelLP.Data u)).pos =
      (KernelLP.kernel ([] : KernelLP.Data u)).neg := rfl
  rw [hz, sub_self, add_zero, KernelLP.Piece.measure,
    KernelLP.bar_tail hp.1 (hp.2.trans_lt hu), max_eq_right (sub_nonpos.mpr ht), sub_zero]

theorem pair_bar (hu : u < 1) (hp : p ∈ Icc 0 u) (d : ℝ) (f : ℝ → ℝ) :
    (bar hp d).pair f = d * ∫ t in (0:ℝ)..p, f t := by
  let μ : Measure ℝ := volume.restrict (Ico (0:ℝ) p)
  have he : μ.restrict (Ico 0 1) = volume.restrict (Ioc 0 p) := by
    unfold μ
    rw [Measure.restrict_restrict measurableSet_Ico,
      inter_eq_self_of_subset_right (Ico_subset_Ico le_rfl (hp.2.trans hu.le))]
    exact Measure.restrict_congr_set Ico_ae_eq_Ioc
  change (∫ t in Ico 0 1, f t ∂(ENNReal.ofReal (1 * d) • μ + 0)) -
      (∫ t in Ico 0 1, f t ∂(ENNReal.ofReal (-1 * d) • μ + 0)) = _
  rw [add_zero, add_zero, Measure.restrict_smul, Measure.restrict_smul, he,
    integral_smul_measure, integral_smul_measure, intervalIntegral.integral_of_le hp.1,
    smul_eq_mul, smul_eq_mul, one_mul, neg_one_mul, ENNReal.toReal_ofReal',
    ENNReal.toReal_ofReal', ← sub_mul]
  rcases le_total 0 d with hd | hd
  · rw [max_eq_left hd, max_eq_right (neg_nonpos.mpr hd), sub_zero]
  · rw [max_eq_right hd, max_eq_left (neg_nonneg.mpr hd), zero_sub, neg_neg]

/-- One alternative per receiver for the original two inequalities. -/
def endpoint (h₁ : p₁ ∈ Icc 0 u) (h₂ : p₂ ∈ Icc 0 u) (a₁ a₂ b₁ b₂ : ℝ)
    (i : Fin 2) (_ : Unit) (r : Fin 2) : Kernel u :=
  if i = 0 then
    if r = 0 then bar h₁ (a₁ - 1) else bar h₂ (-b₁)
  else
    if r = 0 then bar h₁ (-b₂) else bar h₂ (a₂ - 1)

/-- The original row balances ensure both column tests. -/
theorem endpoint_feasible (hu : u < 1) (h₁ : p₁ ∈ Icc 0 u) (h₂ : p₂ ∈ Icc 0 u)
    {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : 1 + b₂ ≤ a₁) (ha₂ : 1 + b₁ ≤ a₂) :
    Feasible (L := fun _ => Unit) (endpoint h₁ h₂ a₁ a₂ b₁ b₂) (fun _ _ => 1) := by
  refine ⟨⟨h₁.1.trans h₁.2, hu⟩, fun _ _ => zero_le_one, fun _ => by simp, ?_⟩
  intro r t ht
  rw [Fin.sum_univ_two]
  by_cases hr : r = 0
  · simp [endpoint, hr, tail_bar hu _ _ ht.1.le]
    linarith only [mul_nonneg (show 0 ≤ a₁ - 1 - b₂ by linarith) (le_max_right (p₁-t) 0)]
  · simp [endpoint, hr, tail_bar hu _ _ ht.1.le]
    linarith only [mul_nonneg (show 0 ≤ a₂ - 1 - b₁ by linarith) (le_max_right (p₂-t) 0)]
section Symmetry

variable {L J : Type*} [Fintype L] [Fintype J]

/-- Reindex a collection closed under interchange by giving the two
receivers matching alternatives. A and B refer to the receiver's own
input and to the other input respectively. -/
def paired (A B : L → Kernel u) (i : Fin 2) (l : L) (r : Fin 2) : Kernel u :=
  if i = r then A l else B l

/-- Each receiver is free to choose its own weights before symmetrization. -/
def possible (A B : L → Kernel u) :=
  ∃ w : Fin 2 → L → ℝ, Feasible (L := fun _ => L) (paired A B) w

/-- Averaging the two receiver weights is lossless. All atoms at a
threshold are retained, even when an old alternative is discontinuous. -/
theorem common_weights (hu : u ∈ Ico (0:ℝ) 1) (A B : L → Kernel u) :
    possible A B ↔ ∃ z : L → ℝ, (∀ l, 0 ≤ z l) ∧ (∑ l, z l) = 1 ∧
      ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ ∑ l, z l * ((A l).tail t + (B l).tail t) := by
  constructor
  · rintro ⟨w, h⟩
    refine ⟨fun l => (w 0 l + w 1 l) / 2,
      fun l => div_nonneg (add_nonneg (h.nonneg 0 l) (h.nonneg 1 l)) (by norm_num), ?_, ?_⟩
    · rw [← Finset.sum_div, Finset.sum_add_distrib, h.total 0, h.total 1]
      norm_num
    intro t ht
    have h₀ := h.tails 0 t ht
    have h₁ := h.tails 1 t ht
    simp [Fin.sum_univ_two, paired] at h₀ h₁
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, add_mul, mul_add, Finset.sum_add_distrib]
    linarith only [h₀, h₁]
  · rintro ⟨z, hz, hsum, htail⟩
    refine ⟨fun _ => z, hu, fun _ => hz, fun _ => hsum, ?_⟩
    intro r t ht
    have h := htail t ht
    simp only [mul_add, Finset.sum_add_distrib] at h
    fin_cases r
    · simpa [Fin.sum_univ_two, paired] using h
    · simpa [Fin.sum_univ_two, paired, add_comm] using h

/-- Add endpoint alternatives to a paired collection. -/
def extend (hp : p ∈ Icc 0 u) (A : L → Kernel u) (a : J → ℝ) : L ⊕ J → Kernel u :=
  Sum.elim A (fun j => bar hp (a j))

/-- An endpoint alternative contributes exactly this signed ramp. -/
theorem contribution (hu : u < 1) (hp : p ∈ Icc 0 u) (a b : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (bar hp (a-1)).tail t + (bar hp (-b)).tail t = (a-1-b) * max (p-t) 0 := by
  rw [tail_bar hu hp _ ht, tail_bar hu hp _ ht]
  ring

/-- Removing all strictly adverse endpoint pairs preserves feasibility.
The surviving weights have positive mass because the threshold p/2
rules out a feasible choice supported only on the new pairs. -/
theorem remove_endpoints (hu : u < 1) (hp : p ∈ Icc 0 u) (hpos : 0 < p)
    (A B : L → Kernel u) (a b : J → ℝ) (hneg : ∀ j, a j - 1 - b j < 0) :
    possible (extend hp A (fun j => a j - 1)) (extend hp B (fun j => -b j)) ↔
      possible A B := by
  have hu' : u ∈ Ico (0:ℝ) 1 := ⟨hp.1.trans hp.2, hu⟩
  rw [common_weights hu', common_weights hu']
  constructor
  · rintro ⟨z, hz, hsum, htail⟩
    rw [Fintype.sum_sum_type] at hsum
    have hsplit (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
        0 ≤ (∑ l, z (.inl l) * ((A l).tail t + (B l).tail t)) +
            ∑ j, z (.inr j) * ((a j - 1 - b j) * max (p-t) 0) := by
      simpa only [Fintype.sum_sum_type, extend, Sum.elim_inl, Sum.elim_inr,
        contribution hu hp _ _ ht.1.le] using htail t ht
    have hbad (t : ℝ) (j : J) :
        z (.inr j) * ((a j - 1 - b j) * max (p-t) 0) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hz _)
        (mul_nonpos_of_nonpos_of_nonneg (hneg j).le (le_max_right _ _))
    have hmass : 0 < ∑ l, z (.inl l) := by
      by_contra! h
      have hzero := le_antisymm h (Finset.sum_nonneg fun l _ => hz (.inl l))
      have hl (l : L) : z (.inl l) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hz (.inl i))).mp hzero l (Finset.mem_univ _)
      rw [hzero, zero_add] at hsum
      obtain ⟨j, hj, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
      have hh := hsplit (p/2) ⟨by positivity, by linarith [hp.2]⟩
      simp only [hl, zero_mul, Finset.sum_const_zero, zero_add] at hh
      apply hh.not_gt
      refine Finset.sum_neg' (fun j _ => hbad _ j) ⟨j, hj, ?_⟩
      exact mul_neg_of_pos_of_neg (lt_of_le_of_ne (hz _) hn.symm)
        (mul_neg_of_neg_of_pos (hneg _) (lt_max_of_lt_left (by linarith)))
    refine ⟨fun l => z (.inl l) / (∑ k, z (.inl k)), fun _ => div_nonneg (hz _) hmass.le,
      ?_, ?_⟩
    · rw [← Finset.sum_div, div_self hmass.ne']
    intro t ht
    simp only [div_mul_eq_mul_div, ← Finset.sum_div]
    exact div_nonneg ((hsplit t ht).trans
      (add_le_of_nonpos_right (Finset.sum_nonpos fun j _ => hbad _ j))) hmass.le
  · rintro ⟨z, hz, hsum, htail⟩
    refine ⟨Sum.elim z (fun _ => 0), ?_, ?_, ?_⟩
    · rintro (l | j)
      · exact hz l
      · exact le_rfl
    · simp [Fintype.sum_sum_type, hsum]
    intro t ht
    simpa [Fintype.sum_sum_type, extend] using htail t ht

end Symmetry
variable {c : Channel} {g₁ g₂ : ℝ}

/-- An endpoint comparison at either of the two receivers. Its coefficients
are common to all positive block lengths and full-power input laws. -/
def Valid (c : Channel) (g₁ g₂ a b : ℝ) : Prop :=
  (∀ n e, 0 < n → PhysicalCode.Full c g₁ g₂ n e →
    a * F₁ c n e ≤ E₁ c n e + b * F₂ c n e) ∨
  (∀ n e, 0 < n → PhysicalCode.Full c g₁ g₂ n e →
    a * F₂ c n e ≤ E₂ c n e + b * F₁ c n e)

/-- On a symmetric channel the two diagonal input tests coincide.
One valid endpoint row therefore forces the strict sign outside W,
even for opposite signs of the two cross gains. -/
theorem coefficient_neg (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    (hs : c.P₂ = c.P₁) (hq : c.q₂ = c.q₁) (hP : 0 < c.P₁) (hQ : 0 < c.q₁)
    (hout : ¬ Coordinates.Test c.q₁ c.q₂ c.P₁ c.P₂)
    {a b : ℝ} (h : Valid c g₁ g₂ a b) : a - 1 - b < 0 := by
  have hd := PhysicalDiagonal.contains_diagonal hg₁ hg₂
  have hQ' : 0 < c.q₂ := hq.symm ▸ hQ
  have hP' : 0 < c.P₂ := hs.symm ▸ hP
  have hfirst : Necessity.inputRow c.q₁ c.q₂ c.P₁ c.P₂ a b := by
    rcases h with h | h
    · intro n x y hx hy hx' hy'
      cases n with
      | zero => simp
      | succ n =>
        obtain ⟨e, he, ho, _, h₁, h₂⟩ := hd _ (Nat.succ_pos n) x y hx hy hx' hy'
        rw [Weighted.sum_slack hQ, ← ho, ← h₁, ← h₂]
        linarith only [h _ e (Nat.succ_pos n) he]
    · suffices hsecond : Necessity.inputRow c.q₂ c.q₁ c.P₂ c.P₁ a b from
        by simpa only [hs, hq] using hsecond
      intro n y x hy hx hy' hx'
      cases n with
      | zero => simp
      | succ n =>
        obtain ⟨e, he, _, ho, h₁, h₂⟩ := hd _ (Nat.succ_pos n) x y hx hy hx' hy'
        rw [Weighted.sum_slack hQ', ← ho, ← h₁, ← h₂]
        linarith only [h _ e (Nat.succ_pos n) he]
  by_contra! hbad
  have hb : 1 + b ≤ a := by linarith
  apply hout
  exact Necessity.test_of_diagonal hP hP' hQ hQ'
    ⟨hb, hb, hfirst, by simpa only [hs, hq] using hfirst⟩

/-- Outside the weighted region, adjoining any finite list of valid
endpoint comparisons to a symmetric list cannot change feasibility. -/
theorem no_improvement {L J : Type*} [Fintype L] [Fintype J]
    (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    (hs : c.P₂ = c.P₁) (hq : c.q₂ = c.q₁) (hP : 0 < c.P₁) (hQ : 0 < c.q₁)
    (hout : ¬ Coordinates.Test c.q₁ c.q₂ c.P₁ c.P₂)
    (hu : u < 1) (hp : Scaling.fraction (c.q₁ * c.P₁) ∈ Icc 0 u)
    (A B : L → Kernel u) (a b : J → ℝ) (hv : ∀ j, Valid c g₁ g₂ (a j) (b j)) :
    possible (extend hp A (fun j => a j - 1)) (extend hp B (fun j => -b j)) ↔
      possible A B := by
  have hpos : 0 < Scaling.fraction (c.q₁ * c.P₁) := by
    unfold Scaling.fraction
    positivity
  exact remove_endpoints hu hp hpos A B a b
    (fun j => coefficient_neg hg₁ hg₂ hs hq hP hQ hout (hv j))
open KernelCapacity

/-- The two endpoint inequalities act on the actual entropy-deficit
derivatives with the exact transmitter indexing of the kernel program. -/
theorem finite_rows (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    (hP : 0 < c.P₁) (hQ : 0 < c.P₂) (hu : u < 1)
    (h₁ : Scaling.fraction (c.q₁ * c.P₁) ∈ Icc 0 u)
    (h₂ : Scaling.fraction (c.q₂ * c.P₂) ∈ Icc 0 u)
    {a₁ a₂ b₁ b₂ : ℝ}
    (h : ∀ n e, 0 < n → PhysicalCode.Full c g₁ g₂ n e → Deficits.Rows c n e a₁ a₂ b₁ b₂) :
    FiniteRows (L := fun _ => Unit) c g₁ g₂ (endpoint h₁ h₂ a₁ a₂ b₁ b₂) := by
  intro n hn m k hm hk P Q X Y hP₀ hP₁ hQ₀ hQ₁ hx hy i _
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hF := (integral_slope hn hP₀ hP₁ hx hP (fraction_mem hP c.hq₁)).trans
    (deficit_first hP₀ hP₁ hx hP hg₁ (MatrixKL.law Q Y) g₂)
  have hG := (integral_slope hn hQ₀ hQ₁ hy hQ (fraction_mem hQ c.hq₂)).trans
    (deficit_second hQ₀ hQ₁ hy hQ hg₂ (MatrixKL.law P X) g₁)
  have hr := h n (EntropyKL.channelBlock (MatrixKL.law P X) (MatrixKL.law Q Y) g₁ g₂) hn
    ⟨⟨_, MatrixKL.law_prob hP₀ hP₁ X⟩, ⟨_, MatrixKL.law_prob hQ₀ hQ₁ Y⟩, hx, hy, rfl⟩
  by_cases hi : i = 0
  · simp [Fin.sum_univ_two, endpoint, hi, pair_bar hu, column, gap, hF, hG]
    linarith only [hr.1]
  · simp [Fin.sum_univ_two, endpoint, hi, pair_bar hu, column, gap, hF, hG]
    linarith only [hr.2.1]

/-- Every certificate in W gives a feasible single-alternative kernel
program whose entropy rows hold for the finite inputs of Theorem 4. -/
theorem weighted_embedding (hg₁ : g₁ ^ 2 = c.q₁) (hg₂ : g₂ ^ 2 = c.q₂)
    (hP : 0 < c.P₁) (hQ : 0 < c.P₂) (hu : u < 1)
    (h₁ : Scaling.fraction (c.q₁ * c.P₁) ∈ Icc 0 u)
    (h₂ : Scaling.fraction (c.q₂ * c.P₂) ∈ Icc 0 u)
    (hw : Weighted.W c (PhysicalCode.Full c g₁ g₂)) :
    ∃ a₁ a₂ b₁ b₂,
      Feasible (L := fun _ => Unit) (endpoint h₁ h₂ a₁ a₂ b₁ b₂) (fun _ _ => 1) ∧
      FiniteRows (L := fun _ => Unit) c g₁ g₂ (endpoint h₁ h₂ a₁ a₂ b₁ b₂) := by
  obtain ⟨a₁, a₂, b₁, b₂, h⟩ := hw
  obtain ⟨e, he, _⟩ := PhysicalDiagonal.contains_diagonal hg₁ hg₂ 1 Nat.one_pos
    (fun _ => c.P₁) (fun _ => c.P₂) (fun _ => c.hp₁) (fun _ => c.hp₂) (by simp) (by simp)
  obtain ⟨_, _, ha₁, ha₂⟩ := h _ e Nat.one_pos he
  exact ⟨_, _, _, _, endpoint_feasible hu h₁ h₂ ha₁ ha₂,
    finite_rows hg₁ hg₂ hP hQ hu h₁ h₂ h⟩

end
end TIN.KernelEndpoint
