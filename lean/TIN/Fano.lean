import TIN.Deficits

/-!
# Finite Fano inequality and the two-receiver converse

The message and the decoder's estimate take values in the same nonempty finite
set. The message is uniform. All probabilities are exact real numbers and
logarithms are natural. For the form of Fano needed here, a particularly simple
comparison distribution for the message given estimate j is the equal mixture
of a point mass at j and the uniform law. We prove the bound by summing a scalar
log inequality, including entries of zero joint mass.

The last results connect these finite message tables to the two raw entropy
differences in the Gaussian channel. This step uses explicit data processing
hypotheses for the channel and the decoders.
-/

namespace TIN.Fano

noncomputable section

open TIN.Deficits Filter Topology

/-- Joint law of the message (first index) and its estimate (second index).
The row constraints already imply total mass one. -/
structure Joint (M : ℕ) where
  size_pos : 0 < M
  p : Fin M → Fin M → ℝ
  nonneg : ∀ i j, 0 ≤ p i j
  uniform : ∀ i, ∑ j, p i j = 1 / (M : ℝ)

variable {M : ℕ} (d : Joint M)

namespace Joint

def input (i : Fin M) := ∑ j, d.p i j
def output (j : Fin M) := ∑ i, d.p i j

/-- Average decoding error probability. -/
def error := ∑ j, ∑ i, if i = j then (0 : ℝ) else d.p i j

/-- Finite mutual information as the relative entropy of the joint law
with respect to the product of its marginals. When p i j = 0, the summand
is zero. Positive entries have both marginals strictly positive. -/
def information :=
  ∑ j, ∑ i, d.p i j * Real.log (d.p i j / (d.input i * d.output j))

include d in
theorem size_real_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr d.size_pos

theorem output_nonneg (j : Fin M) : 0 ≤ d.output j :=
  Finset.sum_nonneg fun i _ => d.nonneg i j

theorem mass_one : ∑ j, ∑ i, d.p i j = 1 := by
  rw [Finset.sum_comm]
  simp only [d.uniform, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_one_div, div_self d.size_real_pos.ne']

theorem error_mem : d.error ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · apply Finset.sum_nonneg
    intro j _
    apply Finset.sum_nonneg
    intro i _
    split
    · exact le_rfl
    · exact d.nonneg i j
  · apply le_trans _ d.mass_one.le
    apply Finset.sum_le_sum
    intro j _
    apply Finset.sum_le_sum
    intro i _
    split
    · exact d.nonneg i j
    · exact le_rfl

theorem product_pos (i j : Fin M) (hp : 0 < d.p i j) : 0 < d.input i * d.output j := by
  apply mul_pos
  · exact hp.trans_le (Finset.single_le_sum (fun k _ => d.nonneg i k) (Finset.mem_univ j))
  · exact hp.trans_le (Finset.single_le_sum (fun k _ => d.nonneg k j) (Finset.mem_univ i))

end Joint

/-- A lower bound on each information summand with positive joint mass.
Here u is the product mass and r is a positive likelihood ratio. -/
theorem log_tangent {p u r : ℝ} (hp : 0 < p) (hu : 0 < u) (hr : 0 < r) :
    p * Real.log r + (p - u * r) ≤ p * Real.log (p / u) := by
  have h := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos (mul_pos hu hr) hp)) hp.le
  rw [Real.log_div (mul_pos hu hr).ne' hp.ne', Real.log_mul hu.ne' hr.ne',
    mul_sub p (_ / p), mul_div_cancel₀ _ hp.ne', mul_one] at h
  rw [Real.log_div hp.ne' hu.ne']
  linarith only [h]

/-- Likelihood ratio of the comparison law relative to the uniform law.
Multiplication by 1/M gives mass 1/2 at the decoded message plus 1/(2M)
at every message. -/
def ratio (i j : Fin M) : ℝ :=
  (if i = j then (M : ℝ) / 2 else 0) + 1 / 2

theorem ratio_pos (i j : Fin M) : 0 < ratio i j := by
  unfold ratio
  split
  · exact add_pos_of_nonneg_of_pos (div_nonneg (Nat.cast_nonneg M) (by norm_num)) (by norm_num)
  · norm_num

theorem ratio_sum (j : Fin M) : ∑ i, ratio i j = (M : ℝ) := by
  simp only [ratio, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The comparison distribution has the same estimate marginal. -/
theorem comparison_column (j : Fin M) :
    ∑ i, (d.input i * d.output j) * ratio i j = d.output j := by
  simp only [Joint.input, d.uniform, ← Finset.mul_sum, ratio_sum]
  rw [mul_right_comm, one_div_mul_cancel d.size_real_pos.ne', one_mul]

theorem comparison_mass :
    ∑ j, ∑ i, (d.input i * d.output j) * ratio i j = 1 := by
  simp only [comparison_column]
  exact d.mass_one

/-- The diagonal gets at least log M - log 2 and all other entries get
-log 2, before weighting by the joint mass. -/
theorem log_ratio_bound (i j : Fin M) :
    (d.p i j - (if i = j then 0 else d.p i j)) * Real.log M - d.p i j * Real.log 2 ≤
      d.p i j * Real.log (ratio i j) := by
  have hM := d.size_real_pos
  have h2 : (0 : ℝ) < 2 := by norm_num
  by_cases hij : i = j
  · rw [ite_eq_left hij, sub_zero, ← mul_sub, ← Real.log_div hM.ne' h2.ne']
    apply mul_le_mul_of_nonneg_left _ (d.nonneg i j)
    apply Real.log_le_log (div_pos hM h2)
    rw [ratio, ite_eq_left hij]
    exact le_add_of_nonneg_right (by norm_num)
  · rw [ite_eq_right hij, sub_self, zero_mul, ratio, ite_eq_right hij, zero_add,
      Real.log_div one_ne_zero h2.ne', Real.log_one, mul_sub, mul_zero]

theorem entry_bound (i j : Fin M) :
    (d.p i j - (if i = j then 0 else d.p i j)) * Real.log M - d.p i j * Real.log 2 +
      (d.p i j - (d.input i * d.output j) * ratio i j) ≤
      d.p i j * Real.log (d.p i j / (d.input i * d.output j)) := by
  refine (add_le_add (log_ratio_bound d i j) (le_refl _)).trans ?_
  rcases (d.nonneg i j).eq_or_lt with h | h
  · have hu : 0 ≤ d.input i * d.output j :=
      mul_nonneg (Finset.sum_nonneg fun k _ => d.nonneg i k) (d.output_nonneg j)
    rw [← h, zero_mul, zero_mul, zero_add]
    exact sub_nonpos.mpr (mul_nonneg hu (ratio_pos i j).le)
  · exact log_tangent h (d.product_pos i j h) (ratio_pos i j)

/-- Fano's inequality in the form needed for a uniform M-message code.
No assumption about the decoder or the conditional error pattern is needed. -/
theorem finite_fano :
    (1 - d.error) * Real.log M ≤ d.information + Real.log 2 := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    Finset.sum_le_sum (s := Finset.univ) fun i _ => entry_bound d i j
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    d.mass_one, comparison_mass, sub_self, add_zero, one_mul] at h
  exact sub_le_iff_le_add.mp h

/-- One receiver, allowing a common upper bound ε on its error probability
and a data processing upper bound J on the information in its estimate. -/
theorem receiver_fano {ε J : ℝ} (he : d.error ≤ ε) (dpi : d.information ≤ J) :
    (1 - ε) * Real.log M ≤ J + Real.log 2 := by
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast d.size_pos
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left he 1) (Real.log_nonneg hm)).trans
    ((finite_fano d).trans (add_le_add dpi le_rfl))

/-- The two Gaussian-channel Fano estimates follow from the finite message
tables, the common error bound and data processing from each channel output
to the corresponding estimate. The information at each output uses the
additive-noise entropy formula from TIN.Deficits. -/
theorem code_fano (w : Code) (d₁ : Joint w.messages₁) (d₂ : Joint w.messages₂)
    (he₁ : d₁.error ≤ w.error) (he₂ : d₂.error ≤ w.error)
    (dpi₁ : d₁.information ≤ I w.block.hY₁ w.block.hV₁)
    (dpi₂ : d₂.information ≤ I w.block.hY₂ w.block.hV₂) : w.fano :=
  ⟨receiver_fano d₁ he₁ dpi₁, receiver_fano d₂ he₂ dpi₂⟩

/-- Existence of decoded message tables consistent with the reported error
and the entropy upper bounds at both receivers. -/
def DecoderTables (w : Code) : Prop :=
  ∃ (d₁ : Joint w.messages₁) (d₂ : Joint w.messages₂),
    d₁.error ≤ w.error ∧ d₂.error ≤ w.error ∧
    d₁.information ≤ I w.block.hY₁ w.block.hV₁ ∧
    d₂.information ≤ I w.block.hY₂ w.block.hV₂

/-- The capacity converse of TIN.Deficits with the Fano step proved from the
finite laws. The hypotheses describe admissibility, independent repetition
and padding, the two entropy comparisons and the decoder data processing bounds.
The code lengths may increase along any sequence tending to infinity. -/
theorem capacity_bound (c : Channel) {admissible full : ℕ → Block → Prop}
    (pad : Padding c admissible full)
    (positive : ∀ n e, 0 < n → full n e → 0 ≤ F₁ c n e ∧ 0 ≤ F₂ c n e)
    {a₁ a₂ b₁ b₂ : ℝ}
    (rows : ∀ n e, 0 < n → full n e → Rows c n e a₁ a₂ b₁ b₂)
    {rates : Set ℝ} {C : ℝ} (capacity : IsLUB rates C)
    (codes : ∀ R ∈ rates, ∃ w : ℕ → Code, (∀ k, admissible (w k).length (w k).block) ∧
      (∀ k, DecoderTables (w k)) ∧ Tendsto (fun k => (w k).length) atTop atTop ∧
      Tendsto (fun k => (w k).error) atTop (𝓝 0) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, R - ε ≤ (w k).rate) : C ≤ c.rate := by
  apply weighted_capacity_bound c pad positive rows capacity
  intro R hR
  obtain ⟨w, valid, tables, len, err, lower⟩ := codes R hR
  refine ⟨w, valid, ?_, len, err, lower⟩
  intro k
  obtain ⟨d₁, d₂, he₁, he₂, dpi₁, dpi₂⟩ := tables k
  exact code_fano (w k) d₁ d₂ he₁ he₂ dpi₁ dpi₂

end

end TIN.Fano
