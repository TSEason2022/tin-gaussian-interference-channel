import TIN.RestrictDecoder
import TIN.RandomCode

/-!
# From average power to power constraints on every codeword

At each transmitter, independently discard messages whose codewords exceed
the enlarged power budget. Reindex the surviving messages and compose both
physical decoders with the corresponding retractions. For a fixed power
increment, restricting the rectangular message set increases average error
by at most a fixed factor and loses at most a fixed number of nats per block.
-/

namespace TIN.Subcode

noncomputable section
open PhysicalCode Encoding

variable {P Q ε g₁ g₂ : ℝ} {w : Trial} {M N n m k : ℕ}

/-- Each transmitted word satisfies the indicated block energy constraint. -/
def Peak (v : Trial) (P Q : ℝ) : Prop :=
  (∀ i, (∑ t, v.x₁ i t ^ 2) ≤ v.n * P) ∧ (∀ j, (∑ t, v.x₂ j t ^ 2) ≤ v.n * Q)

theorem Peak.budget (h : Peak w P Q) : w.Budget P Q := by
  constructor
  · simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => h.1 i)
  · simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun j _ => h.2 j)

/-- Lower bound on the fraction of retained messages at one transmitter. -/
def fraction (P ε : ℝ) := ε / (P + ε)

/-- Upper bound on the error amplification factor. -/
def C (P Q ε : ℝ) := (fraction P ε * fraction Q ε)⁻¹

/-- Upper bound on the number of nats lost per block. -/
def L (P Q ε : ℝ) := Real.log (C P Q ε)

theorem fraction_pos (hP : 0 ≤ P) (hε : 0 < ε) : 0 < fraction P ε :=
  div_pos hε (add_pos_of_nonneg_of_pos hP hε)

theorem fraction_le_one (hP : 0 ≤ P) (hε : 0 < ε) : fraction P ε ≤ 1 :=
  (div_le_one (add_pos_of_nonneg_of_pos hP hε)).mpr (le_add_of_nonneg_left hP)

theorem C_pos (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hε : 0 < ε) : 0 < C P Q ε :=
  inv_pos.mpr (mul_pos (fraction_pos hP hε) (fraction_pos hQ hε))

theorem L_nonneg (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hε : 0 < ε) : 0 ≤ L P Q ε := by
  apply Real.log_nonneg
  unfold C
  refine (one_le_inv₀ (mul_pos (fraction_pos hP hε) (fraction_pos hQ hε))).mpr ?_
  exact (mul_le_of_le_one_left (fraction_pos hQ hε).le
    (fraction_le_one hP hε)).trans (fraction_le_one hQ hε)

/-- Retain every message whose block energy is within the enlarged budget.
Each surviving label is taken exactly once, even for repeated codewords. -/
theorem retain (hP : 0 ≤ P) (hε : 0 < ε) (hn : 0 < n) (hM : 0 < M)
    (x : Fin M → Fin n → ℝ) (hx : (∑ i, ∑ t, x i t ^ 2) ≤ M * (n * P)) :
    ∃ (m : ℕ) (_ : 0 < m) (u : Fin m ↪ Fin M),
      fraction P ε * M ≤ m ∧ ∀ i, (∑ t, x (u i) t ^ 2) ≤ n * (P+ε) := by
  let E := fun i => ∑ t, x i t ^ 2
  let S := Finset.univ.filter (fun i => E i ≤ n * (P+ε))
  have hs : (∑ _i : Fin M, n * (P+ε)) ≤ (∑ _i ∈ S, n * (P+ε)) + ∑ i, E i := by
    unfold S
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    split
    · exact le_add_of_nonneg_right (Finset.sum_nonneg fun t _ => sq_nonneg _)
    · simpa only [zero_add] using (le_of_not_ge ‹¬ E i ≤ n * (P+ε)›)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hcard : fraction P ε * M ≤ S.card := by
    rw [fraction, div_mul_eq_mul_div, div_le_iff₀ (add_pos_of_nonneg_of_pos hP hε)]
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn : (0 : ℝ) < n)
    change (∑ i, E i) ≤ M * (n * P) at hx
    linarith only [hs, hx]
  have hpos : 0 < (S.card : ℝ) :=
    (mul_pos (fraction_pos hP hε) (Nat.cast_pos.mpr hM)).trans_le hcard
  refine ⟨S.card, Nat.cast_pos.mp hpos, (S.orderEmbOfFin rfl).toEmbedding, hcard, ?_⟩
  exact fun i => (Finset.mem_filter.mp (S.orderEmbOfFin_mem rfl i)).2

private theorem subsum (u : Fin m ↪ Fin M) (f : Fin M → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i, f (u i) ≤ ∑ i, f i := by
  rw [← Finset.sum_map]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hf i

private theorem error_mass (d : Decoder M N) (hM : 0 < M) (hN : 0 < N) :
    M * (N : ℝ) * (d.table hM hN).error = ∑ i, ∑ j, (1 - d.prob i j i) := by
  rw [RandomCode.error_eq, ← Finset.mul_sum]
  have hm : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  field_simp

/-- A rectangle of retained message pairs can only lose total error mass
when the correct decision probability increases pointwise. -/
theorem error_restrict (d : Decoder M N) (d' : Decoder m k)
    (hM : 0 < M) (hN : 0 < N) (hm : 0 < m) (hk : 0 < k)
    (u : Fin m ↪ Fin M) (v : Fin k ↪ Fin N)
    (hd : ∀ i j, d.prob (u i) (v j) (u i) ≤ d'.prob i j i) :
    m * (k : ℝ) * (d'.table hm hk).error ≤ M * (N : ℝ) * (d.table hM hN).error := by
  have hn (i j) : 0 ≤ 1 - d.prob i j i := by
    rw [sub_nonneg, ← d.total i j]
    exact Finset.single_le_sum (fun t _ => d.nonneg i j t) (Finset.mem_univ i)
  rw [error_mass, error_mass]
  apply le_trans _ (subsum u (fun i => ∑ j, (1 - d.prob i j i))
    (fun i => Finset.sum_nonneg fun j _ => hn i j))
  refine Finset.sum_le_sum fun i _ => ?_
  apply le_trans _ (subsum v (fun j => 1 - d.prob (u i) j (u i)) (hn (u i)))
  exact Finset.sum_le_sum fun j _ => sub_le_sub_left (hd i j) 1

private theorem count_bound (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hε : 0 < ε)
    (hp : fraction P ε * M ≤ m) (hq : fraction Q ε * N ≤ k) :
    M * (N : ℝ) ≤ C P Q ε * (m * (k : ℝ)) := by
  rw [C, ← div_eq_inv_mul, le_div_iff₀ (mul_pos (fraction_pos hP hε) (fraction_pos hQ hε))]
  calc
    _ = (fraction P ε * M) * (fraction Q ε * N) := by ring
    _ ≤ _ := mul_le_mul hp hq (mul_nonneg (fraction_pos hQ hε).le (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)

private theorem rate_bound (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hε : 0 < ε)
    (hM : 0 < M) (hN : 0 < N) (hm : 0 < m) (hk : 0 < k)
    (hc : M * (N : ℝ) ≤ C P Q ε * (m * (k : ℝ))) :
    (Real.log M + Real.log N) / n - L P Q ε / n ≤ (Real.log m + Real.log k) / n := by
  have h := Real.log_le_log (by positivity) hc
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (C_pos hP hQ hε).ne' (by positivity),
    Real.log_mul (by positivity) (by positivity)] at h
  rw [← sub_div, L]
  exact div_le_div_of_nonneg_right (sub_le_iff_le_add'.mpr h) (Nat.cast_nonneg _)

/-- Expurgation for the physical Gaussian interference channel. The rate
loss is at most log(C)/n and each receiver's average error is amplified by
at most C. Neither bound requires independence of the two decoding errors. -/
theorem subcode (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hε : 0 < ε)
    (hw : Realizes g₁ g₂ w) (hb : w.Budget P Q) :
    ∃ v : Trial, Realizes g₁ g₂ v ∧ v.n = w.n ∧ Peak v (P+ε) (Q+ε) ∧
      v.code.error ≤ C P Q ε * w.code.error ∧
      w.code.rate - L P Q ε / w.n ≤ v.code.rate := by
  obtain ⟨m, hm, u, hu, hx⟩ := retain hP hε w.hn w.hm w.x₁ hb.1
  obtain ⟨k, hk, v, hv, hy⟩ := retain hQ hε w.hn w.hk w.x₂ hb.2
  obtain ⟨d, hd, h₁⟩ := RestrictDecoder.exists_decoder hw.first hm u v
  obtain ⟨f, hf, h₂⟩ := RestrictDecoder.exists_decoder hw.second hk v u
  let x := fun i => w.x₁ (u i)
  let y := fun j => w.x₂ (v j)
  let z : Trial := ⟨w.n, m, k, w.hn, hm, hk, x, y, d, f,
    EntropyKL.channelBlock (law hm (word x)) (law hk (word y)) g₁ g₂⟩
  have hc := count_bound hP hQ hε hu hv
  refine ⟨z, ⟨rfl, hd, hf⟩, rfl, ⟨hx, hy⟩, ?_,
    rate_bound (n := w.n) hP hQ hε w.hm w.hk hm hk hc⟩
  have herr {a b : ℝ} (ha : m * (k : ℝ) * a ≤ w.M * (w.N : ℝ) * b)
      (hb : b ≤ w.code.error) : a ≤ C P Q ε * w.code.error := by
    apply le_of_mul_le_mul_left _ (show 0 < m * (k : ℝ) by positivity)
    calc
      _ ≤ _ := ha
      _ ≤ w.M * (w.N : ℝ) * w.code.error := mul_le_mul_of_nonneg_left hb (by positivity)
      _ ≤ C P Q ε * (m * (k : ℝ)) * w.code.error :=
        mul_le_mul_of_nonneg_right hc w.code.error_mem.1
      _ = _ := by ring
  have he₁ := error_restrict w.d₁ d w.hm w.hk hm hk u v h₁
  have he₂ := error_restrict w.d₂ f w.hk w.hm hk hm v u h₂
  rw [mul_comm (k : ℝ) m, mul_comm (w.N : ℝ) w.M] at he₂
  exact max_le (herr he₁ (le_max_left ..)) (herr he₂ (le_max_right ..))


end
end TIN.Subcode
