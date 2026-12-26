import TIN.Padding
import TIN.PhysicalCode

/-!
# Deterministic concatenation of two physical Gaussian interference codes

The messages of each user are pairs. An orthogonal identification of the
two Euclidean blocks preserves their summed energy. The receiver applies
the inverse transformation and decodes both components. The exact product
law of the white noise yields the product conditional decoding table and
hence the product success probability for each receiver.
-/

namespace TIN.CodeConcat

noncomputable section

open MeasureTheory ProbabilityTheory PhysicalCode Encoding WithLp

variable {M N M' N' n k : ℕ} {g g₁ g₂ : ℝ}

/-- The canonical bijection between the joint message and the pair. -/
def splitMsg : Fin (M * M') ≃ Fin M × Fin M' := finProdFinEquiv.symm

theorem sum_product (a : Fin M → ℝ) (b : Fin M' → ℝ) :
    (∑ i : Fin (M*M'), a (splitMsg i).1 * b (splitMsg i).2) =
      (∑ i, a i) * ∑ j, b j := by
  rw [← (finProdFinEquiv (m := M) (n := M')).sum_comp, Fintype.sum_prod_type]
  simp only [splitMsg, Equiv.symm_apply_apply, ← Finset.mul_sum, ← Finset.sum_mul]

/-- Each decoder acts on the two independent blocks separately. -/
def paired (d : Decoder M N) (e : Decoder M' N') : Decoder (M*M') (N*N') where
  prob i j l :=
    d.prob (splitMsg i).1 (splitMsg j).1 (splitMsg l).1 *
    e.prob (splitMsg i).2 (splitMsg j).2 (splitMsg l).2
  nonneg _ _ _ := mul_nonneg (d.nonneg ..) (e.nonneg ..)
  total i j := by
    rw [sum_product (d.prob _ _) (e.prob _ _), d.total, e.total, one_mul]

variable (d : Decoder M N) (e : Decoder M' N')

theorem table_prod (hm : 0 < M) (hn : 0 < N) (hm' : 0 < M') (hn' : 0 < N')
    (i j : Fin (M*M')) :
    ((paired d e).table (Nat.mul_pos hm hm') (Nat.mul_pos hn hn')).p i j =
      (d.table hm hn).p (splitMsg i).1 (splitMsg j).1 *
      (e.table hm' hn').p (splitMsg i).2 (splitMsg j).2 := by
  simp only [Decoder.table, paired, Nat.cast_mul]
  rw [sum_product (fun l => d.prob (splitMsg i).1 l (splitMsg j).1)
    (fun l => e.prob (splitMsg i).2 l (splitMsg j).2)]
  simp only [one_div, mul_inv_rev]
  ring

private theorem success (a : Fano.Joint M) : (∑ i, a.p i i) = 1 - a.error := by
  rw [eq_sub_iff_add_eq, ← a.mass_one, Fano.Joint.error, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : a.p j j = ∑ i, if i = j then a.p i j else 0 := by simp
  rw [he, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by split <;> simp

/-- Exact success probability for one user, averaged over both messages. -/
theorem success_prod (hm : 0 < M) (hn : 0 < N) (hm' : 0 < M') (hn' : 0 < N') :
    1 - ((paired d e).table (Nat.mul_pos hm hm') (Nat.mul_pos hn hn')).error =
      (1 - (d.table hm hn).error) * (1 - (e.table hm' hn').error) := by
  rw [← success, ← success, ← success]
  simp_rw [table_prod d e hm hn hm' hn']
  exact sum_product (fun i => (d.table hm hn).p i i) (fun i => (e.table hm' hn').p i i)

theorem error_le (hm : 0 < M) (hn : 0 < N) (hm' : 0 < M') (hn' : 0 < N') :
    ((paired d e).table (Nat.mul_pos hm hm') (Nat.mul_pos hn hn')).error ≤
      (d.table hm hn).error + (e.table hm' hn').error := by
  linarith only [success_prod d e hm hn hm' hn',
    mul_nonneg (d.table hm hn).error_mem.1 (e.table hm' hn').error_mem.1]

/-- Place two codewords in orthogonal subspaces of a block of length n+k. -/
def combine (x : Fin M → Fin n → ℝ) (y : Fin M' → Fin k → ℝ) :
    Fin (M*M') → Fin (n+k) → ℝ :=
  fun i => ofLp (Padding.concatenate n k
    (toLp 2 (word x (splitMsg i).1, word y (splitMsg i).2)))

theorem energy (x : Fin M → Fin n → ℝ) (y : Fin M' → Fin k → ℝ) :
    (∑ i, ∑ j, combine x y i j ^ 2) =
      M' * (∑ i, ∑ j, x i j ^ 2) + M * (∑ i, ∑ j, y i j ^ 2) := by
  have hs (i : Fin (M*M')) :
      (∑ j, combine x y i j ^ 2) = (∑ j, x (splitMsg i).1 j ^ 2) +
        ∑ j, y (splitMsg i).2 j ^ 2 := by
    change (∑ j, (ofLp (Padding.concatenate n k
        (toLp 2 (word x (splitMsg i).1, word y (splitMsg i).2)))) j ^ 2) = _
    rw [← EuclideanSpace.real_norm_sq_eq, LinearIsometryEquiv.norm_map, prod_norm_sq_eq_of_L2]
    change ‖word x (splitMsg i).1‖ ^ 2 + ‖word y (splitMsg i).2‖ ^ 2 = _
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    rfl
  rw [← (finProdFinEquiv (m := M) (n := M')).sum_comp, Fintype.sum_prod_type]
  simp only [hs, splitMsg, Equiv.symm_apply_apply, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]

theorem budget {x : Fin M → Fin n → ℝ} {y : Fin M' → Fin k → ℝ} {P Q A : ℝ}
    (hx : (∑ i, ∑ j, x i j ^ 2) ≤ M * (n * P))
    (hy : (∑ i, ∑ j, y i j ^ 2) ≤ M' * (k * Q))
    (ha : n * P + k * Q ≤ ((n : ℝ) + k) * A) :
    (∑ i, ∑ j, combine x y i j ^ 2) ≤ ((M*M' : ℕ) : ℝ) * (((n+k : ℕ) : ℝ) * A) := by
  rw [energy, Nat.cast_mul, Nat.cast_add]
  apply le_trans _ (mul_le_mul_of_nonneg_left ha (by positivity))
  linarith only [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) M'),
    mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α := ℝ) M)]

/-- Undo the orthogonal identification before applying the component decoders. -/
def readPair (a : Space n → Fin M) (b : Space k → Fin M') (z : Space (n+k)) :
    Fin (M*M') :=
  let p := ofLp ((Padding.concatenate n k).symm z)
  splitMsg.symm (a p.1, b p.2)

theorem readPair_measurable {a : Space n → Fin M} {b : Space k → Fin M'}
    (ha : Measurable a) (hb : Measurable b) : Measurable (readPair a b) := by
  have h := measurable_of_finite (splitMsg (M := M) (M' := M')).symm
  unfold readPair
  exact h.comp (Measurable.prodMk (ha.comp (by fun_prop)) (hb.comp (by fun_prop)))

private theorem pair_mass {a : Space n → Fin M} {b : Space k → Fin M'}
    (ha : Measurable a) (hb : Measurable b) (j : Fin (M*M')) :
    ((stdGaussian (Space (n+k))).map (readPair a b)).real {j} =
      ((stdGaussian (Space n)).map a).real {(splitMsg j).1} *
      ((stdGaussian (Space k)).map b).real {(splitMsg j).2} := by
  let u := Padding.concatenate n k
  rw [← Padding.join_std u, Padding.join,
    Measure.map_map (readPair_measurable ha hb) (by fun_prop),
    map_measureReal_apply ((readPair_measurable ha hb).comp (by fun_prop)) (measurableSet_singleton _),
    map_measureReal_apply ha (measurableSet_singleton _),
    map_measureReal_apply hb (measurableSet_singleton _), ← measureReal_prod_prod]
  congr 1
  ext z
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply, readPair, u,
    LinearIsometryEquiv.symm_apply_apply, ofLp_toLp, Set.mem_prod]
  rw [Equiv.symm_apply_eq, Prod.mk.injEq]

private theorem decode_identity (x y : Space n) (s t : Space k) (g : ℝ)
    (a : Space n → Fin M) (b : Space k → Fin M') :
    (fun z => readPair a b (Padding.concatenate n k (toLp 2 (x,s)) +
      (g • Padding.concatenate n k (toLp 2 (y,t)) + z))) =
    readPair (fun z => a (x + (g • y + z))) (fun z => b (s + (g • t + z))) := by
  funext z
  simp only [readPair, map_add, map_smul, LinearIsometryEquiv.symm_apply_apply]
  rfl

/-- Conditional probabilities are computed from a single measurable decoder
on the physical block, with the correct signed interference gain. -/
theorem decodes {x : Fin M → Fin n → ℝ} {y : Fin N → Fin n → ℝ}
    {s : Fin M' → Fin k → ℝ} {t : Fin N' → Fin k → ℝ}
    (h : Decodes d (word x) (word y) g) (h' : Decodes e (word s) (word t) g) :
    Decodes (paired d e) (word (combine x s)) (word (combine y t)) g := by
  obtain ⟨a,ha,hea⟩ := h
  obtain ⟨b,hb,heb⟩ := h'
  refine ⟨readPair a b, readPair_measurable ha hb, fun i j l => ?_⟩
  dsimp only [paired]
  rw [hea, heb]
  have hw (r : Fin (M*M')) : word (combine x s) r =
      Padding.concatenate n k (toLp 2 (word x (splitMsg r).1, word s (splitMsg r).2)) := rfl
  have hw' (r : Fin (N*N')) : word (combine y t) r =
      Padding.concatenate n k (toLp 2 (word y (splitMsg r).1, word t (splitMsg r).2)) := rfl
  rw [hw, hw', decode_identity]
  exact (pair_mass (ha.comp (by fun_prop)) (hb.comp (by fun_prop)) l).symm

/-- The joint trial uses the empirical laws of its new deterministic encoders. -/
def jointTrial (g₁ g₂ : ℝ) (w v : Trial) : Trial where
  n := w.n + v.n
  M := w.M * v.M
  N := w.N * v.N
  hn := add_pos w.hn v.hn
  hm := Nat.mul_pos w.hm v.hm
  hk := Nat.mul_pos w.hk v.hk
  x₁ := combine w.x₁ v.x₁
  x₂ := combine w.x₂ v.x₂
  d₁ := paired w.d₁ v.d₁
  d₂ := paired w.d₂ v.d₂
  block := EntropyKL.channelBlock
    (law (Nat.mul_pos w.hm v.hm) (word (combine w.x₁ v.x₁)))
    (law (Nat.mul_pos w.hk v.hk) (word (combine w.x₂ v.x₂))) g₁ g₂

variable {w v : Trial}

theorem physical (hw : Realizes g₁ g₂ w) (hv : Realizes g₁ g₂ v) :
    Realizes g₁ g₂ (jointTrial g₁ g₂ w v) :=
  ⟨rfl, decodes w.d₁ v.d₁ hw.first hv.first, decodes w.d₂ v.d₂ hw.second hv.second⟩

theorem error (g₁ g₂ : ℝ) (w v : Trial) :
    (jointTrial g₁ g₂ w v).code.error ≤ w.code.error + v.code.error :=
  max_le
    ((error_le w.d₁ v.d₁ w.hm w.hk v.hm v.hk).trans
      (add_le_add (le_max_left w.first.error w.second.error)
        (le_max_left v.first.error v.second.error)))
    ((error_le w.d₂ v.d₂ w.hk w.hm v.hk v.hm).trans
      (add_le_add (le_max_right w.first.error w.second.error)
        (le_max_right v.first.error v.second.error)))

theorem rate (g₁ g₂ : ℝ) (w v : Trial) :
    (jointTrial g₁ g₂ w v).code.rate =
      ((w.n : ℝ)*w.code.rate + v.n*v.code.rate) / ((w.n : ℝ) + v.n) := by
  have pos {a : ℕ} (ha : 0 < a) : (a : ℝ) ≠ 0 := (Nat.cast_pos.mpr ha).ne'
  simp only [Trial.code, Deficits.Code.rate, jointTrial, Nat.cast_mul, Nat.cast_add]
  rw [Real.log_mul (pos w.hm) (pos v.hm), Real.log_mul (pos w.hk) (pos v.hk),
    mul_div_cancel₀ _ (pos w.hn), mul_div_cancel₀ _ (pos v.hn)]
  ring

/-- The same joint code works for every pair of target powers exceeding
the actual length-weighted budget. The rate is exact. The error bound
applies to the larger of the two average error probabilities. -/
theorem concat {P Q X Y : ℝ}
    (hw : Realizes g₁ g₂ w) (hv : Realizes g₁ g₂ v)
    (hbw : w.Budget P Q) (hbv : v.Budget X Y) :
    ∃ t : Trial, Realizes g₁ g₂ t ∧ t.n = w.n + v.n ∧
      t.code.error ≤ w.code.error + v.code.error ∧
      t.code.rate = ((w.n : ℝ)*w.code.rate + v.n*v.code.rate) / ((w.n : ℝ) + v.n) ∧
      ∀ A B : ℝ, (w.n : ℝ)*P + v.n*X ≤ ((w.n : ℝ) + v.n)*A →
        (w.n : ℝ)*Q + v.n*Y ≤ ((w.n : ℝ) + v.n)*B → t.Budget A B :=
  ⟨jointTrial g₁ g₂ w v, physical hw hv, rfl, error g₁ g₂ w v, rate g₁ g₂ w v,
    fun _ _ ha hb => ⟨budget hbw.1 hbv.1 ha, budget hbw.2 hbv.2 hb⟩⟩

end
end TIN.CodeConcat
