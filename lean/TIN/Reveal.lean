import TIN.HeatPrediction

/-!
# Revealing the component of a finite Gaussian-smoothed mixture

At every observed value, the unrevealed prediction is a weighted mean
of the predictions within the individual components. Its squared
value is bounded by the revealed second moment. The centering
condition removes the cross term after integrating over observations.
-/

namespace TIN.Reveal

open MeasureTheory ProbabilityTheory Filter Set
open TIN.HeatFlow TIN.HeatBoundary TIN.HeatPrediction TIN.KernelDPI

noncomputable section

variable {J ι E : Type*} [Fintype J] [Fintype ι] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {s k : ℝ} {α : J → ℝ} {f : J → E → ℝ} {u : E → ℝ} {Z : E → ℝ}
  {g : J → E → ℝ} {b : J → ℝ}


private theorem mix_sq {w r : J → ℝ} {a y : ℝ} (hw : ∀ j, 0 ≤ w j)
    (hw' : ∑ j, w j = a) (he : ∑ j, w j * r j = a * y) :
    a * y ^ 2 ≤ ∑ j, w j * r j ^ 2 := by
  have h : 0 ≤ ∑ j, w j * (r j - y) ^ 2 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (sq_nonneg _)
  have hm : (∑ j, w j * (r j - y) ^ 2) =
      (∑ j, w j * r j ^ 2) - 2 * (∑ j, w j * r j) * y + (∑ j, w j) * y ^ 2 := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hm, hw', he] at h
  linarith

variable (B : OrthonormalBasis ι ℝ E)

private theorem kernel_int (hs : 0 < s) (hi : Integrable u) (x : E) :
    Integrable (fun y => u y * (normal B 0 y).p s x) := by
  have hc : Measurable (fun y : E => (normal B 0 y).p s x) := by
    dsimp [normal, gaussian]; fun_prop
  apply (hi.norm.mul_const (gaussian s (0 : E))).mono'
    (hi.aestronglyMeasurable.mul hc.aestronglyMeasurable)
  refine ae_of_all _ fun y => ?_
  rw [Pi.mul_apply, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa [normal, Real.norm_of_nonneg (gaussian_pos s (x - y)).le] using gaussian_le hs (x - y)

private theorem score_int (hs : 0 < s) (hm : Measurable u) (hp : ∀ y, 0 < u y)
    (hi : Integrable Z (law u)) (x : E) :
    Integrable (fun y => u y * (normal B 0 y).p s x * Z y) := by
  have h := kernel_int B hs ((weighted_iff hm hp _).mp hi) x
  exact h.congr (ae_of_all _ fun _ => mul_right_comm _ _ _)

private theorem mix_density (hs : 0 < s) (hmix : ∀ y, u y = ∑ j, α j * f j y)
    (hi : ∀ j, Integrable (f j)) (x : E) :
    ∑ j, α j * (smooth B (f j)).p s x = (smooth B u).p s x := by
  simp only [smooth, ite_eq_right hs.ne']
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun j _ => (kernel_int B hs (hi j) x).const_mul (α j))]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [hmix, Finset.sum_mul, mul_assoc]

private theorem mix_mean (hs : 0 < s) (hmix : ∀ y, u y = ∑ j, α j * f j y)
    (hi : ∀ j, Integrable (f j)) (hm : ∀ j, Measurable (f j)) (hp : ∀ j y, 0 < f j y)
    (hui : Integrable u) (hup : ∀ y, 0 < u y)
    (hg : ∀ j, Integrable (g j) (law (f j))) (hstat : ∀ j y, Z y + k * g j y = b j)
    (x : E) :
    ∑ j, (α j * (smooth B (f j)).p s x) * (b j - k * posterior B (f j) (g j) s x) =
      (smooth B u).p s x * posterior B u Z s x := by
  let H := fun j y => f j y * (normal B 0 y).p s x
  have hj (j) : Integrable (H j) := kernel_int B hs (hi j) x
  have hgj (j) : Integrable (fun y => H j y * g j y) := score_int B hs (hm j) (hp j) (hg j) x
  have he (j) : (α j * (smooth B (f j)).p s x) *
      (b j - k * posterior B (f j) (g j) s x) =
      ∫ y, α j * (b j * H j y - k * (H j y * g j y)) := by
    rw [integral_const_mul, integral_sub ((hj j).const_mul _) ((hgj j).const_mul _),
      integral_const_mul, integral_const_mul]
    have hden : (smooth B (f j)).p s x = ∫ y, H j y := ite_eq_right hs.ne'
    have hpos := smooth_positive (hi j) (hp j) B hs x
    unfold posterior
    rw [← hden]
    change _ * (_ - _ * ((∫ y, H j y * g j y) / _)) = _
    field_simp
  simp_rw [he]
  have hint (j) : Integrable (fun y => α j * (b j * H j y - k * (H j y * g j y))) :=
    (((hj j).const_mul (b j)).sub ((hgj j).const_mul k)).const_mul (α j)
  rw [← integral_finsetSum _ (fun j _ => hint j), posterior,
    mul_div_cancel₀ _ (smooth_positive hui hup B hs x).ne']
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [hmix, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold H
  rw [← hstat j y]
  ring


private theorem transfer (hs : 0 < s) (hi : Integrable u) (hm : Measurable u)
    (hp : ∀ y, 0 < u y) {T : E → ℝ} (h : Integrable T (law u ∗ white E s)) :
    Integrable (fun x => (smooth B u).p s x * T x) ∧
    (∫ x, (smooth B u).p s x * T x) = ∫ x, T x ∂(law u ∗ white E s) := by
  have hmeas := HeatPrediction.smooth_meas B hm hs
  have hpos := smooth_positive hi hp B hs
  rw [← smooth_law B hi hp hs.le] at h ⊢
  refine ⟨(weighted_iff hmeas hpos T).mp h, ?_⟩
  rw [law, integral_withDensity_eq_integral_toReal_smul hmeas.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hpos _).le, smul_eq_mul]

/-- An initially centered component remains centered after prediction. -/
theorem centered [IsProbabilityMeasure (law u)] (hs : 0 < s) (hi : Integrable u)
    (hm : Measurable u) (hp : ∀ y, 0 < u y) (hZ : Integrable Z (law u))
    (hz : (∫ y, Z y ∂law u) = 0) :
    (∫ x, posterior B u Z s x ∂(law u ∗ white E s)) = 0 := by
  change (∫ x, posterior B u Z s x ∂((law u).prod (white E s)).map observe) = 0
  rw [integral_map observe_meas.aemeasurable
    (posterior_meas B hm hp hs hZ).aestronglyMeasurable,
    integral_congr_ae (posterior_condExp B hi hm hp hs hZ),
    integral_condExp observe_meas.comap_le, integral_fun_fst, hz, smul_zero]

private theorem component [IsProbabilityMeasure (law u)] (hs : 0 < s) (hi : Integrable u)
    (hm : Measurable u) (hp : ∀ y, 0 < u y) (hZ : MemLp Z 2 (law u))
    (hz : (∫ y, Z y ∂law u) = 0) (b k : ℝ) :
    Integrable (fun x => (smooth B u).p s x * (b - k * posterior B u Z s x) ^ 2) ∧
    (∫ x, (smooth B u).p s x * (b - k * posterior B u Z s x) ^ 2) =
      b ^ 2 + k ^ 2 * (∫ x, posterior B u Z s x ^ 2 ∂(law u ∗ white E s)) := by
  have hint := hZ.integrable (by norm_num)
  have h₁ : Integrable (posterior B u Z s) (law u ∗ white E s) := by
    rw [Measure.conv]
    exact (integrable_map_measure (posterior_meas B hm hp hs hint).aestronglyMeasurable
      observe_meas.aemeasurable).mpr (posterior_integrable B hi hm hp hs hint)
  have h₂ := posterior_sq B hi hm hp hs hZ
  have he : (fun x => (b - k * posterior B u Z s x) ^ 2) =
      fun x => b ^ 2 - 2 * b * k * posterior B u Z s x + k ^ 2 * posterior B u Z s x ^ 2 := by
    funext x
    ring
  have haux : Integrable (fun x => b ^ 2 - 2 * b * k * posterior B u Z s x)
      (law u ∗ white E s) :=
    (integrable_const _).sub (h₁.const_mul _)
  have hT : Integrable (fun x => (b - k * posterior B u Z s x) ^ 2)
      (law u ∗ white E s) := by
    rw [he]
    exact haux.add (h₂.const_mul _)
  obtain ⟨hI, hE⟩ := transfer B hs hi hm hp hT
  refine ⟨hI, hE.trans ?_⟩
  rw [he, integral_add haux (h₂.const_mul _),
    integral_sub (integrable_const _) (h₁.const_mul _), integral_const,
    probReal_univ, one_smul, integral_const_mul, centered B hs hi hm hp hint hz,
    mul_zero, sub_zero, integral_const_mul]

/-- Revealing the finite component index can only increase prediction
energy. Centering removes the cross term in each component. -/
theorem bound (hs : 0 < s) (hα : ∀ j, 0 < α j)
    [∀ j, IsProbabilityMeasure (law (f j))] [IsProbabilityMeasure (law u)]
    (hmix : ∀ y, u y = ∑ j, α j * f j y)
    (hi : ∀ j, Integrable (f j)) (hm : ∀ j, Measurable (f j)) (hp : ∀ j y, 0 < f j y)
    (hZ : MemLp Z 2 (law u)) (hg : ∀ j, MemLp (g j) 2 (law (f j)))
    (hz : ∀ j, (∫ y, g j y ∂law (f j)) = 0)
    (hstat : ∀ j y, Z y + k * g j y = b j) :
    (∫ y, posterior B u Z s y ^ 2 ∂(law u ∗ white E s)) ≤
      (∑ j, α j * b j ^ 2) +
      k ^ 2 * (∑ j, α j * ∫ y, posterior B (f j) (g j) s y ^ 2 ∂(law (f j) ∗ white E s)) := by
  have : Nonempty J := by
    by_contra! he
    have hu : u = fun _ => 0 := by funext x; simp [hmix]
    have hprob := IsProbabilityMeasure.measure_univ (μ := law u)
    simp [hu, law] at hprob
  have hiu : Integrable u := by
    rw [funext hmix]
    exact integrable_finsetSum _ fun j _ => (hi j).const_mul (α j)
  have hmu : Measurable u := by
    rw [funext hmix]
    exact Finset.measurable_sum _ fun j _ => (hm j).const_mul (α j)
  have hpu (x) : 0 < u x := by
    rw [hmix]
    exact Finset.sum_pos (fun j _ => mul_pos (hα j) (hp j x)) Finset.univ_nonempty
  have hgc (j : J) := component B hs (hi j) (hm j) (hp j) (hg j) (hz j) (b j) k
  let T := fun j y => (smooth B (f j)).p s y * (b j - k * posterior B (f j) (g j) s y) ^ 2
  obtain ⟨hL, he⟩ := transfer B hs hiu hmu hpu (posterior_sq B hiu hmu hpu hs hZ)
  have hT (j : J) : Integrable (fun y => α j * T j y) := (hgc j).1.const_mul (α j)
  rw [← he]
  calc
    _ ≤ ∫ y, ∑ j, α j * T j y := by
      apply integral_mono hL (integrable_finsetSum _ (fun j _ => hT j))
      intro y
      have hmean := mix_mean B hs hmix hi hm hp hiu hpu
        (fun j => (hg j).integrable (by norm_num)) hstat y
      have hsq := mix_sq
        (fun j => (mul_pos (hα j) (smooth_positive (hi j) (hp j) B hs y)).le)
        (mix_density B hs hmix hi y) hmean
      simpa only [T, mul_assoc] using hsq
    _ = _ := by
      rw [integral_finsetSum _ (fun j _ => hT j), Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [integral_const_mul]
      change α j * (∫ y, T j y) = _
      unfold T
      rw [(hgc j).2]
      ring

end
end TIN.Reveal


