import TIN.RampData

/-!
# Descending merge passes for the ramp sweep

Fourteen passes suffice for up to 16384 singleton runs. The certificate
checks order separately. Even when the input exceeds the fuel bound, the
merge retains every term, including the multiplicity of repeated knots.
-/

namespace TIN.RampData

private def join : ℕ → List Event → List Event → List Event
  | _, [], ys => ys
  | _, xs, [] => xs
  | 0, x :: xs, y :: ys => (x :: xs) ++ (y :: ys)
  | n + 1, x :: xs, y :: ys =>
    if y.t ≤ x.t then x :: join n xs (y :: ys) else y :: join n (x :: xs) ys

private def pairs : List (List Event) → List (List Event)
  | [] => []
  | [xs] => [xs]
  | xs :: ys :: more => join 16384 xs ys :: pairs more

private def runs : ℕ → List (List Event) → List Event
  | 0, ls => ls.flatten
  | k + 1, ls => runs k (pairs ls)

/-- Order by descending event time, retaining both contributions at a tie. -/
def sort (es : List Event) : List Event := runs 14 (es.map fun e => [e])

private theorem append_total (xs ys : List Event) (z : ℕ) :
    total (xs ++ ys) z = total xs z + total ys z := by
  simp [total]

private theorem cons_total (x : Event) (xs : List Event) (z : ℕ) :
    total (x :: xs) z = value x z + total xs z := by
  simp [total]

private theorem join_total (n : ℕ) (xs ys : List Event) (z : ℕ) :
    total (join n xs ys) z = total xs z + total ys z := by
  induction n generalizing xs ys with
  | zero => cases xs <;> cases ys <;> simp [join, total, add_assoc]
  | succ n ih =>
    cases xs with
    | nil => simp [join, total]
    | cons x xs =>
      cases ys with
      | nil => simp [join, total]
      | cons y ys =>
        rw [join]
        split <;> simp only [cons_total, ih] <;> ac_rfl

private theorem pairs_total (ls : List (List Event)) (z : ℕ) :
    total (pairs ls).flatten z = total ls.flatten z := by
  match ls with
  | [] => rfl
  | [_] => rfl
  | xs :: ys :: more =>
    simp only [pairs, List.flatten_cons, append_total, join_total, pairs_total more, add_assoc]

private theorem runs_total (n : ℕ) (ls : List (List Event)) (z : ℕ) :
    total (runs n ls) z = total ls.flatten z := by
  induction n generalizing ls with
  | zero => rfl
  | succ n ih => rw [runs, ih, pairs_total]

/-- The signed ramp value at every tick is invariant under all merge passes. -/
theorem sort_total (es : List Event) (z : ℕ) : total (sort es) z = total es z := by
  have he : (es.map fun e => [e]).flatten = es := by
    induction es with
    | nil => rfl
    | cons e es ih => simp [ih]
  rw [sort, runs_total, he]

/-- A single adjacent comparison per pair of consecutive events. -/
def sorted : List Event → Bool
  | [] => true
  | [_] => true
  | x :: y :: ys => decide (y.t ≤ x.t) && sorted (y :: ys)

/-- If the adjacent checks succeed, every subsequent event has a weakly
smaller time. This does not require a bound on the number of events. -/
theorem sorted_sound {es : List Event} (hs : sorted es = true) :
    es.Pairwise (fun e f => f.t ≤ e.t) := by
  induction es with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      simp only [sorted, Bool.and_eq_true, decide_eq_true_eq] at hs
      have ht := ih hs.2
      refine List.pairwise_cons.mpr ⟨?_, ht⟩
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact hs.1
      · exact le_trans ((List.pairwise_cons.mp ht).1 f hf) hs.1

end TIN.RampData
