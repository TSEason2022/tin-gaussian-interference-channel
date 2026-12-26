import TIN.Interpolation

/-! Integer ramp representation for the two signed tail sums.
All abscissas use the common fine denominator H = grid * mult. -/
namespace TIN.RampData
open PathData PathCheck

def scale : ℕ := 10 ^ 100

structure Event where
  t : ℕ
  pos : ℕ
  neg : ℕ

def value (e : Event) (z : ℕ) : ℝ :=
  ((e.pos : ℝ) - e.neg) * ((e.t - z : ℕ) : ℝ)

def total (es : List Event) (z : ℕ) : ℝ := (es.map (fun e => value e z)).sum

def ramp (t w : ℕ) (neg : Bool) : Event :=
  if neg then ⟨t, 0, w⟩ else ⟨t, w, 0⟩

def segment (upper neg : Bool) (b n d a c : ℕ) : List Event :=
  let hi := max a c
  let lo := min a c
  let den := d * (hi - lo)
  let num := b * n * scale
  let w := if upper == neg then num / den else (num + den - 1) / den
  [ramp hi w neg, ramp lo w (!neg)]

def edge (C : Corner) (upper own : Bool) (b : ℕ) (v w : Node) : List Event :=
  if own then segment upper false b (w.a - v.a) 1 v.d w.d
  else segment upper false b (wNum C v w) (edgeDen v w) v.s w.s ++
       segment upper true b (kNum C v w) (edgeDen v w) v.u w.u

def events (C : Corner) (upper own : Bool) (b : ℕ) (p : Path) : List Event :=
  let v := vertex C p.rows 0
  let start := if own then [ramp v.a (b * scale) false, ramp (unitDen C) (b * scale) true]
               else [ramp v.c (b * scale) false]
  start ++ (List.finRange 66).flatMap fun i =>
    edge C upper own b (vertex C p.rows i.val) (vertex C p.rows (i.val + 1))

def library (C : Corner) (own : Bool) (ps : List Path) : List Event :=
  ps.flatMap fun p => events C false own p.weights.sum p

noncomputable def profile (C : Corner) (own : Bool) (p : Path) (z : ℕ) : ℝ :=
  if own then Interpolation.pathOwn (Mixture.decodePath C p) (phys C z)
  else Interpolation.pathCross (Mixture.decodePath C p) (phys C z)

end TIN.RampData
