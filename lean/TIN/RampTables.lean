import TIN.RampSort
import TIN.RampSweep
import TIN.KnotData

/-!
# End-to-end lower checks on the path lists

For each library both columns are certified directly at all the rows. The
right limit is included as the first row of each increasing list.
-/
namespace TIN.RampData
open PathData PathCheck Suffix

def verifyColumn (C : Corner) (own : Bool) (ps : List Path) (rs : List Row) : Bool :=
  let es := sort (library C own ps)
  sorted es && walkRows C own 8000 (unitDen C) empty es rs.reverse

theorem column_sound {C : Corner} {own : Bool} {ps : List Path} {rs : List Row}
    (h : verifyColumn C own ps rs = true) :
    ∀ i ∈ rs, target C own (library C own ps) i := by
  rw [verifyColumn, Bool.and_eq_true] at h
  intro i hi
  have he := from_sweep C own _ rs (sorted_sound h.1) h.2 i hi
  rwa [target, sort_total] at he

def data5813 : List Row :=
  (0, KnotData.zeroA5813, KnotData.zeroCp5813, KnotData.zeroCm5813, 0) :: KnotData.rows5813

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem own5813 : verifyColumn corner5813 true paths5813 data5813 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem cross5813 : verifyColumn corner5813 false paths5813 data5813 = true := by
  decide +kernel

def data3821 : List Row :=
  (0, KnotData.zeroA3821, KnotData.zeroCp3821, KnotData.zeroCm3821, 0) :: KnotData.rows3821

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem own3821 : verifyColumn corner3821 true paths3821 data3821 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem cross3821 : verifyColumn corner3821 false paths3821 data3821 = true := by
  decide +kernel

end TIN.RampData
