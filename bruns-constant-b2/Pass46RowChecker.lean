import Pass45MeshCells

namespace TwinBrunSieve.Certificate46
open Certificate43 Certificate44 Certificate45

structure Row where
  k : ℤ
  lowerJ : ℤ
  upperJ : ℤ
  upperQ : ℤ
  upperIntegral : ℤ
  deriving DecidableEq, Repr

def checkRow (r : Row) : Bool :=
  decide (MeshCellCheck r.k r.lowerJ r.upperJ r.upperQ r.upperIntegral)

def checkRows (rs : List Row) : Bool := rs.all checkRow

theorem checkRow_sound {r : Row} (h : checkRow r = true) :
    MeshCellCheck r.k r.lowerJ r.upperJ r.upperQ r.upperIntegral := by
  exact of_decide_eq_true h

theorem checkRows_sound {rs : List Row} (h : checkRows rs = true) {r : Row} (hr : r ∈ rs) :
    MeshCellCheck r.k r.lowerJ r.upperJ r.upperQ r.upperIntegral := by
  exact checkRow_sound (List.all_eq_true.mp h r hr)

end TwinBrunSieve.Certificate46
