import Pass43ProfileEvaluator

namespace TwinBrunSieve.Certificate90Vaaler
open Certificate43
structure GridState where
  j : ℕ
  s : Box
  c : Box
  loSum : ℤ
  hiSum : ℤ
  deriving DecidableEq, Repr

def stepSin : Box := ⟨314159260191160,314159260191370⟩
def stepCos : Box := ⟨999999950651978300,999999950651978500⟩
def originState : GridState := ⟨0,point candidateScale 0,point candidateScale 1,0,0⟩

def nextSin (u : GridState) : Box := add (mul candidateScale u.s stepCos) (mul candidateScale u.c stepSin)
def nextCos (u : GridState) : Box := sub (mul candidateScale u.c stepCos) (mul candidateScale u.s stepSin)
def vbox (j : ℕ) : Box := fracPos candidateScale j 10000
def valueBox (v : GridState) : Box :=
  let S := candidateScale
  let V := vbox v.j
  let J := profileEval S candidatePi V v.s v.c
  divPos S (sub (mul S J J) (point S 1)) (mul S V V)

def validMove (u v : GridState) : Bool :=
  v.j == u.j+1 && decide (v.j<10000) && v.s == nextSin u && v.c == nextCos u &&
  decide (0<v.s.lo ∧ 0<(mul candidateScale (vbox v.j) (vbox v.j)).lo) &&
  v.loSum == u.loSum+(valueBox v).lo*1000000/candidateScale &&
  v.hiSum == u.hiSum+ceilDiv ((valueBox v).hi*1000000) candidateScale

end TwinBrunSieve.Certificate90Vaaler
