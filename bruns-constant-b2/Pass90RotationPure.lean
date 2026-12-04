import Init

namespace TwinBrunSieve.Certificate90RotationPure
structure Box where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

def ceilDiv (a b : Int) : Int := -((-a)/b)
def min4 (a b c d : Int) : Int := min (min a b) (min c d)
def max4 (a b c d : Int) : Int := max (max a b) (max c d)
def point (S n : Int) : Box := ⟨n*S,n*S⟩
def fracPos (S p q : Int) : Box := ⟨p*S/q,ceilDiv (p*S) q⟩
def neg (I : Box) : Box := ⟨-I.hi,-I.lo⟩
def add (I J : Box) : Box := ⟨I.lo+J.lo,I.hi+J.hi⟩
def sub (I J : Box) : Box := ⟨I.lo-J.hi,I.hi-J.lo⟩
def mul (S : Int) (I J : Box) : Box :=
  ⟨min4 (I.lo*J.lo) (I.lo*J.hi) (I.hi*J.lo) (I.hi*J.hi)/S,
    ceilDiv (max4 (I.lo*J.lo) (I.lo*J.hi) (I.hi*J.lo) (I.hi*J.hi)) S⟩
def divPos (S : Int) (I J : Box) : Box :=
  ⟨min4 (I.lo*S/J.lo) (I.lo*S/J.hi) (I.hi*S/J.lo) (I.hi*S/J.hi),
    max4 (ceilDiv (I.lo*S) J.lo) (ceilDiv (I.lo*S) J.hi)
      (ceilDiv (I.hi*S) J.lo) (ceilDiv (I.hi*S) J.hi)⟩
def divide (S : Int) (I J : Box) : Box :=
  if 0 < J.lo then divPos S I J else divPos S (neg I) (neg J)

def profileEval (S : Int) (P V T C : Box) : Box :=
  add (mul S (mul S (mul S P V) (sub (point S 1) V)) (divide S C T)) V

def candidateScale : Int := 10^18
def candidatePi : Box := ⟨3141592653589792980,3141592653589793504⟩
structure GridState where
  j : Nat
  s : Box
  c : Box
  loSum : Int
  hiSum : Int
  deriving DecidableEq, Repr

def stepSin : Box := ⟨314159260191160,314159260191370⟩
def stepCos : Box := ⟨999999950651978300,999999950651978500⟩
def originState : GridState := ⟨0,point candidateScale 0,point candidateScale 1,0,0⟩

def nextSin (u : GridState) : Box := add (mul candidateScale u.s stepCos) (mul candidateScale u.c stepSin)
def nextCos (u : GridState) : Box := sub (mul candidateScale u.c stepCos) (mul candidateScale u.s stepSin)
def vbox (j : Nat) : Box := fracPos candidateScale j 10000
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

def checkPath (a : GridState) : List GridState → GridState → Bool
  | [], b => a == b
  | t :: ts, b => validMove a t && checkPath t ts b
end TwinBrunSieve.Certificate90RotationPure
