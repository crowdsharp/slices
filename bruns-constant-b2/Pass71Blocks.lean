import Pass70CertificateData
import Pass71Fixed

namespace TwinBrunSieve.Certificate71
structure Totals where
  slopeLo : Nat
  slopeHi : Nat
  curveLo : Nat
  curveHi : Nat
  productLo : Nat
deriving DecidableEq, Repr

def addPrime (s : Totals) (p : Nat) : Totals :=
  ⟨s.slopeLo+lowerSlope p,s.slopeHi+upperSlope p,
   s.curveLo+lowerCurve p,s.curveHi+upperCurve p,lowerProduct s.productLo p⟩

def advance (s : Totals) (p : Nat) : Totals :=
  if p%2 = 1 && Certificate70.certifiedPrime p then addPrime s p else s

def sweep (n : Nat) : Nat → Totals → Totals
  | 0, s => s
  | k+1, s => sweep (n+1) k (advance s (n+1))

end TwinBrunSieve.Certificate71
