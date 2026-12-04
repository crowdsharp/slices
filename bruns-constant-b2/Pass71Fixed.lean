

namespace TwinBrunSieve.Certificate71

def scale : Nat := 1000000000000
def term (a b j : Nat) : Nat :=
  2 * scale * a^(2*j+1) / ((2*j+1)*b^(2*j+1))

def series (a b : Nat) : Nat := term a b 0 + term a b 1 + term a b 2 + term a b 3 + term a b 4

def bits : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, n => if n < 2 then 0 else bits fuel (n/2)+1

def exponent (p : Nat) : Nat := if p < 2^32 then bits 32 p else p.log2

def logLo (p : Nat) : Nat :=
  let k := exponent p
  let t := 2^k
  k*693147180450 + series (p-t) (p+t)

def logHi (p : Nat) : Nat :=
  let k := exponent p+1
  let t := 2^k
  k*693147180700 - series (t-p) (t+p)

def lowerSlope (p : Nat) : Nat := (2*logLo p*1000)/(p*(p-1))
def upperSlope (p : Nat) : Nat := (2*logHi p*1000)/(p*(p-1))+1
def lowerCurve (p : Nat) : Nat :=
  (2*(4*p^2+2-5*p)*(logLo p)^2)/(p^2*(p-1)^2*1000000000)
def upperCurve (p : Nat) : Nat :=
  (2*(4*p^2+2-5*p)*(logHi p)^2)/(p^2*(p-1)^2*1000000000)+1
def lowerProduct (u p : Nat) : Nat := u*p*(p-2)/(p-1)^2

end TwinBrunSieve.Certificate71
