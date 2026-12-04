import Pass90Core
import Pass71Fixed

namespace TwinBrunSieve.Certificate90Curve
open Certificate71

def selected (p : Nat) : Bool := (p%2==1 && p%3!=0 && p%5!=0) && Certificate90Core.flag p

def addRange (a : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, l, u => (l,u)
  | k+1, l, u =>
    let p := a+k+1
    if selected p then addRange a k (l+lowerCurve p) (u+upperCurve p) else addRange a k l u

inductive Ranges : Nat → Nat → Nat → Nat → Prop where
  | leaf (a k l u : Nat) (h : addRange a k 0 0=(l,u)) : Ranges a (a+k) l u
  | join {a b c l u v w : Nat} : Ranges a b l u → Ranges b c v w → Ranges a c (l+v) (u+w)
end TwinBrunSieve.Certificate90Curve
