import Pass90Core

namespace TwinBrunSieve.Certificate90H6

def scale : Nat := 10^9

def denominator (p : Nat) : Nat :=
  (if p=2 then 4 else if p=3 then 9 else p^2*(p-2))*scale^3

def numerator (p r : Nat) : Nat :=
  denominator p + (if p=2 then 4*r*scale^2+r^2*scale else
    if p=3 then 6*r*scale^2+r^2*scale else
    4*p*r*scale^2+(3*p+2)*r^2*scale+2*r^3)

def check (a : Nat) : Nat → List Nat → Nat → Nat → Option (Nat × Nat)
  | 0, rs, l, u => if rs.isEmpty then some (l,u) else none
  | k+1, rs, l, u =>
    let p := a+1
    if Certificate90Core.flag p then
      match rs with
      | [] => none
      | r::rest =>
        if r^5 ≤ p^2*scale^5 ∧ p^2*scale^5 ≤ (r+1)^5 then
          check p k rest (l*numerator p r/denominator p) (u*numerator p (r+1)/denominator p+1)
        else none
    else check p k rs l u

inductive Blocks : Nat → Nat → Nat → Nat → Nat → Nat → Prop where
  | leaf (a k l u v w : Nat) (rs : List Nat) (h : check a k rs l u=some (v,w)) :
      Blocks a (a+k) l u v w
  | join {a b c l u v w x y : Nat} : Blocks a b l u v w → Blocks b c v w x y → Blocks a c l u x y
end TwinBrunSieve.Certificate90H6
