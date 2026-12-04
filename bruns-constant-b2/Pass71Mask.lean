

namespace TwinBrunSieve.Certificate71

/-- Each 11-bit digit proposes a proper divisor of an odd integer. -/
def allowance (p d : Nat) : Nat :=
  if 1 < d ∧ d < p ∧ p % d = 0 then 0 else 1

/-- Scan the odd integers in (a,a+2k], with a odd. -/
def maskCount (a : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, digits =>
    maskCount a k (digits/2048) + allowance (a+2*(k+1)) (digits%2048)

end TwinBrunSieve.Certificate71
