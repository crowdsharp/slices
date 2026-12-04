import Pass115.MaskRaw

namespace Subcubic.Raw116

def pair (a word : Nat) (s : Nat × Nat) : Nat → Nat × Nat
  | 0 => s
  | k+1 =>
    let b := pair a word s k
    let n := a+k
    if word.testBit k then b else (b.1*(n-1)/n,b.2*(n-1)/n+1)

def endpoint (a w lo hi : Nat) : Nat × Nat :=
  let word := Mask115.composite a w Mask115.divisors % 2^w
  pair a word (lo,hi) w

end Subcubic.Raw116
