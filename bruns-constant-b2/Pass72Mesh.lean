import Pass71Walk
import Pass71Fixed

namespace TwinBrunSieve.Certificate72
open Certificate71

/-- Adjacent intervals with checked prime counts and directed weight estimates. -/
inductive Mesh : Nat → Nat → Nat → Nat → Nat → Prop where
  | start (a : Nat) : Mesh a a 0 0 0
  | step {a b c S Q L s q l k : Nat} {cs : List (Nat × Nat)} (prev : Mesh a b S Q L)
      (hb : 5 ≤ b) (ho : b%2=1) (hbc : b ≤ c)
      (check : Direct.walk b cs = (c,k))
      (slopeCap : k*2*logHi c*1000 ≤ s*(b*(b-1)))
      (curveCap : k*8*(logHi c)^2 ≤ q*((b-1)^2*1000000000))
      (lossCap : k*10^15 ≤ l*(b-1)^2) : Mesh a c (S+s) (Q+q) (L+l)
end TwinBrunSieve.Certificate72
