import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Factorial.Basic

namespace TwinBrunSieve.Certificate90Fourier
open scoped BigOperators

def angularCap (j : ℕ) : ℚ := (min 12560 (16*314159*(512-j)/(4900*j)):ℕ)/1000
def primitiveRat (a : ℚ) : ℚ := ∑ k ∈ Finset.range 24,
  (2*(-1:ℚ)^k/(2*k+2).factorial)*(a^(2*k+1)/(2*k+1:ℕ))
def baselineRat (v : ℚ) : ℚ := (40000/110103)*(2-v)/(2*(40000/110103)+(2-40000/110103)*v)

set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
end TwinBrunSieve.Certificate90Fourier
