import TwinJacobsthal.D6FiniteErrorChecker

namespace TwinJacobsthal

def d6LogLowerIndex (n : ℕ) : ℕ :=
  if n<2 then 0 else if n<4 then 1 else if n<8 then 2 else if n<16 then 3
  else if n<32 then 4 else if n<64 then 5 else 6

def d6RootLower (n : ℕ) : ℕ :=
  if n<4 then 1 else if n<9 then 2 else if n<16 then 3 else if n<25 then 4
  else if n<36 then 5 else if n<49 then 6 else if n<64 then 7 else 8

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem d6SmallError_certificate :
    ∀ n ∈ Finset.range 81, 1≤n →
      D6ErrorCell n (d6LogLowerIndex n) (d6LogLowerIndex (n+1)+1) (d6RootLower n) := by
  decide +kernel

end TwinJacobsthal
