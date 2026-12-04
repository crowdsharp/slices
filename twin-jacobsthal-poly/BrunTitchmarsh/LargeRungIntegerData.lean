import BrunTitchmarsh.LargePrimeData

set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace BrunTitchmarsh

def largeRungBasePrimes (W : ℕ) : List ℕ :=
  ((List.range 100).flatMap (fun i => largePrimeBlocks[i]!)).filter (fun p => decide (p ≤ W))

def largeRungPrimes (W : ℕ) : List ℕ :=
  (largeRungBasePrimes W).filter (fun p => decide (p.Coprime 210))

end BrunTitchmarsh
