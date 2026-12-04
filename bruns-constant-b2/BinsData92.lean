import Pass90PeakBins

namespace TwinBrunSieve.Certificate92
open Certificate90Fourier
open scoped BigOperators
def finiteCap (j : ℕ) : ℚ := min 5 (angularCap j)
def finiteCode (j : ℕ) : ℕ := ⌊(10^9:ℚ)*max 0 (primitiveRat (finiteCap j)/(31416/10000) -
  2*finiteCap j*(186/10000)/(314159/100000) - baselineRat ((j-1:ℕ)/256)) / j⌋₊
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
end TwinBrunSieve.Certificate92
