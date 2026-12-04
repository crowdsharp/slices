import Pass90PeakBins

namespace TwinBrunSieve.Certificate90Fourier
open scoped BigOperators
def finiteCap (j : ℕ) : ℚ := min 4 (angularCap j)
def finiteCode (j : ℕ) : ℕ := ⌊(10^9:ℚ)*max 0 (primitiveRat (finiteCap j)/(31416/10000) -
  82/1000 - baselineRat ((j-1:ℕ)/256)) / j⌋₊
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
theorem finite_codes_total : (∑ i ∈ Finset.range 255, finiteCode (i+2))=438482102 := by decide +kernel
end TwinBrunSieve.Certificate90Fourier
