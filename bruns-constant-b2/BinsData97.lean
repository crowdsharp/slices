import Pass90PeakBins

namespace TwinBrunSieve.Certificate97
open Certificate90Fourier
open scoped BigOperators
def cap97 (j : ℕ) : ℚ := min (27/5) (angularCap j)
def code97 (j : ℕ) : ℕ := ⌊(10^9:ℚ)*max 0 (primitiveRat (cap97 j)/(31416/10000) -
  ((cap97 j)^2*(22/10000)+2*cap97 j*(1/10000))/(314159/100000) -
  baselineRat ((j-1:ℕ)/256))/j⌋₊
end TwinBrunSieve.Certificate97
