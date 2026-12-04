import Pass90PeakBins

namespace TwinBrunSieve.Certificate98
open Certificate90Fourier
open scoped BigOperators
def cap98 (j : ℕ) : ℚ := min (23/2) (angularCap j)
def code98 (j : ℕ) : ℕ := ⌊(10^9:ℚ)*max 0 (primitiveRat (cap98 j)/(31416/10000) -
  (min ((cap98 j)^2) (3*cap98 j+1)*(20/10000)+2*cap98 j*(1/10000))/(314159/100000) -
  baselineRat ((j-1:ℕ)/256))/j⌋₊
end TwinBrunSieve.Certificate98
