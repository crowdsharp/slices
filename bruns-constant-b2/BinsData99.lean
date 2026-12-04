import Pass90PeakBins

namespace TwinBrunSieve.Certificate99
open Certificate90Fourier
open scoped BigOperators
def angularCap (j : ℕ) : ℚ := (min 12560 (16*314159*(1024-j)/(4900*j)):ℕ)/1000
def cap99 (j : ℕ) : ℚ := min (23/2) (angularCap j)
def code99 (j : ℕ) : ℕ := ⌊(10^9:ℚ)*max 0 (primitiveRat (cap99 j)/(31416/10000) -
 (min ((cap99 j)^2) (3*cap99 j+1)*(104/100000)+2*cap99 j*(1/10000))/(314159/100000)-baselineRat ((j-1:ℕ)/512))/j⌋₊
end TwinBrunSieve.Certificate99
