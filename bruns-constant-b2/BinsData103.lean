import Numeric102
import Pass90BinCalibration

namespace TwinBrunSieve.Certificate103
open Certificate90Fourier
open scoped BigOperators
def angularCap (j : ℕ) : ℚ := (min 32000 (16*314159*(1024-j)/(4900*j)):ℕ)/1000
def cap103 (j : ℕ) : ℚ := min 24 (angularCap j)
def code103 (j : ℕ) : ℕ := ⌊(10^9:ℚ)*max 0 (Certificate102.primitiveRat 24 (cap103 j)/(31416/10000) -
 (min ((cap103 j)^2) (3*cap103 j+1)*(369/500000)+2*cap103 j*(1/1000000))/(314159/100000)-baselineRat ((j-1:ℕ)/512))/j⌋₊
end TwinBrunSieve.Certificate103
