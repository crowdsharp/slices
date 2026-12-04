import Numeric102
import Pass90BinCalibration

namespace TwinBrunSieve.Certificate104
open Certificate90Fourier
open scoped BigOperators
def angularCap (j : ℕ) : ℚ := (min 32000 (16*314159*(1024-j)/(4900*j)):ℕ)/1000
def cap104 (j : ℕ) : ℚ := min 32 (angularCap j)
def code104 (j : ℕ) : ℕ := ⌊(10^9:ℚ)*max 0 (Certificate102.primitiveRat 24 (cap104 j)/(31416/10000) -
 (min ((cap104 j)^2) (3*cap104 j+1)*(24879/1000000000)+2*cap104 j*(1/1000000))/(314159/100000)-baselineRat ((j-1:ℕ)/512))/j⌋₊
end TwinBrunSieve.Certificate104
