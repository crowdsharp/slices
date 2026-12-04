import Numeric102
import Pass90BinCalibration

namespace TwinBrunSieve.Certificate107
open Certificate90Fourier
open scoped BigOperators
def angularCap (j : ℕ) : ℚ := (min 32000 (16*314159*(1024-j)/(4900*j)):ℕ)/1000
def cap107 (j : ℕ) : ℚ := min 30 (angularCap j)
def code107 (j : ℕ) : ℕ := ⌊(10^9:ℚ)*max 0 (Certificate102.primitiveRat 24 (cap107 j)/(31416/10000) -
 (min ((cap107 j)^2) ((8/3)*cap107 j+5/3)*(744132/1000000000)+2*cap107 j*(1/1000000))/(314159/100000)-baselineRat ((j-1:ℕ)/512))/j⌋₊
end TwinBrunSieve.Certificate107
