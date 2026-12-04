import Numeric102
import Sine108
import Pass90BinCalibration

namespace TwinBrunSieve.Certificate110
open Certificate90Fourier
open Certificate108 (lossRat)
open scoped BigOperators
def angularCap (j : ℕ) : ℚ := (min 32000 (16*314159*(1024-j)/(4900*j)):ℕ)/1000
def cap110 (j : ℕ) : ℚ := min 30 (angularCap j)
def code110 (j : ℕ) : ℕ := ⌊(10^9:ℚ)*max 0 (Certificate102.primitiveRat 24 (cap110 j)/(31416/10000) -
 (lossRat (cap110 j)*(157897/1000000000)+2*cap110 j*(1/1000000))/(314159/100000)-baselineRat ((j-1:ℕ)/512))/j⌋₊
end TwinBrunSieve.Certificate110
