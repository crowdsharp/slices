import Pass88Knot
import Pass88Witness

namespace TwinBrunSieve.Certificate88
open Certificate69 Certificate76
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
private def factors1 : List (List ℕ) := [[]]
private theorem piece1 : blockSum massUnits (1+0) 1 = 10000000000000000 := by
  have ht := weightTally_sound factors1 (1+0) 0 10000000000000000 (by decide) (by decide +kernel)
  simpa only [Nat.zero_add,show factors1.length=1 by decide +kernel] using ht
theorem block0to1 : blockSum massUnits (1+0) 1 = 10000000000000000 :=
  (blockSum_add massUnits (1+0) 0 1).trans (congrArg₂ (·+·) (by rfl : blockSum massUnits (1+0) 0 = 0) piece1)
theorem massAt1 : blockSum massUnits 1 1 = 10000000000000000 :=
  (blockSum_add massUnits 1 0 1).trans (congrArg₂ (·+·) (by rfl : blockSum massUnits 1 0 = 0) block0to1)
private theorem logAt1 : (0/1:ℝ) ≤ Real.log (1:ℝ) ∧ Real.log (1:ℝ) ≤ (0/1:ℝ) := by
  norm_num
theorem polynomialAt1 : (52946869381/100000000000:ℝ) ≤ actualSievePolynomialAt 1 ∧ actualSievePolynomialAt 1 ≤ (26476339219/50000000000:ℝ) := by
  convert polynomial_enclosure (by norm_num : 0 ≤ (0/1:ℝ)) logAt1.1 logAt1.2 using 1 <;> norm_num
end TwinBrunSieve.Certificate88
