import BrunTitchmarsh.ModerateWheelBounds
import BrunTitchmarsh.ModerateOriginClosure
import BrunTitchmarsh.SharpGlobalBounds
import BrunTitchmarsh.OriginTransfer

/-! Stronger moderate-length conclusions, with every remaining range restriction explicit. -/
namespace BrunTitchmarsh

theorem primeCounting_24225_to_14000 {x y : ℝ} (hx : 0 ≤ x)
    (hy : 50 < y) (hyu : y ≤ 14000) :
    intervalPrimeCount x y < 2 * y / (Real.log y + 969 / 400) := by
  by_cases h200 : y ≤ 200
  · exact primeCounting_24225_50_200 hx hy h200
  by_cases h1500 : y ≤ 1500
  · exact primeCounting_24225_cell_200_1500 hx (by linarith) h1500
  by_cases h5000 : y ≤ 5000
  · exact primeCounting_24225_cell_1500_5000 hx (by linarith) h5000
  by_cases h10000 : y ≤ 10000
  · exact primeCounting_24225_cell_5000_10000 hx (by linarith) h10000
  exact primeCounting_24225_cell_10000_14000 hx (by linarith) hyu

theorem primeCounting_24225_to_26000 {x y : ℝ} (hx : 0 ≤ x)
    (hy : 50 < y) (hyu : y ≤ 26000) :
    intervalPrimeCount x y < 2 * y / (Real.log y + 969 / 400) := by
  by_cases h14 : y ≤ 14000
  · exact primeCounting_24225_to_14000 hx hy h14
  by_cases h20 : y ≤ 20000
  · exact primeCounting_24225_cell_14000_20000 (by linarith) h20
  exact primeCounting_24225_cell_20000_26000 (by linarith) hyu

end BrunTitchmarsh
