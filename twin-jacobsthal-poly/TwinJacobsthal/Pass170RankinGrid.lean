import TwinJacobsthal.Pass170RankinBoxes0
import TwinJacobsthal.Pass170RankinBoxes1
import TwinJacobsthal.Pass170RankinBoxes2
import TwinJacobsthal.Pass170RankinBoxes3

namespace TwinJacobsthal.Pass170
set_option maxRecDepth 40000

theorem rankin_page_boundaries :
    (rankinBoxes0Block15[18]?).map RankinBox.lnb1e7 =
      (rankinBoxes1Block0[0]?).map RankinBox.lna1e7 ∧
    (rankinBoxes1Block15[19]?).map RankinBox.lnb1e7 =
      (rankinBoxes2Block0[0]?).map RankinBox.lna1e7 ∧
    (rankinBoxes2Block15[18]?).map RankinBox.lnb1e7 =
      (rankinBoxes3Block0[0]?).map RankinBox.lna1e7 := by decide +kernel

theorem rankin_grid_endpoints :
    (rankinBoxes0Block0[0]?).map RankinBox.lna1e7 = some 575646270 ∧
      (rankinBoxes3Block15[19]?).map RankinBox.lnb1e7 = some 6000000000 := by decide +kernel

end TwinJacobsthal.Pass170
