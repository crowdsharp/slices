import TwinJacobsthal.Pass179RankinFiniteBudget

namespace TwinJacobsthal.Pass179
open Pass170 Pass178
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private theorem rankinBudgetBlock0_0 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes0Block0] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes0Block0 (by decide +kernel)

private theorem rankinBudgetBlock0_1 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes0Block1] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes0Block1 (by decide +kernel)

private theorem rankinBudgetBlock0_2 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes0Block2] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes0Block2 (by decide +kernel)

private theorem rankinBudgetBlock0_3 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes0Block3] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes0Block3 (by decide +kernel)

private theorem rankinBudgetBlock0_4 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes0Block4] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes0Block4 (by decide +kernel)

private theorem rankinBudgetBlock0_5 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes0Block5] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes0Block5 (by decide +kernel)

private theorem rankinBudgetBlock0_6 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes0Block6] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes0Block6 (by decide +kernel)

private theorem rankinBudgetBlock0_7 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes0Block7] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes0Block7 (by decide +kernel)

private theorem rankinBudgetBlock0_8 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes0Block8] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes0Block8 (by decide +kernel)

private theorem rankinBudgetBlock0_9 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes0Block9] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes0Block9 (by decide +kernel)

private theorem rankinBudgetBlock0_10 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes0Block10] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes0Block10 (by decide +kernel)

private theorem rankinBudgetBlock0_11 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes0Block11] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes0Block11 (by decide +kernel)

private theorem rankinBudgetBlock0_12 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes0Block12] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes0Block12 (by decide +kernel)

private theorem rankinBudgetBlock0_13 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes0Block13] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes0Block13 (by decide +kernel)

private theorem rankinBudgetBlock0_14 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes0Block14] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes0Block14 (by decide +kernel)

private theorem rankinBudgetBlock0_15 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes0Block15] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes0Block15 (by decide +kernel)

theorem rankinBudgetPage0 : RankinRowsChecked checkRankinFiniteBudget rankinBlocks0 := by
  have q0 := (rankinBudgetBlock0_0.append rankinBudgetBlock0_1).append (rankinBudgetBlock0_2.append rankinBudgetBlock0_3)
  have q1 := (rankinBudgetBlock0_4.append rankinBudgetBlock0_5).append (rankinBudgetBlock0_6.append rankinBudgetBlock0_7)
  have q2 := (rankinBudgetBlock0_8.append rankinBudgetBlock0_9).append (rankinBudgetBlock0_10.append rankinBudgetBlock0_11)
  have q3 := (rankinBudgetBlock0_12.append rankinBudgetBlock0_13).append (rankinBudgetBlock0_14.append rankinBudgetBlock0_15)
  exact (q0.append q1).append (q2.append q3)

end TwinJacobsthal.Pass179
