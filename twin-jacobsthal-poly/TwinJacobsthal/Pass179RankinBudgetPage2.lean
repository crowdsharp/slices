import TwinJacobsthal.Pass179RankinFiniteBudget

namespace TwinJacobsthal.Pass179
open Pass170 Pass178
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private theorem rankinBudgetBlock2_0 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes2Block0] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes2Block0 (by decide +kernel)

private theorem rankinBudgetBlock2_1 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes2Block1] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes2Block1 (by decide +kernel)

private theorem rankinBudgetBlock2_2 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes2Block2] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes2Block2 (by decide +kernel)

private theorem rankinBudgetBlock2_3 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes2Block3] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes2Block3 (by decide +kernel)

private theorem rankinBudgetBlock2_4 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes2Block4] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes2Block4 (by decide +kernel)

private theorem rankinBudgetBlock2_5 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes2Block5] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes2Block5 (by decide +kernel)

private theorem rankinBudgetBlock2_6 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes2Block6] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes2Block6 (by decide +kernel)

private theorem rankinBudgetBlock2_7 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes2Block7] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes2Block7 (by decide +kernel)

private theorem rankinBudgetBlock2_8 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes2Block8] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes2Block8 (by decide +kernel)

private theorem rankinBudgetBlock2_9 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes2Block9] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes2Block9 (by decide +kernel)

private theorem rankinBudgetBlock2_10 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes2Block10] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes2Block10 (by decide +kernel)

private theorem rankinBudgetBlock2_11 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes2Block11] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes2Block11 (by decide +kernel)

private theorem rankinBudgetBlock2_12 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes2Block12] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes2Block12 (by decide +kernel)

private theorem rankinBudgetBlock2_13 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes2Block13] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes2Block13 (by decide +kernel)

private theorem rankinBudgetBlock2_14 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes2Block14] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes2Block14 (by decide +kernel)

private theorem rankinBudgetBlock2_15 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes2Block15] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes2Block15 (by decide +kernel)

theorem rankinBudgetPage2 : RankinRowsChecked checkRankinFiniteBudget rankinBlocks2 := by
  have q0 := (rankinBudgetBlock2_0.append rankinBudgetBlock2_1).append (rankinBudgetBlock2_2.append rankinBudgetBlock2_3)
  have q1 := (rankinBudgetBlock2_4.append rankinBudgetBlock2_5).append (rankinBudgetBlock2_6.append rankinBudgetBlock2_7)
  have q2 := (rankinBudgetBlock2_8.append rankinBudgetBlock2_9).append (rankinBudgetBlock2_10.append rankinBudgetBlock2_11)
  have q3 := (rankinBudgetBlock2_12.append rankinBudgetBlock2_13).append (rankinBudgetBlock2_14.append rankinBudgetBlock2_15)
  exact (q0.append q1).append (q2.append q3)

end TwinJacobsthal.Pass179
