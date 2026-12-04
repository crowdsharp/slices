import TwinJacobsthal.Pass179RankinFiniteBudget

namespace TwinJacobsthal.Pass179
open Pass170 Pass178
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private theorem rankinBudgetBlock3_0 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes3Block0] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes3Block0 (by decide +kernel)

private theorem rankinBudgetBlock3_1 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes3Block1] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes3Block1 (by decide +kernel)

private theorem rankinBudgetBlock3_2 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes3Block2] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes3Block2 (by decide +kernel)

private theorem rankinBudgetBlock3_3 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes3Block3] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes3Block3 (by decide +kernel)

private theorem rankinBudgetBlock3_4 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes3Block4] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes3Block4 (by decide +kernel)

private theorem rankinBudgetBlock3_5 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes3Block5] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes3Block5 (by decide +kernel)

private theorem rankinBudgetBlock3_6 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes3Block6] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes3Block6 (by decide +kernel)

private theorem rankinBudgetBlock3_7 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes3Block7] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes3Block7 (by decide +kernel)

private theorem rankinBudgetBlock3_8 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes3Block8] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes3Block8 (by decide +kernel)

private theorem rankinBudgetBlock3_9 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes3Block9] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes3Block9 (by decide +kernel)

private theorem rankinBudgetBlock3_10 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes3Block10] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes3Block10 (by decide +kernel)

private theorem rankinBudgetBlock3_11 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes3Block11] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes3Block11 (by decide +kernel)

private theorem rankinBudgetBlock3_12 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes3Block12] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes3Block12 (by decide +kernel)

private theorem rankinBudgetBlock3_13 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes3Block13] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes3Block13 (by decide +kernel)

private theorem rankinBudgetBlock3_14 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes3Block14] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes3Block14 (by decide +kernel)

private theorem rankinBudgetBlock3_15 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes3Block15] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes3Block15 (by decide +kernel)

theorem rankinBudgetPage3 : RankinRowsChecked checkRankinFiniteBudget rankinBlocks3 := by
  have q0 := (rankinBudgetBlock3_0.append rankinBudgetBlock3_1).append (rankinBudgetBlock3_2.append rankinBudgetBlock3_3)
  have q1 := (rankinBudgetBlock3_4.append rankinBudgetBlock3_5).append (rankinBudgetBlock3_6.append rankinBudgetBlock3_7)
  have q2 := (rankinBudgetBlock3_8.append rankinBudgetBlock3_9).append (rankinBudgetBlock3_10.append rankinBudgetBlock3_11)
  have q3 := (rankinBudgetBlock3_12.append rankinBudgetBlock3_13).append (rankinBudgetBlock3_14.append rankinBudgetBlock3_15)
  exact (q0.append q1).append (q2.append q3)

end TwinJacobsthal.Pass179
