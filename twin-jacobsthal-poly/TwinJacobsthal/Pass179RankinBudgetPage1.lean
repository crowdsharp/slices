import TwinJacobsthal.Pass179RankinFiniteBudget

namespace TwinJacobsthal.Pass179
open Pass170 Pass178
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private theorem rankinBudgetBlock1_0 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes1Block0] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes1Block0 (by decide +kernel)

private theorem rankinBudgetBlock1_1 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes1Block1] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes1Block1 (by decide +kernel)

private theorem rankinBudgetBlock1_2 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes1Block2] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes1Block2 (by decide +kernel)

private theorem rankinBudgetBlock1_3 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes1Block3] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes1Block3 (by decide +kernel)

private theorem rankinBudgetBlock1_4 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes1Block4] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes1Block4 (by decide +kernel)

private theorem rankinBudgetBlock1_5 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes1Block5] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes1Block5 (by decide +kernel)

private theorem rankinBudgetBlock1_6 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes1Block6] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes1Block6 (by decide +kernel)

private theorem rankinBudgetBlock1_7 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes1Block7] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes1Block7 (by decide +kernel)

private theorem rankinBudgetBlock1_8 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes1Block8] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes1Block8 (by decide +kernel)

private theorem rankinBudgetBlock1_9 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes1Block9] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes1Block9 (by decide +kernel)

private theorem rankinBudgetBlock1_10 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes1Block10] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes1Block10 (by decide +kernel)

private theorem rankinBudgetBlock1_11 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes1Block11] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes1Block11 (by decide +kernel)

private theorem rankinBudgetBlock1_12 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes1Block12] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes1Block12 (by decide +kernel)

private theorem rankinBudgetBlock1_13 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes1Block13] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes1Block13 (by decide +kernel)

private theorem rankinBudgetBlock1_14 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes1Block14] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes1Block14 (by decide +kernel)

private theorem rankinBudgetBlock1_15 : RankinRowsChecked checkRankinFiniteBudget [rankinBoxes1Block15] :=
  rankin_rows_checked checkRankinFiniteBudget rankinBoxes1Block15 (by decide +kernel)

theorem rankinBudgetPage1 : RankinRowsChecked checkRankinFiniteBudget rankinBlocks1 := by
  have q0 := (rankinBudgetBlock1_0.append rankinBudgetBlock1_1).append (rankinBudgetBlock1_2.append rankinBudgetBlock1_3)
  have q1 := (rankinBudgetBlock1_4.append rankinBudgetBlock1_5).append (rankinBudgetBlock1_6.append rankinBudgetBlock1_7)
  have q2 := (rankinBudgetBlock1_8.append rankinBudgetBlock1_9).append (rankinBudgetBlock1_10.append rankinBudgetBlock1_11)
  have q3 := (rankinBudgetBlock1_12.append rankinBudgetBlock1_13).append (rankinBudgetBlock1_14.append rankinBudgetBlock1_15)
  exact (q0.append q1).append (q2.append q3)

end TwinJacobsthal.Pass179
