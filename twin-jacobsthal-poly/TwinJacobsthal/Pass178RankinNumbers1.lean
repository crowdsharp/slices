import TwinJacobsthal.Pass178RankinAnalyticBounds

namespace TwinJacobsthal.Pass178
open Pass170
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private theorem rankinAnalyticBlock1_0 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes1Block0] :=
  rankin_rows_checked checkRankinAnalyticNumbers rankinBoxes1Block0 (by decide +kernel)

private theorem rankinAnalyticBlock1_1 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes1Block1] :=
  rankin_rows_checked checkRankinAnalyticNumbers rankinBoxes1Block1 (by decide +kernel)

private theorem rankinAnalyticBlock1_2 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes1Block2] :=
  rankin_rows_checked checkRankinAnalyticNumbers rankinBoxes1Block2 (by decide +kernel)

private theorem rankinAnalyticBlock1_3 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes1Block3] :=
  rankin_rows_checked checkRankinAnalyticNumbers rankinBoxes1Block3 (by decide +kernel)

private theorem rankinAnalyticBlock1_4 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes1Block4] :=
  rankin_rows_checked checkRankinAnalyticNumbers rankinBoxes1Block4 (by decide +kernel)

private theorem rankinAnalyticBlock1_5 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes1Block5] :=
  rankin_rows_checked checkRankinAnalyticNumbers rankinBoxes1Block5 (by decide +kernel)

private theorem rankinAnalyticBlock1_6 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes1Block6] :=
  rankin_rows_checked checkRankinAnalyticNumbers rankinBoxes1Block6 (by decide +kernel)

private theorem rankinAnalyticBlock1_7 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes1Block7] :=
  rankin_rows_checked checkRankinAnalyticNumbers rankinBoxes1Block7 (by decide +kernel)

private theorem rankinAnalyticBlock1_8 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes1Block8] :=
  rankin_rows_checked checkRankinAnalyticNumbers rankinBoxes1Block8 (by decide +kernel)

private theorem rankinAnalyticBlock1_9 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes1Block9] :=
  rankin_rows_checked checkRankinAnalyticNumbers rankinBoxes1Block9 (by decide +kernel)

private theorem rankinAnalyticBlock1_10 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes1Block10] :=
  rankin_rows_checked checkRankinAnalyticNumbers rankinBoxes1Block10 (by decide +kernel)

private theorem rankinAnalyticBlock1_11 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes1Block11] :=
  rankin_rows_checked checkRankinAnalyticNumbers rankinBoxes1Block11 (by decide +kernel)

private theorem rankinAnalyticBlock1_12 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes1Block12] :=
  rankin_rows_checked checkRankinAnalyticNumbers rankinBoxes1Block12 (by decide +kernel)

private theorem rankinAnalyticBlock1_13 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes1Block13] :=
  rankin_rows_checked checkRankinAnalyticNumbers rankinBoxes1Block13 (by decide +kernel)

private theorem rankinAnalyticBlock1_14 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes1Block14] :=
  rankin_rows_checked checkRankinAnalyticNumbers rankinBoxes1Block14 (by decide +kernel)

private theorem rankinAnalyticBlock1_15 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes1Block15] :=
  rankin_rows_checked checkRankinAnalyticNumbers rankinBoxes1Block15 (by decide +kernel)

theorem rankinAnalyticPage1 : RankinRowsChecked checkRankinAnalyticNumbers rankinBlocks1 := by
  have q0 := (rankinAnalyticBlock1_0.append rankinAnalyticBlock1_1).append (rankinAnalyticBlock1_2.append rankinAnalyticBlock1_3)
  have q1 := (rankinAnalyticBlock1_4.append rankinAnalyticBlock1_5).append (rankinAnalyticBlock1_6.append rankinAnalyticBlock1_7)
  have q2 := (rankinAnalyticBlock1_8.append rankinAnalyticBlock1_9).append (rankinAnalyticBlock1_10.append rankinAnalyticBlock1_11)
  have q3 := (rankinAnalyticBlock1_12.append rankinAnalyticBlock1_13).append (rankinAnalyticBlock1_14.append rankinAnalyticBlock1_15)
  exact (q0.append q1).append (q2.append q3)

end TwinJacobsthal.Pass178
