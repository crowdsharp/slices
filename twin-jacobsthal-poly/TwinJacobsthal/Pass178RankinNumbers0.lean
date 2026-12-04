import TwinJacobsthal.Pass178RankinAnalyticBounds

namespace TwinJacobsthal.Pass178
open Pass170
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private theorem rankinAnalyticBlock0_0 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes0Block0] :=
  rankin_rows_checked checkRankinAnalyticNumbers rankinBoxes0Block0 (by decide +kernel)

private theorem rankinAnalyticBlock0_1 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes0Block1] :=
  rankin_rows_checked checkRankinAnalyticNumbers rankinBoxes0Block1 (by decide +kernel)

private theorem rankinAnalyticBlock0_2 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes0Block2] :=
  rankin_rows_checked checkRankinAnalyticNumbers rankinBoxes0Block2 (by decide +kernel)

private theorem rankinAnalyticBlock0_3 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes0Block3] :=
  rankin_rows_checked checkRankinAnalyticNumbers rankinBoxes0Block3 (by decide +kernel)

private theorem rankinAnalyticBlock0_4 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes0Block4] :=
  rankin_rows_checked checkRankinAnalyticNumbers rankinBoxes0Block4 (by decide +kernel)

private theorem rankinAnalyticBlock0_5 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes0Block5] :=
  rankin_rows_checked checkRankinAnalyticNumbers rankinBoxes0Block5 (by decide +kernel)

private theorem rankinAnalyticBlock0_6 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes0Block6] :=
  rankin_rows_checked checkRankinAnalyticNumbers rankinBoxes0Block6 (by decide +kernel)

private theorem rankinAnalyticBlock0_7 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes0Block7] :=
  rankin_rows_checked checkRankinAnalyticNumbers rankinBoxes0Block7 (by decide +kernel)

private theorem rankinAnalyticBlock0_8 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes0Block8] :=
  rankin_rows_checked checkRankinAnalyticNumbers rankinBoxes0Block8 (by decide +kernel)

private theorem rankinAnalyticBlock0_9 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes0Block9] :=
  rankin_rows_checked checkRankinAnalyticNumbers rankinBoxes0Block9 (by decide +kernel)

private theorem rankinAnalyticBlock0_10 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes0Block10] :=
  rankin_rows_checked checkRankinAnalyticNumbers rankinBoxes0Block10 (by decide +kernel)

private theorem rankinAnalyticBlock0_11 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes0Block11] :=
  rankin_rows_checked checkRankinAnalyticNumbers rankinBoxes0Block11 (by decide +kernel)

private theorem rankinAnalyticBlock0_12 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes0Block12] :=
  rankin_rows_checked checkRankinAnalyticNumbers rankinBoxes0Block12 (by decide +kernel)

private theorem rankinAnalyticBlock0_13 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes0Block13] :=
  rankin_rows_checked checkRankinAnalyticNumbers rankinBoxes0Block13 (by decide +kernel)

private theorem rankinAnalyticBlock0_14 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes0Block14] :=
  rankin_rows_checked checkRankinAnalyticNumbers rankinBoxes0Block14 (by decide +kernel)

private theorem rankinAnalyticBlock0_15 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes0Block15] :=
  rankin_rows_checked checkRankinAnalyticNumbers rankinBoxes0Block15 (by decide +kernel)

theorem rankinAnalyticPage0 : RankinRowsChecked checkRankinAnalyticNumbers rankinBlocks0 := by
  have q0 := (rankinAnalyticBlock0_0.append rankinAnalyticBlock0_1).append (rankinAnalyticBlock0_2.append rankinAnalyticBlock0_3)
  have q1 := (rankinAnalyticBlock0_4.append rankinAnalyticBlock0_5).append (rankinAnalyticBlock0_6.append rankinAnalyticBlock0_7)
  have q2 := (rankinAnalyticBlock0_8.append rankinAnalyticBlock0_9).append (rankinAnalyticBlock0_10.append rankinAnalyticBlock0_11)
  have q3 := (rankinAnalyticBlock0_12.append rankinAnalyticBlock0_13).append (rankinAnalyticBlock0_14.append rankinAnalyticBlock0_15)
  exact (q0.append q1).append (q2.append q3)

end TwinJacobsthal.Pass178
