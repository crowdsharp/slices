import TwinJacobsthal.Pass178RankinAnalyticBounds
import TwinJacobsthal.Pass178RankinSlices

namespace TwinJacobsthal.Pass178
open Pass170
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private theorem rankinAnalyticBlock2_0 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes2Block0] :=
  rankin_rows_checked_by_slices checkRankinAnalyticNumbers rankinBoxes2Block0 (by decide +kernel) (by
    intro j hj
    interval_cases j <;> decide +kernel)

private theorem rankinAnalyticBlock2_1 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes2Block1] :=
  rankin_rows_checked_by_slices checkRankinAnalyticNumbers rankinBoxes2Block1 (by decide +kernel) (by
    intro j hj
    interval_cases j <;> decide +kernel)

private theorem rankinAnalyticBlock2_2 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes2Block2] :=
  rankin_rows_checked_by_slices checkRankinAnalyticNumbers rankinBoxes2Block2 (by decide +kernel) (by
    intro j hj
    interval_cases j <;> decide +kernel)

private theorem rankinAnalyticBlock2_3 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes2Block3] :=
  rankin_rows_checked_by_slices checkRankinAnalyticNumbers rankinBoxes2Block3 (by decide +kernel) (by
    intro j hj
    interval_cases j <;> decide +kernel)

private theorem rankinAnalyticBlock2_4 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes2Block4] :=
  rankin_rows_checked_by_slices checkRankinAnalyticNumbers rankinBoxes2Block4 (by decide +kernel) (by
    intro j hj
    interval_cases j <;> decide +kernel)

private theorem rankinAnalyticBlock2_5 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes2Block5] :=
  rankin_rows_checked_by_slices checkRankinAnalyticNumbers rankinBoxes2Block5 (by decide +kernel) (by
    intro j hj
    interval_cases j <;> decide +kernel)

private theorem rankinAnalyticBlock2_6 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes2Block6] :=
  rankin_rows_checked_by_slices checkRankinAnalyticNumbers rankinBoxes2Block6 (by decide +kernel) (by
    intro j hj
    interval_cases j <;> decide +kernel)

private theorem rankinAnalyticBlock2_7 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes2Block7] :=
  rankin_rows_checked_by_slices checkRankinAnalyticNumbers rankinBoxes2Block7 (by decide +kernel) (by
    intro j hj
    interval_cases j <;> decide +kernel)

private theorem rankinAnalyticBlock2_8 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes2Block8] :=
  rankin_rows_checked_by_slices checkRankinAnalyticNumbers rankinBoxes2Block8 (by decide +kernel) (by
    intro j hj
    interval_cases j <;> decide +kernel)

private theorem rankinAnalyticBlock2_9 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes2Block9] :=
  rankin_rows_checked_by_slices checkRankinAnalyticNumbers rankinBoxes2Block9 (by decide +kernel) (by
    intro j hj
    interval_cases j <;> decide +kernel)

private theorem rankinAnalyticBlock2_10 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes2Block10] :=
  rankin_rows_checked_by_slices checkRankinAnalyticNumbers rankinBoxes2Block10 (by decide +kernel) (by
    intro j hj
    interval_cases j <;> decide +kernel)

private theorem rankinAnalyticBlock2_11 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes2Block11] :=
  rankin_rows_checked_by_slices checkRankinAnalyticNumbers rankinBoxes2Block11 (by decide +kernel) (by
    intro j hj
    interval_cases j <;> decide +kernel)

private theorem rankinAnalyticBlock2_12 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes2Block12] :=
  rankin_rows_checked_by_slices checkRankinAnalyticNumbers rankinBoxes2Block12 (by decide +kernel) (by
    intro j hj
    interval_cases j <;> decide +kernel)

private theorem rankinAnalyticBlock2_13 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes2Block13] :=
  rankin_rows_checked_by_slices checkRankinAnalyticNumbers rankinBoxes2Block13 (by decide +kernel) (by
    intro j hj
    interval_cases j <;> decide +kernel)

private theorem rankinAnalyticBlock2_14 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes2Block14] :=
  rankin_rows_checked_by_slices checkRankinAnalyticNumbers rankinBoxes2Block14 (by decide +kernel) (by
    intro j hj
    interval_cases j <;> decide +kernel)

private theorem rankinAnalyticBlock2_15 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes2Block15] :=
  rankin_rows_checked_by_slices checkRankinAnalyticNumbers rankinBoxes2Block15 (by decide +kernel) (by
    intro j hj
    interval_cases j <;> decide +kernel)

theorem rankinAnalyticPage2 : RankinRowsChecked checkRankinAnalyticNumbers rankinBlocks2 := by
  have q0 := (rankinAnalyticBlock2_0.append rankinAnalyticBlock2_1).append (rankinAnalyticBlock2_2.append rankinAnalyticBlock2_3)
  have q1 := (rankinAnalyticBlock2_4.append rankinAnalyticBlock2_5).append (rankinAnalyticBlock2_6.append rankinAnalyticBlock2_7)
  have q2 := (rankinAnalyticBlock2_8.append rankinAnalyticBlock2_9).append (rankinAnalyticBlock2_10.append rankinAnalyticBlock2_11)
  have q3 := (rankinAnalyticBlock2_12.append rankinAnalyticBlock2_13).append (rankinAnalyticBlock2_14.append rankinAnalyticBlock2_15)
  exact (q0.append q1).append (q2.append q3)

end TwinJacobsthal.Pass178
