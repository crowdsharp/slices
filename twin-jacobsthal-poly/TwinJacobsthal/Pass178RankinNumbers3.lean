import TwinJacobsthal.Pass178RankinAnalyticBounds
import TwinJacobsthal.Pass178RankinSlices

namespace TwinJacobsthal.Pass178
open Pass170
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private theorem rankinAnalyticBlock3_0 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes3Block0] :=
  rankin_rows_checked_by_slices checkRankinAnalyticNumbers rankinBoxes3Block0 (by decide +kernel) (by
    intro j hj
    interval_cases j <;> decide +kernel)

private theorem rankinAnalyticBlock3_1 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes3Block1] :=
  rankin_rows_checked_by_slices checkRankinAnalyticNumbers rankinBoxes3Block1 (by decide +kernel) (by
    intro j hj
    interval_cases j <;> decide +kernel)

private theorem rankinAnalyticBlock3_2 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes3Block2] :=
  rankin_rows_checked_by_slices checkRankinAnalyticNumbers rankinBoxes3Block2 (by decide +kernel) (by
    intro j hj
    interval_cases j <;> decide +kernel)

private theorem rankinAnalyticBlock3_3 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes3Block3] :=
  rankin_rows_checked_by_slices checkRankinAnalyticNumbers rankinBoxes3Block3 (by decide +kernel) (by
    intro j hj
    interval_cases j <;> decide +kernel)

private theorem rankinAnalyticBlock3_4 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes3Block4] :=
  rankin_rows_checked_by_slices checkRankinAnalyticNumbers rankinBoxes3Block4 (by decide +kernel) (by
    intro j hj
    interval_cases j <;> decide +kernel)

private theorem rankinAnalyticBlock3_5 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes3Block5] :=
  rankin_rows_checked_by_slices checkRankinAnalyticNumbers rankinBoxes3Block5 (by decide +kernel) (by
    intro j hj
    interval_cases j <;> decide +kernel)

private theorem rankinAnalyticBlock3_6 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes3Block6] :=
  rankin_rows_checked_by_slices checkRankinAnalyticNumbers rankinBoxes3Block6 (by decide +kernel) (by
    intro j hj
    interval_cases j <;> decide +kernel)

private theorem rankinAnalyticBlock3_7 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes3Block7] :=
  rankin_rows_checked_by_slices checkRankinAnalyticNumbers rankinBoxes3Block7 (by decide +kernel) (by
    intro j hj
    interval_cases j <;> decide +kernel)

private theorem rankinAnalyticBlock3_8 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes3Block8] :=
  rankin_rows_checked_by_slices checkRankinAnalyticNumbers rankinBoxes3Block8 (by decide +kernel) (by
    intro j hj
    interval_cases j <;> decide +kernel)

private theorem rankinAnalyticBlock3_9 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes3Block9] :=
  rankin_rows_checked_by_slices checkRankinAnalyticNumbers rankinBoxes3Block9 (by decide +kernel) (by
    intro j hj
    interval_cases j <;> decide +kernel)

private theorem rankinAnalyticBlock3_10 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes3Block10] :=
  rankin_rows_checked_by_slices checkRankinAnalyticNumbers rankinBoxes3Block10 (by decide +kernel) (by
    intro j hj
    interval_cases j <;> decide +kernel)

private theorem rankinAnalyticBlock3_11 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes3Block11] :=
  rankin_rows_checked_by_slices checkRankinAnalyticNumbers rankinBoxes3Block11 (by decide +kernel) (by
    intro j hj
    interval_cases j <;> decide +kernel)

private theorem rankinAnalyticBlock3_12 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes3Block12] :=
  rankin_rows_checked_by_slices checkRankinAnalyticNumbers rankinBoxes3Block12 (by decide +kernel) (by
    intro j hj
    interval_cases j <;> decide +kernel)

private theorem rankinAnalyticBlock3_13 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes3Block13] :=
  rankin_rows_checked_by_slices checkRankinAnalyticNumbers rankinBoxes3Block13 (by decide +kernel) (by
    intro j hj
    interval_cases j <;> decide +kernel)

private theorem rankinAnalyticBlock3_14 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes3Block14] :=
  rankin_rows_checked_by_slices checkRankinAnalyticNumbers rankinBoxes3Block14 (by decide +kernel) (by
    intro j hj
    interval_cases j <;> decide +kernel)

private theorem rankinAnalyticBlock3_15 : RankinRowsChecked checkRankinAnalyticNumbers [rankinBoxes3Block15] :=
  rankin_rows_checked_by_slices checkRankinAnalyticNumbers rankinBoxes3Block15 (by decide +kernel) (by
    intro j hj
    interval_cases j <;> decide +kernel)

theorem rankinAnalyticPage3 : RankinRowsChecked checkRankinAnalyticNumbers rankinBlocks3 := by
  have q0 := (rankinAnalyticBlock3_0.append rankinAnalyticBlock3_1).append (rankinAnalyticBlock3_2.append rankinAnalyticBlock3_3)
  have q1 := (rankinAnalyticBlock3_4.append rankinAnalyticBlock3_5).append (rankinAnalyticBlock3_6.append rankinAnalyticBlock3_7)
  have q2 := (rankinAnalyticBlock3_8.append rankinAnalyticBlock3_9).append (rankinAnalyticBlock3_10.append rankinAnalyticBlock3_11)
  have q3 := (rankinAnalyticBlock3_12.append rankinAnalyticBlock3_13).append (rankinAnalyticBlock3_14.append rankinAnalyticBlock3_15)
  exact (q0.append q1).append (q2.append q3)

end TwinJacobsthal.Pass178
