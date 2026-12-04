import TwinJacobsthal.Pass178RankinLogBounds

namespace TwinJacobsthal.Pass178
open Pass170
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private theorem rankinLogsBlock3_0 : RankinRowsChecked checkRankinLogs [rankinBoxes3Block0] :=
  rankin_rows_checked checkRankinLogs rankinBoxes3Block0 (by decide +kernel)

private theorem rankinLogsBlock3_1 : RankinRowsChecked checkRankinLogs [rankinBoxes3Block1] :=
  rankin_rows_checked checkRankinLogs rankinBoxes3Block1 (by decide +kernel)

private theorem rankinLogsBlock3_2 : RankinRowsChecked checkRankinLogs [rankinBoxes3Block2] :=
  rankin_rows_checked checkRankinLogs rankinBoxes3Block2 (by decide +kernel)

private theorem rankinLogsBlock3_3 : RankinRowsChecked checkRankinLogs [rankinBoxes3Block3] :=
  rankin_rows_checked checkRankinLogs rankinBoxes3Block3 (by decide +kernel)

private theorem rankinLogsBlock3_4 : RankinRowsChecked checkRankinLogs [rankinBoxes3Block4] :=
  rankin_rows_checked checkRankinLogs rankinBoxes3Block4 (by decide +kernel)

private theorem rankinLogsBlock3_5 : RankinRowsChecked checkRankinLogs [rankinBoxes3Block5] :=
  rankin_rows_checked checkRankinLogs rankinBoxes3Block5 (by decide +kernel)

private theorem rankinLogsBlock3_6 : RankinRowsChecked checkRankinLogs [rankinBoxes3Block6] :=
  rankin_rows_checked checkRankinLogs rankinBoxes3Block6 (by decide +kernel)

private theorem rankinLogsBlock3_7 : RankinRowsChecked checkRankinLogs [rankinBoxes3Block7] :=
  rankin_rows_checked checkRankinLogs rankinBoxes3Block7 (by decide +kernel)

private theorem rankinLogsBlock3_8 : RankinRowsChecked checkRankinLogs [rankinBoxes3Block8] :=
  rankin_rows_checked checkRankinLogs rankinBoxes3Block8 (by decide +kernel)

private theorem rankinLogsBlock3_9 : RankinRowsChecked checkRankinLogs [rankinBoxes3Block9] :=
  rankin_rows_checked checkRankinLogs rankinBoxes3Block9 (by decide +kernel)

private theorem rankinLogsBlock3_10 : RankinRowsChecked checkRankinLogs [rankinBoxes3Block10] :=
  rankin_rows_checked checkRankinLogs rankinBoxes3Block10 (by decide +kernel)

private theorem rankinLogsBlock3_11 : RankinRowsChecked checkRankinLogs [rankinBoxes3Block11] :=
  rankin_rows_checked checkRankinLogs rankinBoxes3Block11 (by decide +kernel)

private theorem rankinLogsBlock3_12 : RankinRowsChecked checkRankinLogs [rankinBoxes3Block12] :=
  rankin_rows_checked checkRankinLogs rankinBoxes3Block12 (by decide +kernel)

private theorem rankinLogsBlock3_13 : RankinRowsChecked checkRankinLogs [rankinBoxes3Block13] :=
  rankin_rows_checked checkRankinLogs rankinBoxes3Block13 (by decide +kernel)

private theorem rankinLogsBlock3_14 : RankinRowsChecked checkRankinLogs [rankinBoxes3Block14] :=
  rankin_rows_checked checkRankinLogs rankinBoxes3Block14 (by decide +kernel)

private theorem rankinLogsBlock3_15 : RankinRowsChecked checkRankinLogs [rankinBoxes3Block15] :=
  rankin_rows_checked checkRankinLogs rankinBoxes3Block15 (by decide +kernel)

theorem rankinLogsPage3 : RankinRowsChecked checkRankinLogs rankinBlocks3 := by
  have q0 := (rankinLogsBlock3_0.append rankinLogsBlock3_1).append (rankinLogsBlock3_2.append rankinLogsBlock3_3)
  have q1 := (rankinLogsBlock3_4.append rankinLogsBlock3_5).append (rankinLogsBlock3_6.append rankinLogsBlock3_7)
  have q2 := (rankinLogsBlock3_8.append rankinLogsBlock3_9).append (rankinLogsBlock3_10.append rankinLogsBlock3_11)
  have q3 := (rankinLogsBlock3_12.append rankinLogsBlock3_13).append (rankinLogsBlock3_14.append rankinLogsBlock3_15)
  exact (q0.append q1).append (q2.append q3)

end TwinJacobsthal.Pass178
