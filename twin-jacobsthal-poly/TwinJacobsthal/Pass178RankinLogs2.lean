import TwinJacobsthal.Pass178RankinLogBounds

namespace TwinJacobsthal.Pass178
open Pass170
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private theorem rankinLogsBlock2_0 : RankinRowsChecked checkRankinLogs [rankinBoxes2Block0] :=
  rankin_rows_checked checkRankinLogs rankinBoxes2Block0 (by decide +kernel)

private theorem rankinLogsBlock2_1 : RankinRowsChecked checkRankinLogs [rankinBoxes2Block1] :=
  rankin_rows_checked checkRankinLogs rankinBoxes2Block1 (by decide +kernel)

private theorem rankinLogsBlock2_2 : RankinRowsChecked checkRankinLogs [rankinBoxes2Block2] :=
  rankin_rows_checked checkRankinLogs rankinBoxes2Block2 (by decide +kernel)

private theorem rankinLogsBlock2_3 : RankinRowsChecked checkRankinLogs [rankinBoxes2Block3] :=
  rankin_rows_checked checkRankinLogs rankinBoxes2Block3 (by decide +kernel)

private theorem rankinLogsBlock2_4 : RankinRowsChecked checkRankinLogs [rankinBoxes2Block4] :=
  rankin_rows_checked checkRankinLogs rankinBoxes2Block4 (by decide +kernel)

private theorem rankinLogsBlock2_5 : RankinRowsChecked checkRankinLogs [rankinBoxes2Block5] :=
  rankin_rows_checked checkRankinLogs rankinBoxes2Block5 (by decide +kernel)

private theorem rankinLogsBlock2_6 : RankinRowsChecked checkRankinLogs [rankinBoxes2Block6] :=
  rankin_rows_checked checkRankinLogs rankinBoxes2Block6 (by decide +kernel)

private theorem rankinLogsBlock2_7 : RankinRowsChecked checkRankinLogs [rankinBoxes2Block7] :=
  rankin_rows_checked checkRankinLogs rankinBoxes2Block7 (by decide +kernel)

private theorem rankinLogsBlock2_8 : RankinRowsChecked checkRankinLogs [rankinBoxes2Block8] :=
  rankin_rows_checked checkRankinLogs rankinBoxes2Block8 (by decide +kernel)

private theorem rankinLogsBlock2_9 : RankinRowsChecked checkRankinLogs [rankinBoxes2Block9] :=
  rankin_rows_checked checkRankinLogs rankinBoxes2Block9 (by decide +kernel)

private theorem rankinLogsBlock2_10 : RankinRowsChecked checkRankinLogs [rankinBoxes2Block10] :=
  rankin_rows_checked checkRankinLogs rankinBoxes2Block10 (by decide +kernel)

private theorem rankinLogsBlock2_11 : RankinRowsChecked checkRankinLogs [rankinBoxes2Block11] :=
  rankin_rows_checked checkRankinLogs rankinBoxes2Block11 (by decide +kernel)

private theorem rankinLogsBlock2_12 : RankinRowsChecked checkRankinLogs [rankinBoxes2Block12] :=
  rankin_rows_checked checkRankinLogs rankinBoxes2Block12 (by decide +kernel)

private theorem rankinLogsBlock2_13 : RankinRowsChecked checkRankinLogs [rankinBoxes2Block13] :=
  rankin_rows_checked checkRankinLogs rankinBoxes2Block13 (by decide +kernel)

private theorem rankinLogsBlock2_14 : RankinRowsChecked checkRankinLogs [rankinBoxes2Block14] :=
  rankin_rows_checked checkRankinLogs rankinBoxes2Block14 (by decide +kernel)

private theorem rankinLogsBlock2_15 : RankinRowsChecked checkRankinLogs [rankinBoxes2Block15] :=
  rankin_rows_checked checkRankinLogs rankinBoxes2Block15 (by decide +kernel)

theorem rankinLogsPage2 : RankinRowsChecked checkRankinLogs rankinBlocks2 := by
  have q0 := (rankinLogsBlock2_0.append rankinLogsBlock2_1).append (rankinLogsBlock2_2.append rankinLogsBlock2_3)
  have q1 := (rankinLogsBlock2_4.append rankinLogsBlock2_5).append (rankinLogsBlock2_6.append rankinLogsBlock2_7)
  have q2 := (rankinLogsBlock2_8.append rankinLogsBlock2_9).append (rankinLogsBlock2_10.append rankinLogsBlock2_11)
  have q3 := (rankinLogsBlock2_12.append rankinLogsBlock2_13).append (rankinLogsBlock2_14.append rankinLogsBlock2_15)
  exact (q0.append q1).append (q2.append q3)

end TwinJacobsthal.Pass178
