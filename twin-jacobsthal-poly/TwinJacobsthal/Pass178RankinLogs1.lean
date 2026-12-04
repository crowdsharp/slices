import TwinJacobsthal.Pass178RankinLogBounds

namespace TwinJacobsthal.Pass178
open Pass170
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private theorem rankinLogsBlock1_0 : RankinRowsChecked checkRankinLogs [rankinBoxes1Block0] :=
  rankin_rows_checked checkRankinLogs rankinBoxes1Block0 (by decide +kernel)

private theorem rankinLogsBlock1_1 : RankinRowsChecked checkRankinLogs [rankinBoxes1Block1] :=
  rankin_rows_checked checkRankinLogs rankinBoxes1Block1 (by decide +kernel)

private theorem rankinLogsBlock1_2 : RankinRowsChecked checkRankinLogs [rankinBoxes1Block2] :=
  rankin_rows_checked checkRankinLogs rankinBoxes1Block2 (by decide +kernel)

private theorem rankinLogsBlock1_3 : RankinRowsChecked checkRankinLogs [rankinBoxes1Block3] :=
  rankin_rows_checked checkRankinLogs rankinBoxes1Block3 (by decide +kernel)

private theorem rankinLogsBlock1_4 : RankinRowsChecked checkRankinLogs [rankinBoxes1Block4] :=
  rankin_rows_checked checkRankinLogs rankinBoxes1Block4 (by decide +kernel)

private theorem rankinLogsBlock1_5 : RankinRowsChecked checkRankinLogs [rankinBoxes1Block5] :=
  rankin_rows_checked checkRankinLogs rankinBoxes1Block5 (by decide +kernel)

private theorem rankinLogsBlock1_6 : RankinRowsChecked checkRankinLogs [rankinBoxes1Block6] :=
  rankin_rows_checked checkRankinLogs rankinBoxes1Block6 (by decide +kernel)

private theorem rankinLogsBlock1_7 : RankinRowsChecked checkRankinLogs [rankinBoxes1Block7] :=
  rankin_rows_checked checkRankinLogs rankinBoxes1Block7 (by decide +kernel)

private theorem rankinLogsBlock1_8 : RankinRowsChecked checkRankinLogs [rankinBoxes1Block8] :=
  rankin_rows_checked checkRankinLogs rankinBoxes1Block8 (by decide +kernel)

private theorem rankinLogsBlock1_9 : RankinRowsChecked checkRankinLogs [rankinBoxes1Block9] :=
  rankin_rows_checked checkRankinLogs rankinBoxes1Block9 (by decide +kernel)

private theorem rankinLogsBlock1_10 : RankinRowsChecked checkRankinLogs [rankinBoxes1Block10] :=
  rankin_rows_checked checkRankinLogs rankinBoxes1Block10 (by decide +kernel)

private theorem rankinLogsBlock1_11 : RankinRowsChecked checkRankinLogs [rankinBoxes1Block11] :=
  rankin_rows_checked checkRankinLogs rankinBoxes1Block11 (by decide +kernel)

private theorem rankinLogsBlock1_12 : RankinRowsChecked checkRankinLogs [rankinBoxes1Block12] :=
  rankin_rows_checked checkRankinLogs rankinBoxes1Block12 (by decide +kernel)

private theorem rankinLogsBlock1_13 : RankinRowsChecked checkRankinLogs [rankinBoxes1Block13] :=
  rankin_rows_checked checkRankinLogs rankinBoxes1Block13 (by decide +kernel)

private theorem rankinLogsBlock1_14 : RankinRowsChecked checkRankinLogs [rankinBoxes1Block14] :=
  rankin_rows_checked checkRankinLogs rankinBoxes1Block14 (by decide +kernel)

private theorem rankinLogsBlock1_15 : RankinRowsChecked checkRankinLogs [rankinBoxes1Block15] :=
  rankin_rows_checked checkRankinLogs rankinBoxes1Block15 (by decide +kernel)

theorem rankinLogsPage1 : RankinRowsChecked checkRankinLogs rankinBlocks1 := by
  have q0 := (rankinLogsBlock1_0.append rankinLogsBlock1_1).append (rankinLogsBlock1_2.append rankinLogsBlock1_3)
  have q1 := (rankinLogsBlock1_4.append rankinLogsBlock1_5).append (rankinLogsBlock1_6.append rankinLogsBlock1_7)
  have q2 := (rankinLogsBlock1_8.append rankinLogsBlock1_9).append (rankinLogsBlock1_10.append rankinLogsBlock1_11)
  have q3 := (rankinLogsBlock1_12.append rankinLogsBlock1_13).append (rankinLogsBlock1_14.append rankinLogsBlock1_15)
  exact (q0.append q1).append (q2.append q3)

end TwinJacobsthal.Pass178
