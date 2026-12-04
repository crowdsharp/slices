import TwinJacobsthal.Pass178RankinLogBounds

namespace TwinJacobsthal.Pass178
open Pass170
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private theorem rankinLogsBlock0_0 : RankinRowsChecked checkRankinLogs [rankinBoxes0Block0] :=
  rankin_rows_checked checkRankinLogs rankinBoxes0Block0 (by decide +kernel)

private theorem rankinLogsBlock0_1 : RankinRowsChecked checkRankinLogs [rankinBoxes0Block1] :=
  rankin_rows_checked checkRankinLogs rankinBoxes0Block1 (by decide +kernel)

private theorem rankinLogsBlock0_2 : RankinRowsChecked checkRankinLogs [rankinBoxes0Block2] :=
  rankin_rows_checked checkRankinLogs rankinBoxes0Block2 (by decide +kernel)

private theorem rankinLogsBlock0_3 : RankinRowsChecked checkRankinLogs [rankinBoxes0Block3] :=
  rankin_rows_checked checkRankinLogs rankinBoxes0Block3 (by decide +kernel)

private theorem rankinLogsBlock0_4 : RankinRowsChecked checkRankinLogs [rankinBoxes0Block4] :=
  rankin_rows_checked checkRankinLogs rankinBoxes0Block4 (by decide +kernel)

private theorem rankinLogsBlock0_5 : RankinRowsChecked checkRankinLogs [rankinBoxes0Block5] :=
  rankin_rows_checked checkRankinLogs rankinBoxes0Block5 (by decide +kernel)

private theorem rankinLogsBlock0_6 : RankinRowsChecked checkRankinLogs [rankinBoxes0Block6] :=
  rankin_rows_checked checkRankinLogs rankinBoxes0Block6 (by decide +kernel)

private theorem rankinLogsBlock0_7 : RankinRowsChecked checkRankinLogs [rankinBoxes0Block7] :=
  rankin_rows_checked checkRankinLogs rankinBoxes0Block7 (by decide +kernel)

private theorem rankinLogsBlock0_8 : RankinRowsChecked checkRankinLogs [rankinBoxes0Block8] :=
  rankin_rows_checked checkRankinLogs rankinBoxes0Block8 (by decide +kernel)

private theorem rankinLogsBlock0_9 : RankinRowsChecked checkRankinLogs [rankinBoxes0Block9] :=
  rankin_rows_checked checkRankinLogs rankinBoxes0Block9 (by decide +kernel)

private theorem rankinLogsBlock0_10 : RankinRowsChecked checkRankinLogs [rankinBoxes0Block10] :=
  rankin_rows_checked checkRankinLogs rankinBoxes0Block10 (by decide +kernel)

private theorem rankinLogsBlock0_11 : RankinRowsChecked checkRankinLogs [rankinBoxes0Block11] :=
  rankin_rows_checked checkRankinLogs rankinBoxes0Block11 (by decide +kernel)

private theorem rankinLogsBlock0_12 : RankinRowsChecked checkRankinLogs [rankinBoxes0Block12] :=
  rankin_rows_checked checkRankinLogs rankinBoxes0Block12 (by decide +kernel)

private theorem rankinLogsBlock0_13 : RankinRowsChecked checkRankinLogs [rankinBoxes0Block13] :=
  rankin_rows_checked checkRankinLogs rankinBoxes0Block13 (by decide +kernel)

private theorem rankinLogsBlock0_14 : RankinRowsChecked checkRankinLogs [rankinBoxes0Block14] :=
  rankin_rows_checked checkRankinLogs rankinBoxes0Block14 (by decide +kernel)

private theorem rankinLogsBlock0_15 : RankinRowsChecked checkRankinLogs [rankinBoxes0Block15] :=
  rankin_rows_checked checkRankinLogs rankinBoxes0Block15 (by decide +kernel)

theorem rankinLogsPage0 : RankinRowsChecked checkRankinLogs rankinBlocks0 := by
  have q0 := (rankinLogsBlock0_0.append rankinLogsBlock0_1).append (rankinLogsBlock0_2.append rankinLogsBlock0_3)
  have q1 := (rankinLogsBlock0_4.append rankinLogsBlock0_5).append (rankinLogsBlock0_6.append rankinLogsBlock0_7)
  have q2 := (rankinLogsBlock0_8.append rankinLogsBlock0_9).append (rankinLogsBlock0_10.append rankinLogsBlock0_11)
  have q3 := (rankinLogsBlock0_12.append rankinLogsBlock0_13).append (rankinLogsBlock0_14.append rankinLogsBlock0_15)
  exact (q0.append q1).append (q2.append q3)

end TwinJacobsthal.Pass178
