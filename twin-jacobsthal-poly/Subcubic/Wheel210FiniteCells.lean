import Subcubic.Wheel210FinitePrefixes

/-! Exact cells covering both remaining real cutoff ranges. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
namespace Subcubic.Wheel210.Finite

theorem cell_01 : WheelLowerCell 100000000 15 17 4 (117/50) := by
  unfold WheelLowerCell
  rw [prefix_15]
  norm_num [dyadicLogUpperN, Finset.sum_range_succ]

theorem cell_02 : WheelLowerCell 100000000 17 22 4 (117/50) := by
  unfold WheelLowerCell
  rw [prefix_17]
  norm_num [dyadicLogUpperN, Finset.sum_range_succ]

theorem cell_03 : WheelLowerCell 100000000 22 28 4 (117/50) := by
  unfold WheelLowerCell
  rw [prefix_22]
  norm_num [dyadicLogUpperN, Finset.sum_range_succ]

theorem cell_04 : WheelLowerCell 100000000 28 34 5 (117/50) := by
  unfold WheelLowerCell
  rw [prefix_28]
  norm_num [dyadicLogUpperN, Finset.sum_range_succ]

theorem cell_05 : WheelLowerCell 100000000 34 47 5 (117/50) := by
  unfold WheelLowerCell
  rw [prefix_34]
  norm_num [dyadicLogUpperN, Finset.sum_range_succ]

theorem cell_06 : WheelLowerCell 100000000 47 72 6 (117/50) := by
  unfold WheelLowerCell
  rw [prefix_47]
  norm_num [dyadicLogUpperN, Finset.sum_range_succ]

theorem cell_07 : WheelLowerCell 100000000 72 103 6 (117/50) := by
  unfold WheelLowerCell
  rw [prefix_72]
  norm_num [dyadicLogUpperN, Finset.sum_range_succ]

theorem cell_08 : WheelLowerCell 100000000 103 121 6 (117/50) := by
  unfold WheelLowerCell
  rw [prefix_103]
  norm_num [dyadicLogUpperN, Finset.sum_range_succ]

theorem cell_09 : WheelLowerCell 100000000 121 143 7 (249/100) := by
  unfold WheelLowerCell
  rw [prefix_121]
  norm_num [dyadicLogUpperN, Finset.sum_range_succ]

theorem cell_10 : WheelLowerCell 100000000 143 170 7 (249/100) := by
  unfold WheelLowerCell
  rw [prefix_143]
  norm_num [dyadicLogUpperN, Finset.sum_range_succ]

theorem cell_11 : WheelLowerCell 100000000 170 194 7 (249/100) := by
  unfold WheelLowerCell
  rw [prefix_170]
  norm_num [dyadicLogUpperN, Finset.sum_range_succ]

theorem cell_12 : WheelLowerCell 100000000 194 222 7 (249/100) := by
  unfold WheelLowerCell
  rw [prefix_194]
  norm_num [dyadicLogUpperN, Finset.sum_range_succ]

theorem cell_13 : WheelLowerCell 100000000 222 244 7 (249/100) := by
  unfold WheelLowerCell
  rw [prefix_222]
  norm_num [dyadicLogUpperN, Finset.sum_range_succ]

theorem cell_14 : WheelLowerCell 100000000 244 284 8 (249/100) := by
  unfold WheelLowerCell
  rw [prefix_244]
  norm_num [dyadicLogUpperN, Finset.sum_range_succ]

theorem cell_15 : WheelLowerCell 100000000 284 337 8 (249/100) := by
  unfold WheelLowerCell
  rw [prefix_284]
  norm_num [dyadicLogUpperN, Finset.sum_range_succ]

theorem cell_16 : WheelLowerCell 100000000 337 388 8 (249/100) := by
  unfold WheelLowerCell
  rw [prefix_337]
  norm_num [dyadicLogUpperN, Finset.sum_range_succ]

theorem cell_17 : WheelLowerCell 100000000 388 434 8 (249/100) := by
  unfold WheelLowerCell
  rw [prefix_388]
  norm_num [dyadicLogUpperN, Finset.sum_range_succ]

theorem cell_18 : WheelLowerCell 100000000 434 482 8 (249/100) := by
  unfold WheelLowerCell
  rw [prefix_434]
  norm_num [dyadicLogUpperN, Finset.sum_range_succ]

theorem cell_19 : WheelLowerCell 100000000 482 562 9 (249/100) := by
  unfold WheelLowerCell
  rw [prefix_482]
  norm_num [dyadicLogUpperN, Finset.sum_range_succ]

theorem cell_20 : WheelLowerCell 100000000 562 646 9 (249/100) := by
  unfold WheelLowerCell
  rw [prefix_562]
  norm_num [dyadicLogUpperN, Finset.sum_range_succ]

theorem cell_21 : WheelLowerCell 100000000 646 742 9 (249/100) := by
  unfold WheelLowerCell
  rw [prefix_646]
  norm_num [dyadicLogUpperN, Finset.sum_range_succ]

theorem cell_22 : WheelLowerCell 100000000 742 854 9 (249/100) := by
  unfold WheelLowerCell
  rw [prefix_742]
  norm_num [dyadicLogUpperN, Finset.sum_range_succ]

theorem cell_23 : WheelLowerCell 100000000 854 959 9 (249/100) := by
  unfold WheelLowerCell
  rw [prefix_854]
  norm_num [dyadicLogUpperN, Finset.sum_range_succ]

theorem cell_24 : WheelLowerCell 100000000 959 1120 10 (249/100) := by
  unfold WheelLowerCell
  rw [prefix_959]
  norm_num [dyadicLogUpperN, Finset.sum_range_succ]

theorem cell_25 : WheelLowerCell 100000000 1120 1308 10 (249/100) := by
  unfold WheelLowerCell
  rw [prefix_1120]
  norm_num [dyadicLogUpperN, Finset.sum_range_succ]

theorem cell_26 : WheelLowerCell 100000000 1308 1534 10 (249/100) := by
  unfold WheelLowerCell
  rw [prefix_1308]
  norm_num [dyadicLogUpperN, Finset.sum_range_succ]

theorem cell_27 : WheelLowerCell 100000000 1534 1768 10 (249/100) := by
  unfold WheelLowerCell
  rw [prefix_1534]
  norm_num [dyadicLogUpperN, Finset.sum_range_succ]

theorem cell_28 : WheelLowerCell 100000000 1768 1984 10 (249/100) := by
  unfold WheelLowerCell
  rw [prefix_1768]
  norm_num [dyadicLogUpperN, Finset.sum_range_succ]

theorem cell_29 : WheelLowerCell 100000000 1984 2319 11 (249/100) := by
  unfold WheelLowerCell
  rw [prefix_1984]
  norm_num [dyadicLogUpperN, Finset.sum_range_succ]

theorem cell_30 : WheelLowerCell 100000000 2319 2694 11 (249/100) := by
  unfold WheelLowerCell
  rw [prefix_2319]
  norm_num [dyadicLogUpperN, Finset.sum_range_succ]

theorem cell_31 : WheelLowerCell 100000000 2694 3137 11 (249/100) := by
  unfold WheelLowerCell
  rw [prefix_2694]
  norm_num [dyadicLogUpperN, Finset.sum_range_succ]

theorem cell_32 : WheelLowerCell 100000000 3137 3601 11 (249/100) := by
  unfold WheelLowerCell
  rw [prefix_3137]
  norm_num [dyadicLogUpperN, Finset.sum_range_succ]

theorem cell_33 : WheelLowerCell 100000000 3601 4026 11 (249/100) := by
  unfold WheelLowerCell
  rw [prefix_3601]
  norm_num [dyadicLogUpperN, Finset.sum_range_succ]

theorem cell_34 : WheelLowerCell 100000000 4026 4200 12 (249/100) := by
  unfold WheelLowerCell
  rw [prefix_4026]
  norm_num [dyadicLogUpperN, Finset.sum_range_succ]

end Subcubic.Wheel210.Finite
