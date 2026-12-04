import Subcubic.SelbergFiniteCertificate
import Subcubic.SelbergPrefixCertificates

/-! Thirty-six exact cells covering the finite branch of Lemma 4.5. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Subcubic.SelbergFinite

theorem cell_1 : SelbergCellCertificate 100000000 9 11 3 (287/100) := by
  unfold SelbergCellCertificate
  rw [prefix_9]
  norm_num [dyadicLogUpper, Finset.sum_range_succ]

theorem cell_2 : SelbergCellCertificate 100000000 11 13 3 (287/100) := by
  unfold SelbergCellCertificate
  rw [prefix_11]
  norm_num [dyadicLogUpper, Finset.sum_range_succ]

theorem cell_3 : SelbergCellCertificate 100000000 13 15 3 (287/100) := by
  unfold SelbergCellCertificate
  rw [prefix_13]
  norm_num [dyadicLogUpper, Finset.sum_range_succ]

theorem cell_4 : SelbergCellCertificate 100000000 15 19 4 (287/100) := by
  unfold SelbergCellCertificate
  rw [prefix_15]
  norm_num [dyadicLogUpper, Finset.sum_range_succ]

theorem cell_5 : SelbergCellCertificate 100000000 19 23 4 (303/100) := by
  unfold SelbergCellCertificate
  rw [prefix_19]
  norm_num [dyadicLogUpper, Finset.sum_range_succ]

theorem cell_6 : SelbergCellCertificate 100000000 23 30 4 (303/100) := by
  unfold SelbergCellCertificate
  rw [prefix_23]
  norm_num [dyadicLogUpper, Finset.sum_range_succ]

theorem cell_7 : SelbergCellCertificate 100000000 30 33 5 (303/100) := by
  unfold SelbergCellCertificate
  rw [prefix_30]
  norm_num [dyadicLogUpper, Finset.sum_range_succ]

theorem cell_8 : SelbergCellCertificate 100000000 33 39 5 (303/100) := by
  unfold SelbergCellCertificate
  rw [prefix_33]
  norm_num [dyadicLogUpper, Finset.sum_range_succ]

theorem cell_9 : SelbergCellCertificate 100000000 39 48 5 (303/100) := by
  unfold SelbergCellCertificate
  rw [prefix_39]
  norm_num [dyadicLogUpper, Finset.sum_range_succ]

theorem cell_10 : SelbergCellCertificate 100000000 48 56 5 (303/100) := by
  unfold SelbergCellCertificate
  rw [prefix_48]
  norm_num [dyadicLogUpper, Finset.sum_range_succ]

theorem cell_11 : SelbergCellCertificate 100000000 56 65 6 (303/100) := by
  unfold SelbergCellCertificate
  rw [prefix_56]
  norm_num [dyadicLogUpper, Finset.sum_range_succ]

theorem cell_12 : SelbergCellCertificate 100000000 65 77 6 (303/100) := by
  unfold SelbergCellCertificate
  rw [prefix_65]
  norm_num [dyadicLogUpper, Finset.sum_range_succ]

theorem cell_13 : SelbergCellCertificate 100000000 77 91 6 (303/100) := by
  unfold SelbergCellCertificate
  rw [prefix_77]
  norm_num [dyadicLogUpper, Finset.sum_range_succ]

theorem cell_14 : SelbergCellCertificate 100000000 91 107 6 (303/100) := by
  unfold SelbergCellCertificate
  rw [prefix_91]
  norm_num [dyadicLogUpper, Finset.sum_range_succ]

theorem cell_15 : SelbergCellCertificate 100000000 107 129 7 (303/100) := by
  unfold SelbergCellCertificate
  rw [prefix_107]
  norm_num [dyadicLogUpper, Finset.sum_range_succ]

theorem cell_16 : SelbergCellCertificate 100000000 129 153 7 (303/100) := by
  unfold SelbergCellCertificate
  rw [prefix_129]
  norm_num [dyadicLogUpper, Finset.sum_range_succ]

theorem cell_17 : SelbergCellCertificate 100000000 153 177 7 (303/100) := by
  unfold SelbergCellCertificate
  rw [prefix_153]
  norm_num [dyadicLogUpper, Finset.sum_range_succ]

theorem cell_18 : SelbergCellCertificate 100000000 177 204 7 (303/100) := by
  unfold SelbergCellCertificate
  rw [prefix_177]
  norm_num [dyadicLogUpper, Finset.sum_range_succ]

theorem cell_19 : SelbergCellCertificate 100000000 204 238 7 (303/100) := by
  unfold SelbergCellCertificate
  rw [prefix_204]
  norm_num [dyadicLogUpper, Finset.sum_range_succ]

theorem cell_20 : SelbergCellCertificate 100000000 238 283 8 (303/100) := by
  unfold SelbergCellCertificate
  rw [prefix_238]
  norm_num [dyadicLogUpper, Finset.sum_range_succ]

theorem cell_21 : SelbergCellCertificate 100000000 283 334 8 (303/100) := by
  unfold SelbergCellCertificate
  rw [prefix_283]
  norm_num [dyadicLogUpper, Finset.sum_range_succ]

theorem cell_22 : SelbergCellCertificate 100000000 334 394 8 (303/100) := by
  unfold SelbergCellCertificate
  rw [prefix_334]
  norm_num [dyadicLogUpper, Finset.sum_range_succ]

theorem cell_23 : SelbergCellCertificate 100000000 394 461 8 (303/100) := by
  unfold SelbergCellCertificate
  rw [prefix_394]
  norm_num [dyadicLogUpper, Finset.sum_range_succ]

theorem cell_24 : SelbergCellCertificate 100000000 461 545 9 (303/100) := by
  unfold SelbergCellCertificate
  rw [prefix_461]
  norm_num [dyadicLogUpper, Finset.sum_range_succ]

theorem cell_25 : SelbergCellCertificate 100000000 545 640 9 (303/100) := by
  unfold SelbergCellCertificate
  rw [prefix_545]
  norm_num [dyadicLogUpper, Finset.sum_range_succ]

theorem cell_26 : SelbergCellCertificate 100000000 640 748 9 (303/100) := by
  unfold SelbergCellCertificate
  rw [prefix_640]
  norm_num [dyadicLogUpper, Finset.sum_range_succ]

theorem cell_27 : SelbergCellCertificate 100000000 748 882 9 (303/100) := by
  unfold SelbergCellCertificate
  rw [prefix_748]
  norm_num [dyadicLogUpper, Finset.sum_range_succ]

theorem cell_28 : SelbergCellCertificate 100000000 882 1031 10 (303/100) := by
  unfold SelbergCellCertificate
  rw [prefix_882]
  norm_num [dyadicLogUpper, Finset.sum_range_succ]

theorem cell_29 : SelbergCellCertificate 100000000 1031 1209 10 (303/100) := by
  unfold SelbergCellCertificate
  rw [prefix_1031]
  norm_num [dyadicLogUpper, Finset.sum_range_succ]

theorem cell_30 : SelbergCellCertificate 100000000 1209 1425 10 (303/100) := by
  unfold SelbergCellCertificate
  rw [prefix_1209]
  norm_num [dyadicLogUpper, Finset.sum_range_succ]

theorem cell_31 : SelbergCellCertificate 100000000 1425 1682 10 (303/100) := by
  unfold SelbergCellCertificate
  rw [prefix_1425]
  norm_num [dyadicLogUpper, Finset.sum_range_succ]

theorem cell_32 : SelbergCellCertificate 100000000 1682 1985 10 (303/100) := by
  unfold SelbergCellCertificate
  rw [prefix_1682]
  norm_num [dyadicLogUpper, Finset.sum_range_succ]

theorem cell_33 : SelbergCellCertificate 100000000 1985 2337 11 (303/100) := by
  unfold SelbergCellCertificate
  rw [prefix_1985]
  norm_num [dyadicLogUpper, Finset.sum_range_succ]

theorem cell_34 : SelbergCellCertificate 100000000 2337 2752 11 (303/100) := by
  unfold SelbergCellCertificate
  rw [prefix_2337]
  norm_num [dyadicLogUpper, Finset.sum_range_succ]

theorem cell_35 : SelbergCellCertificate 100000000 2752 3238 11 (303/100) := by
  unfold SelbergCellCertificate
  rw [prefix_2752]
  norm_num [dyadicLogUpper, Finset.sum_range_succ]

theorem cell_36 : SelbergCellCertificate 100000000 3238 3722 11 (303/100) := by
  unfold SelbergCellCertificate
  rw [prefix_3238]
  norm_num [dyadicLogUpper, Finset.sum_range_succ]

end Subcubic.SelbergFinite
