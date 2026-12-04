import H434.Sieve19


namespace JacobsthalH434
open JacobsthalFormal

theorem upper_26_115 : Upper (oddPrimorial 26) 115 51 :=
  upper_step 25 101 115 51 0
    (by decide) prime_25 upper_25_115 lower_25_1

theorem upper_27_115 : Upper (oddPrimorial 27) 115 51 :=
  upper_step 26 103 115 51 0
    (by decide) prime_26 upper_26_115 lower_26_1

theorem upper_28_115 : Upper (oddPrimorial 28) 115 51 :=
  upper_step 27 107 115 51 0
    (by decide) prime_27 upper_27_115 lower_27_1

theorem upper_29_115 : Upper (oddPrimorial 29) 115 51 :=
  upper_step 28 109 115 51 0
    (by decide) prime_28 upper_28_115 lower_28_1

theorem upper_30_115 : Upper (oddPrimorial 30) 115 51 :=
  upper_step 29 113 115 51 0
    (by decide) prime_29 upper_29_115 lower_29_1

theorem upper_133_115 : Upper (oddPrimorial 133) 115 51 :=
  upper_divisor_mono (oddPrimorial_dvd (show 30 ≤ 133 by decide)) upper_30_115

theorem lower_134_86553 : Lower (oddPrimorial 134) 86553 7530 :=
  lower_step 133 757 86553 7581 51
    (by decide) prime_133 lower_133_86553 upper_133_115

theorem upper_6_114 : Upper (oddPrimorial 6) 114 51 :=
  upper_base 114 51 wheel_upper_114

theorem upper_7_114 : Upper (oddPrimorial 7) 114 51 :=
  upper_step 6 17 114 51 0
    (by decide) prime_6 upper_6_114 lower_6_6

theorem upper_8_114 : Upper (oddPrimorial 8) 114 51 :=
  upper_step 7 19 114 51 0
    (by decide) prime_7 upper_7_114 lower_7_6

theorem lower_8_4 : Lower (oddPrimorial 8) 4 0 :=
  lower_trivial _ _

theorem upper_9_114 : Upper (oddPrimorial 9) 114 51 :=
  upper_step 8 23 114 51 0
    (by decide) prime_8 upper_8_114 lower_8_4

theorem upper_10_114 : Upper (oddPrimorial 10) 114 51 :=
  upper_step 9 29 114 51 0
    (by decide) prime_9 upper_9_114 lower_9_3

theorem upper_11_114 : Upper (oddPrimorial 11) 114 51 :=
  upper_step 10 31 114 51 0
    (by decide) prime_10 upper_10_114 lower_10_3

theorem upper_12_114 : Upper (oddPrimorial 12) 114 51 :=
  upper_step 11 37 114 51 0
    (by decide) prime_11 upper_11_114 lower_11_3

theorem upper_13_114 : Upper (oddPrimorial 13) 114 51 :=
  upper_step 12 41 114 51 0
    (by decide) prime_12 upper_12_114 lower_12_2

theorem upper_14_114 : Upper (oddPrimorial 14) 114 51 :=
  upper_step 13 43 114 51 0
    (by decide) prime_13 upper_13_114 lower_13_2

theorem upper_15_114 : Upper (oddPrimorial 15) 114 51 :=
  upper_step 14 47 114 51 0
    (by decide) prime_14 upper_14_114 lower_14_2

theorem upper_16_114 : Upper (oddPrimorial 16) 114 51 :=
  upper_step 15 53 114 51 0
    (by decide) prime_15 upper_15_114 lower_15_2

theorem upper_17_114 : Upper (oddPrimorial 17) 114 51 :=
  upper_step 16 59 114 51 0
    (by decide) prime_16 upper_16_114 lower_16_1

theorem upper_18_114 : Upper (oddPrimorial 18) 114 51 :=
  upper_step 17 61 114 51 0
    (by decide) prime_17 upper_17_114 lower_17_1

theorem upper_19_114 : Upper (oddPrimorial 19) 114 51 :=
  upper_step 18 67 114 51 0
    (by decide) prime_18 upper_18_114 lower_18_1

theorem upper_20_114 : Upper (oddPrimorial 20) 114 51 :=
  upper_step 19 71 114 51 0
    (by decide) prime_19 upper_19_114 lower_19_1

theorem upper_21_114 : Upper (oddPrimorial 21) 114 51 :=
  upper_step 20 73 114 51 0
    (by decide) prime_20 upper_20_114 lower_20_1

theorem upper_22_114 : Upper (oddPrimorial 22) 114 51 :=
  upper_step 21 79 114 51 0
    (by decide) prime_21 upper_21_114 lower_21_1

theorem upper_23_114 : Upper (oddPrimorial 23) 114 51 :=
  upper_step 22 83 114 51 0
    (by decide) prime_22 upper_22_114 lower_22_1

theorem upper_24_114 : Upper (oddPrimorial 24) 114 51 :=
  upper_step 23 89 114 51 0
    (by decide) prime_23 upper_23_114 lower_23_1

theorem upper_25_114 : Upper (oddPrimorial 25) 114 51 :=
  upper_step 24 97 114 51 0
    (by decide) prime_24 upper_24_114 lower_24_1

theorem upper_26_114 : Upper (oddPrimorial 26) 114 51 :=
  upper_step 25 101 114 51 0
    (by decide) prime_25 upper_25_114 lower_25_1

theorem upper_27_114 : Upper (oddPrimorial 27) 114 51 :=
  upper_step 26 103 114 51 0
    (by decide) prime_26 upper_26_114 lower_26_1

theorem upper_28_114 : Upper (oddPrimorial 28) 114 51 :=
  upper_step 27 107 114 51 0
    (by decide) prime_27 upper_27_114 lower_27_1

theorem upper_29_114 : Upper (oddPrimorial 29) 114 51 :=
  upper_step 28 109 114 51 0
    (by decide) prime_28 upper_28_114 lower_28_1

theorem upper_30_114 : Upper (oddPrimorial 30) 114 51 :=
  upper_step 29 113 114 51 0
    (by decide) prime_29 upper_29_114 lower_29_1

theorem upper_134_114 : Upper (oddPrimorial 134) 114 51 :=
  upper_divisor_mono (oddPrimorial_dvd (show 30 ≤ 134 by decide)) upper_30_114

theorem lower_135_86553 : Lower (oddPrimorial 135) 86553 7479 :=
  lower_step 134 761 86553 7530 51
    (by decide) prime_134 lower_134_86553 upper_134_114

theorem upper_6_113 : Upper (oddPrimorial 6) 113 50 :=
  upper_base 113 50 wheel_upper_113

theorem upper_7_113 : Upper (oddPrimorial 7) 113 50 :=
  upper_step 6 17 113 50 0
    (by decide) prime_6 upper_6_113 lower_6_6

theorem lower_7_5 : Lower (oddPrimorial 7) 5 0 :=
  lower_trivial _ _

theorem upper_8_113 : Upper (oddPrimorial 8) 113 50 :=
  upper_step 7 19 113 50 0
    (by decide) prime_7 upper_7_113 lower_7_5

theorem upper_9_113 : Upper (oddPrimorial 9) 113 50 :=
  upper_step 8 23 113 50 0
    (by decide) prime_8 upper_8_113 lower_8_4

theorem upper_10_113 : Upper (oddPrimorial 10) 113 50 :=
  upper_step 9 29 113 50 0
    (by decide) prime_9 upper_9_113 lower_9_3

theorem upper_11_113 : Upper (oddPrimorial 11) 113 50 :=
  upper_step 10 31 113 50 0
    (by decide) prime_10 upper_10_113 lower_10_3

theorem upper_12_113 : Upper (oddPrimorial 12) 113 50 :=
  upper_step 11 37 113 50 0
    (by decide) prime_11 upper_11_113 lower_11_3

theorem upper_13_113 : Upper (oddPrimorial 13) 113 50 :=
  upper_step 12 41 113 50 0
    (by decide) prime_12 upper_12_113 lower_12_2

theorem upper_14_113 : Upper (oddPrimorial 14) 113 50 :=
  upper_step 13 43 113 50 0
    (by decide) prime_13 upper_13_113 lower_13_2

theorem upper_15_113 : Upper (oddPrimorial 15) 113 50 :=
  upper_step 14 47 113 50 0
    (by decide) prime_14 upper_14_113 lower_14_2

theorem upper_16_113 : Upper (oddPrimorial 16) 113 50 :=
  upper_step 15 53 113 50 0
    (by decide) prime_15 upper_15_113 lower_15_2

theorem upper_17_113 : Upper (oddPrimorial 17) 113 50 :=
  upper_step 16 59 113 50 0
    (by decide) prime_16 upper_16_113 lower_16_1

theorem upper_18_113 : Upper (oddPrimorial 18) 113 50 :=
  upper_step 17 61 113 50 0
    (by decide) prime_17 upper_17_113 lower_17_1

theorem upper_19_113 : Upper (oddPrimorial 19) 113 50 :=
  upper_step 18 67 113 50 0
    (by decide) prime_18 upper_18_113 lower_18_1

theorem upper_20_113 : Upper (oddPrimorial 20) 113 50 :=
  upper_step 19 71 113 50 0
    (by decide) prime_19 upper_19_113 lower_19_1

theorem upper_21_113 : Upper (oddPrimorial 21) 113 50 :=
  upper_step 20 73 113 50 0
    (by decide) prime_20 upper_20_113 lower_20_1

theorem upper_22_113 : Upper (oddPrimorial 22) 113 50 :=
  upper_step 21 79 113 50 0
    (by decide) prime_21 upper_21_113 lower_21_1

theorem upper_23_113 : Upper (oddPrimorial 23) 113 50 :=
  upper_step 22 83 113 50 0
    (by decide) prime_22 upper_22_113 lower_22_1

theorem upper_24_113 : Upper (oddPrimorial 24) 113 50 :=
  upper_step 23 89 113 50 0
    (by decide) prime_23 upper_23_113 lower_23_1

theorem upper_25_113 : Upper (oddPrimorial 25) 113 50 :=
  upper_step 24 97 113 50 0
    (by decide) prime_24 upper_24_113 lower_24_1

theorem upper_26_113 : Upper (oddPrimorial 26) 113 50 :=
  upper_step 25 101 113 50 0
    (by decide) prime_25 upper_25_113 lower_25_1

theorem upper_27_113 : Upper (oddPrimorial 27) 113 50 :=
  upper_step 26 103 113 50 0
    (by decide) prime_26 upper_26_113 lower_26_1

theorem upper_28_113 : Upper (oddPrimorial 28) 113 50 :=
  upper_step 27 107 113 50 0
    (by decide) prime_27 upper_27_113 lower_27_1

theorem upper_29_113 : Upper (oddPrimorial 29) 113 50 :=
  upper_step 28 109 113 50 0
    (by decide) prime_28 upper_28_113 lower_28_1

theorem upper_30_113 : Upper (oddPrimorial 30) 113 50 :=
  upper_step 29 113 113 50 0
    (by decide) prime_29 upper_29_113 lower_29_1

theorem upper_135_113 : Upper (oddPrimorial 135) 113 50 :=
  upper_divisor_mono (oddPrimorial_dvd (show 30 ≤ 135 by decide)) upper_30_113

theorem lower_136_86553 : Lower (oddPrimorial 136) 86553 7429 :=
  lower_step 135 769 86553 7479 50
    (by decide) prime_135 lower_135_86553 upper_135_113

theorem upper_6_112 : Upper (oddPrimorial 6) 112 50 :=
  upper_base 112 50 wheel_upper_112

theorem upper_7_112 : Upper (oddPrimorial 7) 112 50 :=
  upper_step 6 17 112 50 0
    (by decide) prime_6 upper_6_112 lower_6_6

theorem upper_8_112 : Upper (oddPrimorial 8) 112 50 :=
  upper_step 7 19 112 50 0
    (by decide) prime_7 upper_7_112 lower_7_5

theorem upper_9_112 : Upper (oddPrimorial 9) 112 50 :=
  upper_step 8 23 112 50 0
    (by decide) prime_8 upper_8_112 lower_8_4

theorem upper_10_112 : Upper (oddPrimorial 10) 112 50 :=
  upper_step 9 29 112 50 0
    (by decide) prime_9 upper_9_112 lower_9_3

theorem upper_11_112 : Upper (oddPrimorial 11) 112 50 :=
  upper_step 10 31 112 50 0
    (by decide) prime_10 upper_10_112 lower_10_3

theorem upper_12_112 : Upper (oddPrimorial 12) 112 50 :=
  upper_step 11 37 112 50 0
    (by decide) prime_11 upper_11_112 lower_11_3

theorem upper_13_112 : Upper (oddPrimorial 13) 112 50 :=
  upper_step 12 41 112 50 0
    (by decide) prime_12 upper_12_112 lower_12_2

theorem upper_14_112 : Upper (oddPrimorial 14) 112 50 :=
  upper_step 13 43 112 50 0
    (by decide) prime_13 upper_13_112 lower_13_2

theorem upper_15_112 : Upper (oddPrimorial 15) 112 50 :=
  upper_step 14 47 112 50 0
    (by decide) prime_14 upper_14_112 lower_14_2

theorem upper_16_112 : Upper (oddPrimorial 16) 112 50 :=
  upper_step 15 53 112 50 0
    (by decide) prime_15 upper_15_112 lower_15_2

theorem upper_17_112 : Upper (oddPrimorial 17) 112 50 :=
  upper_step 16 59 112 50 0
    (by decide) prime_16 upper_16_112 lower_16_1

theorem upper_18_112 : Upper (oddPrimorial 18) 112 50 :=
  upper_step 17 61 112 50 0
    (by decide) prime_17 upper_17_112 lower_17_1

theorem upper_19_112 : Upper (oddPrimorial 19) 112 50 :=
  upper_step 18 67 112 50 0
    (by decide) prime_18 upper_18_112 lower_18_1

theorem upper_20_112 : Upper (oddPrimorial 20) 112 50 :=
  upper_step 19 71 112 50 0
    (by decide) prime_19 upper_19_112 lower_19_1

theorem upper_21_112 : Upper (oddPrimorial 21) 112 50 :=
  upper_step 20 73 112 50 0
    (by decide) prime_20 upper_20_112 lower_20_1

theorem upper_22_112 : Upper (oddPrimorial 22) 112 50 :=
  upper_step 21 79 112 50 0
    (by decide) prime_21 upper_21_112 lower_21_1

theorem upper_23_112 : Upper (oddPrimorial 23) 112 50 :=
  upper_step 22 83 112 50 0
    (by decide) prime_22 upper_22_112 lower_22_1

theorem upper_24_112 : Upper (oddPrimorial 24) 112 50 :=
  upper_step 23 89 112 50 0
    (by decide) prime_23 upper_23_112 lower_23_1

theorem upper_25_112 : Upper (oddPrimorial 25) 112 50 :=
  upper_step 24 97 112 50 0
    (by decide) prime_24 upper_24_112 lower_24_1

theorem upper_26_112 : Upper (oddPrimorial 26) 112 50 :=
  upper_step 25 101 112 50 0
    (by decide) prime_25 upper_25_112 lower_25_1

theorem upper_27_112 : Upper (oddPrimorial 27) 112 50 :=
  upper_step 26 103 112 50 0
    (by decide) prime_26 upper_26_112 lower_26_1

theorem upper_28_112 : Upper (oddPrimorial 28) 112 50 :=
  upper_step 27 107 112 50 0
    (by decide) prime_27 upper_27_112 lower_27_1

theorem upper_29_112 : Upper (oddPrimorial 29) 112 50 :=
  upper_step 28 109 112 50 0
    (by decide) prime_28 upper_28_112 lower_28_1

theorem upper_136_112 : Upper (oddPrimorial 136) 112 50 :=
  upper_divisor_mono (oddPrimorial_dvd (show 29 ≤ 136 by decide)) upper_29_112

theorem lower_137_86553 : Lower (oddPrimorial 137) 86553 7379 :=
  lower_step 136 773 86553 7429 50
    (by decide) prime_136 lower_136_86553 upper_136_112

theorem upper_6_110 : Upper (oddPrimorial 6) 110 49 :=
  upper_base 110 49 wheel_upper_110

theorem upper_7_110 : Upper (oddPrimorial 7) 110 49 :=
  upper_step 6 17 110 49 0
    (by decide) prime_6 upper_6_110 lower_6_6

theorem upper_8_110 : Upper (oddPrimorial 8) 110 49 :=
  upper_step 7 19 110 49 0
    (by decide) prime_7 upper_7_110 lower_7_5

theorem upper_9_110 : Upper (oddPrimorial 9) 110 49 :=
  upper_step 8 23 110 49 0
    (by decide) prime_8 upper_8_110 lower_8_4

theorem upper_10_110 : Upper (oddPrimorial 10) 110 49 :=
  upper_step 9 29 110 49 0
    (by decide) prime_9 upper_9_110 lower_9_3

theorem upper_11_110 : Upper (oddPrimorial 11) 110 49 :=
  upper_step 10 31 110 49 0
    (by decide) prime_10 upper_10_110 lower_10_3

theorem lower_11_2 : Lower (oddPrimorial 11) 2 0 :=
  lower_trivial _ _

theorem upper_12_110 : Upper (oddPrimorial 12) 110 49 :=
  upper_step 11 37 110 49 0
    (by decide) prime_11 upper_11_110 lower_11_2

theorem upper_13_110 : Upper (oddPrimorial 13) 110 49 :=
  upper_step 12 41 110 49 0
    (by decide) prime_12 upper_12_110 lower_12_2

theorem upper_14_110 : Upper (oddPrimorial 14) 110 49 :=
  upper_step 13 43 110 49 0
    (by decide) prime_13 upper_13_110 lower_13_2

theorem upper_15_110 : Upper (oddPrimorial 15) 110 49 :=
  upper_step 14 47 110 49 0
    (by decide) prime_14 upper_14_110 lower_14_2

theorem upper_16_110 : Upper (oddPrimorial 16) 110 49 :=
  upper_step 15 53 110 49 0
    (by decide) prime_15 upper_15_110 lower_15_2

theorem upper_17_110 : Upper (oddPrimorial 17) 110 49 :=
  upper_step 16 59 110 49 0
    (by decide) prime_16 upper_16_110 lower_16_1

theorem upper_18_110 : Upper (oddPrimorial 18) 110 49 :=
  upper_step 17 61 110 49 0
    (by decide) prime_17 upper_17_110 lower_17_1

theorem upper_19_110 : Upper (oddPrimorial 19) 110 49 :=
  upper_step 18 67 110 49 0
    (by decide) prime_18 upper_18_110 lower_18_1

theorem upper_20_110 : Upper (oddPrimorial 20) 110 49 :=
  upper_step 19 71 110 49 0
    (by decide) prime_19 upper_19_110 lower_19_1

theorem upper_21_110 : Upper (oddPrimorial 21) 110 49 :=
  upper_step 20 73 110 49 0
    (by decide) prime_20 upper_20_110 lower_20_1

theorem upper_22_110 : Upper (oddPrimorial 22) 110 49 :=
  upper_step 21 79 110 49 0
    (by decide) prime_21 upper_21_110 lower_21_1

theorem upper_23_110 : Upper (oddPrimorial 23) 110 49 :=
  upper_step 22 83 110 49 0
    (by decide) prime_22 upper_22_110 lower_22_1

theorem upper_24_110 : Upper (oddPrimorial 24) 110 49 :=
  upper_step 23 89 110 49 0
    (by decide) prime_23 upper_23_110 lower_23_1

theorem upper_25_110 : Upper (oddPrimorial 25) 110 49 :=
  upper_step 24 97 110 49 0
    (by decide) prime_24 upper_24_110 lower_24_1

theorem upper_26_110 : Upper (oddPrimorial 26) 110 49 :=
  upper_step 25 101 110 49 0
    (by decide) prime_25 upper_25_110 lower_25_1

theorem upper_27_110 : Upper (oddPrimorial 27) 110 49 :=
  upper_step 26 103 110 49 0
    (by decide) prime_26 upper_26_110 lower_26_1

theorem upper_28_110 : Upper (oddPrimorial 28) 110 49 :=
  upper_step 27 107 110 49 0
    (by decide) prime_27 upper_27_110 lower_27_1

theorem upper_29_110 : Upper (oddPrimorial 29) 110 49 :=
  upper_step 28 109 110 49 0
    (by decide) prime_28 upper_28_110 lower_28_1

theorem upper_137_110 : Upper (oddPrimorial 137) 110 49 :=
  upper_divisor_mono (oddPrimorial_dvd (show 29 ≤ 137 by decide)) upper_29_110

theorem lower_138_86553 : Lower (oddPrimorial 138) 86553 7330 :=
  lower_step 137 787 86553 7379 49
    (by decide) prime_137 lower_137_86553 upper_137_110

theorem upper_6_109 : Upper (oddPrimorial 6) 109 48 :=
  upper_base 109 48 wheel_upper_109

theorem upper_7_109 : Upper (oddPrimorial 7) 109 48 :=
  upper_step 6 17 109 48 0
    (by decide) prime_6 upper_6_109 lower_6_6

theorem upper_8_109 : Upper (oddPrimorial 8) 109 48 :=
  upper_step 7 19 109 48 0
    (by decide) prime_7 upper_7_109 lower_7_5

theorem upper_9_109 : Upper (oddPrimorial 9) 109 48 :=
  upper_step 8 23 109 48 0
    (by decide) prime_8 upper_8_109 lower_8_4

theorem upper_10_109 : Upper (oddPrimorial 10) 109 48 :=
  upper_step 9 29 109 48 0
    (by decide) prime_9 upper_9_109 lower_9_3

theorem upper_11_109 : Upper (oddPrimorial 11) 109 48 :=
  upper_step 10 31 109 48 0
    (by decide) prime_10 upper_10_109 lower_10_3

theorem upper_12_109 : Upper (oddPrimorial 12) 109 48 :=
  upper_step 11 37 109 48 0
    (by decide) prime_11 upper_11_109 lower_11_2

theorem upper_13_109 : Upper (oddPrimorial 13) 109 48 :=
  upper_step 12 41 109 48 0
    (by decide) prime_12 upper_12_109 lower_12_2

theorem upper_14_109 : Upper (oddPrimorial 14) 109 48 :=
  upper_step 13 43 109 48 0
    (by decide) prime_13 upper_13_109 lower_13_2

theorem upper_15_109 : Upper (oddPrimorial 15) 109 48 :=
  upper_step 14 47 109 48 0
    (by decide) prime_14 upper_14_109 lower_14_2

theorem upper_16_109 : Upper (oddPrimorial 16) 109 48 :=
  upper_step 15 53 109 48 0
    (by decide) prime_15 upper_15_109 lower_15_2

theorem upper_17_109 : Upper (oddPrimorial 17) 109 48 :=
  upper_step 16 59 109 48 0
    (by decide) prime_16 upper_16_109 lower_16_1

theorem upper_18_109 : Upper (oddPrimorial 18) 109 48 :=
  upper_step 17 61 109 48 0
    (by decide) prime_17 upper_17_109 lower_17_1

theorem upper_19_109 : Upper (oddPrimorial 19) 109 48 :=
  upper_step 18 67 109 48 0
    (by decide) prime_18 upper_18_109 lower_18_1

theorem upper_20_109 : Upper (oddPrimorial 20) 109 48 :=
  upper_step 19 71 109 48 0
    (by decide) prime_19 upper_19_109 lower_19_1

theorem upper_21_109 : Upper (oddPrimorial 21) 109 48 :=
  upper_step 20 73 109 48 0
    (by decide) prime_20 upper_20_109 lower_20_1

theorem upper_22_109 : Upper (oddPrimorial 22) 109 48 :=
  upper_step 21 79 109 48 0
    (by decide) prime_21 upper_21_109 lower_21_1

theorem upper_23_109 : Upper (oddPrimorial 23) 109 48 :=
  upper_step 22 83 109 48 0
    (by decide) prime_22 upper_22_109 lower_22_1

theorem upper_24_109 : Upper (oddPrimorial 24) 109 48 :=
  upper_step 23 89 109 48 0
    (by decide) prime_23 upper_23_109 lower_23_1

theorem upper_25_109 : Upper (oddPrimorial 25) 109 48 :=
  upper_step 24 97 109 48 0
    (by decide) prime_24 upper_24_109 lower_24_1

theorem upper_26_109 : Upper (oddPrimorial 26) 109 48 :=
  upper_step 25 101 109 48 0
    (by decide) prime_25 upper_25_109 lower_25_1

theorem upper_27_109 : Upper (oddPrimorial 27) 109 48 :=
  upper_step 26 103 109 48 0
    (by decide) prime_26 upper_26_109 lower_26_1

theorem upper_28_109 : Upper (oddPrimorial 28) 109 48 :=
  upper_step 27 107 109 48 0
    (by decide) prime_27 upper_27_109 lower_27_1

theorem upper_29_109 : Upper (oddPrimorial 29) 109 48 :=
  upper_step 28 109 109 48 0
    (by decide) prime_28 upper_28_109 lower_28_1

theorem upper_138_109 : Upper (oddPrimorial 138) 109 48 :=
  upper_divisor_mono (oddPrimorial_dvd (show 29 ≤ 138 by decide)) upper_29_109

theorem lower_139_86553 : Lower (oddPrimorial 139) 86553 7282 :=
  lower_step 138 797 86553 7330 48
    (by decide) prime_138 lower_138_86553 upper_138_109

theorem upper_6_107 : Upper (oddPrimorial 6) 107 47 :=
  upper_base 107 47 wheel_upper_107

theorem upper_7_107 : Upper (oddPrimorial 7) 107 47 :=
  upper_step 6 17 107 47 0
    (by decide) prime_6 upper_6_107 lower_6_6

theorem upper_8_107 : Upper (oddPrimorial 8) 107 47 :=
  upper_step 7 19 107 47 0
    (by decide) prime_7 upper_7_107 lower_7_5

theorem upper_9_107 : Upper (oddPrimorial 9) 107 47 :=
  upper_step 8 23 107 47 0
    (by decide) prime_8 upper_8_107 lower_8_4

theorem upper_10_107 : Upper (oddPrimorial 10) 107 47 :=
  upper_step 9 29 107 47 0
    (by decide) prime_9 upper_9_107 lower_9_3

theorem upper_11_107 : Upper (oddPrimorial 11) 107 47 :=
  upper_step 10 31 107 47 0
    (by decide) prime_10 upper_10_107 lower_10_3

theorem upper_12_107 : Upper (oddPrimorial 12) 107 47 :=
  upper_step 11 37 107 47 0
    (by decide) prime_11 upper_11_107 lower_11_2

theorem upper_13_107 : Upper (oddPrimorial 13) 107 47 :=
  upper_step 12 41 107 47 0
    (by decide) prime_12 upper_12_107 lower_12_2

theorem upper_14_107 : Upper (oddPrimorial 14) 107 47 :=
  upper_step 13 43 107 47 0
    (by decide) prime_13 upper_13_107 lower_13_2

theorem upper_15_107 : Upper (oddPrimorial 15) 107 47 :=
  upper_step 14 47 107 47 0
    (by decide) prime_14 upper_14_107 lower_14_2

theorem upper_16_107 : Upper (oddPrimorial 16) 107 47 :=
  upper_step 15 53 107 47 0
    (by decide) prime_15 upper_15_107 lower_15_2

theorem upper_17_107 : Upper (oddPrimorial 17) 107 47 :=
  upper_step 16 59 107 47 0
    (by decide) prime_16 upper_16_107 lower_16_1

theorem upper_18_107 : Upper (oddPrimorial 18) 107 47 :=
  upper_step 17 61 107 47 0
    (by decide) prime_17 upper_17_107 lower_17_1

theorem upper_19_107 : Upper (oddPrimorial 19) 107 47 :=
  upper_step 18 67 107 47 0
    (by decide) prime_18 upper_18_107 lower_18_1

theorem upper_20_107 : Upper (oddPrimorial 20) 107 47 :=
  upper_step 19 71 107 47 0
    (by decide) prime_19 upper_19_107 lower_19_1

theorem upper_21_107 : Upper (oddPrimorial 21) 107 47 :=
  upper_step 20 73 107 47 0
    (by decide) prime_20 upper_20_107 lower_20_1

theorem upper_22_107 : Upper (oddPrimorial 22) 107 47 :=
  upper_step 21 79 107 47 0
    (by decide) prime_21 upper_21_107 lower_21_1

theorem upper_23_107 : Upper (oddPrimorial 23) 107 47 :=
  upper_step 22 83 107 47 0
    (by decide) prime_22 upper_22_107 lower_22_1

theorem upper_24_107 : Upper (oddPrimorial 24) 107 47 :=
  upper_step 23 89 107 47 0
    (by decide) prime_23 upper_23_107 lower_23_1

theorem upper_25_107 : Upper (oddPrimorial 25) 107 47 :=
  upper_step 24 97 107 47 0
    (by decide) prime_24 upper_24_107 lower_24_1

theorem upper_26_107 : Upper (oddPrimorial 26) 107 47 :=
  upper_step 25 101 107 47 0
    (by decide) prime_25 upper_25_107 lower_25_1

theorem upper_27_107 : Upper (oddPrimorial 27) 107 47 :=
  upper_step 26 103 107 47 0
    (by decide) prime_26 upper_26_107 lower_26_1

theorem upper_28_107 : Upper (oddPrimorial 28) 107 47 :=
  upper_step 27 107 107 47 0
    (by decide) prime_27 upper_27_107 lower_27_1

theorem upper_139_107 : Upper (oddPrimorial 139) 107 47 :=
  upper_divisor_mono (oddPrimorial_dvd (show 28 ≤ 139 by decide)) upper_28_107

theorem lower_140_86553 : Lower (oddPrimorial 140) 86553 7235 :=
  lower_step 139 809 86553 7282 47
    (by decide) prime_139 lower_139_86553 upper_139_107

theorem upper_140_107 : Upper (oddPrimorial 140) 107 47 :=
  upper_divisor_mono (oddPrimorial_dvd (show 28 ≤ 140 by decide)) upper_28_107

theorem lower_141_86553 : Lower (oddPrimorial 141) 86553 7188 :=
  lower_step 140 811 86553 7235 47
    (by decide) prime_140 lower_140_86553 upper_140_107

theorem upper_6_106 : Upper (oddPrimorial 6) 106 46 :=
  upper_base 106 46 wheel_upper_106

theorem upper_7_106 : Upper (oddPrimorial 7) 106 46 :=
  upper_step 6 17 106 46 0
    (by decide) prime_6 upper_6_106 lower_6_6

theorem upper_8_106 : Upper (oddPrimorial 8) 106 46 :=
  upper_step 7 19 106 46 0
    (by decide) prime_7 upper_7_106 lower_7_5

theorem upper_9_106 : Upper (oddPrimorial 9) 106 46 :=
  upper_step 8 23 106 46 0
    (by decide) prime_8 upper_8_106 lower_8_4

theorem upper_10_106 : Upper (oddPrimorial 10) 106 46 :=
  upper_step 9 29 106 46 0
    (by decide) prime_9 upper_9_106 lower_9_3

theorem upper_11_106 : Upper (oddPrimorial 11) 106 46 :=
  upper_step 10 31 106 46 0
    (by decide) prime_10 upper_10_106 lower_10_3

theorem upper_12_106 : Upper (oddPrimorial 12) 106 46 :=
  upper_step 11 37 106 46 0
    (by decide) prime_11 upper_11_106 lower_11_2

theorem upper_13_106 : Upper (oddPrimorial 13) 106 46 :=
  upper_step 12 41 106 46 0
    (by decide) prime_12 upper_12_106 lower_12_2

theorem upper_14_106 : Upper (oddPrimorial 14) 106 46 :=
  upper_step 13 43 106 46 0
    (by decide) prime_13 upper_13_106 lower_13_2

theorem upper_15_106 : Upper (oddPrimorial 15) 106 46 :=
  upper_step 14 47 106 46 0
    (by decide) prime_14 upper_14_106 lower_14_2

theorem upper_16_106 : Upper (oddPrimorial 16) 106 46 :=
  upper_step 15 53 106 46 0
    (by decide) prime_15 upper_15_106 lower_15_2

theorem upper_17_106 : Upper (oddPrimorial 17) 106 46 :=
  upper_step 16 59 106 46 0
    (by decide) prime_16 upper_16_106 lower_16_1

theorem upper_18_106 : Upper (oddPrimorial 18) 106 46 :=
  upper_step 17 61 106 46 0
    (by decide) prime_17 upper_17_106 lower_17_1

theorem upper_19_106 : Upper (oddPrimorial 19) 106 46 :=
  upper_step 18 67 106 46 0
    (by decide) prime_18 upper_18_106 lower_18_1

theorem upper_20_106 : Upper (oddPrimorial 20) 106 46 :=
  upper_step 19 71 106 46 0
    (by decide) prime_19 upper_19_106 lower_19_1

theorem upper_21_106 : Upper (oddPrimorial 21) 106 46 :=
  upper_step 20 73 106 46 0
    (by decide) prime_20 upper_20_106 lower_20_1

theorem upper_22_106 : Upper (oddPrimorial 22) 106 46 :=
  upper_step 21 79 106 46 0
    (by decide) prime_21 upper_21_106 lower_21_1

theorem upper_23_106 : Upper (oddPrimorial 23) 106 46 :=
  upper_step 22 83 106 46 0
    (by decide) prime_22 upper_22_106 lower_22_1

theorem upper_24_106 : Upper (oddPrimorial 24) 106 46 :=
  upper_step 23 89 106 46 0
    (by decide) prime_23 upper_23_106 lower_23_1

theorem upper_25_106 : Upper (oddPrimorial 25) 106 46 :=
  upper_step 24 97 106 46 0
    (by decide) prime_24 upper_24_106 lower_24_1

theorem upper_26_106 : Upper (oddPrimorial 26) 106 46 :=
  upper_step 25 101 106 46 0
    (by decide) prime_25 upper_25_106 lower_25_1

theorem upper_27_106 : Upper (oddPrimorial 27) 106 46 :=
  upper_step 26 103 106 46 0
    (by decide) prime_26 upper_26_106 lower_26_1

theorem upper_141_106 : Upper (oddPrimorial 141) 106 46 :=
  upper_divisor_mono (oddPrimorial_dvd (show 27 ≤ 141 by decide)) upper_27_106

theorem lower_142_86553 : Lower (oddPrimorial 142) 86553 7142 :=
  lower_step 141 821 86553 7188 46
    (by decide) prime_141 lower_141_86553 upper_141_106

theorem upper_142_106 : Upper (oddPrimorial 142) 106 46 :=
  upper_divisor_mono (oddPrimorial_dvd (show 27 ≤ 142 by decide)) upper_27_106

theorem lower_143_86553 : Lower (oddPrimorial 143) 86553 7096 :=
  lower_step 142 823 86553 7142 46
    (by decide) prime_142 lower_142_86553 upper_142_106

theorem upper_6_105 : Upper (oddPrimorial 6) 105 45 :=
  upper_base 105 45 wheel_upper_105

theorem upper_7_105 : Upper (oddPrimorial 7) 105 45 :=
  upper_step 6 17 105 45 0
    (by decide) prime_6 upper_6_105 lower_6_6

theorem upper_8_105 : Upper (oddPrimorial 8) 105 45 :=
  upper_step 7 19 105 45 0
    (by decide) prime_7 upper_7_105 lower_7_5

theorem upper_9_105 : Upper (oddPrimorial 9) 105 45 :=
  upper_step 8 23 105 45 0
    (by decide) prime_8 upper_8_105 lower_8_4

theorem upper_10_105 : Upper (oddPrimorial 10) 105 45 :=
  upper_step 9 29 105 45 0
    (by decide) prime_9 upper_9_105 lower_9_3

theorem upper_11_105 : Upper (oddPrimorial 11) 105 45 :=
  upper_step 10 31 105 45 0
    (by decide) prime_10 upper_10_105 lower_10_3

theorem upper_12_105 : Upper (oddPrimorial 12) 105 45 :=
  upper_step 11 37 105 45 0
    (by decide) prime_11 upper_11_105 lower_11_2

theorem upper_13_105 : Upper (oddPrimorial 13) 105 45 :=
  upper_step 12 41 105 45 0
    (by decide) prime_12 upper_12_105 lower_12_2

theorem upper_14_105 : Upper (oddPrimorial 14) 105 45 :=
  upper_step 13 43 105 45 0
    (by decide) prime_13 upper_13_105 lower_13_2

theorem upper_15_105 : Upper (oddPrimorial 15) 105 45 :=
  upper_step 14 47 105 45 0
    (by decide) prime_14 upper_14_105 lower_14_2

theorem lower_15_1 : Lower (oddPrimorial 15) 1 0 :=
  lower_trivial _ _

theorem upper_16_105 : Upper (oddPrimorial 16) 105 45 :=
  upper_step 15 53 105 45 0
    (by decide) prime_15 upper_15_105 lower_15_1

theorem upper_17_105 : Upper (oddPrimorial 17) 105 45 :=
  upper_step 16 59 105 45 0
    (by decide) prime_16 upper_16_105 lower_16_1

theorem upper_18_105 : Upper (oddPrimorial 18) 105 45 :=
  upper_step 17 61 105 45 0
    (by decide) prime_17 upper_17_105 lower_17_1

theorem upper_19_105 : Upper (oddPrimorial 19) 105 45 :=
  upper_step 18 67 105 45 0
    (by decide) prime_18 upper_18_105 lower_18_1

theorem upper_20_105 : Upper (oddPrimorial 20) 105 45 :=
  upper_step 19 71 105 45 0
    (by decide) prime_19 upper_19_105 lower_19_1

theorem upper_21_105 : Upper (oddPrimorial 21) 105 45 :=
  upper_step 20 73 105 45 0
    (by decide) prime_20 upper_20_105 lower_20_1

theorem upper_22_105 : Upper (oddPrimorial 22) 105 45 :=
  upper_step 21 79 105 45 0
    (by decide) prime_21 upper_21_105 lower_21_1

theorem upper_23_105 : Upper (oddPrimorial 23) 105 45 :=
  upper_step 22 83 105 45 0
    (by decide) prime_22 upper_22_105 lower_22_1

theorem upper_24_105 : Upper (oddPrimorial 24) 105 45 :=
  upper_step 23 89 105 45 0
    (by decide) prime_23 upper_23_105 lower_23_1

theorem upper_25_105 : Upper (oddPrimorial 25) 105 45 :=
  upper_step 24 97 105 45 0
    (by decide) prime_24 upper_24_105 lower_24_1

theorem upper_26_105 : Upper (oddPrimorial 26) 105 45 :=
  upper_step 25 101 105 45 0
    (by decide) prime_25 upper_25_105 lower_25_1

theorem upper_27_105 : Upper (oddPrimorial 27) 105 45 :=
  upper_step 26 103 105 45 0
    (by decide) prime_26 upper_26_105 lower_26_1

theorem upper_143_105 : Upper (oddPrimorial 143) 105 45 :=
  upper_divisor_mono (oddPrimorial_dvd (show 27 ≤ 143 by decide)) upper_27_105

theorem lower_144_86553 : Lower (oddPrimorial 144) 86553 7051 :=
  lower_step 143 827 86553 7096 45
    (by decide) prime_143 lower_143_86553 upper_143_105

theorem upper_144_105 : Upper (oddPrimorial 144) 105 45 :=
  upper_divisor_mono (oddPrimorial_dvd (show 27 ≤ 144 by decide)) upper_27_105

theorem lower_145_86553 : Lower (oddPrimorial 145) 86553 7006 :=
  lower_step 144 829 86553 7051 45
    (by decide) prime_144 lower_144_86553 upper_144_105

theorem upper_6_104 : Upper (oddPrimorial 6) 104 45 :=
  upper_base 104 45 wheel_upper_104

theorem upper_7_104 : Upper (oddPrimorial 7) 104 45 :=
  upper_step 6 17 104 45 0
    (by decide) prime_6 upper_6_104 lower_6_6

theorem upper_8_104 : Upper (oddPrimorial 8) 104 45 :=
  upper_step 7 19 104 45 0
    (by decide) prime_7 upper_7_104 lower_7_5

theorem upper_9_104 : Upper (oddPrimorial 9) 104 45 :=
  upper_step 8 23 104 45 0
    (by decide) prime_8 upper_8_104 lower_8_4

theorem upper_10_104 : Upper (oddPrimorial 10) 104 45 :=
  upper_step 9 29 104 45 0
    (by decide) prime_9 upper_9_104 lower_9_3

theorem upper_11_104 : Upper (oddPrimorial 11) 104 45 :=
  upper_step 10 31 104 45 0
    (by decide) prime_10 upper_10_104 lower_10_3

theorem upper_12_104 : Upper (oddPrimorial 12) 104 45 :=
  upper_step 11 37 104 45 0
    (by decide) prime_11 upper_11_104 lower_11_2

theorem upper_13_104 : Upper (oddPrimorial 13) 104 45 :=
  upper_step 12 41 104 45 0
    (by decide) prime_12 upper_12_104 lower_12_2

theorem upper_14_104 : Upper (oddPrimorial 14) 104 45 :=
  upper_step 13 43 104 45 0
    (by decide) prime_13 upper_13_104 lower_13_2

theorem upper_15_104 : Upper (oddPrimorial 15) 104 45 :=
  upper_step 14 47 104 45 0
    (by decide) prime_14 upper_14_104 lower_14_2

theorem upper_16_104 : Upper (oddPrimorial 16) 104 45 :=
  upper_step 15 53 104 45 0
    (by decide) prime_15 upper_15_104 lower_15_1

theorem upper_17_104 : Upper (oddPrimorial 17) 104 45 :=
  upper_step 16 59 104 45 0
    (by decide) prime_16 upper_16_104 lower_16_1

theorem upper_18_104 : Upper (oddPrimorial 18) 104 45 :=
  upper_step 17 61 104 45 0
    (by decide) prime_17 upper_17_104 lower_17_1

theorem upper_19_104 : Upper (oddPrimorial 19) 104 45 :=
  upper_step 18 67 104 45 0
    (by decide) prime_18 upper_18_104 lower_18_1

theorem upper_20_104 : Upper (oddPrimorial 20) 104 45 :=
  upper_step 19 71 104 45 0
    (by decide) prime_19 upper_19_104 lower_19_1

theorem upper_21_104 : Upper (oddPrimorial 21) 104 45 :=
  upper_step 20 73 104 45 0
    (by decide) prime_20 upper_20_104 lower_20_1

theorem upper_22_104 : Upper (oddPrimorial 22) 104 45 :=
  upper_step 21 79 104 45 0
    (by decide) prime_21 upper_21_104 lower_21_1

theorem upper_23_104 : Upper (oddPrimorial 23) 104 45 :=
  upper_step 22 83 104 45 0
    (by decide) prime_22 upper_22_104 lower_22_1

theorem upper_24_104 : Upper (oddPrimorial 24) 104 45 :=
  upper_step 23 89 104 45 0
    (by decide) prime_23 upper_23_104 lower_23_1

theorem upper_25_104 : Upper (oddPrimorial 25) 104 45 :=
  upper_step 24 97 104 45 0
    (by decide) prime_24 upper_24_104 lower_24_1

theorem upper_26_104 : Upper (oddPrimorial 26) 104 45 :=
  upper_step 25 101 104 45 0
    (by decide) prime_25 upper_25_104 lower_25_1

theorem upper_27_104 : Upper (oddPrimorial 27) 104 45 :=
  upper_step 26 103 104 45 0
    (by decide) prime_26 upper_26_104 lower_26_1

theorem upper_145_104 : Upper (oddPrimorial 145) 104 45 :=
  upper_divisor_mono (oddPrimorial_dvd (show 27 ≤ 145 by decide)) upper_27_104

theorem lower_146_86553 : Lower (oddPrimorial 146) 86553 6961 :=
  lower_step 145 839 86553 7006 45
    (by decide) prime_145 lower_145_86553 upper_145_104

theorem upper_6_102 : Upper (oddPrimorial 6) 102 45 :=
  upper_base 102 45 wheel_upper_102

theorem upper_7_102 : Upper (oddPrimorial 7) 102 45 :=
  upper_step 6 17 102 45 0
    (by decide) prime_6 upper_6_102 lower_6_6

theorem upper_8_102 : Upper (oddPrimorial 8) 102 45 :=
  upper_step 7 19 102 45 0
    (by decide) prime_7 upper_7_102 lower_7_5

theorem upper_9_102 : Upper (oddPrimorial 9) 102 45 :=
  upper_step 8 23 102 45 0
    (by decide) prime_8 upper_8_102 lower_8_4

end JacobsthalH434
