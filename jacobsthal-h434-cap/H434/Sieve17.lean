import H434.Sieve16


namespace JacobsthalH434
open JacobsthalFormal

theorem upper_11_146 : Upper (oddPrimorial 11) 146 62 :=
  upper_step 10 31 146 62 0
    (by decide) prime_10 upper_10_146 lower_10_4

theorem lower_11_3 : Lower (oddPrimorial 11) 3 0 :=
  lower_trivial _ _

theorem upper_12_146 : Upper (oddPrimorial 12) 146 62 :=
  upper_step 11 37 146 62 0
    (by decide) prime_11 upper_11_146 lower_11_3

theorem upper_13_146 : Upper (oddPrimorial 13) 146 62 :=
  upper_step 12 41 146 62 0
    (by decide) prime_12 upper_12_146 lower_12_3

theorem upper_14_146 : Upper (oddPrimorial 14) 146 62 :=
  upper_step 13 43 146 62 0
    (by decide) prime_13 upper_13_146 lower_13_3

theorem upper_15_146 : Upper (oddPrimorial 15) 146 62 :=
  upper_step 14 47 146 62 0
    (by decide) prime_14 upper_14_146 lower_14_3

theorem upper_16_146 : Upper (oddPrimorial 16) 146 62 :=
  upper_step 15 53 146 62 0
    (by decide) prime_15 upper_15_146 lower_15_2

theorem upper_17_146 : Upper (oddPrimorial 17) 146 62 :=
  upper_step 16 59 146 62 0
    (by decide) prime_16 upper_16_146 lower_16_2

theorem upper_18_146 : Upper (oddPrimorial 18) 146 62 :=
  upper_step 17 61 146 62 0
    (by decide) prime_17 upper_17_146 lower_17_2

theorem upper_19_146 : Upper (oddPrimorial 19) 146 62 :=
  upper_step 18 67 146 62 0
    (by decide) prime_18 upper_18_146 lower_18_2

theorem upper_20_146 : Upper (oddPrimorial 20) 146 62 :=
  upper_step 19 71 146 62 0
    (by decide) prime_19 upper_19_146 lower_19_2

theorem upper_21_146 : Upper (oddPrimorial 21) 146 62 :=
  upper_step 20 73 146 62 0
    (by decide) prime_20 upper_20_146 lower_20_2

theorem upper_22_146 : Upper (oddPrimorial 22) 146 62 :=
  upper_step 21 79 146 62 0
    (by decide) prime_21 upper_21_146 lower_21_1

theorem upper_23_146 : Upper (oddPrimorial 23) 146 62 :=
  upper_step 22 83 146 62 0
    (by decide) prime_22 upper_22_146 lower_22_1

theorem upper_24_146 : Upper (oddPrimorial 24) 146 62 :=
  upper_step 23 89 146 62 0
    (by decide) prime_23 upper_23_146 lower_23_1

theorem upper_25_146 : Upper (oddPrimorial 25) 146 62 :=
  upper_step 24 97 146 62 0
    (by decide) prime_24 upper_24_146 lower_24_1

theorem upper_26_146 : Upper (oddPrimorial 26) 146 62 :=
  upper_step 25 101 146 62 0
    (by decide) prime_25 upper_25_146 lower_25_1

theorem upper_27_146 : Upper (oddPrimorial 27) 146 62 :=
  upper_step 26 103 146 62 0
    (by decide) prime_26 upper_26_146 lower_26_1

theorem upper_28_146 : Upper (oddPrimorial 28) 146 62 :=
  upper_step 27 107 146 62 0
    (by decide) prime_27 upper_27_146 lower_27_1

theorem upper_29_146 : Upper (oddPrimorial 29) 146 62 :=
  upper_step 28 109 146 62 0
    (by decide) prime_28 upper_28_146 lower_28_1

theorem upper_30_146 : Upper (oddPrimorial 30) 146 62 :=
  upper_step 29 113 146 62 0
    (by decide) prime_29 upper_29_146 lower_29_1

theorem upper_31_146 : Upper (oddPrimorial 31) 146 62 :=
  upper_step 30 127 146 62 0
    (by decide) prime_30 upper_30_146 lower_30_1

theorem upper_32_146 : Upper (oddPrimorial 32) 146 62 :=
  upper_step 31 131 146 62 0
    (by decide) prime_31 upper_31_146 lower_31_1

theorem upper_33_146 : Upper (oddPrimorial 33) 146 62 :=
  upper_step 32 137 146 62 0
    (by decide) prime_32 upper_32_146 lower_32_1

theorem upper_34_146 : Upper (oddPrimorial 34) 146 62 :=
  upper_step 33 139 146 62 0
    (by decide) prime_33 upper_33_146 lower_33_1

theorem upper_107_146 : Upper (oddPrimorial 107) 146 62 :=
  upper_divisor_mono (oddPrimorial_dvd (show 34 ≤ 107 by decide)) upper_34_146

theorem lower_108_86553 : Lower (oddPrimorial 108) 86553 8979 :=
  lower_step 107 593 86553 9041 62
    (by decide) prime_107 lower_107_86553 upper_107_146

theorem upper_6_145 : Upper (oddPrimorial 6) 145 62 :=
  upper_base 145 62 wheel_upper_145

theorem upper_7_145 : Upper (oddPrimorial 7) 145 62 :=
  upper_step 6 17 145 62 0
    (by decide) prime_6 upper_6_145 lower_6_8

theorem upper_8_145 : Upper (oddPrimorial 8) 145 62 :=
  upper_step 7 19 145 62 0
    (by decide) prime_7 upper_7_145 lower_7_7

theorem upper_9_145 : Upper (oddPrimorial 9) 145 62 :=
  upper_step 8 23 145 62 0
    (by decide) prime_8 upper_8_145 lower_8_6

theorem upper_10_145 : Upper (oddPrimorial 10) 145 62 :=
  upper_step 9 29 145 62 0
    (by decide) prime_9 upper_9_145 lower_9_5

theorem upper_11_145 : Upper (oddPrimorial 11) 145 62 :=
  upper_step 10 31 145 62 0
    (by decide) prime_10 upper_10_145 lower_10_4

theorem upper_12_145 : Upper (oddPrimorial 12) 145 62 :=
  upper_step 11 37 145 62 0
    (by decide) prime_11 upper_11_145 lower_11_3

theorem upper_13_145 : Upper (oddPrimorial 13) 145 62 :=
  upper_step 12 41 145 62 0
    (by decide) prime_12 upper_12_145 lower_12_3

theorem upper_14_145 : Upper (oddPrimorial 14) 145 62 :=
  upper_step 13 43 145 62 0
    (by decide) prime_13 upper_13_145 lower_13_3

theorem upper_15_145 : Upper (oddPrimorial 15) 145 62 :=
  upper_step 14 47 145 62 0
    (by decide) prime_14 upper_14_145 lower_14_3

theorem upper_16_145 : Upper (oddPrimorial 16) 145 62 :=
  upper_step 15 53 145 62 0
    (by decide) prime_15 upper_15_145 lower_15_2

theorem upper_17_145 : Upper (oddPrimorial 17) 145 62 :=
  upper_step 16 59 145 62 0
    (by decide) prime_16 upper_16_145 lower_16_2

theorem upper_18_145 : Upper (oddPrimorial 18) 145 62 :=
  upper_step 17 61 145 62 0
    (by decide) prime_17 upper_17_145 lower_17_2

theorem upper_19_145 : Upper (oddPrimorial 19) 145 62 :=
  upper_step 18 67 145 62 0
    (by decide) prime_18 upper_18_145 lower_18_2

theorem upper_20_145 : Upper (oddPrimorial 20) 145 62 :=
  upper_step 19 71 145 62 0
    (by decide) prime_19 upper_19_145 lower_19_2

theorem lower_20_1 : Lower (oddPrimorial 20) 1 0 :=
  lower_trivial _ _

theorem upper_21_145 : Upper (oddPrimorial 21) 145 62 :=
  upper_step 20 73 145 62 0
    (by decide) prime_20 upper_20_145 lower_20_1

theorem upper_22_145 : Upper (oddPrimorial 22) 145 62 :=
  upper_step 21 79 145 62 0
    (by decide) prime_21 upper_21_145 lower_21_1

theorem upper_23_145 : Upper (oddPrimorial 23) 145 62 :=
  upper_step 22 83 145 62 0
    (by decide) prime_22 upper_22_145 lower_22_1

theorem upper_24_145 : Upper (oddPrimorial 24) 145 62 :=
  upper_step 23 89 145 62 0
    (by decide) prime_23 upper_23_145 lower_23_1

theorem upper_25_145 : Upper (oddPrimorial 25) 145 62 :=
  upper_step 24 97 145 62 0
    (by decide) prime_24 upper_24_145 lower_24_1

theorem upper_26_145 : Upper (oddPrimorial 26) 145 62 :=
  upper_step 25 101 145 62 0
    (by decide) prime_25 upper_25_145 lower_25_1

theorem upper_27_145 : Upper (oddPrimorial 27) 145 62 :=
  upper_step 26 103 145 62 0
    (by decide) prime_26 upper_26_145 lower_26_1

theorem upper_28_145 : Upper (oddPrimorial 28) 145 62 :=
  upper_step 27 107 145 62 0
    (by decide) prime_27 upper_27_145 lower_27_1

theorem upper_29_145 : Upper (oddPrimorial 29) 145 62 :=
  upper_step 28 109 145 62 0
    (by decide) prime_28 upper_28_145 lower_28_1

theorem upper_30_145 : Upper (oddPrimorial 30) 145 62 :=
  upper_step 29 113 145 62 0
    (by decide) prime_29 upper_29_145 lower_29_1

theorem upper_31_145 : Upper (oddPrimorial 31) 145 62 :=
  upper_step 30 127 145 62 0
    (by decide) prime_30 upper_30_145 lower_30_1

theorem upper_32_145 : Upper (oddPrimorial 32) 145 62 :=
  upper_step 31 131 145 62 0
    (by decide) prime_31 upper_31_145 lower_31_1

theorem upper_33_145 : Upper (oddPrimorial 33) 145 62 :=
  upper_step 32 137 145 62 0
    (by decide) prime_32 upper_32_145 lower_32_1

theorem upper_34_145 : Upper (oddPrimorial 34) 145 62 :=
  upper_step 33 139 145 62 0
    (by decide) prime_33 upper_33_145 lower_33_1

theorem upper_108_145 : Upper (oddPrimorial 108) 145 62 :=
  upper_divisor_mono (oddPrimorial_dvd (show 34 ≤ 108 by decide)) upper_34_145

theorem lower_109_86553 : Lower (oddPrimorial 109) 86553 8917 :=
  lower_step 108 599 86553 8979 62
    (by decide) prime_108 lower_108_86553 upper_108_145

theorem upper_109_145 : Upper (oddPrimorial 109) 145 62 :=
  upper_divisor_mono (oddPrimorial_dvd (show 34 ≤ 109 by decide)) upper_34_145

theorem lower_110_86553 : Lower (oddPrimorial 110) 86553 8855 :=
  lower_step 109 601 86553 8917 62
    (by decide) prime_109 lower_109_86553 upper_109_145

theorem upper_6_143 : Upper (oddPrimorial 6) 143 61 :=
  upper_base 143 61 wheel_upper_143

theorem upper_7_143 : Upper (oddPrimorial 7) 143 61 :=
  upper_step 6 17 143 61 0
    (by decide) prime_6 upper_6_143 lower_6_8

theorem upper_8_143 : Upper (oddPrimorial 8) 143 61 :=
  upper_step 7 19 143 61 0
    (by decide) prime_7 upper_7_143 lower_7_7

theorem upper_9_143 : Upper (oddPrimorial 9) 143 61 :=
  upper_step 8 23 143 61 0
    (by decide) prime_8 upper_8_143 lower_8_6

theorem lower_9_4 : Lower (oddPrimorial 9) 4 0 :=
  lower_trivial _ _

theorem upper_10_143 : Upper (oddPrimorial 10) 143 61 :=
  upper_step 9 29 143 61 0
    (by decide) prime_9 upper_9_143 lower_9_4

theorem upper_11_143 : Upper (oddPrimorial 11) 143 61 :=
  upper_step 10 31 143 61 0
    (by decide) prime_10 upper_10_143 lower_10_4

theorem upper_12_143 : Upper (oddPrimorial 12) 143 61 :=
  upper_step 11 37 143 61 0
    (by decide) prime_11 upper_11_143 lower_11_3

theorem upper_13_143 : Upper (oddPrimorial 13) 143 61 :=
  upper_step 12 41 143 61 0
    (by decide) prime_12 upper_12_143 lower_12_3

theorem upper_14_143 : Upper (oddPrimorial 14) 143 61 :=
  upper_step 13 43 143 61 0
    (by decide) prime_13 upper_13_143 lower_13_3

theorem upper_15_143 : Upper (oddPrimorial 15) 143 61 :=
  upper_step 14 47 143 61 0
    (by decide) prime_14 upper_14_143 lower_14_3

theorem upper_16_143 : Upper (oddPrimorial 16) 143 61 :=
  upper_step 15 53 143 61 0
    (by decide) prime_15 upper_15_143 lower_15_2

theorem upper_17_143 : Upper (oddPrimorial 17) 143 61 :=
  upper_step 16 59 143 61 0
    (by decide) prime_16 upper_16_143 lower_16_2

theorem upper_18_143 : Upper (oddPrimorial 18) 143 61 :=
  upper_step 17 61 143 61 0
    (by decide) prime_17 upper_17_143 lower_17_2

theorem upper_19_143 : Upper (oddPrimorial 19) 143 61 :=
  upper_step 18 67 143 61 0
    (by decide) prime_18 upper_18_143 lower_18_2

theorem upper_20_143 : Upper (oddPrimorial 20) 143 61 :=
  upper_step 19 71 143 61 0
    (by decide) prime_19 upper_19_143 lower_19_2

theorem upper_21_143 : Upper (oddPrimorial 21) 143 61 :=
  upper_step 20 73 143 61 0
    (by decide) prime_20 upper_20_143 lower_20_1

theorem upper_22_143 : Upper (oddPrimorial 22) 143 61 :=
  upper_step 21 79 143 61 0
    (by decide) prime_21 upper_21_143 lower_21_1

theorem upper_23_143 : Upper (oddPrimorial 23) 143 61 :=
  upper_step 22 83 143 61 0
    (by decide) prime_22 upper_22_143 lower_22_1

theorem upper_24_143 : Upper (oddPrimorial 24) 143 61 :=
  upper_step 23 89 143 61 0
    (by decide) prime_23 upper_23_143 lower_23_1

theorem upper_25_143 : Upper (oddPrimorial 25) 143 61 :=
  upper_step 24 97 143 61 0
    (by decide) prime_24 upper_24_143 lower_24_1

theorem upper_26_143 : Upper (oddPrimorial 26) 143 61 :=
  upper_step 25 101 143 61 0
    (by decide) prime_25 upper_25_143 lower_25_1

theorem upper_27_143 : Upper (oddPrimorial 27) 143 61 :=
  upper_step 26 103 143 61 0
    (by decide) prime_26 upper_26_143 lower_26_1

theorem upper_28_143 : Upper (oddPrimorial 28) 143 61 :=
  upper_step 27 107 143 61 0
    (by decide) prime_27 upper_27_143 lower_27_1

theorem upper_29_143 : Upper (oddPrimorial 29) 143 61 :=
  upper_step 28 109 143 61 0
    (by decide) prime_28 upper_28_143 lower_28_1

theorem upper_30_143 : Upper (oddPrimorial 30) 143 61 :=
  upper_step 29 113 143 61 0
    (by decide) prime_29 upper_29_143 lower_29_1

theorem upper_31_143 : Upper (oddPrimorial 31) 143 61 :=
  upper_step 30 127 143 61 0
    (by decide) prime_30 upper_30_143 lower_30_1

theorem upper_32_143 : Upper (oddPrimorial 32) 143 61 :=
  upper_step 31 131 143 61 0
    (by decide) prime_31 upper_31_143 lower_31_1

theorem upper_33_143 : Upper (oddPrimorial 33) 143 61 :=
  upper_step 32 137 143 61 0
    (by decide) prime_32 upper_32_143 lower_32_1

theorem upper_34_143 : Upper (oddPrimorial 34) 143 61 :=
  upper_step 33 139 143 61 0
    (by decide) prime_33 upper_33_143 lower_33_1

theorem upper_110_143 : Upper (oddPrimorial 110) 143 61 :=
  upper_divisor_mono (oddPrimorial_dvd (show 34 ≤ 110 by decide)) upper_34_143

theorem lower_111_86553 : Lower (oddPrimorial 111) 86553 8794 :=
  lower_step 110 607 86553 8855 61
    (by decide) prime_110 lower_110_86553 upper_110_143

theorem upper_6_142 : Upper (oddPrimorial 6) 142 61 :=
  upper_base 142 61 wheel_upper_142

theorem upper_7_142 : Upper (oddPrimorial 7) 142 61 :=
  upper_step 6 17 142 61 0
    (by decide) prime_6 upper_6_142 lower_6_8

theorem upper_8_142 : Upper (oddPrimorial 8) 142 61 :=
  upper_step 7 19 142 61 0
    (by decide) prime_7 upper_7_142 lower_7_7

theorem upper_9_142 : Upper (oddPrimorial 9) 142 61 :=
  upper_step 8 23 142 61 0
    (by decide) prime_8 upper_8_142 lower_8_6

theorem upper_10_142 : Upper (oddPrimorial 10) 142 61 :=
  upper_step 9 29 142 61 0
    (by decide) prime_9 upper_9_142 lower_9_4

theorem upper_11_142 : Upper (oddPrimorial 11) 142 61 :=
  upper_step 10 31 142 61 0
    (by decide) prime_10 upper_10_142 lower_10_4

theorem upper_12_142 : Upper (oddPrimorial 12) 142 61 :=
  upper_step 11 37 142 61 0
    (by decide) prime_11 upper_11_142 lower_11_3

theorem upper_13_142 : Upper (oddPrimorial 13) 142 61 :=
  upper_step 12 41 142 61 0
    (by decide) prime_12 upper_12_142 lower_12_3

theorem upper_14_142 : Upper (oddPrimorial 14) 142 61 :=
  upper_step 13 43 142 61 0
    (by decide) prime_13 upper_13_142 lower_13_3

theorem upper_15_142 : Upper (oddPrimorial 15) 142 61 :=
  upper_step 14 47 142 61 0
    (by decide) prime_14 upper_14_142 lower_14_3

theorem upper_16_142 : Upper (oddPrimorial 16) 142 61 :=
  upper_step 15 53 142 61 0
    (by decide) prime_15 upper_15_142 lower_15_2

theorem upper_17_142 : Upper (oddPrimorial 17) 142 61 :=
  upper_step 16 59 142 61 0
    (by decide) prime_16 upper_16_142 lower_16_2

theorem upper_18_142 : Upper (oddPrimorial 18) 142 61 :=
  upper_step 17 61 142 61 0
    (by decide) prime_17 upper_17_142 lower_17_2

theorem upper_19_142 : Upper (oddPrimorial 19) 142 61 :=
  upper_step 18 67 142 61 0
    (by decide) prime_18 upper_18_142 lower_18_2

theorem upper_20_142 : Upper (oddPrimorial 20) 142 61 :=
  upper_step 19 71 142 61 0
    (by decide) prime_19 upper_19_142 lower_19_2

theorem upper_21_142 : Upper (oddPrimorial 21) 142 61 :=
  upper_step 20 73 142 61 0
    (by decide) prime_20 upper_20_142 lower_20_1

theorem upper_22_142 : Upper (oddPrimorial 22) 142 61 :=
  upper_step 21 79 142 61 0
    (by decide) prime_21 upper_21_142 lower_21_1

theorem upper_23_142 : Upper (oddPrimorial 23) 142 61 :=
  upper_step 22 83 142 61 0
    (by decide) prime_22 upper_22_142 lower_22_1

theorem upper_24_142 : Upper (oddPrimorial 24) 142 61 :=
  upper_step 23 89 142 61 0
    (by decide) prime_23 upper_23_142 lower_23_1

theorem upper_25_142 : Upper (oddPrimorial 25) 142 61 :=
  upper_step 24 97 142 61 0
    (by decide) prime_24 upper_24_142 lower_24_1

theorem upper_26_142 : Upper (oddPrimorial 26) 142 61 :=
  upper_step 25 101 142 61 0
    (by decide) prime_25 upper_25_142 lower_25_1

theorem upper_27_142 : Upper (oddPrimorial 27) 142 61 :=
  upper_step 26 103 142 61 0
    (by decide) prime_26 upper_26_142 lower_26_1

theorem upper_28_142 : Upper (oddPrimorial 28) 142 61 :=
  upper_step 27 107 142 61 0
    (by decide) prime_27 upper_27_142 lower_27_1

theorem upper_29_142 : Upper (oddPrimorial 29) 142 61 :=
  upper_step 28 109 142 61 0
    (by decide) prime_28 upper_28_142 lower_28_1

theorem upper_30_142 : Upper (oddPrimorial 30) 142 61 :=
  upper_step 29 113 142 61 0
    (by decide) prime_29 upper_29_142 lower_29_1

theorem upper_31_142 : Upper (oddPrimorial 31) 142 61 :=
  upper_step 30 127 142 61 0
    (by decide) prime_30 upper_30_142 lower_30_1

theorem upper_32_142 : Upper (oddPrimorial 32) 142 61 :=
  upper_step 31 131 142 61 0
    (by decide) prime_31 upper_31_142 lower_31_1

theorem upper_33_142 : Upper (oddPrimorial 33) 142 61 :=
  upper_step 32 137 142 61 0
    (by decide) prime_32 upper_32_142 lower_32_1

theorem upper_34_142 : Upper (oddPrimorial 34) 142 61 :=
  upper_step 33 139 142 61 0
    (by decide) prime_33 upper_33_142 lower_33_1

theorem upper_111_142 : Upper (oddPrimorial 111) 142 61 :=
  upper_divisor_mono (oddPrimorial_dvd (show 34 ≤ 111 by decide)) upper_34_142

theorem lower_112_86553 : Lower (oddPrimorial 112) 86553 8733 :=
  lower_step 111 613 86553 8794 61
    (by decide) prime_111 lower_111_86553 upper_111_142

theorem upper_6_141 : Upper (oddPrimorial 6) 141 59 :=
  upper_base 141 59 wheel_upper_141

theorem upper_7_141 : Upper (oddPrimorial 7) 141 59 :=
  upper_step 6 17 141 59 0
    (by decide) prime_6 upper_6_141 lower_6_8

theorem upper_8_141 : Upper (oddPrimorial 8) 141 59 :=
  upper_step 7 19 141 59 0
    (by decide) prime_7 upper_7_141 lower_7_7

theorem upper_9_141 : Upper (oddPrimorial 9) 141 59 :=
  upper_step 8 23 141 59 0
    (by decide) prime_8 upper_8_141 lower_8_6

theorem upper_10_141 : Upper (oddPrimorial 10) 141 59 :=
  upper_step 9 29 141 59 0
    (by decide) prime_9 upper_9_141 lower_9_4

theorem upper_11_141 : Upper (oddPrimorial 11) 141 59 :=
  upper_step 10 31 141 59 0
    (by decide) prime_10 upper_10_141 lower_10_4

theorem upper_12_141 : Upper (oddPrimorial 12) 141 59 :=
  upper_step 11 37 141 59 0
    (by decide) prime_11 upper_11_141 lower_11_3

theorem upper_13_141 : Upper (oddPrimorial 13) 141 59 :=
  upper_step 12 41 141 59 0
    (by decide) prime_12 upper_12_141 lower_12_3

theorem upper_14_141 : Upper (oddPrimorial 14) 141 59 :=
  upper_step 13 43 141 59 0
    (by decide) prime_13 upper_13_141 lower_13_3

theorem upper_15_141 : Upper (oddPrimorial 15) 141 59 :=
  upper_step 14 47 141 59 0
    (by decide) prime_14 upper_14_141 lower_14_3

theorem upper_16_141 : Upper (oddPrimorial 16) 141 59 :=
  upper_step 15 53 141 59 0
    (by decide) prime_15 upper_15_141 lower_15_2

theorem upper_17_141 : Upper (oddPrimorial 17) 141 59 :=
  upper_step 16 59 141 59 0
    (by decide) prime_16 upper_16_141 lower_16_2

theorem upper_18_141 : Upper (oddPrimorial 18) 141 59 :=
  upper_step 17 61 141 59 0
    (by decide) prime_17 upper_17_141 lower_17_2

theorem upper_19_141 : Upper (oddPrimorial 19) 141 59 :=
  upper_step 18 67 141 59 0
    (by decide) prime_18 upper_18_141 lower_18_2

theorem lower_19_1 : Lower (oddPrimorial 19) 1 0 :=
  lower_trivial _ _

theorem upper_20_141 : Upper (oddPrimorial 20) 141 59 :=
  upper_step 19 71 141 59 0
    (by decide) prime_19 upper_19_141 lower_19_1

theorem upper_21_141 : Upper (oddPrimorial 21) 141 59 :=
  upper_step 20 73 141 59 0
    (by decide) prime_20 upper_20_141 lower_20_1

theorem upper_22_141 : Upper (oddPrimorial 22) 141 59 :=
  upper_step 21 79 141 59 0
    (by decide) prime_21 upper_21_141 lower_21_1

theorem upper_23_141 : Upper (oddPrimorial 23) 141 59 :=
  upper_step 22 83 141 59 0
    (by decide) prime_22 upper_22_141 lower_22_1

theorem upper_24_141 : Upper (oddPrimorial 24) 141 59 :=
  upper_step 23 89 141 59 0
    (by decide) prime_23 upper_23_141 lower_23_1

theorem upper_25_141 : Upper (oddPrimorial 25) 141 59 :=
  upper_step 24 97 141 59 0
    (by decide) prime_24 upper_24_141 lower_24_1

theorem upper_26_141 : Upper (oddPrimorial 26) 141 59 :=
  upper_step 25 101 141 59 0
    (by decide) prime_25 upper_25_141 lower_25_1

theorem upper_27_141 : Upper (oddPrimorial 27) 141 59 :=
  upper_step 26 103 141 59 0
    (by decide) prime_26 upper_26_141 lower_26_1

theorem upper_28_141 : Upper (oddPrimorial 28) 141 59 :=
  upper_step 27 107 141 59 0
    (by decide) prime_27 upper_27_141 lower_27_1

theorem upper_29_141 : Upper (oddPrimorial 29) 141 59 :=
  upper_step 28 109 141 59 0
    (by decide) prime_28 upper_28_141 lower_28_1

theorem upper_30_141 : Upper (oddPrimorial 30) 141 59 :=
  upper_step 29 113 141 59 0
    (by decide) prime_29 upper_29_141 lower_29_1

theorem upper_31_141 : Upper (oddPrimorial 31) 141 59 :=
  upper_step 30 127 141 59 0
    (by decide) prime_30 upper_30_141 lower_30_1

theorem upper_32_141 : Upper (oddPrimorial 32) 141 59 :=
  upper_step 31 131 141 59 0
    (by decide) prime_31 upper_31_141 lower_31_1

theorem upper_33_141 : Upper (oddPrimorial 33) 141 59 :=
  upper_step 32 137 141 59 0
    (by decide) prime_32 upper_32_141 lower_32_1

theorem upper_34_141 : Upper (oddPrimorial 34) 141 59 :=
  upper_step 33 139 141 59 0
    (by decide) prime_33 upper_33_141 lower_33_1

theorem upper_112_141 : Upper (oddPrimorial 112) 141 59 :=
  upper_divisor_mono (oddPrimorial_dvd (show 34 ≤ 112 by decide)) upper_34_141

theorem lower_113_86553 : Lower (oddPrimorial 113) 86553 8674 :=
  lower_step 112 617 86553 8733 59
    (by decide) prime_112 lower_112_86553 upper_112_141

theorem upper_6_140 : Upper (oddPrimorial 6) 140 60 :=
  upper_base 140 60 wheel_upper_140

theorem upper_7_140 : Upper (oddPrimorial 7) 140 60 :=
  upper_step 6 17 140 60 0
    (by decide) prime_6 upper_6_140 lower_6_8

theorem upper_8_140 : Upper (oddPrimorial 8) 140 60 :=
  upper_step 7 19 140 60 0
    (by decide) prime_7 upper_7_140 lower_7_7

theorem upper_9_140 : Upper (oddPrimorial 9) 140 60 :=
  upper_step 8 23 140 60 0
    (by decide) prime_8 upper_8_140 lower_8_6

theorem upper_10_140 : Upper (oddPrimorial 10) 140 60 :=
  upper_step 9 29 140 60 0
    (by decide) prime_9 upper_9_140 lower_9_4

theorem upper_11_140 : Upper (oddPrimorial 11) 140 60 :=
  upper_step 10 31 140 60 0
    (by decide) prime_10 upper_10_140 lower_10_4

theorem upper_12_140 : Upper (oddPrimorial 12) 140 60 :=
  upper_step 11 37 140 60 0
    (by decide) prime_11 upper_11_140 lower_11_3

theorem upper_13_140 : Upper (oddPrimorial 13) 140 60 :=
  upper_step 12 41 140 60 0
    (by decide) prime_12 upper_12_140 lower_12_3

theorem upper_14_140 : Upper (oddPrimorial 14) 140 60 :=
  upper_step 13 43 140 60 0
    (by decide) prime_13 upper_13_140 lower_13_3

theorem lower_14_2 : Lower (oddPrimorial 14) 2 0 :=
  lower_trivial _ _

theorem upper_15_140 : Upper (oddPrimorial 15) 140 60 :=
  upper_step 14 47 140 60 0
    (by decide) prime_14 upper_14_140 lower_14_2

theorem upper_16_140 : Upper (oddPrimorial 16) 140 60 :=
  upper_step 15 53 140 60 0
    (by decide) prime_15 upper_15_140 lower_15_2

theorem upper_17_140 : Upper (oddPrimorial 17) 140 60 :=
  upper_step 16 59 140 60 0
    (by decide) prime_16 upper_16_140 lower_16_2

theorem upper_18_140 : Upper (oddPrimorial 18) 140 60 :=
  upper_step 17 61 140 60 0
    (by decide) prime_17 upper_17_140 lower_17_2

theorem upper_19_140 : Upper (oddPrimorial 19) 140 60 :=
  upper_step 18 67 140 60 0
    (by decide) prime_18 upper_18_140 lower_18_2

theorem upper_20_140 : Upper (oddPrimorial 20) 140 60 :=
  upper_step 19 71 140 60 0
    (by decide) prime_19 upper_19_140 lower_19_1

theorem upper_21_140 : Upper (oddPrimorial 21) 140 60 :=
  upper_step 20 73 140 60 0
    (by decide) prime_20 upper_20_140 lower_20_1

theorem upper_22_140 : Upper (oddPrimorial 22) 140 60 :=
  upper_step 21 79 140 60 0
    (by decide) prime_21 upper_21_140 lower_21_1

theorem upper_23_140 : Upper (oddPrimorial 23) 140 60 :=
  upper_step 22 83 140 60 0
    (by decide) prime_22 upper_22_140 lower_22_1

theorem upper_24_140 : Upper (oddPrimorial 24) 140 60 :=
  upper_step 23 89 140 60 0
    (by decide) prime_23 upper_23_140 lower_23_1

theorem upper_25_140 : Upper (oddPrimorial 25) 140 60 :=
  upper_step 24 97 140 60 0
    (by decide) prime_24 upper_24_140 lower_24_1

theorem upper_26_140 : Upper (oddPrimorial 26) 140 60 :=
  upper_step 25 101 140 60 0
    (by decide) prime_25 upper_25_140 lower_25_1

theorem upper_27_140 : Upper (oddPrimorial 27) 140 60 :=
  upper_step 26 103 140 60 0
    (by decide) prime_26 upper_26_140 lower_26_1

theorem upper_28_140 : Upper (oddPrimorial 28) 140 60 :=
  upper_step 27 107 140 60 0
    (by decide) prime_27 upper_27_140 lower_27_1

theorem upper_29_140 : Upper (oddPrimorial 29) 140 60 :=
  upper_step 28 109 140 60 0
    (by decide) prime_28 upper_28_140 lower_28_1

theorem upper_30_140 : Upper (oddPrimorial 30) 140 60 :=
  upper_step 29 113 140 60 0
    (by decide) prime_29 upper_29_140 lower_29_1

theorem upper_31_140 : Upper (oddPrimorial 31) 140 60 :=
  upper_step 30 127 140 60 0
    (by decide) prime_30 upper_30_140 lower_30_1

theorem upper_32_140 : Upper (oddPrimorial 32) 140 60 :=
  upper_step 31 131 140 60 0
    (by decide) prime_31 upper_31_140 lower_31_1

theorem upper_33_140 : Upper (oddPrimorial 33) 140 60 :=
  upper_step 32 137 140 60 0
    (by decide) prime_32 upper_32_140 lower_32_1

theorem upper_34_140 : Upper (oddPrimorial 34) 140 60 :=
  upper_step 33 139 140 60 0
    (by decide) prime_33 upper_33_140 lower_33_1

theorem upper_113_140 : Upper (oddPrimorial 113) 140 60 :=
  upper_divisor_mono (oddPrimorial_dvd (show 34 ≤ 113 by decide)) upper_34_140

theorem lower_114_86553 : Lower (oddPrimorial 114) 86553 8614 :=
  lower_step 113 619 86553 8674 60
    (by decide) prime_113 lower_113_86553 upper_113_140

theorem upper_6_138 : Upper (oddPrimorial 6) 138 59 :=
  upper_base 138 59 wheel_upper_138

theorem upper_7_138 : Upper (oddPrimorial 7) 138 59 :=
  upper_step 6 17 138 59 0
    (by decide) prime_6 upper_6_138 lower_6_8

theorem upper_8_138 : Upper (oddPrimorial 8) 138 59 :=
  upper_step 7 19 138 59 0
    (by decide) prime_7 upper_7_138 lower_7_7

theorem upper_9_138 : Upper (oddPrimorial 9) 138 59 :=
  upper_step 8 23 138 59 0
    (by decide) prime_8 upper_8_138 lower_8_6

theorem upper_10_138 : Upper (oddPrimorial 10) 138 59 :=
  upper_step 9 29 138 59 0
    (by decide) prime_9 upper_9_138 lower_9_4

theorem upper_11_138 : Upper (oddPrimorial 11) 138 59 :=
  upper_step 10 31 138 59 0
    (by decide) prime_10 upper_10_138 lower_10_4

theorem upper_12_138 : Upper (oddPrimorial 12) 138 59 :=
  upper_step 11 37 138 59 0
    (by decide) prime_11 upper_11_138 lower_11_3

theorem upper_13_138 : Upper (oddPrimorial 13) 138 59 :=
  upper_step 12 41 138 59 0
    (by decide) prime_12 upper_12_138 lower_12_3

theorem upper_14_138 : Upper (oddPrimorial 14) 138 59 :=
  upper_step 13 43 138 59 0
    (by decide) prime_13 upper_13_138 lower_13_3

theorem upper_15_138 : Upper (oddPrimorial 15) 138 59 :=
  upper_step 14 47 138 59 0
    (by decide) prime_14 upper_14_138 lower_14_2

theorem upper_16_138 : Upper (oddPrimorial 16) 138 59 :=
  upper_step 15 53 138 59 0
    (by decide) prime_15 upper_15_138 lower_15_2

theorem upper_17_138 : Upper (oddPrimorial 17) 138 59 :=
  upper_step 16 59 138 59 0
    (by decide) prime_16 upper_16_138 lower_16_2

theorem upper_18_138 : Upper (oddPrimorial 18) 138 59 :=
  upper_step 17 61 138 59 0
    (by decide) prime_17 upper_17_138 lower_17_2

theorem upper_19_138 : Upper (oddPrimorial 19) 138 59 :=
  upper_step 18 67 138 59 0
    (by decide) prime_18 upper_18_138 lower_18_2

theorem upper_20_138 : Upper (oddPrimorial 20) 138 59 :=
  upper_step 19 71 138 59 0
    (by decide) prime_19 upper_19_138 lower_19_1

theorem upper_21_138 : Upper (oddPrimorial 21) 138 59 :=
  upper_step 20 73 138 59 0
    (by decide) prime_20 upper_20_138 lower_20_1

theorem upper_22_138 : Upper (oddPrimorial 22) 138 59 :=
  upper_step 21 79 138 59 0
    (by decide) prime_21 upper_21_138 lower_21_1

theorem upper_23_138 : Upper (oddPrimorial 23) 138 59 :=
  upper_step 22 83 138 59 0
    (by decide) prime_22 upper_22_138 lower_22_1

theorem upper_24_138 : Upper (oddPrimorial 24) 138 59 :=
  upper_step 23 89 138 59 0
    (by decide) prime_23 upper_23_138 lower_23_1

theorem upper_25_138 : Upper (oddPrimorial 25) 138 59 :=
  upper_step 24 97 138 59 0
    (by decide) prime_24 upper_24_138 lower_24_1

theorem upper_26_138 : Upper (oddPrimorial 26) 138 59 :=
  upper_step 25 101 138 59 0
    (by decide) prime_25 upper_25_138 lower_25_1

theorem upper_27_138 : Upper (oddPrimorial 27) 138 59 :=
  upper_step 26 103 138 59 0
    (by decide) prime_26 upper_26_138 lower_26_1

theorem upper_28_138 : Upper (oddPrimorial 28) 138 59 :=
  upper_step 27 107 138 59 0
    (by decide) prime_27 upper_27_138 lower_27_1

theorem upper_29_138 : Upper (oddPrimorial 29) 138 59 :=
  upper_step 28 109 138 59 0
    (by decide) prime_28 upper_28_138 lower_28_1

theorem upper_30_138 : Upper (oddPrimorial 30) 138 59 :=
  upper_step 29 113 138 59 0
    (by decide) prime_29 upper_29_138 lower_29_1

theorem upper_31_138 : Upper (oddPrimorial 31) 138 59 :=
  upper_step 30 127 138 59 0
    (by decide) prime_30 upper_30_138 lower_30_1

theorem upper_32_138 : Upper (oddPrimorial 32) 138 59 :=
  upper_step 31 131 138 59 0
    (by decide) prime_31 upper_31_138 lower_31_1

theorem upper_33_138 : Upper (oddPrimorial 33) 138 59 :=
  upper_step 32 137 138 59 0
    (by decide) prime_32 upper_32_138 lower_32_1

theorem upper_114_138 : Upper (oddPrimorial 114) 138 59 :=
  upper_divisor_mono (oddPrimorial_dvd (show 33 ≤ 114 by decide)) upper_33_138

theorem lower_115_86553 : Lower (oddPrimorial 115) 86553 8555 :=
  lower_step 114 631 86553 8614 59
    (by decide) prime_114 lower_114_86553 upper_114_138

theorem upper_6_136 : Upper (oddPrimorial 6) 136 58 :=
  upper_base 136 58 wheel_upper_136

theorem upper_7_136 : Upper (oddPrimorial 7) 136 58 :=
  upper_step 6 17 136 58 0
    (by decide) prime_6 upper_6_136 lower_6_8

theorem upper_8_136 : Upper (oddPrimorial 8) 136 58 :=
  upper_step 7 19 136 58 0
    (by decide) prime_7 upper_7_136 lower_7_7

theorem lower_8_5 : Lower (oddPrimorial 8) 5 0 :=
  lower_trivial _ _

theorem upper_9_136 : Upper (oddPrimorial 9) 136 58 :=
  upper_step 8 23 136 58 0
    (by decide) prime_8 upper_8_136 lower_8_5

theorem upper_10_136 : Upper (oddPrimorial 10) 136 58 :=
  upper_step 9 29 136 58 0
    (by decide) prime_9 upper_9_136 lower_9_4

theorem upper_11_136 : Upper (oddPrimorial 11) 136 58 :=
  upper_step 10 31 136 58 0
    (by decide) prime_10 upper_10_136 lower_10_4

theorem upper_12_136 : Upper (oddPrimorial 12) 136 58 :=
  upper_step 11 37 136 58 0
    (by decide) prime_11 upper_11_136 lower_11_3

theorem upper_13_136 : Upper (oddPrimorial 13) 136 58 :=
  upper_step 12 41 136 58 0
    (by decide) prime_12 upper_12_136 lower_12_3

theorem upper_14_136 : Upper (oddPrimorial 14) 136 58 :=
  upper_step 13 43 136 58 0
    (by decide) prime_13 upper_13_136 lower_13_3

theorem upper_15_136 : Upper (oddPrimorial 15) 136 58 :=
  upper_step 14 47 136 58 0
    (by decide) prime_14 upper_14_136 lower_14_2

theorem upper_16_136 : Upper (oddPrimorial 16) 136 58 :=
  upper_step 15 53 136 58 0
    (by decide) prime_15 upper_15_136 lower_15_2

theorem upper_17_136 : Upper (oddPrimorial 17) 136 58 :=
  upper_step 16 59 136 58 0
    (by decide) prime_16 upper_16_136 lower_16_2

theorem upper_18_136 : Upper (oddPrimorial 18) 136 58 :=
  upper_step 17 61 136 58 0
    (by decide) prime_17 upper_17_136 lower_17_2

theorem upper_19_136 : Upper (oddPrimorial 19) 136 58 :=
  upper_step 18 67 136 58 0
    (by decide) prime_18 upper_18_136 lower_18_2

theorem upper_20_136 : Upper (oddPrimorial 20) 136 58 :=
  upper_step 19 71 136 58 0
    (by decide) prime_19 upper_19_136 lower_19_1

theorem upper_21_136 : Upper (oddPrimorial 21) 136 58 :=
  upper_step 20 73 136 58 0
    (by decide) prime_20 upper_20_136 lower_20_1

theorem upper_22_136 : Upper (oddPrimorial 22) 136 58 :=
  upper_step 21 79 136 58 0
    (by decide) prime_21 upper_21_136 lower_21_1

theorem upper_23_136 : Upper (oddPrimorial 23) 136 58 :=
  upper_step 22 83 136 58 0
    (by decide) prime_22 upper_22_136 lower_22_1

theorem upper_24_136 : Upper (oddPrimorial 24) 136 58 :=
  upper_step 23 89 136 58 0
    (by decide) prime_23 upper_23_136 lower_23_1

theorem upper_25_136 : Upper (oddPrimorial 25) 136 58 :=
  upper_step 24 97 136 58 0
    (by decide) prime_24 upper_24_136 lower_24_1

theorem upper_26_136 : Upper (oddPrimorial 26) 136 58 :=
  upper_step 25 101 136 58 0
    (by decide) prime_25 upper_25_136 lower_25_1

theorem upper_27_136 : Upper (oddPrimorial 27) 136 58 :=
  upper_step 26 103 136 58 0
    (by decide) prime_26 upper_26_136 lower_26_1

theorem upper_28_136 : Upper (oddPrimorial 28) 136 58 :=
  upper_step 27 107 136 58 0
    (by decide) prime_27 upper_27_136 lower_27_1

theorem upper_29_136 : Upper (oddPrimorial 29) 136 58 :=
  upper_step 28 109 136 58 0
    (by decide) prime_28 upper_28_136 lower_28_1

theorem upper_30_136 : Upper (oddPrimorial 30) 136 58 :=
  upper_step 29 113 136 58 0
    (by decide) prime_29 upper_29_136 lower_29_1

theorem upper_31_136 : Upper (oddPrimorial 31) 136 58 :=
  upper_step 30 127 136 58 0
    (by decide) prime_30 upper_30_136 lower_30_1

theorem upper_32_136 : Upper (oddPrimorial 32) 136 58 :=
  upper_step 31 131 136 58 0
    (by decide) prime_31 upper_31_136 lower_31_1

theorem upper_115_136 : Upper (oddPrimorial 115) 136 58 :=
  upper_divisor_mono (oddPrimorial_dvd (show 32 ≤ 115 by decide)) upper_32_136

theorem lower_116_86553 : Lower (oddPrimorial 116) 86553 8497 :=
  lower_step 115 641 86553 8555 58
    (by decide) prime_115 lower_115_86553 upper_115_136

theorem upper_6_135 : Upper (oddPrimorial 6) 135 57 :=
  upper_base 135 57 wheel_upper_135

theorem lower_6_7 : Lower (oddPrimorial 6) 7 0 :=
  lower_trivial _ _

end JacobsthalH434
