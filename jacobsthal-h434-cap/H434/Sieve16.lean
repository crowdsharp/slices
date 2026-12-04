import H434.Sieve15


namespace JacobsthalH434
open JacobsthalFormal

theorem upper_30_160 : Upper (oddPrimorial 30) 160 67 :=
  upper_step 29 113 160 67 0
    (by decide) prime_29 upper_29_160 lower_29_1

theorem upper_31_160 : Upper (oddPrimorial 31) 160 67 :=
  upper_step 30 127 160 67 0
    (by decide) prime_30 upper_30_160 lower_30_1

theorem upper_32_160 : Upper (oddPrimorial 32) 160 67 :=
  upper_step 31 131 160 67 0
    (by decide) prime_31 upper_31_160 lower_31_1

theorem upper_33_160 : Upper (oddPrimorial 33) 160 67 :=
  upper_step 32 137 160 67 0
    (by decide) prime_32 upper_32_160 lower_32_1

theorem upper_34_160 : Upper (oddPrimorial 34) 160 67 :=
  upper_step 33 139 160 67 0
    (by decide) prime_33 upper_33_160 lower_33_1

theorem upper_35_160 : Upper (oddPrimorial 35) 160 67 :=
  upper_step 34 149 160 67 0
    (by decide) prime_34 upper_34_160 lower_34_1

theorem upper_36_160 : Upper (oddPrimorial 36) 160 67 :=
  upper_step 35 151 160 67 0
    (by decide) prime_35 upper_35_160 lower_35_1

theorem upper_37_160 : Upper (oddPrimorial 37) 160 67 :=
  upper_step 36 157 160 67 0
    (by decide) prime_36 upper_36_160 lower_36_1

theorem upper_99_160 : Upper (oddPrimorial 99) 160 67 :=
  upper_divisor_mono (oddPrimorial_dvd (show 37 ≤ 99 by decide)) upper_37_160

theorem lower_100_86553 : Lower (oddPrimorial 100) 86553 9495 :=
  lower_step 99 541 86553 9562 67
    (by decide) prime_99 lower_99_86553 upper_99_160

theorem upper_6_159 : Upper (oddPrimorial 6) 159 67 :=
  upper_base 159 67 wheel_upper_159

theorem upper_7_159 : Upper (oddPrimorial 7) 159 67 :=
  upper_step 6 17 159 67 0
    (by decide) prime_6 upper_6_159 lower_6_9

theorem upper_8_159 : Upper (oddPrimorial 8) 159 67 :=
  upper_step 7 19 159 67 0
    (by decide) prime_7 upper_7_159 lower_7_8

theorem upper_9_159 : Upper (oddPrimorial 9) 159 67 :=
  upper_step 8 23 159 67 0
    (by decide) prime_8 upper_8_159 lower_8_6

theorem upper_10_159 : Upper (oddPrimorial 10) 159 67 :=
  upper_step 9 29 159 67 0
    (by decide) prime_9 upper_9_159 lower_9_5

theorem upper_11_159 : Upper (oddPrimorial 11) 159 67 :=
  upper_step 10 31 159 67 0
    (by decide) prime_10 upper_10_159 lower_10_5

theorem upper_12_159 : Upper (oddPrimorial 12) 159 67 :=
  upper_step 11 37 159 67 0
    (by decide) prime_11 upper_11_159 lower_11_4

theorem upper_13_159 : Upper (oddPrimorial 13) 159 67 :=
  upper_step 12 41 159 67 0
    (by decide) prime_12 upper_12_159 lower_12_3

theorem upper_14_159 : Upper (oddPrimorial 14) 159 67 :=
  upper_step 13 43 159 67 0
    (by decide) prime_13 upper_13_159 lower_13_3

theorem upper_15_159 : Upper (oddPrimorial 15) 159 67 :=
  upper_step 14 47 159 67 0
    (by decide) prime_14 upper_14_159 lower_14_3

theorem upper_16_159 : Upper (oddPrimorial 16) 159 67 :=
  upper_step 15 53 159 67 0
    (by decide) prime_15 upper_15_159 lower_15_3

theorem upper_17_159 : Upper (oddPrimorial 17) 159 67 :=
  upper_step 16 59 159 67 0
    (by decide) prime_16 upper_16_159 lower_16_2

theorem upper_18_159 : Upper (oddPrimorial 18) 159 67 :=
  upper_step 17 61 159 67 0
    (by decide) prime_17 upper_17_159 lower_17_2

theorem upper_19_159 : Upper (oddPrimorial 19) 159 67 :=
  upper_step 18 67 159 67 0
    (by decide) prime_18 upper_18_159 lower_18_2

theorem upper_20_159 : Upper (oddPrimorial 20) 159 67 :=
  upper_step 19 71 159 67 0
    (by decide) prime_19 upper_19_159 lower_19_2

theorem upper_21_159 : Upper (oddPrimorial 21) 159 67 :=
  upper_step 20 73 159 67 0
    (by decide) prime_20 upper_20_159 lower_20_2

theorem upper_22_159 : Upper (oddPrimorial 22) 159 67 :=
  upper_step 21 79 159 67 0
    (by decide) prime_21 upper_21_159 lower_21_2

theorem upper_23_159 : Upper (oddPrimorial 23) 159 67 :=
  upper_step 22 83 159 67 0
    (by decide) prime_22 upper_22_159 lower_22_1

theorem upper_24_159 : Upper (oddPrimorial 24) 159 67 :=
  upper_step 23 89 159 67 0
    (by decide) prime_23 upper_23_159 lower_23_1

theorem upper_25_159 : Upper (oddPrimorial 25) 159 67 :=
  upper_step 24 97 159 67 0
    (by decide) prime_24 upper_24_159 lower_24_1

theorem upper_26_159 : Upper (oddPrimorial 26) 159 67 :=
  upper_step 25 101 159 67 0
    (by decide) prime_25 upper_25_159 lower_25_1

theorem upper_27_159 : Upper (oddPrimorial 27) 159 67 :=
  upper_step 26 103 159 67 0
    (by decide) prime_26 upper_26_159 lower_26_1

theorem upper_28_159 : Upper (oddPrimorial 28) 159 67 :=
  upper_step 27 107 159 67 0
    (by decide) prime_27 upper_27_159 lower_27_1

theorem upper_29_159 : Upper (oddPrimorial 29) 159 67 :=
  upper_step 28 109 159 67 0
    (by decide) prime_28 upper_28_159 lower_28_1

theorem upper_30_159 : Upper (oddPrimorial 30) 159 67 :=
  upper_step 29 113 159 67 0
    (by decide) prime_29 upper_29_159 lower_29_1

theorem upper_31_159 : Upper (oddPrimorial 31) 159 67 :=
  upper_step 30 127 159 67 0
    (by decide) prime_30 upper_30_159 lower_30_1

theorem upper_32_159 : Upper (oddPrimorial 32) 159 67 :=
  upper_step 31 131 159 67 0
    (by decide) prime_31 upper_31_159 lower_31_1

theorem upper_33_159 : Upper (oddPrimorial 33) 159 67 :=
  upper_step 32 137 159 67 0
    (by decide) prime_32 upper_32_159 lower_32_1

theorem upper_34_159 : Upper (oddPrimorial 34) 159 67 :=
  upper_step 33 139 159 67 0
    (by decide) prime_33 upper_33_159 lower_33_1

theorem upper_35_159 : Upper (oddPrimorial 35) 159 67 :=
  upper_step 34 149 159 67 0
    (by decide) prime_34 upper_34_159 lower_34_1

theorem upper_36_159 : Upper (oddPrimorial 36) 159 67 :=
  upper_step 35 151 159 67 0
    (by decide) prime_35 upper_35_159 lower_35_1

theorem upper_37_159 : Upper (oddPrimorial 37) 159 67 :=
  upper_step 36 157 159 67 0
    (by decide) prime_36 upper_36_159 lower_36_1

theorem upper_100_159 : Upper (oddPrimorial 100) 159 67 :=
  upper_divisor_mono (oddPrimorial_dvd (show 37 ≤ 100 by decide)) upper_37_159

theorem lower_101_86553 : Lower (oddPrimorial 101) 86553 9428 :=
  lower_step 100 547 86553 9495 67
    (by decide) prime_100 lower_100_86553 upper_100_159

theorem upper_6_156 : Upper (oddPrimorial 6) 156 66 :=
  upper_base 156 66 wheel_upper_156

theorem upper_7_156 : Upper (oddPrimorial 7) 156 66 :=
  upper_step 6 17 156 66 0
    (by decide) prime_6 upper_6_156 lower_6_9

theorem upper_8_156 : Upper (oddPrimorial 8) 156 66 :=
  upper_step 7 19 156 66 0
    (by decide) prime_7 upper_7_156 lower_7_8

theorem upper_9_156 : Upper (oddPrimorial 9) 156 66 :=
  upper_step 8 23 156 66 0
    (by decide) prime_8 upper_8_156 lower_8_6

theorem upper_10_156 : Upper (oddPrimorial 10) 156 66 :=
  upper_step 9 29 156 66 0
    (by decide) prime_9 upper_9_156 lower_9_5

theorem upper_11_156 : Upper (oddPrimorial 11) 156 66 :=
  upper_step 10 31 156 66 0
    (by decide) prime_10 upper_10_156 lower_10_5

theorem upper_12_156 : Upper (oddPrimorial 12) 156 66 :=
  upper_step 11 37 156 66 0
    (by decide) prime_11 upper_11_156 lower_11_4

theorem upper_13_156 : Upper (oddPrimorial 13) 156 66 :=
  upper_step 12 41 156 66 0
    (by decide) prime_12 upper_12_156 lower_12_3

theorem upper_14_156 : Upper (oddPrimorial 14) 156 66 :=
  upper_step 13 43 156 66 0
    (by decide) prime_13 upper_13_156 lower_13_3

theorem upper_15_156 : Upper (oddPrimorial 15) 156 66 :=
  upper_step 14 47 156 66 0
    (by decide) prime_14 upper_14_156 lower_14_3

theorem lower_15_2 : Lower (oddPrimorial 15) 2 0 :=
  lower_trivial _ _

theorem upper_16_156 : Upper (oddPrimorial 16) 156 66 :=
  upper_step 15 53 156 66 0
    (by decide) prime_15 upper_15_156 lower_15_2

theorem upper_17_156 : Upper (oddPrimorial 17) 156 66 :=
  upper_step 16 59 156 66 0
    (by decide) prime_16 upper_16_156 lower_16_2

theorem upper_18_156 : Upper (oddPrimorial 18) 156 66 :=
  upper_step 17 61 156 66 0
    (by decide) prime_17 upper_17_156 lower_17_2

theorem upper_19_156 : Upper (oddPrimorial 19) 156 66 :=
  upper_step 18 67 156 66 0
    (by decide) prime_18 upper_18_156 lower_18_2

theorem upper_20_156 : Upper (oddPrimorial 20) 156 66 :=
  upper_step 19 71 156 66 0
    (by decide) prime_19 upper_19_156 lower_19_2

theorem upper_21_156 : Upper (oddPrimorial 21) 156 66 :=
  upper_step 20 73 156 66 0
    (by decide) prime_20 upper_20_156 lower_20_2

theorem lower_21_1 : Lower (oddPrimorial 21) 1 0 :=
  lower_trivial _ _

theorem upper_22_156 : Upper (oddPrimorial 22) 156 66 :=
  upper_step 21 79 156 66 0
    (by decide) prime_21 upper_21_156 lower_21_1

theorem upper_23_156 : Upper (oddPrimorial 23) 156 66 :=
  upper_step 22 83 156 66 0
    (by decide) prime_22 upper_22_156 lower_22_1

theorem upper_24_156 : Upper (oddPrimorial 24) 156 66 :=
  upper_step 23 89 156 66 0
    (by decide) prime_23 upper_23_156 lower_23_1

theorem upper_25_156 : Upper (oddPrimorial 25) 156 66 :=
  upper_step 24 97 156 66 0
    (by decide) prime_24 upper_24_156 lower_24_1

theorem upper_26_156 : Upper (oddPrimorial 26) 156 66 :=
  upper_step 25 101 156 66 0
    (by decide) prime_25 upper_25_156 lower_25_1

theorem upper_27_156 : Upper (oddPrimorial 27) 156 66 :=
  upper_step 26 103 156 66 0
    (by decide) prime_26 upper_26_156 lower_26_1

theorem upper_28_156 : Upper (oddPrimorial 28) 156 66 :=
  upper_step 27 107 156 66 0
    (by decide) prime_27 upper_27_156 lower_27_1

theorem upper_29_156 : Upper (oddPrimorial 29) 156 66 :=
  upper_step 28 109 156 66 0
    (by decide) prime_28 upper_28_156 lower_28_1

theorem upper_30_156 : Upper (oddPrimorial 30) 156 66 :=
  upper_step 29 113 156 66 0
    (by decide) prime_29 upper_29_156 lower_29_1

theorem upper_31_156 : Upper (oddPrimorial 31) 156 66 :=
  upper_step 30 127 156 66 0
    (by decide) prime_30 upper_30_156 lower_30_1

theorem upper_32_156 : Upper (oddPrimorial 32) 156 66 :=
  upper_step 31 131 156 66 0
    (by decide) prime_31 upper_31_156 lower_31_1

theorem upper_33_156 : Upper (oddPrimorial 33) 156 66 :=
  upper_step 32 137 156 66 0
    (by decide) prime_32 upper_32_156 lower_32_1

theorem upper_34_156 : Upper (oddPrimorial 34) 156 66 :=
  upper_step 33 139 156 66 0
    (by decide) prime_33 upper_33_156 lower_33_1

theorem upper_35_156 : Upper (oddPrimorial 35) 156 66 :=
  upper_step 34 149 156 66 0
    (by decide) prime_34 upper_34_156 lower_34_1

theorem upper_36_156 : Upper (oddPrimorial 36) 156 66 :=
  upper_step 35 151 156 66 0
    (by decide) prime_35 upper_35_156 lower_35_1

theorem upper_101_156 : Upper (oddPrimorial 101) 156 66 :=
  upper_divisor_mono (oddPrimorial_dvd (show 36 ≤ 101 by decide)) upper_36_156

theorem lower_102_86553 : Lower (oddPrimorial 102) 86553 9362 :=
  lower_step 101 557 86553 9428 66
    (by decide) prime_101 lower_101_86553 upper_101_156

theorem upper_6_154 : Upper (oddPrimorial 6) 154 65 :=
  upper_base 154 65 wheel_upper_154

theorem upper_7_154 : Upper (oddPrimorial 7) 154 65 :=
  upper_step 6 17 154 65 0
    (by decide) prime_6 upper_6_154 lower_6_9

theorem upper_8_154 : Upper (oddPrimorial 8) 154 65 :=
  upper_step 7 19 154 65 0
    (by decide) prime_7 upper_7_154 lower_7_8

theorem upper_9_154 : Upper (oddPrimorial 9) 154 65 :=
  upper_step 8 23 154 65 0
    (by decide) prime_8 upper_8_154 lower_8_6

theorem upper_10_154 : Upper (oddPrimorial 10) 154 65 :=
  upper_step 9 29 154 65 0
    (by decide) prime_9 upper_9_154 lower_9_5

theorem lower_10_4 : Lower (oddPrimorial 10) 4 0 :=
  lower_trivial _ _

theorem upper_11_154 : Upper (oddPrimorial 11) 154 65 :=
  upper_step 10 31 154 65 0
    (by decide) prime_10 upper_10_154 lower_10_4

theorem upper_12_154 : Upper (oddPrimorial 12) 154 65 :=
  upper_step 11 37 154 65 0
    (by decide) prime_11 upper_11_154 lower_11_4

theorem upper_13_154 : Upper (oddPrimorial 13) 154 65 :=
  upper_step 12 41 154 65 0
    (by decide) prime_12 upper_12_154 lower_12_3

theorem upper_14_154 : Upper (oddPrimorial 14) 154 65 :=
  upper_step 13 43 154 65 0
    (by decide) prime_13 upper_13_154 lower_13_3

theorem upper_15_154 : Upper (oddPrimorial 15) 154 65 :=
  upper_step 14 47 154 65 0
    (by decide) prime_14 upper_14_154 lower_14_3

theorem upper_16_154 : Upper (oddPrimorial 16) 154 65 :=
  upper_step 15 53 154 65 0
    (by decide) prime_15 upper_15_154 lower_15_2

theorem upper_17_154 : Upper (oddPrimorial 17) 154 65 :=
  upper_step 16 59 154 65 0
    (by decide) prime_16 upper_16_154 lower_16_2

theorem upper_18_154 : Upper (oddPrimorial 18) 154 65 :=
  upper_step 17 61 154 65 0
    (by decide) prime_17 upper_17_154 lower_17_2

theorem upper_19_154 : Upper (oddPrimorial 19) 154 65 :=
  upper_step 18 67 154 65 0
    (by decide) prime_18 upper_18_154 lower_18_2

theorem upper_20_154 : Upper (oddPrimorial 20) 154 65 :=
  upper_step 19 71 154 65 0
    (by decide) prime_19 upper_19_154 lower_19_2

theorem upper_21_154 : Upper (oddPrimorial 21) 154 65 :=
  upper_step 20 73 154 65 0
    (by decide) prime_20 upper_20_154 lower_20_2

theorem upper_22_154 : Upper (oddPrimorial 22) 154 65 :=
  upper_step 21 79 154 65 0
    (by decide) prime_21 upper_21_154 lower_21_1

theorem upper_23_154 : Upper (oddPrimorial 23) 154 65 :=
  upper_step 22 83 154 65 0
    (by decide) prime_22 upper_22_154 lower_22_1

theorem upper_24_154 : Upper (oddPrimorial 24) 154 65 :=
  upper_step 23 89 154 65 0
    (by decide) prime_23 upper_23_154 lower_23_1

theorem upper_25_154 : Upper (oddPrimorial 25) 154 65 :=
  upper_step 24 97 154 65 0
    (by decide) prime_24 upper_24_154 lower_24_1

theorem upper_26_154 : Upper (oddPrimorial 26) 154 65 :=
  upper_step 25 101 154 65 0
    (by decide) prime_25 upper_25_154 lower_25_1

theorem upper_27_154 : Upper (oddPrimorial 27) 154 65 :=
  upper_step 26 103 154 65 0
    (by decide) prime_26 upper_26_154 lower_26_1

theorem upper_28_154 : Upper (oddPrimorial 28) 154 65 :=
  upper_step 27 107 154 65 0
    (by decide) prime_27 upper_27_154 lower_27_1

theorem upper_29_154 : Upper (oddPrimorial 29) 154 65 :=
  upper_step 28 109 154 65 0
    (by decide) prime_28 upper_28_154 lower_28_1

theorem upper_30_154 : Upper (oddPrimorial 30) 154 65 :=
  upper_step 29 113 154 65 0
    (by decide) prime_29 upper_29_154 lower_29_1

theorem upper_31_154 : Upper (oddPrimorial 31) 154 65 :=
  upper_step 30 127 154 65 0
    (by decide) prime_30 upper_30_154 lower_30_1

theorem upper_32_154 : Upper (oddPrimorial 32) 154 65 :=
  upper_step 31 131 154 65 0
    (by decide) prime_31 upper_31_154 lower_31_1

theorem upper_33_154 : Upper (oddPrimorial 33) 154 65 :=
  upper_step 32 137 154 65 0
    (by decide) prime_32 upper_32_154 lower_32_1

theorem upper_34_154 : Upper (oddPrimorial 34) 154 65 :=
  upper_step 33 139 154 65 0
    (by decide) prime_33 upper_33_154 lower_33_1

theorem upper_35_154 : Upper (oddPrimorial 35) 154 65 :=
  upper_step 34 149 154 65 0
    (by decide) prime_34 upper_34_154 lower_34_1

theorem upper_36_154 : Upper (oddPrimorial 36) 154 65 :=
  upper_step 35 151 154 65 0
    (by decide) prime_35 upper_35_154 lower_35_1

theorem upper_102_154 : Upper (oddPrimorial 102) 154 65 :=
  upper_divisor_mono (oddPrimorial_dvd (show 36 ≤ 102 by decide)) upper_36_154

theorem lower_103_86553 : Lower (oddPrimorial 103) 86553 9297 :=
  lower_step 102 563 86553 9362 65
    (by decide) prime_102 lower_102_86553 upper_102_154

theorem upper_6_153 : Upper (oddPrimorial 6) 153 65 :=
  upper_base 153 65 wheel_upper_153

theorem upper_7_153 : Upper (oddPrimorial 7) 153 65 :=
  upper_step 6 17 153 65 0
    (by decide) prime_6 upper_6_153 lower_6_9

theorem upper_8_153 : Upper (oddPrimorial 8) 153 65 :=
  upper_step 7 19 153 65 0
    (by decide) prime_7 upper_7_153 lower_7_8

theorem upper_9_153 : Upper (oddPrimorial 9) 153 65 :=
  upper_step 8 23 153 65 0
    (by decide) prime_8 upper_8_153 lower_8_6

theorem upper_10_153 : Upper (oddPrimorial 10) 153 65 :=
  upper_step 9 29 153 65 0
    (by decide) prime_9 upper_9_153 lower_9_5

theorem upper_11_153 : Upper (oddPrimorial 11) 153 65 :=
  upper_step 10 31 153 65 0
    (by decide) prime_10 upper_10_153 lower_10_4

theorem upper_12_153 : Upper (oddPrimorial 12) 153 65 :=
  upper_step 11 37 153 65 0
    (by decide) prime_11 upper_11_153 lower_11_4

theorem upper_13_153 : Upper (oddPrimorial 13) 153 65 :=
  upper_step 12 41 153 65 0
    (by decide) prime_12 upper_12_153 lower_12_3

theorem upper_14_153 : Upper (oddPrimorial 14) 153 65 :=
  upper_step 13 43 153 65 0
    (by decide) prime_13 upper_13_153 lower_13_3

theorem upper_15_153 : Upper (oddPrimorial 15) 153 65 :=
  upper_step 14 47 153 65 0
    (by decide) prime_14 upper_14_153 lower_14_3

theorem upper_16_153 : Upper (oddPrimorial 16) 153 65 :=
  upper_step 15 53 153 65 0
    (by decide) prime_15 upper_15_153 lower_15_2

theorem upper_17_153 : Upper (oddPrimorial 17) 153 65 :=
  upper_step 16 59 153 65 0
    (by decide) prime_16 upper_16_153 lower_16_2

theorem upper_18_153 : Upper (oddPrimorial 18) 153 65 :=
  upper_step 17 61 153 65 0
    (by decide) prime_17 upper_17_153 lower_17_2

theorem upper_19_153 : Upper (oddPrimorial 19) 153 65 :=
  upper_step 18 67 153 65 0
    (by decide) prime_18 upper_18_153 lower_18_2

theorem upper_20_153 : Upper (oddPrimorial 20) 153 65 :=
  upper_step 19 71 153 65 0
    (by decide) prime_19 upper_19_153 lower_19_2

theorem upper_21_153 : Upper (oddPrimorial 21) 153 65 :=
  upper_step 20 73 153 65 0
    (by decide) prime_20 upper_20_153 lower_20_2

theorem upper_22_153 : Upper (oddPrimorial 22) 153 65 :=
  upper_step 21 79 153 65 0
    (by decide) prime_21 upper_21_153 lower_21_1

theorem upper_23_153 : Upper (oddPrimorial 23) 153 65 :=
  upper_step 22 83 153 65 0
    (by decide) prime_22 upper_22_153 lower_22_1

theorem upper_24_153 : Upper (oddPrimorial 24) 153 65 :=
  upper_step 23 89 153 65 0
    (by decide) prime_23 upper_23_153 lower_23_1

theorem upper_25_153 : Upper (oddPrimorial 25) 153 65 :=
  upper_step 24 97 153 65 0
    (by decide) prime_24 upper_24_153 lower_24_1

theorem upper_26_153 : Upper (oddPrimorial 26) 153 65 :=
  upper_step 25 101 153 65 0
    (by decide) prime_25 upper_25_153 lower_25_1

theorem upper_27_153 : Upper (oddPrimorial 27) 153 65 :=
  upper_step 26 103 153 65 0
    (by decide) prime_26 upper_26_153 lower_26_1

theorem upper_28_153 : Upper (oddPrimorial 28) 153 65 :=
  upper_step 27 107 153 65 0
    (by decide) prime_27 upper_27_153 lower_27_1

theorem upper_29_153 : Upper (oddPrimorial 29) 153 65 :=
  upper_step 28 109 153 65 0
    (by decide) prime_28 upper_28_153 lower_28_1

theorem upper_30_153 : Upper (oddPrimorial 30) 153 65 :=
  upper_step 29 113 153 65 0
    (by decide) prime_29 upper_29_153 lower_29_1

theorem upper_31_153 : Upper (oddPrimorial 31) 153 65 :=
  upper_step 30 127 153 65 0
    (by decide) prime_30 upper_30_153 lower_30_1

theorem upper_32_153 : Upper (oddPrimorial 32) 153 65 :=
  upper_step 31 131 153 65 0
    (by decide) prime_31 upper_31_153 lower_31_1

theorem upper_33_153 : Upper (oddPrimorial 33) 153 65 :=
  upper_step 32 137 153 65 0
    (by decide) prime_32 upper_32_153 lower_32_1

theorem upper_34_153 : Upper (oddPrimorial 34) 153 65 :=
  upper_step 33 139 153 65 0
    (by decide) prime_33 upper_33_153 lower_33_1

theorem upper_35_153 : Upper (oddPrimorial 35) 153 65 :=
  upper_step 34 149 153 65 0
    (by decide) prime_34 upper_34_153 lower_34_1

theorem upper_36_153 : Upper (oddPrimorial 36) 153 65 :=
  upper_step 35 151 153 65 0
    (by decide) prime_35 upper_35_153 lower_35_1

theorem upper_103_153 : Upper (oddPrimorial 103) 153 65 :=
  upper_divisor_mono (oddPrimorial_dvd (show 36 ≤ 103 by decide)) upper_36_153

theorem lower_104_86553 : Lower (oddPrimorial 104) 86553 9232 :=
  lower_step 103 569 86553 9297 65
    (by decide) prime_103 lower_103_86553 upper_103_153

theorem upper_6_152 : Upper (oddPrimorial 6) 152 64 :=
  upper_base 152 64 wheel_upper_152

theorem lower_6_8 : Lower (oddPrimorial 6) 8 0 :=
  lower_trivial _ _

theorem upper_7_152 : Upper (oddPrimorial 7) 152 64 :=
  upper_step 6 17 152 64 0
    (by decide) prime_6 upper_6_152 lower_6_8

theorem upper_8_152 : Upper (oddPrimorial 8) 152 64 :=
  upper_step 7 19 152 64 0
    (by decide) prime_7 upper_7_152 lower_7_8

theorem upper_9_152 : Upper (oddPrimorial 9) 152 64 :=
  upper_step 8 23 152 64 0
    (by decide) prime_8 upper_8_152 lower_8_6

theorem upper_10_152 : Upper (oddPrimorial 10) 152 64 :=
  upper_step 9 29 152 64 0
    (by decide) prime_9 upper_9_152 lower_9_5

theorem upper_11_152 : Upper (oddPrimorial 11) 152 64 :=
  upper_step 10 31 152 64 0
    (by decide) prime_10 upper_10_152 lower_10_4

theorem upper_12_152 : Upper (oddPrimorial 12) 152 64 :=
  upper_step 11 37 152 64 0
    (by decide) prime_11 upper_11_152 lower_11_4

theorem upper_13_152 : Upper (oddPrimorial 13) 152 64 :=
  upper_step 12 41 152 64 0
    (by decide) prime_12 upper_12_152 lower_12_3

theorem upper_14_152 : Upper (oddPrimorial 14) 152 64 :=
  upper_step 13 43 152 64 0
    (by decide) prime_13 upper_13_152 lower_13_3

theorem upper_15_152 : Upper (oddPrimorial 15) 152 64 :=
  upper_step 14 47 152 64 0
    (by decide) prime_14 upper_14_152 lower_14_3

theorem upper_16_152 : Upper (oddPrimorial 16) 152 64 :=
  upper_step 15 53 152 64 0
    (by decide) prime_15 upper_15_152 lower_15_2

theorem upper_17_152 : Upper (oddPrimorial 17) 152 64 :=
  upper_step 16 59 152 64 0
    (by decide) prime_16 upper_16_152 lower_16_2

theorem upper_18_152 : Upper (oddPrimorial 18) 152 64 :=
  upper_step 17 61 152 64 0
    (by decide) prime_17 upper_17_152 lower_17_2

theorem upper_19_152 : Upper (oddPrimorial 19) 152 64 :=
  upper_step 18 67 152 64 0
    (by decide) prime_18 upper_18_152 lower_18_2

theorem upper_20_152 : Upper (oddPrimorial 20) 152 64 :=
  upper_step 19 71 152 64 0
    (by decide) prime_19 upper_19_152 lower_19_2

theorem upper_21_152 : Upper (oddPrimorial 21) 152 64 :=
  upper_step 20 73 152 64 0
    (by decide) prime_20 upper_20_152 lower_20_2

theorem upper_22_152 : Upper (oddPrimorial 22) 152 64 :=
  upper_step 21 79 152 64 0
    (by decide) prime_21 upper_21_152 lower_21_1

theorem upper_23_152 : Upper (oddPrimorial 23) 152 64 :=
  upper_step 22 83 152 64 0
    (by decide) prime_22 upper_22_152 lower_22_1

theorem upper_24_152 : Upper (oddPrimorial 24) 152 64 :=
  upper_step 23 89 152 64 0
    (by decide) prime_23 upper_23_152 lower_23_1

theorem upper_25_152 : Upper (oddPrimorial 25) 152 64 :=
  upper_step 24 97 152 64 0
    (by decide) prime_24 upper_24_152 lower_24_1

theorem upper_26_152 : Upper (oddPrimorial 26) 152 64 :=
  upper_step 25 101 152 64 0
    (by decide) prime_25 upper_25_152 lower_25_1

theorem upper_27_152 : Upper (oddPrimorial 27) 152 64 :=
  upper_step 26 103 152 64 0
    (by decide) prime_26 upper_26_152 lower_26_1

theorem upper_28_152 : Upper (oddPrimorial 28) 152 64 :=
  upper_step 27 107 152 64 0
    (by decide) prime_27 upper_27_152 lower_27_1

theorem upper_29_152 : Upper (oddPrimorial 29) 152 64 :=
  upper_step 28 109 152 64 0
    (by decide) prime_28 upper_28_152 lower_28_1

theorem upper_30_152 : Upper (oddPrimorial 30) 152 64 :=
  upper_step 29 113 152 64 0
    (by decide) prime_29 upper_29_152 lower_29_1

theorem upper_31_152 : Upper (oddPrimorial 31) 152 64 :=
  upper_step 30 127 152 64 0
    (by decide) prime_30 upper_30_152 lower_30_1

theorem upper_32_152 : Upper (oddPrimorial 32) 152 64 :=
  upper_step 31 131 152 64 0
    (by decide) prime_31 upper_31_152 lower_31_1

theorem upper_33_152 : Upper (oddPrimorial 33) 152 64 :=
  upper_step 32 137 152 64 0
    (by decide) prime_32 upper_32_152 lower_32_1

theorem upper_34_152 : Upper (oddPrimorial 34) 152 64 :=
  upper_step 33 139 152 64 0
    (by decide) prime_33 upper_33_152 lower_33_1

theorem upper_35_152 : Upper (oddPrimorial 35) 152 64 :=
  upper_step 34 149 152 64 0
    (by decide) prime_34 upper_34_152 lower_34_1

theorem upper_36_152 : Upper (oddPrimorial 36) 152 64 :=
  upper_step 35 151 152 64 0
    (by decide) prime_35 upper_35_152 lower_35_1

theorem upper_104_152 : Upper (oddPrimorial 104) 152 64 :=
  upper_divisor_mono (oddPrimorial_dvd (show 36 ≤ 104 by decide)) upper_36_152

theorem lower_105_86553 : Lower (oddPrimorial 105) 86553 9168 :=
  lower_step 104 571 86553 9232 64
    (by decide) prime_104 lower_104_86553 upper_104_152

theorem upper_6_151 : Upper (oddPrimorial 6) 151 64 :=
  upper_base 151 64 wheel_upper_151

theorem upper_7_151 : Upper (oddPrimorial 7) 151 64 :=
  upper_step 6 17 151 64 0
    (by decide) prime_6 upper_6_151 lower_6_8

theorem lower_7_7 : Lower (oddPrimorial 7) 7 0 :=
  lower_trivial _ _

theorem upper_8_151 : Upper (oddPrimorial 8) 151 64 :=
  upper_step 7 19 151 64 0
    (by decide) prime_7 upper_7_151 lower_7_7

theorem upper_9_151 : Upper (oddPrimorial 9) 151 64 :=
  upper_step 8 23 151 64 0
    (by decide) prime_8 upper_8_151 lower_8_6

theorem upper_10_151 : Upper (oddPrimorial 10) 151 64 :=
  upper_step 9 29 151 64 0
    (by decide) prime_9 upper_9_151 lower_9_5

theorem upper_11_151 : Upper (oddPrimorial 11) 151 64 :=
  upper_step 10 31 151 64 0
    (by decide) prime_10 upper_10_151 lower_10_4

theorem upper_12_151 : Upper (oddPrimorial 12) 151 64 :=
  upper_step 11 37 151 64 0
    (by decide) prime_11 upper_11_151 lower_11_4

theorem upper_13_151 : Upper (oddPrimorial 13) 151 64 :=
  upper_step 12 41 151 64 0
    (by decide) prime_12 upper_12_151 lower_12_3

theorem upper_14_151 : Upper (oddPrimorial 14) 151 64 :=
  upper_step 13 43 151 64 0
    (by decide) prime_13 upper_13_151 lower_13_3

theorem upper_15_151 : Upper (oddPrimorial 15) 151 64 :=
  upper_step 14 47 151 64 0
    (by decide) prime_14 upper_14_151 lower_14_3

theorem upper_16_151 : Upper (oddPrimorial 16) 151 64 :=
  upper_step 15 53 151 64 0
    (by decide) prime_15 upper_15_151 lower_15_2

theorem upper_17_151 : Upper (oddPrimorial 17) 151 64 :=
  upper_step 16 59 151 64 0
    (by decide) prime_16 upper_16_151 lower_16_2

theorem upper_18_151 : Upper (oddPrimorial 18) 151 64 :=
  upper_step 17 61 151 64 0
    (by decide) prime_17 upper_17_151 lower_17_2

theorem upper_19_151 : Upper (oddPrimorial 19) 151 64 :=
  upper_step 18 67 151 64 0
    (by decide) prime_18 upper_18_151 lower_18_2

theorem upper_20_151 : Upper (oddPrimorial 20) 151 64 :=
  upper_step 19 71 151 64 0
    (by decide) prime_19 upper_19_151 lower_19_2

theorem upper_21_151 : Upper (oddPrimorial 21) 151 64 :=
  upper_step 20 73 151 64 0
    (by decide) prime_20 upper_20_151 lower_20_2

theorem upper_22_151 : Upper (oddPrimorial 22) 151 64 :=
  upper_step 21 79 151 64 0
    (by decide) prime_21 upper_21_151 lower_21_1

theorem upper_23_151 : Upper (oddPrimorial 23) 151 64 :=
  upper_step 22 83 151 64 0
    (by decide) prime_22 upper_22_151 lower_22_1

theorem upper_24_151 : Upper (oddPrimorial 24) 151 64 :=
  upper_step 23 89 151 64 0
    (by decide) prime_23 upper_23_151 lower_23_1

theorem upper_25_151 : Upper (oddPrimorial 25) 151 64 :=
  upper_step 24 97 151 64 0
    (by decide) prime_24 upper_24_151 lower_24_1

theorem upper_26_151 : Upper (oddPrimorial 26) 151 64 :=
  upper_step 25 101 151 64 0
    (by decide) prime_25 upper_25_151 lower_25_1

theorem upper_27_151 : Upper (oddPrimorial 27) 151 64 :=
  upper_step 26 103 151 64 0
    (by decide) prime_26 upper_26_151 lower_26_1

theorem upper_28_151 : Upper (oddPrimorial 28) 151 64 :=
  upper_step 27 107 151 64 0
    (by decide) prime_27 upper_27_151 lower_27_1

theorem upper_29_151 : Upper (oddPrimorial 29) 151 64 :=
  upper_step 28 109 151 64 0
    (by decide) prime_28 upper_28_151 lower_28_1

theorem upper_30_151 : Upper (oddPrimorial 30) 151 64 :=
  upper_step 29 113 151 64 0
    (by decide) prime_29 upper_29_151 lower_29_1

theorem upper_31_151 : Upper (oddPrimorial 31) 151 64 :=
  upper_step 30 127 151 64 0
    (by decide) prime_30 upper_30_151 lower_30_1

theorem upper_32_151 : Upper (oddPrimorial 32) 151 64 :=
  upper_step 31 131 151 64 0
    (by decide) prime_31 upper_31_151 lower_31_1

theorem upper_33_151 : Upper (oddPrimorial 33) 151 64 :=
  upper_step 32 137 151 64 0
    (by decide) prime_32 upper_32_151 lower_32_1

theorem upper_34_151 : Upper (oddPrimorial 34) 151 64 :=
  upper_step 33 139 151 64 0
    (by decide) prime_33 upper_33_151 lower_33_1

theorem upper_35_151 : Upper (oddPrimorial 35) 151 64 :=
  upper_step 34 149 151 64 0
    (by decide) prime_34 upper_34_151 lower_34_1

theorem upper_36_151 : Upper (oddPrimorial 36) 151 64 :=
  upper_step 35 151 151 64 0
    (by decide) prime_35 upper_35_151 lower_35_1

theorem upper_105_151 : Upper (oddPrimorial 105) 151 64 :=
  upper_divisor_mono (oddPrimorial_dvd (show 36 ≤ 105 by decide)) upper_36_151

theorem lower_106_86553 : Lower (oddPrimorial 106) 86553 9104 :=
  lower_step 105 577 86553 9168 64
    (by decide) prime_105 lower_105_86553 upper_105_151

theorem upper_6_148 : Upper (oddPrimorial 6) 148 63 :=
  upper_base 148 63 wheel_upper_148

theorem upper_7_148 : Upper (oddPrimorial 7) 148 63 :=
  upper_step 6 17 148 63 0
    (by decide) prime_6 upper_6_148 lower_6_8

theorem upper_8_148 : Upper (oddPrimorial 8) 148 63 :=
  upper_step 7 19 148 63 0
    (by decide) prime_7 upper_7_148 lower_7_7

theorem upper_9_148 : Upper (oddPrimorial 9) 148 63 :=
  upper_step 8 23 148 63 0
    (by decide) prime_8 upper_8_148 lower_8_6

theorem upper_10_148 : Upper (oddPrimorial 10) 148 63 :=
  upper_step 9 29 148 63 0
    (by decide) prime_9 upper_9_148 lower_9_5

theorem upper_11_148 : Upper (oddPrimorial 11) 148 63 :=
  upper_step 10 31 148 63 0
    (by decide) prime_10 upper_10_148 lower_10_4

theorem upper_12_148 : Upper (oddPrimorial 12) 148 63 :=
  upper_step 11 37 148 63 0
    (by decide) prime_11 upper_11_148 lower_11_4

theorem upper_13_148 : Upper (oddPrimorial 13) 148 63 :=
  upper_step 12 41 148 63 0
    (by decide) prime_12 upper_12_148 lower_12_3

theorem upper_14_148 : Upper (oddPrimorial 14) 148 63 :=
  upper_step 13 43 148 63 0
    (by decide) prime_13 upper_13_148 lower_13_3

theorem upper_15_148 : Upper (oddPrimorial 15) 148 63 :=
  upper_step 14 47 148 63 0
    (by decide) prime_14 upper_14_148 lower_14_3

theorem upper_16_148 : Upper (oddPrimorial 16) 148 63 :=
  upper_step 15 53 148 63 0
    (by decide) prime_15 upper_15_148 lower_15_2

theorem upper_17_148 : Upper (oddPrimorial 17) 148 63 :=
  upper_step 16 59 148 63 0
    (by decide) prime_16 upper_16_148 lower_16_2

theorem upper_18_148 : Upper (oddPrimorial 18) 148 63 :=
  upper_step 17 61 148 63 0
    (by decide) prime_17 upper_17_148 lower_17_2

theorem upper_19_148 : Upper (oddPrimorial 19) 148 63 :=
  upper_step 18 67 148 63 0
    (by decide) prime_18 upper_18_148 lower_18_2

theorem upper_20_148 : Upper (oddPrimorial 20) 148 63 :=
  upper_step 19 71 148 63 0
    (by decide) prime_19 upper_19_148 lower_19_2

theorem upper_21_148 : Upper (oddPrimorial 21) 148 63 :=
  upper_step 20 73 148 63 0
    (by decide) prime_20 upper_20_148 lower_20_2

theorem upper_22_148 : Upper (oddPrimorial 22) 148 63 :=
  upper_step 21 79 148 63 0
    (by decide) prime_21 upper_21_148 lower_21_1

theorem upper_23_148 : Upper (oddPrimorial 23) 148 63 :=
  upper_step 22 83 148 63 0
    (by decide) prime_22 upper_22_148 lower_22_1

theorem upper_24_148 : Upper (oddPrimorial 24) 148 63 :=
  upper_step 23 89 148 63 0
    (by decide) prime_23 upper_23_148 lower_23_1

theorem upper_25_148 : Upper (oddPrimorial 25) 148 63 :=
  upper_step 24 97 148 63 0
    (by decide) prime_24 upper_24_148 lower_24_1

theorem upper_26_148 : Upper (oddPrimorial 26) 148 63 :=
  upper_step 25 101 148 63 0
    (by decide) prime_25 upper_25_148 lower_25_1

theorem upper_27_148 : Upper (oddPrimorial 27) 148 63 :=
  upper_step 26 103 148 63 0
    (by decide) prime_26 upper_26_148 lower_26_1

theorem upper_28_148 : Upper (oddPrimorial 28) 148 63 :=
  upper_step 27 107 148 63 0
    (by decide) prime_27 upper_27_148 lower_27_1

theorem upper_29_148 : Upper (oddPrimorial 29) 148 63 :=
  upper_step 28 109 148 63 0
    (by decide) prime_28 upper_28_148 lower_28_1

theorem upper_30_148 : Upper (oddPrimorial 30) 148 63 :=
  upper_step 29 113 148 63 0
    (by decide) prime_29 upper_29_148 lower_29_1

theorem upper_31_148 : Upper (oddPrimorial 31) 148 63 :=
  upper_step 30 127 148 63 0
    (by decide) prime_30 upper_30_148 lower_30_1

theorem upper_32_148 : Upper (oddPrimorial 32) 148 63 :=
  upper_step 31 131 148 63 0
    (by decide) prime_31 upper_31_148 lower_31_1

theorem upper_33_148 : Upper (oddPrimorial 33) 148 63 :=
  upper_step 32 137 148 63 0
    (by decide) prime_32 upper_32_148 lower_32_1

theorem upper_34_148 : Upper (oddPrimorial 34) 148 63 :=
  upper_step 33 139 148 63 0
    (by decide) prime_33 upper_33_148 lower_33_1

theorem upper_106_148 : Upper (oddPrimorial 106) 148 63 :=
  upper_divisor_mono (oddPrimorial_dvd (show 34 ≤ 106 by decide)) upper_34_148

theorem lower_107_86553 : Lower (oddPrimorial 107) 86553 9041 :=
  lower_step 106 587 86553 9104 63
    (by decide) prime_106 lower_106_86553 upper_106_148

theorem upper_6_146 : Upper (oddPrimorial 6) 146 62 :=
  upper_base 146 62 wheel_upper_146

theorem upper_7_146 : Upper (oddPrimorial 7) 146 62 :=
  upper_step 6 17 146 62 0
    (by decide) prime_6 upper_6_146 lower_6_8

theorem upper_8_146 : Upper (oddPrimorial 8) 146 62 :=
  upper_step 7 19 146 62 0
    (by decide) prime_7 upper_7_146 lower_7_7

theorem upper_9_146 : Upper (oddPrimorial 9) 146 62 :=
  upper_step 8 23 146 62 0
    (by decide) prime_8 upper_8_146 lower_8_6

theorem upper_10_146 : Upper (oddPrimorial 10) 146 62 :=
  upper_step 9 29 146 62 0
    (by decide) prime_9 upper_9_146 lower_9_5

end JacobsthalH434
