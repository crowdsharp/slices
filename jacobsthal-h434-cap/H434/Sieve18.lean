import H434.Sieve17


namespace JacobsthalH434
open JacobsthalFormal

theorem upper_7_135 : Upper (oddPrimorial 7) 135 57 :=
  upper_step 6 17 135 57 0
    (by decide) prime_6 upper_6_135 lower_6_7

theorem upper_8_135 : Upper (oddPrimorial 8) 135 57 :=
  upper_step 7 19 135 57 0
    (by decide) prime_7 upper_7_135 lower_7_7

theorem upper_9_135 : Upper (oddPrimorial 9) 135 57 :=
  upper_step 8 23 135 57 0
    (by decide) prime_8 upper_8_135 lower_8_5

theorem upper_10_135 : Upper (oddPrimorial 10) 135 57 :=
  upper_step 9 29 135 57 0
    (by decide) prime_9 upper_9_135 lower_9_4

theorem upper_11_135 : Upper (oddPrimorial 11) 135 57 :=
  upper_step 10 31 135 57 0
    (by decide) prime_10 upper_10_135 lower_10_4

theorem upper_12_135 : Upper (oddPrimorial 12) 135 57 :=
  upper_step 11 37 135 57 0
    (by decide) prime_11 upper_11_135 lower_11_3

theorem upper_13_135 : Upper (oddPrimorial 13) 135 57 :=
  upper_step 12 41 135 57 0
    (by decide) prime_12 upper_12_135 lower_12_3

theorem upper_14_135 : Upper (oddPrimorial 14) 135 57 :=
  upper_step 13 43 135 57 0
    (by decide) prime_13 upper_13_135 lower_13_3

theorem upper_15_135 : Upper (oddPrimorial 15) 135 57 :=
  upper_step 14 47 135 57 0
    (by decide) prime_14 upper_14_135 lower_14_2

theorem upper_16_135 : Upper (oddPrimorial 16) 135 57 :=
  upper_step 15 53 135 57 0
    (by decide) prime_15 upper_15_135 lower_15_2

theorem upper_17_135 : Upper (oddPrimorial 17) 135 57 :=
  upper_step 16 59 135 57 0
    (by decide) prime_16 upper_16_135 lower_16_2

theorem upper_18_135 : Upper (oddPrimorial 18) 135 57 :=
  upper_step 17 61 135 57 0
    (by decide) prime_17 upper_17_135 lower_17_2

theorem upper_19_135 : Upper (oddPrimorial 19) 135 57 :=
  upper_step 18 67 135 57 0
    (by decide) prime_18 upper_18_135 lower_18_2

theorem upper_20_135 : Upper (oddPrimorial 20) 135 57 :=
  upper_step 19 71 135 57 0
    (by decide) prime_19 upper_19_135 lower_19_1

theorem upper_21_135 : Upper (oddPrimorial 21) 135 57 :=
  upper_step 20 73 135 57 0
    (by decide) prime_20 upper_20_135 lower_20_1

theorem upper_22_135 : Upper (oddPrimorial 22) 135 57 :=
  upper_step 21 79 135 57 0
    (by decide) prime_21 upper_21_135 lower_21_1

theorem upper_23_135 : Upper (oddPrimorial 23) 135 57 :=
  upper_step 22 83 135 57 0
    (by decide) prime_22 upper_22_135 lower_22_1

theorem upper_24_135 : Upper (oddPrimorial 24) 135 57 :=
  upper_step 23 89 135 57 0
    (by decide) prime_23 upper_23_135 lower_23_1

theorem upper_25_135 : Upper (oddPrimorial 25) 135 57 :=
  upper_step 24 97 135 57 0
    (by decide) prime_24 upper_24_135 lower_24_1

theorem upper_26_135 : Upper (oddPrimorial 26) 135 57 :=
  upper_step 25 101 135 57 0
    (by decide) prime_25 upper_25_135 lower_25_1

theorem upper_27_135 : Upper (oddPrimorial 27) 135 57 :=
  upper_step 26 103 135 57 0
    (by decide) prime_26 upper_26_135 lower_26_1

theorem upper_28_135 : Upper (oddPrimorial 28) 135 57 :=
  upper_step 27 107 135 57 0
    (by decide) prime_27 upper_27_135 lower_27_1

theorem upper_29_135 : Upper (oddPrimorial 29) 135 57 :=
  upper_step 28 109 135 57 0
    (by decide) prime_28 upper_28_135 lower_28_1

theorem upper_30_135 : Upper (oddPrimorial 30) 135 57 :=
  upper_step 29 113 135 57 0
    (by decide) prime_29 upper_29_135 lower_29_1

theorem upper_31_135 : Upper (oddPrimorial 31) 135 57 :=
  upper_step 30 127 135 57 0
    (by decide) prime_30 upper_30_135 lower_30_1

theorem upper_32_135 : Upper (oddPrimorial 32) 135 57 :=
  upper_step 31 131 135 57 0
    (by decide) prime_31 upper_31_135 lower_31_1

theorem upper_116_135 : Upper (oddPrimorial 116) 135 57 :=
  upper_divisor_mono (oddPrimorial_dvd (show 32 ≤ 116 by decide)) upper_32_135

theorem lower_117_86553 : Lower (oddPrimorial 117) 86553 8440 :=
  lower_step 116 643 86553 8497 57
    (by decide) prime_116 lower_116_86553 upper_116_135

theorem upper_6_134 : Upper (oddPrimorial 6) 134 57 :=
  upper_base 134 57 wheel_upper_134

theorem upper_7_134 : Upper (oddPrimorial 7) 134 57 :=
  upper_step 6 17 134 57 0
    (by decide) prime_6 upper_6_134 lower_6_7

theorem upper_8_134 : Upper (oddPrimorial 8) 134 57 :=
  upper_step 7 19 134 57 0
    (by decide) prime_7 upper_7_134 lower_7_7

theorem upper_9_134 : Upper (oddPrimorial 9) 134 57 :=
  upper_step 8 23 134 57 0
    (by decide) prime_8 upper_8_134 lower_8_5

theorem upper_10_134 : Upper (oddPrimorial 10) 134 57 :=
  upper_step 9 29 134 57 0
    (by decide) prime_9 upper_9_134 lower_9_4

theorem upper_11_134 : Upper (oddPrimorial 11) 134 57 :=
  upper_step 10 31 134 57 0
    (by decide) prime_10 upper_10_134 lower_10_4

theorem upper_12_134 : Upper (oddPrimorial 12) 134 57 :=
  upper_step 11 37 134 57 0
    (by decide) prime_11 upper_11_134 lower_11_3

theorem upper_13_134 : Upper (oddPrimorial 13) 134 57 :=
  upper_step 12 41 134 57 0
    (by decide) prime_12 upper_12_134 lower_12_3

theorem upper_14_134 : Upper (oddPrimorial 14) 134 57 :=
  upper_step 13 43 134 57 0
    (by decide) prime_13 upper_13_134 lower_13_3

theorem upper_15_134 : Upper (oddPrimorial 15) 134 57 :=
  upper_step 14 47 134 57 0
    (by decide) prime_14 upper_14_134 lower_14_2

theorem upper_16_134 : Upper (oddPrimorial 16) 134 57 :=
  upper_step 15 53 134 57 0
    (by decide) prime_15 upper_15_134 lower_15_2

theorem upper_17_134 : Upper (oddPrimorial 17) 134 57 :=
  upper_step 16 59 134 57 0
    (by decide) prime_16 upper_16_134 lower_16_2

theorem upper_18_134 : Upper (oddPrimorial 18) 134 57 :=
  upper_step 17 61 134 57 0
    (by decide) prime_17 upper_17_134 lower_17_2

theorem upper_19_134 : Upper (oddPrimorial 19) 134 57 :=
  upper_step 18 67 134 57 0
    (by decide) prime_18 upper_18_134 lower_18_2

theorem upper_20_134 : Upper (oddPrimorial 20) 134 57 :=
  upper_step 19 71 134 57 0
    (by decide) prime_19 upper_19_134 lower_19_1

theorem upper_21_134 : Upper (oddPrimorial 21) 134 57 :=
  upper_step 20 73 134 57 0
    (by decide) prime_20 upper_20_134 lower_20_1

theorem upper_22_134 : Upper (oddPrimorial 22) 134 57 :=
  upper_step 21 79 134 57 0
    (by decide) prime_21 upper_21_134 lower_21_1

theorem upper_23_134 : Upper (oddPrimorial 23) 134 57 :=
  upper_step 22 83 134 57 0
    (by decide) prime_22 upper_22_134 lower_22_1

theorem upper_24_134 : Upper (oddPrimorial 24) 134 57 :=
  upper_step 23 89 134 57 0
    (by decide) prime_23 upper_23_134 lower_23_1

theorem upper_25_134 : Upper (oddPrimorial 25) 134 57 :=
  upper_step 24 97 134 57 0
    (by decide) prime_24 upper_24_134 lower_24_1

theorem upper_26_134 : Upper (oddPrimorial 26) 134 57 :=
  upper_step 25 101 134 57 0
    (by decide) prime_25 upper_25_134 lower_25_1

theorem upper_27_134 : Upper (oddPrimorial 27) 134 57 :=
  upper_step 26 103 134 57 0
    (by decide) prime_26 upper_26_134 lower_26_1

theorem upper_28_134 : Upper (oddPrimorial 28) 134 57 :=
  upper_step 27 107 134 57 0
    (by decide) prime_27 upper_27_134 lower_27_1

theorem upper_29_134 : Upper (oddPrimorial 29) 134 57 :=
  upper_step 28 109 134 57 0
    (by decide) prime_28 upper_28_134 lower_28_1

theorem upper_30_134 : Upper (oddPrimorial 30) 134 57 :=
  upper_step 29 113 134 57 0
    (by decide) prime_29 upper_29_134 lower_29_1

theorem upper_31_134 : Upper (oddPrimorial 31) 134 57 :=
  upper_step 30 127 134 57 0
    (by decide) prime_30 upper_30_134 lower_30_1

theorem upper_32_134 : Upper (oddPrimorial 32) 134 57 :=
  upper_step 31 131 134 57 0
    (by decide) prime_31 upper_31_134 lower_31_1

theorem upper_117_134 : Upper (oddPrimorial 117) 134 57 :=
  upper_divisor_mono (oddPrimorial_dvd (show 32 ≤ 117 by decide)) upper_32_134

theorem lower_118_86553 : Lower (oddPrimorial 118) 86553 8383 :=
  lower_step 117 647 86553 8440 57
    (by decide) prime_117 lower_117_86553 upper_117_134

theorem upper_6_133 : Upper (oddPrimorial 6) 133 57 :=
  upper_base 133 57 wheel_upper_133

theorem upper_7_133 : Upper (oddPrimorial 7) 133 57 :=
  upper_step 6 17 133 57 0
    (by decide) prime_6 upper_6_133 lower_6_7

theorem upper_8_133 : Upper (oddPrimorial 8) 133 57 :=
  upper_step 7 19 133 57 0
    (by decide) prime_7 upper_7_133 lower_7_7

theorem upper_9_133 : Upper (oddPrimorial 9) 133 57 :=
  upper_step 8 23 133 57 0
    (by decide) prime_8 upper_8_133 lower_8_5

theorem upper_10_133 : Upper (oddPrimorial 10) 133 57 :=
  upper_step 9 29 133 57 0
    (by decide) prime_9 upper_9_133 lower_9_4

theorem upper_11_133 : Upper (oddPrimorial 11) 133 57 :=
  upper_step 10 31 133 57 0
    (by decide) prime_10 upper_10_133 lower_10_4

theorem upper_12_133 : Upper (oddPrimorial 12) 133 57 :=
  upper_step 11 37 133 57 0
    (by decide) prime_11 upper_11_133 lower_11_3

theorem upper_13_133 : Upper (oddPrimorial 13) 133 57 :=
  upper_step 12 41 133 57 0
    (by decide) prime_12 upper_12_133 lower_12_3

theorem upper_14_133 : Upper (oddPrimorial 14) 133 57 :=
  upper_step 13 43 133 57 0
    (by decide) prime_13 upper_13_133 lower_13_3

theorem upper_15_133 : Upper (oddPrimorial 15) 133 57 :=
  upper_step 14 47 133 57 0
    (by decide) prime_14 upper_14_133 lower_14_2

theorem upper_16_133 : Upper (oddPrimorial 16) 133 57 :=
  upper_step 15 53 133 57 0
    (by decide) prime_15 upper_15_133 lower_15_2

theorem upper_17_133 : Upper (oddPrimorial 17) 133 57 :=
  upper_step 16 59 133 57 0
    (by decide) prime_16 upper_16_133 lower_16_2

theorem upper_18_133 : Upper (oddPrimorial 18) 133 57 :=
  upper_step 17 61 133 57 0
    (by decide) prime_17 upper_17_133 lower_17_2

theorem lower_18_1 : Lower (oddPrimorial 18) 1 0 :=
  lower_trivial _ _

theorem upper_19_133 : Upper (oddPrimorial 19) 133 57 :=
  upper_step 18 67 133 57 0
    (by decide) prime_18 upper_18_133 lower_18_1

theorem upper_20_133 : Upper (oddPrimorial 20) 133 57 :=
  upper_step 19 71 133 57 0
    (by decide) prime_19 upper_19_133 lower_19_1

theorem upper_21_133 : Upper (oddPrimorial 21) 133 57 :=
  upper_step 20 73 133 57 0
    (by decide) prime_20 upper_20_133 lower_20_1

theorem upper_22_133 : Upper (oddPrimorial 22) 133 57 :=
  upper_step 21 79 133 57 0
    (by decide) prime_21 upper_21_133 lower_21_1

theorem upper_23_133 : Upper (oddPrimorial 23) 133 57 :=
  upper_step 22 83 133 57 0
    (by decide) prime_22 upper_22_133 lower_22_1

theorem upper_24_133 : Upper (oddPrimorial 24) 133 57 :=
  upper_step 23 89 133 57 0
    (by decide) prime_23 upper_23_133 lower_23_1

theorem upper_25_133 : Upper (oddPrimorial 25) 133 57 :=
  upper_step 24 97 133 57 0
    (by decide) prime_24 upper_24_133 lower_24_1

theorem upper_26_133 : Upper (oddPrimorial 26) 133 57 :=
  upper_step 25 101 133 57 0
    (by decide) prime_25 upper_25_133 lower_25_1

theorem upper_27_133 : Upper (oddPrimorial 27) 133 57 :=
  upper_step 26 103 133 57 0
    (by decide) prime_26 upper_26_133 lower_26_1

theorem upper_28_133 : Upper (oddPrimorial 28) 133 57 :=
  upper_step 27 107 133 57 0
    (by decide) prime_27 upper_27_133 lower_27_1

theorem upper_29_133 : Upper (oddPrimorial 29) 133 57 :=
  upper_step 28 109 133 57 0
    (by decide) prime_28 upper_28_133 lower_28_1

theorem upper_30_133 : Upper (oddPrimorial 30) 133 57 :=
  upper_step 29 113 133 57 0
    (by decide) prime_29 upper_29_133 lower_29_1

theorem upper_31_133 : Upper (oddPrimorial 31) 133 57 :=
  upper_step 30 127 133 57 0
    (by decide) prime_30 upper_30_133 lower_30_1

theorem upper_32_133 : Upper (oddPrimorial 32) 133 57 :=
  upper_step 31 131 133 57 0
    (by decide) prime_31 upper_31_133 lower_31_1

theorem upper_118_133 : Upper (oddPrimorial 118) 133 57 :=
  upper_divisor_mono (oddPrimorial_dvd (show 32 ≤ 118 by decide)) upper_32_133

theorem lower_119_86553 : Lower (oddPrimorial 119) 86553 8326 :=
  lower_step 118 653 86553 8383 57
    (by decide) prime_118 lower_118_86553 upper_118_133

theorem upper_6_132 : Upper (oddPrimorial 6) 132 56 :=
  upper_base 132 56 wheel_upper_132

theorem upper_7_132 : Upper (oddPrimorial 7) 132 56 :=
  upper_step 6 17 132 56 0
    (by decide) prime_6 upper_6_132 lower_6_7

theorem lower_7_6 : Lower (oddPrimorial 7) 6 0 :=
  lower_trivial _ _

theorem upper_8_132 : Upper (oddPrimorial 8) 132 56 :=
  upper_step 7 19 132 56 0
    (by decide) prime_7 upper_7_132 lower_7_6

theorem upper_9_132 : Upper (oddPrimorial 9) 132 56 :=
  upper_step 8 23 132 56 0
    (by decide) prime_8 upper_8_132 lower_8_5

theorem upper_10_132 : Upper (oddPrimorial 10) 132 56 :=
  upper_step 9 29 132 56 0
    (by decide) prime_9 upper_9_132 lower_9_4

theorem upper_11_132 : Upper (oddPrimorial 11) 132 56 :=
  upper_step 10 31 132 56 0
    (by decide) prime_10 upper_10_132 lower_10_4

theorem upper_12_132 : Upper (oddPrimorial 12) 132 56 :=
  upper_step 11 37 132 56 0
    (by decide) prime_11 upper_11_132 lower_11_3

theorem upper_13_132 : Upper (oddPrimorial 13) 132 56 :=
  upper_step 12 41 132 56 0
    (by decide) prime_12 upper_12_132 lower_12_3

theorem upper_14_132 : Upper (oddPrimorial 14) 132 56 :=
  upper_step 13 43 132 56 0
    (by decide) prime_13 upper_13_132 lower_13_3

theorem upper_15_132 : Upper (oddPrimorial 15) 132 56 :=
  upper_step 14 47 132 56 0
    (by decide) prime_14 upper_14_132 lower_14_2

theorem upper_16_132 : Upper (oddPrimorial 16) 132 56 :=
  upper_step 15 53 132 56 0
    (by decide) prime_15 upper_15_132 lower_15_2

theorem upper_17_132 : Upper (oddPrimorial 17) 132 56 :=
  upper_step 16 59 132 56 0
    (by decide) prime_16 upper_16_132 lower_16_2

theorem upper_18_132 : Upper (oddPrimorial 18) 132 56 :=
  upper_step 17 61 132 56 0
    (by decide) prime_17 upper_17_132 lower_17_2

theorem upper_19_132 : Upper (oddPrimorial 19) 132 56 :=
  upper_step 18 67 132 56 0
    (by decide) prime_18 upper_18_132 lower_18_1

theorem upper_20_132 : Upper (oddPrimorial 20) 132 56 :=
  upper_step 19 71 132 56 0
    (by decide) prime_19 upper_19_132 lower_19_1

theorem upper_21_132 : Upper (oddPrimorial 21) 132 56 :=
  upper_step 20 73 132 56 0
    (by decide) prime_20 upper_20_132 lower_20_1

theorem upper_22_132 : Upper (oddPrimorial 22) 132 56 :=
  upper_step 21 79 132 56 0
    (by decide) prime_21 upper_21_132 lower_21_1

theorem upper_23_132 : Upper (oddPrimorial 23) 132 56 :=
  upper_step 22 83 132 56 0
    (by decide) prime_22 upper_22_132 lower_22_1

theorem upper_24_132 : Upper (oddPrimorial 24) 132 56 :=
  upper_step 23 89 132 56 0
    (by decide) prime_23 upper_23_132 lower_23_1

theorem upper_25_132 : Upper (oddPrimorial 25) 132 56 :=
  upper_step 24 97 132 56 0
    (by decide) prime_24 upper_24_132 lower_24_1

theorem upper_26_132 : Upper (oddPrimorial 26) 132 56 :=
  upper_step 25 101 132 56 0
    (by decide) prime_25 upper_25_132 lower_25_1

theorem upper_27_132 : Upper (oddPrimorial 27) 132 56 :=
  upper_step 26 103 132 56 0
    (by decide) prime_26 upper_26_132 lower_26_1

theorem upper_28_132 : Upper (oddPrimorial 28) 132 56 :=
  upper_step 27 107 132 56 0
    (by decide) prime_27 upper_27_132 lower_27_1

theorem upper_29_132 : Upper (oddPrimorial 29) 132 56 :=
  upper_step 28 109 132 56 0
    (by decide) prime_28 upper_28_132 lower_28_1

theorem upper_30_132 : Upper (oddPrimorial 30) 132 56 :=
  upper_step 29 113 132 56 0
    (by decide) prime_29 upper_29_132 lower_29_1

theorem upper_31_132 : Upper (oddPrimorial 31) 132 56 :=
  upper_step 30 127 132 56 0
    (by decide) prime_30 upper_30_132 lower_30_1

theorem upper_32_132 : Upper (oddPrimorial 32) 132 56 :=
  upper_step 31 131 132 56 0
    (by decide) prime_31 upper_31_132 lower_31_1

theorem upper_119_132 : Upper (oddPrimorial 119) 132 56 :=
  upper_divisor_mono (oddPrimorial_dvd (show 32 ≤ 119 by decide)) upper_32_132

theorem lower_120_86553 : Lower (oddPrimorial 120) 86553 8270 :=
  lower_step 119 659 86553 8326 56
    (by decide) prime_119 lower_119_86553 upper_119_132

theorem upper_6_131 : Upper (oddPrimorial 6) 131 56 :=
  upper_base 131 56 wheel_upper_131

theorem upper_7_131 : Upper (oddPrimorial 7) 131 56 :=
  upper_step 6 17 131 56 0
    (by decide) prime_6 upper_6_131 lower_6_7

theorem upper_8_131 : Upper (oddPrimorial 8) 131 56 :=
  upper_step 7 19 131 56 0
    (by decide) prime_7 upper_7_131 lower_7_6

theorem upper_9_131 : Upper (oddPrimorial 9) 131 56 :=
  upper_step 8 23 131 56 0
    (by decide) prime_8 upper_8_131 lower_8_5

theorem upper_10_131 : Upper (oddPrimorial 10) 131 56 :=
  upper_step 9 29 131 56 0
    (by decide) prime_9 upper_9_131 lower_9_4

theorem upper_11_131 : Upper (oddPrimorial 11) 131 56 :=
  upper_step 10 31 131 56 0
    (by decide) prime_10 upper_10_131 lower_10_4

theorem upper_12_131 : Upper (oddPrimorial 12) 131 56 :=
  upper_step 11 37 131 56 0
    (by decide) prime_11 upper_11_131 lower_11_3

theorem upper_13_131 : Upper (oddPrimorial 13) 131 56 :=
  upper_step 12 41 131 56 0
    (by decide) prime_12 upper_12_131 lower_12_3

theorem upper_14_131 : Upper (oddPrimorial 14) 131 56 :=
  upper_step 13 43 131 56 0
    (by decide) prime_13 upper_13_131 lower_13_3

theorem upper_15_131 : Upper (oddPrimorial 15) 131 56 :=
  upper_step 14 47 131 56 0
    (by decide) prime_14 upper_14_131 lower_14_2

theorem upper_16_131 : Upper (oddPrimorial 16) 131 56 :=
  upper_step 15 53 131 56 0
    (by decide) prime_15 upper_15_131 lower_15_2

theorem upper_17_131 : Upper (oddPrimorial 17) 131 56 :=
  upper_step 16 59 131 56 0
    (by decide) prime_16 upper_16_131 lower_16_2

theorem upper_18_131 : Upper (oddPrimorial 18) 131 56 :=
  upper_step 17 61 131 56 0
    (by decide) prime_17 upper_17_131 lower_17_2

theorem upper_19_131 : Upper (oddPrimorial 19) 131 56 :=
  upper_step 18 67 131 56 0
    (by decide) prime_18 upper_18_131 lower_18_1

theorem upper_20_131 : Upper (oddPrimorial 20) 131 56 :=
  upper_step 19 71 131 56 0
    (by decide) prime_19 upper_19_131 lower_19_1

theorem upper_21_131 : Upper (oddPrimorial 21) 131 56 :=
  upper_step 20 73 131 56 0
    (by decide) prime_20 upper_20_131 lower_20_1

theorem upper_22_131 : Upper (oddPrimorial 22) 131 56 :=
  upper_step 21 79 131 56 0
    (by decide) prime_21 upper_21_131 lower_21_1

theorem upper_23_131 : Upper (oddPrimorial 23) 131 56 :=
  upper_step 22 83 131 56 0
    (by decide) prime_22 upper_22_131 lower_22_1

theorem upper_24_131 : Upper (oddPrimorial 24) 131 56 :=
  upper_step 23 89 131 56 0
    (by decide) prime_23 upper_23_131 lower_23_1

theorem upper_25_131 : Upper (oddPrimorial 25) 131 56 :=
  upper_step 24 97 131 56 0
    (by decide) prime_24 upper_24_131 lower_24_1

theorem upper_26_131 : Upper (oddPrimorial 26) 131 56 :=
  upper_step 25 101 131 56 0
    (by decide) prime_25 upper_25_131 lower_25_1

theorem upper_27_131 : Upper (oddPrimorial 27) 131 56 :=
  upper_step 26 103 131 56 0
    (by decide) prime_26 upper_26_131 lower_26_1

theorem upper_28_131 : Upper (oddPrimorial 28) 131 56 :=
  upper_step 27 107 131 56 0
    (by decide) prime_27 upper_27_131 lower_27_1

theorem upper_29_131 : Upper (oddPrimorial 29) 131 56 :=
  upper_step 28 109 131 56 0
    (by decide) prime_28 upper_28_131 lower_28_1

theorem upper_30_131 : Upper (oddPrimorial 30) 131 56 :=
  upper_step 29 113 131 56 0
    (by decide) prime_29 upper_29_131 lower_29_1

theorem upper_31_131 : Upper (oddPrimorial 31) 131 56 :=
  upper_step 30 127 131 56 0
    (by decide) prime_30 upper_30_131 lower_30_1

theorem upper_32_131 : Upper (oddPrimorial 32) 131 56 :=
  upper_step 31 131 131 56 0
    (by decide) prime_31 upper_31_131 lower_31_1

theorem upper_120_131 : Upper (oddPrimorial 120) 131 56 :=
  upper_divisor_mono (oddPrimorial_dvd (show 32 ≤ 120 by decide)) upper_32_131

theorem lower_121_86553 : Lower (oddPrimorial 121) 86553 8214 :=
  lower_step 120 661 86553 8270 56
    (by decide) prime_120 lower_120_86553 upper_120_131

theorem upper_6_129 : Upper (oddPrimorial 6) 129 55 :=
  upper_base 129 55 wheel_upper_129

theorem upper_7_129 : Upper (oddPrimorial 7) 129 55 :=
  upper_step 6 17 129 55 0
    (by decide) prime_6 upper_6_129 lower_6_7

theorem upper_8_129 : Upper (oddPrimorial 8) 129 55 :=
  upper_step 7 19 129 55 0
    (by decide) prime_7 upper_7_129 lower_7_6

theorem upper_9_129 : Upper (oddPrimorial 9) 129 55 :=
  upper_step 8 23 129 55 0
    (by decide) prime_8 upper_8_129 lower_8_5

theorem upper_10_129 : Upper (oddPrimorial 10) 129 55 :=
  upper_step 9 29 129 55 0
    (by decide) prime_9 upper_9_129 lower_9_4

theorem upper_11_129 : Upper (oddPrimorial 11) 129 55 :=
  upper_step 10 31 129 55 0
    (by decide) prime_10 upper_10_129 lower_10_4

theorem upper_12_129 : Upper (oddPrimorial 12) 129 55 :=
  upper_step 11 37 129 55 0
    (by decide) prime_11 upper_11_129 lower_11_3

theorem upper_13_129 : Upper (oddPrimorial 13) 129 55 :=
  upper_step 12 41 129 55 0
    (by decide) prime_12 upper_12_129 lower_12_3

theorem upper_14_129 : Upper (oddPrimorial 14) 129 55 :=
  upper_step 13 43 129 55 0
    (by decide) prime_13 upper_13_129 lower_13_3

theorem upper_15_129 : Upper (oddPrimorial 15) 129 55 :=
  upper_step 14 47 129 55 0
    (by decide) prime_14 upper_14_129 lower_14_2

theorem upper_16_129 : Upper (oddPrimorial 16) 129 55 :=
  upper_step 15 53 129 55 0
    (by decide) prime_15 upper_15_129 lower_15_2

theorem upper_17_129 : Upper (oddPrimorial 17) 129 55 :=
  upper_step 16 59 129 55 0
    (by decide) prime_16 upper_16_129 lower_16_2

theorem upper_18_129 : Upper (oddPrimorial 18) 129 55 :=
  upper_step 17 61 129 55 0
    (by decide) prime_17 upper_17_129 lower_17_2

theorem upper_19_129 : Upper (oddPrimorial 19) 129 55 :=
  upper_step 18 67 129 55 0
    (by decide) prime_18 upper_18_129 lower_18_1

theorem upper_20_129 : Upper (oddPrimorial 20) 129 55 :=
  upper_step 19 71 129 55 0
    (by decide) prime_19 upper_19_129 lower_19_1

theorem upper_21_129 : Upper (oddPrimorial 21) 129 55 :=
  upper_step 20 73 129 55 0
    (by decide) prime_20 upper_20_129 lower_20_1

theorem upper_22_129 : Upper (oddPrimorial 22) 129 55 :=
  upper_step 21 79 129 55 0
    (by decide) prime_21 upper_21_129 lower_21_1

theorem upper_23_129 : Upper (oddPrimorial 23) 129 55 :=
  upper_step 22 83 129 55 0
    (by decide) prime_22 upper_22_129 lower_22_1

theorem upper_24_129 : Upper (oddPrimorial 24) 129 55 :=
  upper_step 23 89 129 55 0
    (by decide) prime_23 upper_23_129 lower_23_1

theorem upper_25_129 : Upper (oddPrimorial 25) 129 55 :=
  upper_step 24 97 129 55 0
    (by decide) prime_24 upper_24_129 lower_24_1

theorem upper_26_129 : Upper (oddPrimorial 26) 129 55 :=
  upper_step 25 101 129 55 0
    (by decide) prime_25 upper_25_129 lower_25_1

theorem upper_27_129 : Upper (oddPrimorial 27) 129 55 :=
  upper_step 26 103 129 55 0
    (by decide) prime_26 upper_26_129 lower_26_1

theorem upper_28_129 : Upper (oddPrimorial 28) 129 55 :=
  upper_step 27 107 129 55 0
    (by decide) prime_27 upper_27_129 lower_27_1

theorem upper_29_129 : Upper (oddPrimorial 29) 129 55 :=
  upper_step 28 109 129 55 0
    (by decide) prime_28 upper_28_129 lower_28_1

theorem upper_30_129 : Upper (oddPrimorial 30) 129 55 :=
  upper_step 29 113 129 55 0
    (by decide) prime_29 upper_29_129 lower_29_1

theorem upper_31_129 : Upper (oddPrimorial 31) 129 55 :=
  upper_step 30 127 129 55 0
    (by decide) prime_30 upper_30_129 lower_30_1

theorem upper_121_129 : Upper (oddPrimorial 121) 129 55 :=
  upper_divisor_mono (oddPrimorial_dvd (show 31 ≤ 121 by decide)) upper_31_129

theorem lower_122_86553 : Lower (oddPrimorial 122) 86553 8159 :=
  lower_step 121 673 86553 8214 55
    (by decide) prime_121 lower_121_86553 upper_121_129

theorem upper_6_128 : Upper (oddPrimorial 6) 128 55 :=
  upper_base 128 55 wheel_upper_128

theorem upper_7_128 : Upper (oddPrimorial 7) 128 55 :=
  upper_step 6 17 128 55 0
    (by decide) prime_6 upper_6_128 lower_6_7

theorem upper_8_128 : Upper (oddPrimorial 8) 128 55 :=
  upper_step 7 19 128 55 0
    (by decide) prime_7 upper_7_128 lower_7_6

theorem upper_9_128 : Upper (oddPrimorial 9) 128 55 :=
  upper_step 8 23 128 55 0
    (by decide) prime_8 upper_8_128 lower_8_5

theorem upper_10_128 : Upper (oddPrimorial 10) 128 55 :=
  upper_step 9 29 128 55 0
    (by decide) prime_9 upper_9_128 lower_9_4

theorem upper_11_128 : Upper (oddPrimorial 11) 128 55 :=
  upper_step 10 31 128 55 0
    (by decide) prime_10 upper_10_128 lower_10_4

theorem upper_12_128 : Upper (oddPrimorial 12) 128 55 :=
  upper_step 11 37 128 55 0
    (by decide) prime_11 upper_11_128 lower_11_3

theorem upper_13_128 : Upper (oddPrimorial 13) 128 55 :=
  upper_step 12 41 128 55 0
    (by decide) prime_12 upper_12_128 lower_12_3

theorem lower_13_2 : Lower (oddPrimorial 13) 2 0 :=
  lower_trivial _ _

theorem upper_14_128 : Upper (oddPrimorial 14) 128 55 :=
  upper_step 13 43 128 55 0
    (by decide) prime_13 upper_13_128 lower_13_2

theorem upper_15_128 : Upper (oddPrimorial 15) 128 55 :=
  upper_step 14 47 128 55 0
    (by decide) prime_14 upper_14_128 lower_14_2

theorem upper_16_128 : Upper (oddPrimorial 16) 128 55 :=
  upper_step 15 53 128 55 0
    (by decide) prime_15 upper_15_128 lower_15_2

theorem upper_17_128 : Upper (oddPrimorial 17) 128 55 :=
  upper_step 16 59 128 55 0
    (by decide) prime_16 upper_16_128 lower_16_2

theorem upper_18_128 : Upper (oddPrimorial 18) 128 55 :=
  upper_step 17 61 128 55 0
    (by decide) prime_17 upper_17_128 lower_17_2

theorem upper_19_128 : Upper (oddPrimorial 19) 128 55 :=
  upper_step 18 67 128 55 0
    (by decide) prime_18 upper_18_128 lower_18_1

theorem upper_20_128 : Upper (oddPrimorial 20) 128 55 :=
  upper_step 19 71 128 55 0
    (by decide) prime_19 upper_19_128 lower_19_1

theorem upper_21_128 : Upper (oddPrimorial 21) 128 55 :=
  upper_step 20 73 128 55 0
    (by decide) prime_20 upper_20_128 lower_20_1

theorem upper_22_128 : Upper (oddPrimorial 22) 128 55 :=
  upper_step 21 79 128 55 0
    (by decide) prime_21 upper_21_128 lower_21_1

theorem upper_23_128 : Upper (oddPrimorial 23) 128 55 :=
  upper_step 22 83 128 55 0
    (by decide) prime_22 upper_22_128 lower_22_1

theorem upper_24_128 : Upper (oddPrimorial 24) 128 55 :=
  upper_step 23 89 128 55 0
    (by decide) prime_23 upper_23_128 lower_23_1

theorem upper_25_128 : Upper (oddPrimorial 25) 128 55 :=
  upper_step 24 97 128 55 0
    (by decide) prime_24 upper_24_128 lower_24_1

theorem upper_26_128 : Upper (oddPrimorial 26) 128 55 :=
  upper_step 25 101 128 55 0
    (by decide) prime_25 upper_25_128 lower_25_1

theorem upper_27_128 : Upper (oddPrimorial 27) 128 55 :=
  upper_step 26 103 128 55 0
    (by decide) prime_26 upper_26_128 lower_26_1

theorem upper_28_128 : Upper (oddPrimorial 28) 128 55 :=
  upper_step 27 107 128 55 0
    (by decide) prime_27 upper_27_128 lower_27_1

theorem upper_29_128 : Upper (oddPrimorial 29) 128 55 :=
  upper_step 28 109 128 55 0
    (by decide) prime_28 upper_28_128 lower_28_1

theorem upper_30_128 : Upper (oddPrimorial 30) 128 55 :=
  upper_step 29 113 128 55 0
    (by decide) prime_29 upper_29_128 lower_29_1

theorem upper_31_128 : Upper (oddPrimorial 31) 128 55 :=
  upper_step 30 127 128 55 0
    (by decide) prime_30 upper_30_128 lower_30_1

theorem upper_122_128 : Upper (oddPrimorial 122) 128 55 :=
  upper_divisor_mono (oddPrimorial_dvd (show 31 ≤ 122 by decide)) upper_31_128

theorem lower_123_86553 : Lower (oddPrimorial 123) 86553 8104 :=
  lower_step 122 677 86553 8159 55
    (by decide) prime_122 lower_122_86553 upper_122_128

theorem upper_6_127 : Upper (oddPrimorial 6) 127 55 :=
  upper_base 127 55 wheel_upper_127

theorem upper_7_127 : Upper (oddPrimorial 7) 127 55 :=
  upper_step 6 17 127 55 0
    (by decide) prime_6 upper_6_127 lower_6_7

theorem upper_8_127 : Upper (oddPrimorial 8) 127 55 :=
  upper_step 7 19 127 55 0
    (by decide) prime_7 upper_7_127 lower_7_6

theorem upper_9_127 : Upper (oddPrimorial 9) 127 55 :=
  upper_step 8 23 127 55 0
    (by decide) prime_8 upper_8_127 lower_8_5

theorem upper_10_127 : Upper (oddPrimorial 10) 127 55 :=
  upper_step 9 29 127 55 0
    (by decide) prime_9 upper_9_127 lower_9_4

theorem upper_11_127 : Upper (oddPrimorial 11) 127 55 :=
  upper_step 10 31 127 55 0
    (by decide) prime_10 upper_10_127 lower_10_4

theorem upper_12_127 : Upper (oddPrimorial 12) 127 55 :=
  upper_step 11 37 127 55 0
    (by decide) prime_11 upper_11_127 lower_11_3

theorem upper_13_127 : Upper (oddPrimorial 13) 127 55 :=
  upper_step 12 41 127 55 0
    (by decide) prime_12 upper_12_127 lower_12_3

theorem upper_14_127 : Upper (oddPrimorial 14) 127 55 :=
  upper_step 13 43 127 55 0
    (by decide) prime_13 upper_13_127 lower_13_2

theorem upper_15_127 : Upper (oddPrimorial 15) 127 55 :=
  upper_step 14 47 127 55 0
    (by decide) prime_14 upper_14_127 lower_14_2

theorem upper_16_127 : Upper (oddPrimorial 16) 127 55 :=
  upper_step 15 53 127 55 0
    (by decide) prime_15 upper_15_127 lower_15_2

theorem upper_17_127 : Upper (oddPrimorial 17) 127 55 :=
  upper_step 16 59 127 55 0
    (by decide) prime_16 upper_16_127 lower_16_2

theorem upper_18_127 : Upper (oddPrimorial 18) 127 55 :=
  upper_step 17 61 127 55 0
    (by decide) prime_17 upper_17_127 lower_17_2

theorem upper_19_127 : Upper (oddPrimorial 19) 127 55 :=
  upper_step 18 67 127 55 0
    (by decide) prime_18 upper_18_127 lower_18_1

theorem upper_20_127 : Upper (oddPrimorial 20) 127 55 :=
  upper_step 19 71 127 55 0
    (by decide) prime_19 upper_19_127 lower_19_1

theorem upper_21_127 : Upper (oddPrimorial 21) 127 55 :=
  upper_step 20 73 127 55 0
    (by decide) prime_20 upper_20_127 lower_20_1

theorem upper_22_127 : Upper (oddPrimorial 22) 127 55 :=
  upper_step 21 79 127 55 0
    (by decide) prime_21 upper_21_127 lower_21_1

theorem upper_23_127 : Upper (oddPrimorial 23) 127 55 :=
  upper_step 22 83 127 55 0
    (by decide) prime_22 upper_22_127 lower_22_1

theorem upper_24_127 : Upper (oddPrimorial 24) 127 55 :=
  upper_step 23 89 127 55 0
    (by decide) prime_23 upper_23_127 lower_23_1

theorem upper_25_127 : Upper (oddPrimorial 25) 127 55 :=
  upper_step 24 97 127 55 0
    (by decide) prime_24 upper_24_127 lower_24_1

theorem upper_26_127 : Upper (oddPrimorial 26) 127 55 :=
  upper_step 25 101 127 55 0
    (by decide) prime_25 upper_25_127 lower_25_1

theorem upper_27_127 : Upper (oddPrimorial 27) 127 55 :=
  upper_step 26 103 127 55 0
    (by decide) prime_26 upper_26_127 lower_26_1

theorem upper_28_127 : Upper (oddPrimorial 28) 127 55 :=
  upper_step 27 107 127 55 0
    (by decide) prime_27 upper_27_127 lower_27_1

theorem upper_29_127 : Upper (oddPrimorial 29) 127 55 :=
  upper_step 28 109 127 55 0
    (by decide) prime_28 upper_28_127 lower_28_1

theorem upper_30_127 : Upper (oddPrimorial 30) 127 55 :=
  upper_step 29 113 127 55 0
    (by decide) prime_29 upper_29_127 lower_29_1

theorem upper_31_127 : Upper (oddPrimorial 31) 127 55 :=
  upper_step 30 127 127 55 0
    (by decide) prime_30 upper_30_127 lower_30_1

theorem upper_123_127 : Upper (oddPrimorial 123) 127 55 :=
  upper_divisor_mono (oddPrimorial_dvd (show 31 ≤ 123 by decide)) upper_31_127

theorem lower_124_86553 : Lower (oddPrimorial 124) 86553 8049 :=
  lower_step 123 683 86553 8104 55
    (by decide) prime_123 lower_123_86553 upper_123_127

theorem upper_6_126 : Upper (oddPrimorial 6) 126 54 :=
  upper_base 126 54 wheel_upper_126

theorem upper_7_126 : Upper (oddPrimorial 7) 126 54 :=
  upper_step 6 17 126 54 0
    (by decide) prime_6 upper_6_126 lower_6_7

theorem upper_8_126 : Upper (oddPrimorial 8) 126 54 :=
  upper_step 7 19 126 54 0
    (by decide) prime_7 upper_7_126 lower_7_6

theorem upper_9_126 : Upper (oddPrimorial 9) 126 54 :=
  upper_step 8 23 126 54 0
    (by decide) prime_8 upper_8_126 lower_8_5

theorem upper_10_126 : Upper (oddPrimorial 10) 126 54 :=
  upper_step 9 29 126 54 0
    (by decide) prime_9 upper_9_126 lower_9_4

theorem upper_11_126 : Upper (oddPrimorial 11) 126 54 :=
  upper_step 10 31 126 54 0
    (by decide) prime_10 upper_10_126 lower_10_4

theorem upper_12_126 : Upper (oddPrimorial 12) 126 54 :=
  upper_step 11 37 126 54 0
    (by decide) prime_11 upper_11_126 lower_11_3

theorem upper_13_126 : Upper (oddPrimorial 13) 126 54 :=
  upper_step 12 41 126 54 0
    (by decide) prime_12 upper_12_126 lower_12_3

theorem upper_14_126 : Upper (oddPrimorial 14) 126 54 :=
  upper_step 13 43 126 54 0
    (by decide) prime_13 upper_13_126 lower_13_2

theorem upper_15_126 : Upper (oddPrimorial 15) 126 54 :=
  upper_step 14 47 126 54 0
    (by decide) prime_14 upper_14_126 lower_14_2

theorem upper_16_126 : Upper (oddPrimorial 16) 126 54 :=
  upper_step 15 53 126 54 0
    (by decide) prime_15 upper_15_126 lower_15_2

theorem upper_17_126 : Upper (oddPrimorial 17) 126 54 :=
  upper_step 16 59 126 54 0
    (by decide) prime_16 upper_16_126 lower_16_2

theorem upper_18_126 : Upper (oddPrimorial 18) 126 54 :=
  upper_step 17 61 126 54 0
    (by decide) prime_17 upper_17_126 lower_17_2

theorem upper_19_126 : Upper (oddPrimorial 19) 126 54 :=
  upper_step 18 67 126 54 0
    (by decide) prime_18 upper_18_126 lower_18_1

theorem upper_20_126 : Upper (oddPrimorial 20) 126 54 :=
  upper_step 19 71 126 54 0
    (by decide) prime_19 upper_19_126 lower_19_1

theorem upper_21_126 : Upper (oddPrimorial 21) 126 54 :=
  upper_step 20 73 126 54 0
    (by decide) prime_20 upper_20_126 lower_20_1

theorem upper_22_126 : Upper (oddPrimorial 22) 126 54 :=
  upper_step 21 79 126 54 0
    (by decide) prime_21 upper_21_126 lower_21_1

theorem upper_23_126 : Upper (oddPrimorial 23) 126 54 :=
  upper_step 22 83 126 54 0
    (by decide) prime_22 upper_22_126 lower_22_1

theorem upper_24_126 : Upper (oddPrimorial 24) 126 54 :=
  upper_step 23 89 126 54 0
    (by decide) prime_23 upper_23_126 lower_23_1

end JacobsthalH434
