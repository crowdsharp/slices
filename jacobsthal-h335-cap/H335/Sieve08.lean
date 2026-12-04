import H335.Sieve07


namespace JacobsthalH335
open JacobsthalFormal

theorem lower_19_1 : Lower (oddPrimorial 19) 1 0 :=
  lower_trivial _ _

theorem upper_20_139 : Upper (oddPrimorial 20) 139 59 :=
  upper_step 19 71 139 59 0
    (by decide) prime_19 upper_19_139 lower_19_1

theorem upper_21_139 : Upper (oddPrimorial 21) 139 59 :=
  upper_step 20 73 139 59 0
    (by decide) prime_20 upper_20_139 lower_20_1

theorem upper_22_139 : Upper (oddPrimorial 22) 139 59 :=
  upper_step 21 79 139 59 0
    (by decide) prime_21 upper_21_139 lower_21_1

theorem upper_23_139 : Upper (oddPrimorial 23) 139 59 :=
  upper_step 22 83 139 59 0
    (by decide) prime_22 upper_22_139 lower_22_1

theorem upper_24_139 : Upper (oddPrimorial 24) 139 59 :=
  upper_step 23 89 139 59 0
    (by decide) prime_23 upper_23_139 lower_23_1

theorem upper_25_139 : Upper (oddPrimorial 25) 139 59 :=
  upper_step 24 97 139 59 0
    (by decide) prime_24 upper_24_139 lower_24_1

theorem upper_26_139 : Upper (oddPrimorial 26) 139 59 :=
  upper_step 25 101 139 59 0
    (by decide) prime_25 upper_25_139 lower_25_1

theorem upper_27_139 : Upper (oddPrimorial 27) 139 59 :=
  upper_step 26 103 139 59 0
    (by decide) prime_26 upper_26_139 lower_26_1

theorem upper_28_139 : Upper (oddPrimorial 28) 139 59 :=
  upper_step 27 107 139 59 0
    (by decide) prime_27 upper_27_139 lower_27_1

theorem upper_29_139 : Upper (oddPrimorial 29) 139 59 :=
  upper_step 28 109 139 59 0
    (by decide) prime_28 upper_28_139 lower_28_1

theorem upper_30_139 : Upper (oddPrimorial 30) 139 59 :=
  upper_step 29 113 139 59 0
    (by decide) prime_29 upper_29_139 lower_29_1

theorem upper_31_139 : Upper (oddPrimorial 31) 139 59 :=
  upper_step 30 127 139 59 0
    (by decide) prime_30 upper_30_139 lower_30_1

theorem upper_32_139 : Upper (oddPrimorial 32) 139 59 :=
  upper_step 31 131 139 59 0
    (by decide) prime_31 upper_31_139 lower_31_1

theorem upper_33_139 : Upper (oddPrimorial 33) 139 59 :=
  upper_step 32 137 139 59 0
    (by decide) prime_32 upper_32_139 lower_32_1

theorem upper_34_139 : Upper (oddPrimorial 34) 139 59 :=
  upper_step 33 139 139 59 0
    (by decide) prime_33 upper_33_139 lower_33_1

theorem upper_66_139 : Upper (oddPrimorial 66) 139 59 :=
  upper_divisor_mono (oddPrimorial_dvd (show 34 ≤ 66 by decide)) upper_34_139

theorem lower_67_45831 : Lower (oddPrimorial 67) 45831 6027 :=
  lower_step 66 331 45831 6086 59
    (by decide) prime_66 lower_66_45831 upper_66_139

theorem upper_6_136 : Upper (oddPrimorial 6) 136 57 :=
  upper_base 136 57 wheel_upper_136

theorem upper_7_136 : Upper (oddPrimorial 7) 136 57 :=
  upper_step 6 17 136 57 0
    (by decide) prime_6 upper_6_136 lower_6_8

theorem upper_8_136 : Upper (oddPrimorial 8) 136 57 :=
  upper_step 7 19 136 57 0
    (by decide) prime_7 upper_7_136 lower_7_7

theorem lower_8_5 : Lower (oddPrimorial 8) 5 0 :=
  lower_trivial _ _

theorem upper_9_136 : Upper (oddPrimorial 9) 136 57 :=
  upper_step 8 23 136 57 0
    (by decide) prime_8 upper_8_136 lower_8_5

theorem upper_10_136 : Upper (oddPrimorial 10) 136 57 :=
  upper_step 9 29 136 57 0
    (by decide) prime_9 upper_9_136 lower_9_4

theorem upper_11_136 : Upper (oddPrimorial 11) 136 57 :=
  upper_step 10 31 136 57 0
    (by decide) prime_10 upper_10_136 lower_10_4

theorem upper_12_136 : Upper (oddPrimorial 12) 136 57 :=
  upper_step 11 37 136 57 0
    (by decide) prime_11 upper_11_136 lower_11_3

theorem upper_13_136 : Upper (oddPrimorial 13) 136 57 :=
  upper_step 12 41 136 57 0
    (by decide) prime_12 upper_12_136 lower_12_3

theorem upper_14_136 : Upper (oddPrimorial 14) 136 57 :=
  upper_step 13 43 136 57 0
    (by decide) prime_13 upper_13_136 lower_13_3

theorem upper_15_136 : Upper (oddPrimorial 15) 136 57 :=
  upper_step 14 47 136 57 0
    (by decide) prime_14 upper_14_136 lower_14_2

theorem upper_16_136 : Upper (oddPrimorial 16) 136 57 :=
  upper_step 15 53 136 57 0
    (by decide) prime_15 upper_15_136 lower_15_2

theorem upper_17_136 : Upper (oddPrimorial 17) 136 57 :=
  upper_step 16 59 136 57 0
    (by decide) prime_16 upper_16_136 lower_16_2

theorem upper_18_136 : Upper (oddPrimorial 18) 136 57 :=
  upper_step 17 61 136 57 0
    (by decide) prime_17 upper_17_136 lower_17_2

theorem upper_19_136 : Upper (oddPrimorial 19) 136 57 :=
  upper_step 18 67 136 57 0
    (by decide) prime_18 upper_18_136 lower_18_2

theorem upper_20_136 : Upper (oddPrimorial 20) 136 57 :=
  upper_step 19 71 136 57 0
    (by decide) prime_19 upper_19_136 lower_19_1

theorem upper_21_136 : Upper (oddPrimorial 21) 136 57 :=
  upper_step 20 73 136 57 0
    (by decide) prime_20 upper_20_136 lower_20_1

theorem upper_22_136 : Upper (oddPrimorial 22) 136 57 :=
  upper_step 21 79 136 57 0
    (by decide) prime_21 upper_21_136 lower_21_1

theorem upper_23_136 : Upper (oddPrimorial 23) 136 57 :=
  upper_step 22 83 136 57 0
    (by decide) prime_22 upper_22_136 lower_22_1

theorem upper_24_136 : Upper (oddPrimorial 24) 136 57 :=
  upper_step 23 89 136 57 0
    (by decide) prime_23 upper_23_136 lower_23_1

theorem upper_25_136 : Upper (oddPrimorial 25) 136 57 :=
  upper_step 24 97 136 57 0
    (by decide) prime_24 upper_24_136 lower_24_1

theorem upper_26_136 : Upper (oddPrimorial 26) 136 57 :=
  upper_step 25 101 136 57 0
    (by decide) prime_25 upper_25_136 lower_25_1

theorem upper_27_136 : Upper (oddPrimorial 27) 136 57 :=
  upper_step 26 103 136 57 0
    (by decide) prime_26 upper_26_136 lower_26_1

theorem upper_28_136 : Upper (oddPrimorial 28) 136 57 :=
  upper_step 27 107 136 57 0
    (by decide) prime_27 upper_27_136 lower_27_1

theorem upper_29_136 : Upper (oddPrimorial 29) 136 57 :=
  upper_step 28 109 136 57 0
    (by decide) prime_28 upper_28_136 lower_28_1

theorem upper_30_136 : Upper (oddPrimorial 30) 136 57 :=
  upper_step 29 113 136 57 0
    (by decide) prime_29 upper_29_136 lower_29_1

theorem upper_31_136 : Upper (oddPrimorial 31) 136 57 :=
  upper_step 30 127 136 57 0
    (by decide) prime_30 upper_30_136 lower_30_1

theorem upper_32_136 : Upper (oddPrimorial 32) 136 57 :=
  upper_step 31 131 136 57 0
    (by decide) prime_31 upper_31_136 lower_31_1

theorem upper_67_136 : Upper (oddPrimorial 67) 136 57 :=
  upper_divisor_mono (oddPrimorial_dvd (show 32 ≤ 67 by decide)) upper_32_136

theorem lower_68_45831 : Lower (oddPrimorial 68) 45831 5970 :=
  lower_step 67 337 45831 6027 57
    (by decide) prime_67 lower_67_45831 upper_67_136

theorem upper_6_133 : Upper (oddPrimorial 6) 133 56 :=
  upper_base 133 56 wheel_upper_133

theorem lower_6_7 : Lower (oddPrimorial 6) 7 0 :=
  lower_trivial _ _

theorem upper_7_133 : Upper (oddPrimorial 7) 133 56 :=
  upper_step 6 17 133 56 0
    (by decide) prime_6 upper_6_133 lower_6_7

theorem upper_8_133 : Upper (oddPrimorial 8) 133 56 :=
  upper_step 7 19 133 56 0
    (by decide) prime_7 upper_7_133 lower_7_7

theorem upper_9_133 : Upper (oddPrimorial 9) 133 56 :=
  upper_step 8 23 133 56 0
    (by decide) prime_8 upper_8_133 lower_8_5

theorem upper_10_133 : Upper (oddPrimorial 10) 133 56 :=
  upper_step 9 29 133 56 0
    (by decide) prime_9 upper_9_133 lower_9_4

theorem upper_11_133 : Upper (oddPrimorial 11) 133 56 :=
  upper_step 10 31 133 56 0
    (by decide) prime_10 upper_10_133 lower_10_4

theorem upper_12_133 : Upper (oddPrimorial 12) 133 56 :=
  upper_step 11 37 133 56 0
    (by decide) prime_11 upper_11_133 lower_11_3

theorem upper_13_133 : Upper (oddPrimorial 13) 133 56 :=
  upper_step 12 41 133 56 0
    (by decide) prime_12 upper_12_133 lower_12_3

theorem upper_14_133 : Upper (oddPrimorial 14) 133 56 :=
  upper_step 13 43 133 56 0
    (by decide) prime_13 upper_13_133 lower_13_3

theorem upper_15_133 : Upper (oddPrimorial 15) 133 56 :=
  upper_step 14 47 133 56 0
    (by decide) prime_14 upper_14_133 lower_14_2

theorem upper_16_133 : Upper (oddPrimorial 16) 133 56 :=
  upper_step 15 53 133 56 0
    (by decide) prime_15 upper_15_133 lower_15_2

theorem upper_17_133 : Upper (oddPrimorial 17) 133 56 :=
  upper_step 16 59 133 56 0
    (by decide) prime_16 upper_16_133 lower_16_2

theorem upper_18_133 : Upper (oddPrimorial 18) 133 56 :=
  upper_step 17 61 133 56 0
    (by decide) prime_17 upper_17_133 lower_17_2

theorem lower_18_1 : Lower (oddPrimorial 18) 1 0 :=
  lower_trivial _ _

theorem upper_19_133 : Upper (oddPrimorial 19) 133 56 :=
  upper_step 18 67 133 56 0
    (by decide) prime_18 upper_18_133 lower_18_1

theorem upper_20_133 : Upper (oddPrimorial 20) 133 56 :=
  upper_step 19 71 133 56 0
    (by decide) prime_19 upper_19_133 lower_19_1

theorem upper_21_133 : Upper (oddPrimorial 21) 133 56 :=
  upper_step 20 73 133 56 0
    (by decide) prime_20 upper_20_133 lower_20_1

theorem upper_22_133 : Upper (oddPrimorial 22) 133 56 :=
  upper_step 21 79 133 56 0
    (by decide) prime_21 upper_21_133 lower_21_1

theorem upper_23_133 : Upper (oddPrimorial 23) 133 56 :=
  upper_step 22 83 133 56 0
    (by decide) prime_22 upper_22_133 lower_22_1

theorem upper_24_133 : Upper (oddPrimorial 24) 133 56 :=
  upper_step 23 89 133 56 0
    (by decide) prime_23 upper_23_133 lower_23_1

theorem upper_25_133 : Upper (oddPrimorial 25) 133 56 :=
  upper_step 24 97 133 56 0
    (by decide) prime_24 upper_24_133 lower_24_1

theorem upper_26_133 : Upper (oddPrimorial 26) 133 56 :=
  upper_step 25 101 133 56 0
    (by decide) prime_25 upper_25_133 lower_25_1

theorem upper_27_133 : Upper (oddPrimorial 27) 133 56 :=
  upper_step 26 103 133 56 0
    (by decide) prime_26 upper_26_133 lower_26_1

theorem upper_28_133 : Upper (oddPrimorial 28) 133 56 :=
  upper_step 27 107 133 56 0
    (by decide) prime_27 upper_27_133 lower_27_1

theorem upper_29_133 : Upper (oddPrimorial 29) 133 56 :=
  upper_step 28 109 133 56 0
    (by decide) prime_28 upper_28_133 lower_28_1

theorem upper_30_133 : Upper (oddPrimorial 30) 133 56 :=
  upper_step 29 113 133 56 0
    (by decide) prime_29 upper_29_133 lower_29_1

theorem upper_31_133 : Upper (oddPrimorial 31) 133 56 :=
  upper_step 30 127 133 56 0
    (by decide) prime_30 upper_30_133 lower_30_1

theorem upper_32_133 : Upper (oddPrimorial 32) 133 56 :=
  upper_step 31 131 133 56 0
    (by decide) prime_31 upper_31_133 lower_31_1

theorem upper_68_133 : Upper (oddPrimorial 68) 133 56 :=
  upper_divisor_mono (oddPrimorial_dvd (show 32 ≤ 68 by decide)) upper_32_133

theorem lower_69_45831 : Lower (oddPrimorial 69) 45831 5914 :=
  lower_step 68 347 45831 5970 56
    (by decide) prime_68 lower_68_45831 upper_68_133

theorem upper_6_132 : Upper (oddPrimorial 6) 132 55 :=
  upper_base 132 55 wheel_upper_132

theorem upper_7_132 : Upper (oddPrimorial 7) 132 55 :=
  upper_step 6 17 132 55 0
    (by decide) prime_6 upper_6_132 lower_6_7

theorem lower_7_6 : Lower (oddPrimorial 7) 6 0 :=
  lower_trivial _ _

theorem upper_8_132 : Upper (oddPrimorial 8) 132 55 :=
  upper_step 7 19 132 55 0
    (by decide) prime_7 upper_7_132 lower_7_6

theorem upper_9_132 : Upper (oddPrimorial 9) 132 55 :=
  upper_step 8 23 132 55 0
    (by decide) prime_8 upper_8_132 lower_8_5

theorem upper_10_132 : Upper (oddPrimorial 10) 132 55 :=
  upper_step 9 29 132 55 0
    (by decide) prime_9 upper_9_132 lower_9_4

theorem upper_11_132 : Upper (oddPrimorial 11) 132 55 :=
  upper_step 10 31 132 55 0
    (by decide) prime_10 upper_10_132 lower_10_4

theorem upper_12_132 : Upper (oddPrimorial 12) 132 55 :=
  upper_step 11 37 132 55 0
    (by decide) prime_11 upper_11_132 lower_11_3

theorem upper_13_132 : Upper (oddPrimorial 13) 132 55 :=
  upper_step 12 41 132 55 0
    (by decide) prime_12 upper_12_132 lower_12_3

theorem upper_14_132 : Upper (oddPrimorial 14) 132 55 :=
  upper_step 13 43 132 55 0
    (by decide) prime_13 upper_13_132 lower_13_3

theorem upper_15_132 : Upper (oddPrimorial 15) 132 55 :=
  upper_step 14 47 132 55 0
    (by decide) prime_14 upper_14_132 lower_14_2

theorem upper_16_132 : Upper (oddPrimorial 16) 132 55 :=
  upper_step 15 53 132 55 0
    (by decide) prime_15 upper_15_132 lower_15_2

theorem upper_17_132 : Upper (oddPrimorial 17) 132 55 :=
  upper_step 16 59 132 55 0
    (by decide) prime_16 upper_16_132 lower_16_2

theorem upper_18_132 : Upper (oddPrimorial 18) 132 55 :=
  upper_step 17 61 132 55 0
    (by decide) prime_17 upper_17_132 lower_17_2

theorem upper_19_132 : Upper (oddPrimorial 19) 132 55 :=
  upper_step 18 67 132 55 0
    (by decide) prime_18 upper_18_132 lower_18_1

theorem upper_20_132 : Upper (oddPrimorial 20) 132 55 :=
  upper_step 19 71 132 55 0
    (by decide) prime_19 upper_19_132 lower_19_1

theorem upper_21_132 : Upper (oddPrimorial 21) 132 55 :=
  upper_step 20 73 132 55 0
    (by decide) prime_20 upper_20_132 lower_20_1

theorem upper_22_132 : Upper (oddPrimorial 22) 132 55 :=
  upper_step 21 79 132 55 0
    (by decide) prime_21 upper_21_132 lower_21_1

theorem upper_23_132 : Upper (oddPrimorial 23) 132 55 :=
  upper_step 22 83 132 55 0
    (by decide) prime_22 upper_22_132 lower_22_1

theorem upper_24_132 : Upper (oddPrimorial 24) 132 55 :=
  upper_step 23 89 132 55 0
    (by decide) prime_23 upper_23_132 lower_23_1

theorem upper_25_132 : Upper (oddPrimorial 25) 132 55 :=
  upper_step 24 97 132 55 0
    (by decide) prime_24 upper_24_132 lower_24_1

theorem upper_26_132 : Upper (oddPrimorial 26) 132 55 :=
  upper_step 25 101 132 55 0
    (by decide) prime_25 upper_25_132 lower_25_1

theorem upper_27_132 : Upper (oddPrimorial 27) 132 55 :=
  upper_step 26 103 132 55 0
    (by decide) prime_26 upper_26_132 lower_26_1

theorem upper_28_132 : Upper (oddPrimorial 28) 132 55 :=
  upper_step 27 107 132 55 0
    (by decide) prime_27 upper_27_132 lower_27_1

theorem upper_29_132 : Upper (oddPrimorial 29) 132 55 :=
  upper_step 28 109 132 55 0
    (by decide) prime_28 upper_28_132 lower_28_1

theorem upper_30_132 : Upper (oddPrimorial 30) 132 55 :=
  upper_step 29 113 132 55 0
    (by decide) prime_29 upper_29_132 lower_29_1

theorem upper_31_132 : Upper (oddPrimorial 31) 132 55 :=
  upper_step 30 127 132 55 0
    (by decide) prime_30 upper_30_132 lower_30_1

theorem upper_32_132 : Upper (oddPrimorial 32) 132 55 :=
  upper_step 31 131 132 55 0
    (by decide) prime_31 upper_31_132 lower_31_1

theorem upper_69_132 : Upper (oddPrimorial 69) 132 55 :=
  upper_divisor_mono (oddPrimorial_dvd (show 32 ≤ 69 by decide)) upper_32_132

theorem lower_70_45831 : Lower (oddPrimorial 70) 45831 5859 :=
  lower_step 69 349 45831 5914 55
    (by decide) prime_69 lower_69_45831 upper_69_132

theorem upper_6_130 : Upper (oddPrimorial 6) 130 55 :=
  upper_base 130 55 wheel_upper_130

theorem upper_7_130 : Upper (oddPrimorial 7) 130 55 :=
  upper_step 6 17 130 55 0
    (by decide) prime_6 upper_6_130 lower_6_7

theorem upper_8_130 : Upper (oddPrimorial 8) 130 55 :=
  upper_step 7 19 130 55 0
    (by decide) prime_7 upper_7_130 lower_7_6

theorem upper_9_130 : Upper (oddPrimorial 9) 130 55 :=
  upper_step 8 23 130 55 0
    (by decide) prime_8 upper_8_130 lower_8_5

theorem upper_10_130 : Upper (oddPrimorial 10) 130 55 :=
  upper_step 9 29 130 55 0
    (by decide) prime_9 upper_9_130 lower_9_4

theorem upper_11_130 : Upper (oddPrimorial 11) 130 55 :=
  upper_step 10 31 130 55 0
    (by decide) prime_10 upper_10_130 lower_10_4

theorem upper_12_130 : Upper (oddPrimorial 12) 130 55 :=
  upper_step 11 37 130 55 0
    (by decide) prime_11 upper_11_130 lower_11_3

theorem upper_13_130 : Upper (oddPrimorial 13) 130 55 :=
  upper_step 12 41 130 55 0
    (by decide) prime_12 upper_12_130 lower_12_3

theorem upper_14_130 : Upper (oddPrimorial 14) 130 55 :=
  upper_step 13 43 130 55 0
    (by decide) prime_13 upper_13_130 lower_13_3

theorem upper_15_130 : Upper (oddPrimorial 15) 130 55 :=
  upper_step 14 47 130 55 0
    (by decide) prime_14 upper_14_130 lower_14_2

theorem upper_16_130 : Upper (oddPrimorial 16) 130 55 :=
  upper_step 15 53 130 55 0
    (by decide) prime_15 upper_15_130 lower_15_2

theorem upper_17_130 : Upper (oddPrimorial 17) 130 55 :=
  upper_step 16 59 130 55 0
    (by decide) prime_16 upper_16_130 lower_16_2

theorem upper_18_130 : Upper (oddPrimorial 18) 130 55 :=
  upper_step 17 61 130 55 0
    (by decide) prime_17 upper_17_130 lower_17_2

theorem upper_19_130 : Upper (oddPrimorial 19) 130 55 :=
  upper_step 18 67 130 55 0
    (by decide) prime_18 upper_18_130 lower_18_1

theorem upper_20_130 : Upper (oddPrimorial 20) 130 55 :=
  upper_step 19 71 130 55 0
    (by decide) prime_19 upper_19_130 lower_19_1

theorem upper_21_130 : Upper (oddPrimorial 21) 130 55 :=
  upper_step 20 73 130 55 0
    (by decide) prime_20 upper_20_130 lower_20_1

theorem upper_22_130 : Upper (oddPrimorial 22) 130 55 :=
  upper_step 21 79 130 55 0
    (by decide) prime_21 upper_21_130 lower_21_1

theorem upper_23_130 : Upper (oddPrimorial 23) 130 55 :=
  upper_step 22 83 130 55 0
    (by decide) prime_22 upper_22_130 lower_22_1

theorem upper_24_130 : Upper (oddPrimorial 24) 130 55 :=
  upper_step 23 89 130 55 0
    (by decide) prime_23 upper_23_130 lower_23_1

theorem upper_25_130 : Upper (oddPrimorial 25) 130 55 :=
  upper_step 24 97 130 55 0
    (by decide) prime_24 upper_24_130 lower_24_1

theorem upper_26_130 : Upper (oddPrimorial 26) 130 55 :=
  upper_step 25 101 130 55 0
    (by decide) prime_25 upper_25_130 lower_25_1

theorem upper_27_130 : Upper (oddPrimorial 27) 130 55 :=
  upper_step 26 103 130 55 0
    (by decide) prime_26 upper_26_130 lower_26_1

theorem upper_28_130 : Upper (oddPrimorial 28) 130 55 :=
  upper_step 27 107 130 55 0
    (by decide) prime_27 upper_27_130 lower_27_1

theorem upper_29_130 : Upper (oddPrimorial 29) 130 55 :=
  upper_step 28 109 130 55 0
    (by decide) prime_28 upper_28_130 lower_28_1

theorem upper_30_130 : Upper (oddPrimorial 30) 130 55 :=
  upper_step 29 113 130 55 0
    (by decide) prime_29 upper_29_130 lower_29_1

theorem upper_31_130 : Upper (oddPrimorial 31) 130 55 :=
  upper_step 30 127 130 55 0
    (by decide) prime_30 upper_30_130 lower_30_1

theorem upper_70_130 : Upper (oddPrimorial 70) 130 55 :=
  upper_divisor_mono (oddPrimorial_dvd (show 31 ≤ 70 by decide)) upper_31_130

theorem lower_71_45831 : Lower (oddPrimorial 71) 45831 5804 :=
  lower_step 70 353 45831 5859 55
    (by decide) prime_70 lower_70_45831 upper_70_130

theorem upper_6_128 : Upper (oddPrimorial 6) 128 54 :=
  upper_base 128 54 wheel_upper_128

theorem upper_7_128 : Upper (oddPrimorial 7) 128 54 :=
  upper_step 6 17 128 54 0
    (by decide) prime_6 upper_6_128 lower_6_7

theorem upper_8_128 : Upper (oddPrimorial 8) 128 54 :=
  upper_step 7 19 128 54 0
    (by decide) prime_7 upper_7_128 lower_7_6

theorem upper_9_128 : Upper (oddPrimorial 9) 128 54 :=
  upper_step 8 23 128 54 0
    (by decide) prime_8 upper_8_128 lower_8_5

theorem upper_10_128 : Upper (oddPrimorial 10) 128 54 :=
  upper_step 9 29 128 54 0
    (by decide) prime_9 upper_9_128 lower_9_4

theorem upper_11_128 : Upper (oddPrimorial 11) 128 54 :=
  upper_step 10 31 128 54 0
    (by decide) prime_10 upper_10_128 lower_10_4

theorem upper_12_128 : Upper (oddPrimorial 12) 128 54 :=
  upper_step 11 37 128 54 0
    (by decide) prime_11 upper_11_128 lower_11_3

theorem upper_13_128 : Upper (oddPrimorial 13) 128 54 :=
  upper_step 12 41 128 54 0
    (by decide) prime_12 upper_12_128 lower_12_3

theorem lower_13_2 : Lower (oddPrimorial 13) 2 0 :=
  lower_trivial _ _

theorem upper_14_128 : Upper (oddPrimorial 14) 128 54 :=
  upper_step 13 43 128 54 0
    (by decide) prime_13 upper_13_128 lower_13_2

theorem upper_15_128 : Upper (oddPrimorial 15) 128 54 :=
  upper_step 14 47 128 54 0
    (by decide) prime_14 upper_14_128 lower_14_2

theorem upper_16_128 : Upper (oddPrimorial 16) 128 54 :=
  upper_step 15 53 128 54 0
    (by decide) prime_15 upper_15_128 lower_15_2

theorem upper_17_128 : Upper (oddPrimorial 17) 128 54 :=
  upper_step 16 59 128 54 0
    (by decide) prime_16 upper_16_128 lower_16_2

theorem upper_18_128 : Upper (oddPrimorial 18) 128 54 :=
  upper_step 17 61 128 54 0
    (by decide) prime_17 upper_17_128 lower_17_2

theorem upper_19_128 : Upper (oddPrimorial 19) 128 54 :=
  upper_step 18 67 128 54 0
    (by decide) prime_18 upper_18_128 lower_18_1

theorem upper_20_128 : Upper (oddPrimorial 20) 128 54 :=
  upper_step 19 71 128 54 0
    (by decide) prime_19 upper_19_128 lower_19_1

theorem upper_21_128 : Upper (oddPrimorial 21) 128 54 :=
  upper_step 20 73 128 54 0
    (by decide) prime_20 upper_20_128 lower_20_1

theorem upper_22_128 : Upper (oddPrimorial 22) 128 54 :=
  upper_step 21 79 128 54 0
    (by decide) prime_21 upper_21_128 lower_21_1

theorem upper_23_128 : Upper (oddPrimorial 23) 128 54 :=
  upper_step 22 83 128 54 0
    (by decide) prime_22 upper_22_128 lower_22_1

theorem upper_24_128 : Upper (oddPrimorial 24) 128 54 :=
  upper_step 23 89 128 54 0
    (by decide) prime_23 upper_23_128 lower_23_1

theorem upper_25_128 : Upper (oddPrimorial 25) 128 54 :=
  upper_step 24 97 128 54 0
    (by decide) prime_24 upper_24_128 lower_24_1

theorem upper_26_128 : Upper (oddPrimorial 26) 128 54 :=
  upper_step 25 101 128 54 0
    (by decide) prime_25 upper_25_128 lower_25_1

theorem upper_27_128 : Upper (oddPrimorial 27) 128 54 :=
  upper_step 26 103 128 54 0
    (by decide) prime_26 upper_26_128 lower_26_1

theorem upper_28_128 : Upper (oddPrimorial 28) 128 54 :=
  upper_step 27 107 128 54 0
    (by decide) prime_27 upper_27_128 lower_27_1

theorem upper_29_128 : Upper (oddPrimorial 29) 128 54 :=
  upper_step 28 109 128 54 0
    (by decide) prime_28 upper_28_128 lower_28_1

theorem upper_30_128 : Upper (oddPrimorial 30) 128 54 :=
  upper_step 29 113 128 54 0
    (by decide) prime_29 upper_29_128 lower_29_1

theorem upper_31_128 : Upper (oddPrimorial 31) 128 54 :=
  upper_step 30 127 128 54 0
    (by decide) prime_30 upper_30_128 lower_30_1

theorem upper_71_128 : Upper (oddPrimorial 71) 128 54 :=
  upper_divisor_mono (oddPrimorial_dvd (show 31 ≤ 71 by decide)) upper_31_128

theorem lower_72_45831 : Lower (oddPrimorial 72) 45831 5750 :=
  lower_step 71 359 45831 5804 54
    (by decide) prime_71 lower_71_45831 upper_71_128

theorem upper_6_125 : Upper (oddPrimorial 6) 125 53 :=
  upper_base 125 53 wheel_upper_125

theorem upper_7_125 : Upper (oddPrimorial 7) 125 53 :=
  upper_step 6 17 125 53 0
    (by decide) prime_6 upper_6_125 lower_6_7

theorem upper_8_125 : Upper (oddPrimorial 8) 125 53 :=
  upper_step 7 19 125 53 0
    (by decide) prime_7 upper_7_125 lower_7_6

theorem upper_9_125 : Upper (oddPrimorial 9) 125 53 :=
  upper_step 8 23 125 53 0
    (by decide) prime_8 upper_8_125 lower_8_5

theorem upper_10_125 : Upper (oddPrimorial 10) 125 53 :=
  upper_step 9 29 125 53 0
    (by decide) prime_9 upper_9_125 lower_9_4

theorem upper_11_125 : Upper (oddPrimorial 11) 125 53 :=
  upper_step 10 31 125 53 0
    (by decide) prime_10 upper_10_125 lower_10_4

theorem upper_12_125 : Upper (oddPrimorial 12) 125 53 :=
  upper_step 11 37 125 53 0
    (by decide) prime_11 upper_11_125 lower_11_3

theorem upper_13_125 : Upper (oddPrimorial 13) 125 53 :=
  upper_step 12 41 125 53 0
    (by decide) prime_12 upper_12_125 lower_12_3

theorem upper_14_125 : Upper (oddPrimorial 14) 125 53 :=
  upper_step 13 43 125 53 0
    (by decide) prime_13 upper_13_125 lower_13_2

theorem upper_15_125 : Upper (oddPrimorial 15) 125 53 :=
  upper_step 14 47 125 53 0
    (by decide) prime_14 upper_14_125 lower_14_2

theorem upper_16_125 : Upper (oddPrimorial 16) 125 53 :=
  upper_step 15 53 125 53 0
    (by decide) prime_15 upper_15_125 lower_15_2

theorem upper_17_125 : Upper (oddPrimorial 17) 125 53 :=
  upper_step 16 59 125 53 0
    (by decide) prime_16 upper_16_125 lower_16_2

theorem upper_18_125 : Upper (oddPrimorial 18) 125 53 :=
  upper_step 17 61 125 53 0
    (by decide) prime_17 upper_17_125 lower_17_2

theorem upper_19_125 : Upper (oddPrimorial 19) 125 53 :=
  upper_step 18 67 125 53 0
    (by decide) prime_18 upper_18_125 lower_18_1

theorem upper_20_125 : Upper (oddPrimorial 20) 125 53 :=
  upper_step 19 71 125 53 0
    (by decide) prime_19 upper_19_125 lower_19_1

theorem upper_21_125 : Upper (oddPrimorial 21) 125 53 :=
  upper_step 20 73 125 53 0
    (by decide) prime_20 upper_20_125 lower_20_1

theorem upper_22_125 : Upper (oddPrimorial 22) 125 53 :=
  upper_step 21 79 125 53 0
    (by decide) prime_21 upper_21_125 lower_21_1

theorem upper_23_125 : Upper (oddPrimorial 23) 125 53 :=
  upper_step 22 83 125 53 0
    (by decide) prime_22 upper_22_125 lower_22_1

theorem upper_24_125 : Upper (oddPrimorial 24) 125 53 :=
  upper_step 23 89 125 53 0
    (by decide) prime_23 upper_23_125 lower_23_1

theorem upper_25_125 : Upper (oddPrimorial 25) 125 53 :=
  upper_step 24 97 125 53 0
    (by decide) prime_24 upper_24_125 lower_24_1

theorem upper_26_125 : Upper (oddPrimorial 26) 125 53 :=
  upper_step 25 101 125 53 0
    (by decide) prime_25 upper_25_125 lower_25_1

theorem upper_27_125 : Upper (oddPrimorial 27) 125 53 :=
  upper_step 26 103 125 53 0
    (by decide) prime_26 upper_26_125 lower_26_1

theorem upper_28_125 : Upper (oddPrimorial 28) 125 53 :=
  upper_step 27 107 125 53 0
    (by decide) prime_27 upper_27_125 lower_27_1

theorem upper_29_125 : Upper (oddPrimorial 29) 125 53 :=
  upper_step 28 109 125 53 0
    (by decide) prime_28 upper_28_125 lower_28_1

theorem upper_30_125 : Upper (oddPrimorial 30) 125 53 :=
  upper_step 29 113 125 53 0
    (by decide) prime_29 upper_29_125 lower_29_1

theorem upper_72_125 : Upper (oddPrimorial 72) 125 53 :=
  upper_divisor_mono (oddPrimorial_dvd (show 30 ≤ 72 by decide)) upper_30_125

theorem lower_73_45831 : Lower (oddPrimorial 73) 45831 5697 :=
  lower_step 72 367 45831 5750 53
    (by decide) prime_72 lower_72_45831 upper_72_125

theorem upper_6_123 : Upper (oddPrimorial 6) 123 52 :=
  upper_base 123 52 wheel_upper_123

theorem upper_7_123 : Upper (oddPrimorial 7) 123 52 :=
  upper_step 6 17 123 52 0
    (by decide) prime_6 upper_6_123 lower_6_7

theorem upper_8_123 : Upper (oddPrimorial 8) 123 52 :=
  upper_step 7 19 123 52 0
    (by decide) prime_7 upper_7_123 lower_7_6

theorem upper_9_123 : Upper (oddPrimorial 9) 123 52 :=
  upper_step 8 23 123 52 0
    (by decide) prime_8 upper_8_123 lower_8_5

theorem upper_10_123 : Upper (oddPrimorial 10) 123 52 :=
  upper_step 9 29 123 52 0
    (by decide) prime_9 upper_9_123 lower_9_4

theorem lower_10_3 : Lower (oddPrimorial 10) 3 0 :=
  lower_trivial _ _

theorem upper_11_123 : Upper (oddPrimorial 11) 123 52 :=
  upper_step 10 31 123 52 0
    (by decide) prime_10 upper_10_123 lower_10_3

theorem upper_12_123 : Upper (oddPrimorial 12) 123 52 :=
  upper_step 11 37 123 52 0
    (by decide) prime_11 upper_11_123 lower_11_3

theorem upper_13_123 : Upper (oddPrimorial 13) 123 52 :=
  upper_step 12 41 123 52 0
    (by decide) prime_12 upper_12_123 lower_12_3

theorem upper_14_123 : Upper (oddPrimorial 14) 123 52 :=
  upper_step 13 43 123 52 0
    (by decide) prime_13 upper_13_123 lower_13_2

theorem upper_15_123 : Upper (oddPrimorial 15) 123 52 :=
  upper_step 14 47 123 52 0
    (by decide) prime_14 upper_14_123 lower_14_2

theorem upper_16_123 : Upper (oddPrimorial 16) 123 52 :=
  upper_step 15 53 123 52 0
    (by decide) prime_15 upper_15_123 lower_15_2

theorem upper_17_123 : Upper (oddPrimorial 17) 123 52 :=
  upper_step 16 59 123 52 0
    (by decide) prime_16 upper_16_123 lower_16_2

theorem upper_18_123 : Upper (oddPrimorial 18) 123 52 :=
  upper_step 17 61 123 52 0
    (by decide) prime_17 upper_17_123 lower_17_2

theorem upper_19_123 : Upper (oddPrimorial 19) 123 52 :=
  upper_step 18 67 123 52 0
    (by decide) prime_18 upper_18_123 lower_18_1

theorem upper_20_123 : Upper (oddPrimorial 20) 123 52 :=
  upper_step 19 71 123 52 0
    (by decide) prime_19 upper_19_123 lower_19_1

theorem upper_21_123 : Upper (oddPrimorial 21) 123 52 :=
  upper_step 20 73 123 52 0
    (by decide) prime_20 upper_20_123 lower_20_1

theorem upper_22_123 : Upper (oddPrimorial 22) 123 52 :=
  upper_step 21 79 123 52 0
    (by decide) prime_21 upper_21_123 lower_21_1

theorem upper_23_123 : Upper (oddPrimorial 23) 123 52 :=
  upper_step 22 83 123 52 0
    (by decide) prime_22 upper_22_123 lower_22_1

theorem upper_24_123 : Upper (oddPrimorial 24) 123 52 :=
  upper_step 23 89 123 52 0
    (by decide) prime_23 upper_23_123 lower_23_1

theorem upper_25_123 : Upper (oddPrimorial 25) 123 52 :=
  upper_step 24 97 123 52 0
    (by decide) prime_24 upper_24_123 lower_24_1

theorem upper_26_123 : Upper (oddPrimorial 26) 123 52 :=
  upper_step 25 101 123 52 0
    (by decide) prime_25 upper_25_123 lower_25_1

theorem upper_27_123 : Upper (oddPrimorial 27) 123 52 :=
  upper_step 26 103 123 52 0
    (by decide) prime_26 upper_26_123 lower_26_1

theorem upper_28_123 : Upper (oddPrimorial 28) 123 52 :=
  upper_step 27 107 123 52 0
    (by decide) prime_27 upper_27_123 lower_27_1

theorem upper_29_123 : Upper (oddPrimorial 29) 123 52 :=
  upper_step 28 109 123 52 0
    (by decide) prime_28 upper_28_123 lower_28_1

theorem upper_30_123 : Upper (oddPrimorial 30) 123 52 :=
  upper_step 29 113 123 52 0
    (by decide) prime_29 upper_29_123 lower_29_1

theorem upper_73_123 : Upper (oddPrimorial 73) 123 52 :=
  upper_divisor_mono (oddPrimorial_dvd (show 30 ≤ 73 by decide)) upper_30_123

theorem lower_74_45831 : Lower (oddPrimorial 74) 45831 5645 :=
  lower_step 73 373 45831 5697 52
    (by decide) prime_73 lower_73_45831 upper_73_123

theorem upper_6_121 : Upper (oddPrimorial 6) 121 51 :=
  upper_base 121 51 wheel_upper_121

theorem upper_7_121 : Upper (oddPrimorial 7) 121 51 :=
  upper_step 6 17 121 51 0
    (by decide) prime_6 upper_6_121 lower_6_7

theorem upper_8_121 : Upper (oddPrimorial 8) 121 51 :=
  upper_step 7 19 121 51 0
    (by decide) prime_7 upper_7_121 lower_7_6

theorem upper_9_121 : Upper (oddPrimorial 9) 121 51 :=
  upper_step 8 23 121 51 0
    (by decide) prime_8 upper_8_121 lower_8_5

theorem upper_10_121 : Upper (oddPrimorial 10) 121 51 :=
  upper_step 9 29 121 51 0
    (by decide) prime_9 upper_9_121 lower_9_4

theorem upper_11_121 : Upper (oddPrimorial 11) 121 51 :=
  upper_step 10 31 121 51 0
    (by decide) prime_10 upper_10_121 lower_10_3

theorem upper_12_121 : Upper (oddPrimorial 12) 121 51 :=
  upper_step 11 37 121 51 0
    (by decide) prime_11 upper_11_121 lower_11_3

theorem lower_12_2 : Lower (oddPrimorial 12) 2 0 :=
  lower_trivial _ _

theorem upper_13_121 : Upper (oddPrimorial 13) 121 51 :=
  upper_step 12 41 121 51 0
    (by decide) prime_12 upper_12_121 lower_12_2

theorem upper_14_121 : Upper (oddPrimorial 14) 121 51 :=
  upper_step 13 43 121 51 0
    (by decide) prime_13 upper_13_121 lower_13_2

theorem upper_15_121 : Upper (oddPrimorial 15) 121 51 :=
  upper_step 14 47 121 51 0
    (by decide) prime_14 upper_14_121 lower_14_2

theorem upper_16_121 : Upper (oddPrimorial 16) 121 51 :=
  upper_step 15 53 121 51 0
    (by decide) prime_15 upper_15_121 lower_15_2

theorem upper_17_121 : Upper (oddPrimorial 17) 121 51 :=
  upper_step 16 59 121 51 0
    (by decide) prime_16 upper_16_121 lower_16_2

theorem lower_17_1 : Lower (oddPrimorial 17) 1 0 :=
  lower_trivial _ _

theorem upper_18_121 : Upper (oddPrimorial 18) 121 51 :=
  upper_step 17 61 121 51 0
    (by decide) prime_17 upper_17_121 lower_17_1

theorem upper_19_121 : Upper (oddPrimorial 19) 121 51 :=
  upper_step 18 67 121 51 0
    (by decide) prime_18 upper_18_121 lower_18_1

theorem upper_20_121 : Upper (oddPrimorial 20) 121 51 :=
  upper_step 19 71 121 51 0
    (by decide) prime_19 upper_19_121 lower_19_1

theorem upper_21_121 : Upper (oddPrimorial 21) 121 51 :=
  upper_step 20 73 121 51 0
    (by decide) prime_20 upper_20_121 lower_20_1

theorem upper_22_121 : Upper (oddPrimorial 22) 121 51 :=
  upper_step 21 79 121 51 0
    (by decide) prime_21 upper_21_121 lower_21_1

theorem upper_23_121 : Upper (oddPrimorial 23) 121 51 :=
  upper_step 22 83 121 51 0
    (by decide) prime_22 upper_22_121 lower_22_1

theorem upper_24_121 : Upper (oddPrimorial 24) 121 51 :=
  upper_step 23 89 121 51 0
    (by decide) prime_23 upper_23_121 lower_23_1

theorem upper_25_121 : Upper (oddPrimorial 25) 121 51 :=
  upper_step 24 97 121 51 0
    (by decide) prime_24 upper_24_121 lower_24_1

theorem upper_26_121 : Upper (oddPrimorial 26) 121 51 :=
  upper_step 25 101 121 51 0
    (by decide) prime_25 upper_25_121 lower_25_1

theorem upper_27_121 : Upper (oddPrimorial 27) 121 51 :=
  upper_step 26 103 121 51 0
    (by decide) prime_26 upper_26_121 lower_26_1

theorem upper_28_121 : Upper (oddPrimorial 28) 121 51 :=
  upper_step 27 107 121 51 0
    (by decide) prime_27 upper_27_121 lower_27_1

theorem upper_29_121 : Upper (oddPrimorial 29) 121 51 :=
  upper_step 28 109 121 51 0
    (by decide) prime_28 upper_28_121 lower_28_1

theorem upper_30_121 : Upper (oddPrimorial 30) 121 51 :=
  upper_step 29 113 121 51 0
    (by decide) prime_29 upper_29_121 lower_29_1

theorem upper_74_121 : Upper (oddPrimorial 74) 121 51 :=
  upper_divisor_mono (oddPrimorial_dvd (show 30 ≤ 74 by decide)) upper_30_121

theorem lower_75_45831 : Lower (oddPrimorial 75) 45831 5594 :=
  lower_step 74 379 45831 5645 51
    (by decide) prime_74 lower_74_45831 upper_74_121

end JacobsthalH335
