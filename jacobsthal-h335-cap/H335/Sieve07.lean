import H335.Sieve06


namespace JacobsthalH335
open JacobsthalFormal

theorem upper_10_164 : Upper (oddPrimorial 10) 164 68 :=
  upper_step 9 29 164 68 0
    (by decide) prime_9 upper_9_164 lower_9_5

theorem upper_11_164 : Upper (oddPrimorial 11) 164 68 :=
  upper_step 10 31 164 68 0
    (by decide) prime_10 upper_10_164 lower_10_5

theorem upper_12_164 : Upper (oddPrimorial 12) 164 68 :=
  upper_step 11 37 164 68 0
    (by decide) prime_11 upper_11_164 lower_11_4

theorem upper_13_164 : Upper (oddPrimorial 13) 164 68 :=
  upper_step 12 41 164 68 0
    (by decide) prime_12 upper_12_164 lower_12_4

theorem upper_14_164 : Upper (oddPrimorial 14) 164 68 :=
  upper_step 13 43 164 68 0
    (by decide) prime_13 upper_13_164 lower_13_3

theorem upper_15_164 : Upper (oddPrimorial 15) 164 68 :=
  upper_step 14 47 164 68 0
    (by decide) prime_14 upper_14_164 lower_14_3

theorem upper_16_164 : Upper (oddPrimorial 16) 164 68 :=
  upper_step 15 53 164 68 0
    (by decide) prime_15 upper_15_164 lower_15_3

theorem upper_17_164 : Upper (oddPrimorial 17) 164 68 :=
  upper_step 16 59 164 68 0
    (by decide) prime_16 upper_16_164 lower_16_2

theorem upper_18_164 : Upper (oddPrimorial 18) 164 68 :=
  upper_step 17 61 164 68 0
    (by decide) prime_17 upper_17_164 lower_17_2

theorem upper_19_164 : Upper (oddPrimorial 19) 164 68 :=
  upper_step 18 67 164 68 0
    (by decide) prime_18 upper_18_164 lower_18_2

theorem upper_20_164 : Upper (oddPrimorial 20) 164 68 :=
  upper_step 19 71 164 68 0
    (by decide) prime_19 upper_19_164 lower_19_2

theorem upper_21_164 : Upper (oddPrimorial 21) 164 68 :=
  upper_step 20 73 164 68 0
    (by decide) prime_20 upper_20_164 lower_20_2

theorem upper_22_164 : Upper (oddPrimorial 22) 164 68 :=
  upper_step 21 79 164 68 0
    (by decide) prime_21 upper_21_164 lower_21_2

theorem lower_22_1 : Lower (oddPrimorial 22) 1 0 :=
  lower_trivial _ _

theorem upper_23_164 : Upper (oddPrimorial 23) 164 68 :=
  upper_step 22 83 164 68 0
    (by decide) prime_22 upper_22_164 lower_22_1

theorem upper_24_164 : Upper (oddPrimorial 24) 164 68 :=
  upper_step 23 89 164 68 0
    (by decide) prime_23 upper_23_164 lower_23_1

theorem upper_25_164 : Upper (oddPrimorial 25) 164 68 :=
  upper_step 24 97 164 68 0
    (by decide) prime_24 upper_24_164 lower_24_1

theorem upper_26_164 : Upper (oddPrimorial 26) 164 68 :=
  upper_step 25 101 164 68 0
    (by decide) prime_25 upper_25_164 lower_25_1

theorem upper_27_164 : Upper (oddPrimorial 27) 164 68 :=
  upper_step 26 103 164 68 0
    (by decide) prime_26 upper_26_164 lower_26_1

theorem upper_28_164 : Upper (oddPrimorial 28) 164 68 :=
  upper_step 27 107 164 68 0
    (by decide) prime_27 upper_27_164 lower_27_1

theorem upper_29_164 : Upper (oddPrimorial 29) 164 68 :=
  upper_step 28 109 164 68 0
    (by decide) prime_28 upper_28_164 lower_28_1

theorem upper_30_164 : Upper (oddPrimorial 30) 164 68 :=
  upper_step 29 113 164 68 0
    (by decide) prime_29 upper_29_164 lower_29_1

theorem upper_31_164 : Upper (oddPrimorial 31) 164 68 :=
  upper_step 30 127 164 68 0
    (by decide) prime_30 upper_30_164 lower_30_1

theorem upper_32_164 : Upper (oddPrimorial 32) 164 68 :=
  upper_step 31 131 164 68 0
    (by decide) prime_31 upper_31_164 lower_31_1

theorem upper_33_164 : Upper (oddPrimorial 33) 164 68 :=
  upper_step 32 137 164 68 0
    (by decide) prime_32 upper_32_164 lower_32_1

theorem upper_34_164 : Upper (oddPrimorial 34) 164 68 :=
  upper_step 33 139 164 68 0
    (by decide) prime_33 upper_33_164 lower_33_1

theorem upper_35_164 : Upper (oddPrimorial 35) 164 68 :=
  upper_step 34 149 164 68 0
    (by decide) prime_34 upper_34_164 lower_34_1

theorem upper_36_164 : Upper (oddPrimorial 36) 164 68 :=
  upper_step 35 151 164 68 0
    (by decide) prime_35 upper_35_164 lower_35_1

theorem upper_37_164 : Upper (oddPrimorial 37) 164 68 :=
  upper_step 36 157 164 68 0
    (by decide) prime_36 upper_36_164 lower_36_1

theorem upper_38_164 : Upper (oddPrimorial 38) 164 68 :=
  upper_step 37 163 164 68 0
    (by decide) prime_37 upper_37_164 lower_37_1

theorem upper_59_164 : Upper (oddPrimorial 59) 164 68 :=
  upper_divisor_mono (oddPrimorial_dvd (show 38 ≤ 59 by decide)) upper_38_164

theorem lower_60_45831 : Lower (oddPrimorial 60) 45831 6464 :=
  lower_step 59 281 45831 6532 68
    (by decide) prime_59 lower_59_45831 upper_59_164

theorem upper_6_162 : Upper (oddPrimorial 6) 162 66 :=
  upper_base 162 66 wheel_upper_162

theorem upper_7_162 : Upper (oddPrimorial 7) 162 66 :=
  upper_step 6 17 162 66 0
    (by decide) prime_6 upper_6_162 lower_6_9

theorem upper_8_162 : Upper (oddPrimorial 8) 162 66 :=
  upper_step 7 19 162 66 0
    (by decide) prime_7 upper_7_162 lower_7_8

theorem upper_9_162 : Upper (oddPrimorial 9) 162 66 :=
  upper_step 8 23 162 66 0
    (by decide) prime_8 upper_8_162 lower_8_7

theorem upper_10_162 : Upper (oddPrimorial 10) 162 66 :=
  upper_step 9 29 162 66 0
    (by decide) prime_9 upper_9_162 lower_9_5

theorem upper_11_162 : Upper (oddPrimorial 11) 162 66 :=
  upper_step 10 31 162 66 0
    (by decide) prime_10 upper_10_162 lower_10_5

theorem upper_12_162 : Upper (oddPrimorial 12) 162 66 :=
  upper_step 11 37 162 66 0
    (by decide) prime_11 upper_11_162 lower_11_4

theorem lower_12_3 : Lower (oddPrimorial 12) 3 0 :=
  lower_trivial _ _

theorem upper_13_162 : Upper (oddPrimorial 13) 162 66 :=
  upper_step 12 41 162 66 0
    (by decide) prime_12 upper_12_162 lower_12_3

theorem upper_14_162 : Upper (oddPrimorial 14) 162 66 :=
  upper_step 13 43 162 66 0
    (by decide) prime_13 upper_13_162 lower_13_3

theorem upper_15_162 : Upper (oddPrimorial 15) 162 66 :=
  upper_step 14 47 162 66 0
    (by decide) prime_14 upper_14_162 lower_14_3

theorem upper_16_162 : Upper (oddPrimorial 16) 162 66 :=
  upper_step 15 53 162 66 0
    (by decide) prime_15 upper_15_162 lower_15_3

theorem upper_17_162 : Upper (oddPrimorial 17) 162 66 :=
  upper_step 16 59 162 66 0
    (by decide) prime_16 upper_16_162 lower_16_2

theorem upper_18_162 : Upper (oddPrimorial 18) 162 66 :=
  upper_step 17 61 162 66 0
    (by decide) prime_17 upper_17_162 lower_17_2

theorem upper_19_162 : Upper (oddPrimorial 19) 162 66 :=
  upper_step 18 67 162 66 0
    (by decide) prime_18 upper_18_162 lower_18_2

theorem upper_20_162 : Upper (oddPrimorial 20) 162 66 :=
  upper_step 19 71 162 66 0
    (by decide) prime_19 upper_19_162 lower_19_2

theorem upper_21_162 : Upper (oddPrimorial 21) 162 66 :=
  upper_step 20 73 162 66 0
    (by decide) prime_20 upper_20_162 lower_20_2

theorem upper_22_162 : Upper (oddPrimorial 22) 162 66 :=
  upper_step 21 79 162 66 0
    (by decide) prime_21 upper_21_162 lower_21_2

theorem upper_23_162 : Upper (oddPrimorial 23) 162 66 :=
  upper_step 22 83 162 66 0
    (by decide) prime_22 upper_22_162 lower_22_1

theorem upper_24_162 : Upper (oddPrimorial 24) 162 66 :=
  upper_step 23 89 162 66 0
    (by decide) prime_23 upper_23_162 lower_23_1

theorem upper_25_162 : Upper (oddPrimorial 25) 162 66 :=
  upper_step 24 97 162 66 0
    (by decide) prime_24 upper_24_162 lower_24_1

theorem upper_26_162 : Upper (oddPrimorial 26) 162 66 :=
  upper_step 25 101 162 66 0
    (by decide) prime_25 upper_25_162 lower_25_1

theorem upper_27_162 : Upper (oddPrimorial 27) 162 66 :=
  upper_step 26 103 162 66 0
    (by decide) prime_26 upper_26_162 lower_26_1

theorem upper_28_162 : Upper (oddPrimorial 28) 162 66 :=
  upper_step 27 107 162 66 0
    (by decide) prime_27 upper_27_162 lower_27_1

theorem upper_29_162 : Upper (oddPrimorial 29) 162 66 :=
  upper_step 28 109 162 66 0
    (by decide) prime_28 upper_28_162 lower_28_1

theorem upper_30_162 : Upper (oddPrimorial 30) 162 66 :=
  upper_step 29 113 162 66 0
    (by decide) prime_29 upper_29_162 lower_29_1

theorem upper_31_162 : Upper (oddPrimorial 31) 162 66 :=
  upper_step 30 127 162 66 0
    (by decide) prime_30 upper_30_162 lower_30_1

theorem upper_32_162 : Upper (oddPrimorial 32) 162 66 :=
  upper_step 31 131 162 66 0
    (by decide) prime_31 upper_31_162 lower_31_1

theorem upper_33_162 : Upper (oddPrimorial 33) 162 66 :=
  upper_step 32 137 162 66 0
    (by decide) prime_32 upper_32_162 lower_32_1

theorem upper_34_162 : Upper (oddPrimorial 34) 162 66 :=
  upper_step 33 139 162 66 0
    (by decide) prime_33 upper_33_162 lower_33_1

theorem upper_35_162 : Upper (oddPrimorial 35) 162 66 :=
  upper_step 34 149 162 66 0
    (by decide) prime_34 upper_34_162 lower_34_1

theorem upper_36_162 : Upper (oddPrimorial 36) 162 66 :=
  upper_step 35 151 162 66 0
    (by decide) prime_35 upper_35_162 lower_35_1

theorem upper_37_162 : Upper (oddPrimorial 37) 162 66 :=
  upper_step 36 157 162 66 0
    (by decide) prime_36 upper_36_162 lower_36_1

theorem upper_60_162 : Upper (oddPrimorial 60) 162 66 :=
  upper_divisor_mono (oddPrimorial_dvd (show 37 ≤ 60 by decide)) upper_37_162

theorem lower_61_45831 : Lower (oddPrimorial 61) 45831 6398 :=
  lower_step 60 283 45831 6464 66
    (by decide) prime_60 lower_60_45831 upper_60_162

theorem upper_6_157 : Upper (oddPrimorial 6) 157 66 :=
  upper_base 157 66 wheel_upper_157

theorem upper_7_157 : Upper (oddPrimorial 7) 157 66 :=
  upper_step 6 17 157 66 0
    (by decide) prime_6 upper_6_157 lower_6_9

theorem upper_8_157 : Upper (oddPrimorial 8) 157 66 :=
  upper_step 7 19 157 66 0
    (by decide) prime_7 upper_7_157 lower_7_8

theorem lower_8_6 : Lower (oddPrimorial 8) 6 0 :=
  lower_trivial _ _

theorem upper_9_157 : Upper (oddPrimorial 9) 157 66 :=
  upper_step 8 23 157 66 0
    (by decide) prime_8 upper_8_157 lower_8_6

theorem upper_10_157 : Upper (oddPrimorial 10) 157 66 :=
  upper_step 9 29 157 66 0
    (by decide) prime_9 upper_9_157 lower_9_5

theorem upper_11_157 : Upper (oddPrimorial 11) 157 66 :=
  upper_step 10 31 157 66 0
    (by decide) prime_10 upper_10_157 lower_10_5

theorem upper_12_157 : Upper (oddPrimorial 12) 157 66 :=
  upper_step 11 37 157 66 0
    (by decide) prime_11 upper_11_157 lower_11_4

theorem upper_13_157 : Upper (oddPrimorial 13) 157 66 :=
  upper_step 12 41 157 66 0
    (by decide) prime_12 upper_12_157 lower_12_3

theorem upper_14_157 : Upper (oddPrimorial 14) 157 66 :=
  upper_step 13 43 157 66 0
    (by decide) prime_13 upper_13_157 lower_13_3

theorem upper_15_157 : Upper (oddPrimorial 15) 157 66 :=
  upper_step 14 47 157 66 0
    (by decide) prime_14 upper_14_157 lower_14_3

theorem lower_15_2 : Lower (oddPrimorial 15) 2 0 :=
  lower_trivial _ _

theorem upper_16_157 : Upper (oddPrimorial 16) 157 66 :=
  upper_step 15 53 157 66 0
    (by decide) prime_15 upper_15_157 lower_15_2

theorem upper_17_157 : Upper (oddPrimorial 17) 157 66 :=
  upper_step 16 59 157 66 0
    (by decide) prime_16 upper_16_157 lower_16_2

theorem upper_18_157 : Upper (oddPrimorial 18) 157 66 :=
  upper_step 17 61 157 66 0
    (by decide) prime_17 upper_17_157 lower_17_2

theorem upper_19_157 : Upper (oddPrimorial 19) 157 66 :=
  upper_step 18 67 157 66 0
    (by decide) prime_18 upper_18_157 lower_18_2

theorem upper_20_157 : Upper (oddPrimorial 20) 157 66 :=
  upper_step 19 71 157 66 0
    (by decide) prime_19 upper_19_157 lower_19_2

theorem upper_21_157 : Upper (oddPrimorial 21) 157 66 :=
  upper_step 20 73 157 66 0
    (by decide) prime_20 upper_20_157 lower_20_2

theorem lower_21_1 : Lower (oddPrimorial 21) 1 0 :=
  lower_trivial _ _

theorem upper_22_157 : Upper (oddPrimorial 22) 157 66 :=
  upper_step 21 79 157 66 0
    (by decide) prime_21 upper_21_157 lower_21_1

theorem upper_23_157 : Upper (oddPrimorial 23) 157 66 :=
  upper_step 22 83 157 66 0
    (by decide) prime_22 upper_22_157 lower_22_1

theorem upper_24_157 : Upper (oddPrimorial 24) 157 66 :=
  upper_step 23 89 157 66 0
    (by decide) prime_23 upper_23_157 lower_23_1

theorem upper_25_157 : Upper (oddPrimorial 25) 157 66 :=
  upper_step 24 97 157 66 0
    (by decide) prime_24 upper_24_157 lower_24_1

theorem upper_26_157 : Upper (oddPrimorial 26) 157 66 :=
  upper_step 25 101 157 66 0
    (by decide) prime_25 upper_25_157 lower_25_1

theorem upper_27_157 : Upper (oddPrimorial 27) 157 66 :=
  upper_step 26 103 157 66 0
    (by decide) prime_26 upper_26_157 lower_26_1

theorem upper_28_157 : Upper (oddPrimorial 28) 157 66 :=
  upper_step 27 107 157 66 0
    (by decide) prime_27 upper_27_157 lower_27_1

theorem upper_29_157 : Upper (oddPrimorial 29) 157 66 :=
  upper_step 28 109 157 66 0
    (by decide) prime_28 upper_28_157 lower_28_1

theorem upper_30_157 : Upper (oddPrimorial 30) 157 66 :=
  upper_step 29 113 157 66 0
    (by decide) prime_29 upper_29_157 lower_29_1

theorem upper_31_157 : Upper (oddPrimorial 31) 157 66 :=
  upper_step 30 127 157 66 0
    (by decide) prime_30 upper_30_157 lower_30_1

theorem upper_32_157 : Upper (oddPrimorial 32) 157 66 :=
  upper_step 31 131 157 66 0
    (by decide) prime_31 upper_31_157 lower_31_1

theorem upper_33_157 : Upper (oddPrimorial 33) 157 66 :=
  upper_step 32 137 157 66 0
    (by decide) prime_32 upper_32_157 lower_32_1

theorem upper_34_157 : Upper (oddPrimorial 34) 157 66 :=
  upper_step 33 139 157 66 0
    (by decide) prime_33 upper_33_157 lower_33_1

theorem upper_35_157 : Upper (oddPrimorial 35) 157 66 :=
  upper_step 34 149 157 66 0
    (by decide) prime_34 upper_34_157 lower_34_1

theorem upper_36_157 : Upper (oddPrimorial 36) 157 66 :=
  upper_step 35 151 157 66 0
    (by decide) prime_35 upper_35_157 lower_35_1

theorem upper_37_157 : Upper (oddPrimorial 37) 157 66 :=
  upper_step 36 157 157 66 0
    (by decide) prime_36 upper_36_157 lower_36_1

theorem upper_61_157 : Upper (oddPrimorial 61) 157 66 :=
  upper_divisor_mono (oddPrimorial_dvd (show 37 ≤ 61 by decide)) upper_37_157

theorem lower_62_45831 : Lower (oddPrimorial 62) 45831 6332 :=
  lower_step 61 293 45831 6398 66
    (by decide) prime_61 lower_61_45831 upper_61_157

theorem upper_6_150 : Upper (oddPrimorial 6) 150 62 :=
  upper_base 150 62 wheel_upper_150

theorem lower_6_8 : Lower (oddPrimorial 6) 8 0 :=
  lower_trivial _ _

theorem upper_7_150 : Upper (oddPrimorial 7) 150 62 :=
  upper_step 6 17 150 62 0
    (by decide) prime_6 upper_6_150 lower_6_8

theorem lower_7_7 : Lower (oddPrimorial 7) 7 0 :=
  lower_trivial _ _

theorem upper_8_150 : Upper (oddPrimorial 8) 150 62 :=
  upper_step 7 19 150 62 0
    (by decide) prime_7 upper_7_150 lower_7_7

theorem upper_9_150 : Upper (oddPrimorial 9) 150 62 :=
  upper_step 8 23 150 62 0
    (by decide) prime_8 upper_8_150 lower_8_6

theorem upper_10_150 : Upper (oddPrimorial 10) 150 62 :=
  upper_step 9 29 150 62 0
    (by decide) prime_9 upper_9_150 lower_9_5

theorem lower_10_4 : Lower (oddPrimorial 10) 4 0 :=
  lower_trivial _ _

theorem upper_11_150 : Upper (oddPrimorial 11) 150 62 :=
  upper_step 10 31 150 62 0
    (by decide) prime_10 upper_10_150 lower_10_4

theorem upper_12_150 : Upper (oddPrimorial 12) 150 62 :=
  upper_step 11 37 150 62 0
    (by decide) prime_11 upper_11_150 lower_11_4

theorem upper_13_150 : Upper (oddPrimorial 13) 150 62 :=
  upper_step 12 41 150 62 0
    (by decide) prime_12 upper_12_150 lower_12_3

theorem upper_14_150 : Upper (oddPrimorial 14) 150 62 :=
  upper_step 13 43 150 62 0
    (by decide) prime_13 upper_13_150 lower_13_3

theorem upper_15_150 : Upper (oddPrimorial 15) 150 62 :=
  upper_step 14 47 150 62 0
    (by decide) prime_14 upper_14_150 lower_14_3

theorem upper_16_150 : Upper (oddPrimorial 16) 150 62 :=
  upper_step 15 53 150 62 0
    (by decide) prime_15 upper_15_150 lower_15_2

theorem upper_17_150 : Upper (oddPrimorial 17) 150 62 :=
  upper_step 16 59 150 62 0
    (by decide) prime_16 upper_16_150 lower_16_2

theorem upper_18_150 : Upper (oddPrimorial 18) 150 62 :=
  upper_step 17 61 150 62 0
    (by decide) prime_17 upper_17_150 lower_17_2

theorem upper_19_150 : Upper (oddPrimorial 19) 150 62 :=
  upper_step 18 67 150 62 0
    (by decide) prime_18 upper_18_150 lower_18_2

theorem upper_20_150 : Upper (oddPrimorial 20) 150 62 :=
  upper_step 19 71 150 62 0
    (by decide) prime_19 upper_19_150 lower_19_2

theorem upper_21_150 : Upper (oddPrimorial 21) 150 62 :=
  upper_step 20 73 150 62 0
    (by decide) prime_20 upper_20_150 lower_20_2

theorem upper_22_150 : Upper (oddPrimorial 22) 150 62 :=
  upper_step 21 79 150 62 0
    (by decide) prime_21 upper_21_150 lower_21_1

theorem upper_23_150 : Upper (oddPrimorial 23) 150 62 :=
  upper_step 22 83 150 62 0
    (by decide) prime_22 upper_22_150 lower_22_1

theorem upper_24_150 : Upper (oddPrimorial 24) 150 62 :=
  upper_step 23 89 150 62 0
    (by decide) prime_23 upper_23_150 lower_23_1

theorem upper_25_150 : Upper (oddPrimorial 25) 150 62 :=
  upper_step 24 97 150 62 0
    (by decide) prime_24 upper_24_150 lower_24_1

theorem upper_26_150 : Upper (oddPrimorial 26) 150 62 :=
  upper_step 25 101 150 62 0
    (by decide) prime_25 upper_25_150 lower_25_1

theorem upper_27_150 : Upper (oddPrimorial 27) 150 62 :=
  upper_step 26 103 150 62 0
    (by decide) prime_26 upper_26_150 lower_26_1

theorem upper_28_150 : Upper (oddPrimorial 28) 150 62 :=
  upper_step 27 107 150 62 0
    (by decide) prime_27 upper_27_150 lower_27_1

theorem upper_29_150 : Upper (oddPrimorial 29) 150 62 :=
  upper_step 28 109 150 62 0
    (by decide) prime_28 upper_28_150 lower_28_1

theorem upper_30_150 : Upper (oddPrimorial 30) 150 62 :=
  upper_step 29 113 150 62 0
    (by decide) prime_29 upper_29_150 lower_29_1

theorem upper_31_150 : Upper (oddPrimorial 31) 150 62 :=
  upper_step 30 127 150 62 0
    (by decide) prime_30 upper_30_150 lower_30_1

theorem upper_32_150 : Upper (oddPrimorial 32) 150 62 :=
  upper_step 31 131 150 62 0
    (by decide) prime_31 upper_31_150 lower_31_1

theorem upper_33_150 : Upper (oddPrimorial 33) 150 62 :=
  upper_step 32 137 150 62 0
    (by decide) prime_32 upper_32_150 lower_32_1

theorem upper_34_150 : Upper (oddPrimorial 34) 150 62 :=
  upper_step 33 139 150 62 0
    (by decide) prime_33 upper_33_150 lower_33_1

theorem upper_35_150 : Upper (oddPrimorial 35) 150 62 :=
  upper_step 34 149 150 62 0
    (by decide) prime_34 upper_34_150 lower_34_1

theorem upper_62_150 : Upper (oddPrimorial 62) 150 62 :=
  upper_divisor_mono (oddPrimorial_dvd (show 35 ≤ 62 by decide)) upper_35_150

theorem lower_63_45831 : Lower (oddPrimorial 63) 45831 6270 :=
  lower_step 62 307 45831 6332 62
    (by decide) prime_62 lower_62_45831 upper_62_150

theorem upper_6_148 : Upper (oddPrimorial 6) 148 62 :=
  upper_base 148 62 wheel_upper_148

theorem upper_7_148 : Upper (oddPrimorial 7) 148 62 :=
  upper_step 6 17 148 62 0
    (by decide) prime_6 upper_6_148 lower_6_8

theorem upper_8_148 : Upper (oddPrimorial 8) 148 62 :=
  upper_step 7 19 148 62 0
    (by decide) prime_7 upper_7_148 lower_7_7

theorem upper_9_148 : Upper (oddPrimorial 9) 148 62 :=
  upper_step 8 23 148 62 0
    (by decide) prime_8 upper_8_148 lower_8_6

theorem upper_10_148 : Upper (oddPrimorial 10) 148 62 :=
  upper_step 9 29 148 62 0
    (by decide) prime_9 upper_9_148 lower_9_5

theorem upper_11_148 : Upper (oddPrimorial 11) 148 62 :=
  upper_step 10 31 148 62 0
    (by decide) prime_10 upper_10_148 lower_10_4

theorem upper_12_148 : Upper (oddPrimorial 12) 148 62 :=
  upper_step 11 37 148 62 0
    (by decide) prime_11 upper_11_148 lower_11_4

theorem upper_13_148 : Upper (oddPrimorial 13) 148 62 :=
  upper_step 12 41 148 62 0
    (by decide) prime_12 upper_12_148 lower_12_3

theorem upper_14_148 : Upper (oddPrimorial 14) 148 62 :=
  upper_step 13 43 148 62 0
    (by decide) prime_13 upper_13_148 lower_13_3

theorem upper_15_148 : Upper (oddPrimorial 15) 148 62 :=
  upper_step 14 47 148 62 0
    (by decide) prime_14 upper_14_148 lower_14_3

theorem upper_16_148 : Upper (oddPrimorial 16) 148 62 :=
  upper_step 15 53 148 62 0
    (by decide) prime_15 upper_15_148 lower_15_2

theorem upper_17_148 : Upper (oddPrimorial 17) 148 62 :=
  upper_step 16 59 148 62 0
    (by decide) prime_16 upper_16_148 lower_16_2

theorem upper_18_148 : Upper (oddPrimorial 18) 148 62 :=
  upper_step 17 61 148 62 0
    (by decide) prime_17 upper_17_148 lower_17_2

theorem upper_19_148 : Upper (oddPrimorial 19) 148 62 :=
  upper_step 18 67 148 62 0
    (by decide) prime_18 upper_18_148 lower_18_2

theorem upper_20_148 : Upper (oddPrimorial 20) 148 62 :=
  upper_step 19 71 148 62 0
    (by decide) prime_19 upper_19_148 lower_19_2

theorem upper_21_148 : Upper (oddPrimorial 21) 148 62 :=
  upper_step 20 73 148 62 0
    (by decide) prime_20 upper_20_148 lower_20_2

theorem upper_22_148 : Upper (oddPrimorial 22) 148 62 :=
  upper_step 21 79 148 62 0
    (by decide) prime_21 upper_21_148 lower_21_1

theorem upper_23_148 : Upper (oddPrimorial 23) 148 62 :=
  upper_step 22 83 148 62 0
    (by decide) prime_22 upper_22_148 lower_22_1

theorem upper_24_148 : Upper (oddPrimorial 24) 148 62 :=
  upper_step 23 89 148 62 0
    (by decide) prime_23 upper_23_148 lower_23_1

theorem upper_25_148 : Upper (oddPrimorial 25) 148 62 :=
  upper_step 24 97 148 62 0
    (by decide) prime_24 upper_24_148 lower_24_1

theorem upper_26_148 : Upper (oddPrimorial 26) 148 62 :=
  upper_step 25 101 148 62 0
    (by decide) prime_25 upper_25_148 lower_25_1

theorem upper_27_148 : Upper (oddPrimorial 27) 148 62 :=
  upper_step 26 103 148 62 0
    (by decide) prime_26 upper_26_148 lower_26_1

theorem upper_28_148 : Upper (oddPrimorial 28) 148 62 :=
  upper_step 27 107 148 62 0
    (by decide) prime_27 upper_27_148 lower_27_1

theorem upper_29_148 : Upper (oddPrimorial 29) 148 62 :=
  upper_step 28 109 148 62 0
    (by decide) prime_28 upper_28_148 lower_28_1

theorem upper_30_148 : Upper (oddPrimorial 30) 148 62 :=
  upper_step 29 113 148 62 0
    (by decide) prime_29 upper_29_148 lower_29_1

theorem upper_31_148 : Upper (oddPrimorial 31) 148 62 :=
  upper_step 30 127 148 62 0
    (by decide) prime_30 upper_30_148 lower_30_1

theorem upper_32_148 : Upper (oddPrimorial 32) 148 62 :=
  upper_step 31 131 148 62 0
    (by decide) prime_31 upper_31_148 lower_31_1

theorem upper_33_148 : Upper (oddPrimorial 33) 148 62 :=
  upper_step 32 137 148 62 0
    (by decide) prime_32 upper_32_148 lower_32_1

theorem upper_34_148 : Upper (oddPrimorial 34) 148 62 :=
  upper_step 33 139 148 62 0
    (by decide) prime_33 upper_33_148 lower_33_1

theorem upper_63_148 : Upper (oddPrimorial 63) 148 62 :=
  upper_divisor_mono (oddPrimorial_dvd (show 34 ≤ 63 by decide)) upper_34_148

theorem lower_64_45831 : Lower (oddPrimorial 64) 45831 6208 :=
  lower_step 63 311 45831 6270 62
    (by decide) prime_63 lower_63_45831 upper_63_148

theorem upper_6_147 : Upper (oddPrimorial 6) 147 61 :=
  upper_base 147 61 wheel_upper_147

theorem upper_7_147 : Upper (oddPrimorial 7) 147 61 :=
  upper_step 6 17 147 61 0
    (by decide) prime_6 upper_6_147 lower_6_8

theorem upper_8_147 : Upper (oddPrimorial 8) 147 61 :=
  upper_step 7 19 147 61 0
    (by decide) prime_7 upper_7_147 lower_7_7

theorem upper_9_147 : Upper (oddPrimorial 9) 147 61 :=
  upper_step 8 23 147 61 0
    (by decide) prime_8 upper_8_147 lower_8_6

theorem upper_10_147 : Upper (oddPrimorial 10) 147 61 :=
  upper_step 9 29 147 61 0
    (by decide) prime_9 upper_9_147 lower_9_5

theorem upper_11_147 : Upper (oddPrimorial 11) 147 61 :=
  upper_step 10 31 147 61 0
    (by decide) prime_10 upper_10_147 lower_10_4

theorem lower_11_3 : Lower (oddPrimorial 11) 3 0 :=
  lower_trivial _ _

theorem upper_12_147 : Upper (oddPrimorial 12) 147 61 :=
  upper_step 11 37 147 61 0
    (by decide) prime_11 upper_11_147 lower_11_3

theorem upper_13_147 : Upper (oddPrimorial 13) 147 61 :=
  upper_step 12 41 147 61 0
    (by decide) prime_12 upper_12_147 lower_12_3

theorem upper_14_147 : Upper (oddPrimorial 14) 147 61 :=
  upper_step 13 43 147 61 0
    (by decide) prime_13 upper_13_147 lower_13_3

theorem upper_15_147 : Upper (oddPrimorial 15) 147 61 :=
  upper_step 14 47 147 61 0
    (by decide) prime_14 upper_14_147 lower_14_3

theorem upper_16_147 : Upper (oddPrimorial 16) 147 61 :=
  upper_step 15 53 147 61 0
    (by decide) prime_15 upper_15_147 lower_15_2

theorem upper_17_147 : Upper (oddPrimorial 17) 147 61 :=
  upper_step 16 59 147 61 0
    (by decide) prime_16 upper_16_147 lower_16_2

theorem upper_18_147 : Upper (oddPrimorial 18) 147 61 :=
  upper_step 17 61 147 61 0
    (by decide) prime_17 upper_17_147 lower_17_2

theorem upper_19_147 : Upper (oddPrimorial 19) 147 61 :=
  upper_step 18 67 147 61 0
    (by decide) prime_18 upper_18_147 lower_18_2

theorem upper_20_147 : Upper (oddPrimorial 20) 147 61 :=
  upper_step 19 71 147 61 0
    (by decide) prime_19 upper_19_147 lower_19_2

theorem upper_21_147 : Upper (oddPrimorial 21) 147 61 :=
  upper_step 20 73 147 61 0
    (by decide) prime_20 upper_20_147 lower_20_2

theorem upper_22_147 : Upper (oddPrimorial 22) 147 61 :=
  upper_step 21 79 147 61 0
    (by decide) prime_21 upper_21_147 lower_21_1

theorem upper_23_147 : Upper (oddPrimorial 23) 147 61 :=
  upper_step 22 83 147 61 0
    (by decide) prime_22 upper_22_147 lower_22_1

theorem upper_24_147 : Upper (oddPrimorial 24) 147 61 :=
  upper_step 23 89 147 61 0
    (by decide) prime_23 upper_23_147 lower_23_1

theorem upper_25_147 : Upper (oddPrimorial 25) 147 61 :=
  upper_step 24 97 147 61 0
    (by decide) prime_24 upper_24_147 lower_24_1

theorem upper_26_147 : Upper (oddPrimorial 26) 147 61 :=
  upper_step 25 101 147 61 0
    (by decide) prime_25 upper_25_147 lower_25_1

theorem upper_27_147 : Upper (oddPrimorial 27) 147 61 :=
  upper_step 26 103 147 61 0
    (by decide) prime_26 upper_26_147 lower_26_1

theorem upper_28_147 : Upper (oddPrimorial 28) 147 61 :=
  upper_step 27 107 147 61 0
    (by decide) prime_27 upper_27_147 lower_27_1

theorem upper_29_147 : Upper (oddPrimorial 29) 147 61 :=
  upper_step 28 109 147 61 0
    (by decide) prime_28 upper_28_147 lower_28_1

theorem upper_30_147 : Upper (oddPrimorial 30) 147 61 :=
  upper_step 29 113 147 61 0
    (by decide) prime_29 upper_29_147 lower_29_1

theorem upper_31_147 : Upper (oddPrimorial 31) 147 61 :=
  upper_step 30 127 147 61 0
    (by decide) prime_30 upper_30_147 lower_30_1

theorem upper_32_147 : Upper (oddPrimorial 32) 147 61 :=
  upper_step 31 131 147 61 0
    (by decide) prime_31 upper_31_147 lower_31_1

theorem upper_33_147 : Upper (oddPrimorial 33) 147 61 :=
  upper_step 32 137 147 61 0
    (by decide) prime_32 upper_32_147 lower_32_1

theorem upper_34_147 : Upper (oddPrimorial 34) 147 61 :=
  upper_step 33 139 147 61 0
    (by decide) prime_33 upper_33_147 lower_33_1

theorem upper_64_147 : Upper (oddPrimorial 64) 147 61 :=
  upper_divisor_mono (oddPrimorial_dvd (show 34 ≤ 64 by decide)) upper_34_147

theorem lower_65_45831 : Lower (oddPrimorial 65) 45831 6147 :=
  lower_step 64 313 45831 6208 61
    (by decide) prime_64 lower_64_45831 upper_64_147

theorem upper_6_145 : Upper (oddPrimorial 6) 145 61 :=
  upper_base 145 61 wheel_upper_145

theorem upper_7_145 : Upper (oddPrimorial 7) 145 61 :=
  upper_step 6 17 145 61 0
    (by decide) prime_6 upper_6_145 lower_6_8

theorem upper_8_145 : Upper (oddPrimorial 8) 145 61 :=
  upper_step 7 19 145 61 0
    (by decide) prime_7 upper_7_145 lower_7_7

theorem upper_9_145 : Upper (oddPrimorial 9) 145 61 :=
  upper_step 8 23 145 61 0
    (by decide) prime_8 upper_8_145 lower_8_6

theorem upper_10_145 : Upper (oddPrimorial 10) 145 61 :=
  upper_step 9 29 145 61 0
    (by decide) prime_9 upper_9_145 lower_9_5

theorem upper_11_145 : Upper (oddPrimorial 11) 145 61 :=
  upper_step 10 31 145 61 0
    (by decide) prime_10 upper_10_145 lower_10_4

theorem upper_12_145 : Upper (oddPrimorial 12) 145 61 :=
  upper_step 11 37 145 61 0
    (by decide) prime_11 upper_11_145 lower_11_3

theorem upper_13_145 : Upper (oddPrimorial 13) 145 61 :=
  upper_step 12 41 145 61 0
    (by decide) prime_12 upper_12_145 lower_12_3

theorem upper_14_145 : Upper (oddPrimorial 14) 145 61 :=
  upper_step 13 43 145 61 0
    (by decide) prime_13 upper_13_145 lower_13_3

theorem upper_15_145 : Upper (oddPrimorial 15) 145 61 :=
  upper_step 14 47 145 61 0
    (by decide) prime_14 upper_14_145 lower_14_3

theorem upper_16_145 : Upper (oddPrimorial 16) 145 61 :=
  upper_step 15 53 145 61 0
    (by decide) prime_15 upper_15_145 lower_15_2

theorem upper_17_145 : Upper (oddPrimorial 17) 145 61 :=
  upper_step 16 59 145 61 0
    (by decide) prime_16 upper_16_145 lower_16_2

theorem upper_18_145 : Upper (oddPrimorial 18) 145 61 :=
  upper_step 17 61 145 61 0
    (by decide) prime_17 upper_17_145 lower_17_2

theorem upper_19_145 : Upper (oddPrimorial 19) 145 61 :=
  upper_step 18 67 145 61 0
    (by decide) prime_18 upper_18_145 lower_18_2

theorem upper_20_145 : Upper (oddPrimorial 20) 145 61 :=
  upper_step 19 71 145 61 0
    (by decide) prime_19 upper_19_145 lower_19_2

theorem lower_20_1 : Lower (oddPrimorial 20) 1 0 :=
  lower_trivial _ _

theorem upper_21_145 : Upper (oddPrimorial 21) 145 61 :=
  upper_step 20 73 145 61 0
    (by decide) prime_20 upper_20_145 lower_20_1

theorem upper_22_145 : Upper (oddPrimorial 22) 145 61 :=
  upper_step 21 79 145 61 0
    (by decide) prime_21 upper_21_145 lower_21_1

theorem upper_23_145 : Upper (oddPrimorial 23) 145 61 :=
  upper_step 22 83 145 61 0
    (by decide) prime_22 upper_22_145 lower_22_1

theorem upper_24_145 : Upper (oddPrimorial 24) 145 61 :=
  upper_step 23 89 145 61 0
    (by decide) prime_23 upper_23_145 lower_23_1

theorem upper_25_145 : Upper (oddPrimorial 25) 145 61 :=
  upper_step 24 97 145 61 0
    (by decide) prime_24 upper_24_145 lower_24_1

theorem upper_26_145 : Upper (oddPrimorial 26) 145 61 :=
  upper_step 25 101 145 61 0
    (by decide) prime_25 upper_25_145 lower_25_1

theorem upper_27_145 : Upper (oddPrimorial 27) 145 61 :=
  upper_step 26 103 145 61 0
    (by decide) prime_26 upper_26_145 lower_26_1

theorem upper_28_145 : Upper (oddPrimorial 28) 145 61 :=
  upper_step 27 107 145 61 0
    (by decide) prime_27 upper_27_145 lower_27_1

theorem upper_29_145 : Upper (oddPrimorial 29) 145 61 :=
  upper_step 28 109 145 61 0
    (by decide) prime_28 upper_28_145 lower_28_1

theorem upper_30_145 : Upper (oddPrimorial 30) 145 61 :=
  upper_step 29 113 145 61 0
    (by decide) prime_29 upper_29_145 lower_29_1

theorem upper_31_145 : Upper (oddPrimorial 31) 145 61 :=
  upper_step 30 127 145 61 0
    (by decide) prime_30 upper_30_145 lower_30_1

theorem upper_32_145 : Upper (oddPrimorial 32) 145 61 :=
  upper_step 31 131 145 61 0
    (by decide) prime_31 upper_31_145 lower_31_1

theorem upper_33_145 : Upper (oddPrimorial 33) 145 61 :=
  upper_step 32 137 145 61 0
    (by decide) prime_32 upper_32_145 lower_32_1

theorem upper_34_145 : Upper (oddPrimorial 34) 145 61 :=
  upper_step 33 139 145 61 0
    (by decide) prime_33 upper_33_145 lower_33_1

theorem upper_65_145 : Upper (oddPrimorial 65) 145 61 :=
  upper_divisor_mono (oddPrimorial_dvd (show 34 ≤ 65 by decide)) upper_34_145

theorem lower_66_45831 : Lower (oddPrimorial 66) 45831 6086 :=
  lower_step 65 317 45831 6147 61
    (by decide) prime_65 lower_65_45831 upper_65_145

theorem upper_6_139 : Upper (oddPrimorial 6) 139 59 :=
  upper_base 139 59 wheel_upper_139

theorem upper_7_139 : Upper (oddPrimorial 7) 139 59 :=
  upper_step 6 17 139 59 0
    (by decide) prime_6 upper_6_139 lower_6_8

theorem upper_8_139 : Upper (oddPrimorial 8) 139 59 :=
  upper_step 7 19 139 59 0
    (by decide) prime_7 upper_7_139 lower_7_7

theorem upper_9_139 : Upper (oddPrimorial 9) 139 59 :=
  upper_step 8 23 139 59 0
    (by decide) prime_8 upper_8_139 lower_8_6

theorem lower_9_4 : Lower (oddPrimorial 9) 4 0 :=
  lower_trivial _ _

theorem upper_10_139 : Upper (oddPrimorial 10) 139 59 :=
  upper_step 9 29 139 59 0
    (by decide) prime_9 upper_9_139 lower_9_4

theorem upper_11_139 : Upper (oddPrimorial 11) 139 59 :=
  upper_step 10 31 139 59 0
    (by decide) prime_10 upper_10_139 lower_10_4

theorem upper_12_139 : Upper (oddPrimorial 12) 139 59 :=
  upper_step 11 37 139 59 0
    (by decide) prime_11 upper_11_139 lower_11_3

theorem upper_13_139 : Upper (oddPrimorial 13) 139 59 :=
  upper_step 12 41 139 59 0
    (by decide) prime_12 upper_12_139 lower_12_3

theorem upper_14_139 : Upper (oddPrimorial 14) 139 59 :=
  upper_step 13 43 139 59 0
    (by decide) prime_13 upper_13_139 lower_13_3

theorem lower_14_2 : Lower (oddPrimorial 14) 2 0 :=
  lower_trivial _ _

theorem upper_15_139 : Upper (oddPrimorial 15) 139 59 :=
  upper_step 14 47 139 59 0
    (by decide) prime_14 upper_14_139 lower_14_2

theorem upper_16_139 : Upper (oddPrimorial 16) 139 59 :=
  upper_step 15 53 139 59 0
    (by decide) prime_15 upper_15_139 lower_15_2

theorem upper_17_139 : Upper (oddPrimorial 17) 139 59 :=
  upper_step 16 59 139 59 0
    (by decide) prime_16 upper_16_139 lower_16_2

theorem upper_18_139 : Upper (oddPrimorial 18) 139 59 :=
  upper_step 17 61 139 59 0
    (by decide) prime_17 upper_17_139 lower_17_2

theorem upper_19_139 : Upper (oddPrimorial 19) 139 59 :=
  upper_step 18 67 139 59 0
    (by decide) prime_18 upper_18_139 lower_18_2

end JacobsthalH335
