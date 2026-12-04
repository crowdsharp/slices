import H434.Sieve13


namespace JacobsthalH434
open JacobsthalFormal

theorem upper_37_193 : Upper (oddPrimorial 37) 193 77 :=
  upper_step 36 157 193 77 0
    (by decide) prime_36 upper_36_193 lower_36_1

theorem upper_38_193 : Upper (oddPrimorial 38) 193 77 :=
  upper_step 37 163 193 77 0
    (by decide) prime_37 upper_37_193 lower_37_1

theorem upper_39_193 : Upper (oddPrimorial 39) 193 77 :=
  upper_step 38 167 193 77 0
    (by decide) prime_38 upper_38_193 lower_38_1

theorem upper_40_193 : Upper (oddPrimorial 40) 193 77 :=
  upper_step 39 173 193 77 0
    (by decide) prime_39 upper_39_193 lower_39_1

theorem upper_41_193 : Upper (oddPrimorial 41) 193 77 :=
  upper_step 40 179 193 77 0
    (by decide) prime_40 upper_40_193 lower_40_1

theorem upper_42_193 : Upper (oddPrimorial 42) 193 77 :=
  upper_step 41 181 193 77 0
    (by decide) prime_41 upper_41_193 lower_41_1

theorem upper_43_193 : Upper (oddPrimorial 43) 193 77 :=
  upper_step 42 191 193 77 0
    (by decide) prime_42 upper_42_193 lower_42_1

theorem upper_44_193 : Upper (oddPrimorial 44) 193 77 :=
  upper_step 43 193 193 77 0
    (by decide) prime_43 upper_43_193 lower_43_1

theorem upper_86_193 : Upper (oddPrimorial 86) 193 77 :=
  upper_divisor_mono (oddPrimorial_dvd (show 44 ≤ 86 by decide)) upper_44_193

theorem lower_87_86553 : Lower (oddPrimorial 87) 86553 10442 :=
  lower_step 86 449 86553 10519 77
    (by decide) prime_86 lower_86_86553 upper_86_193

theorem upper_6_190 : Upper (oddPrimorial 6) 190 78 :=
  upper_base 190 78 wheel_upper_190

theorem upper_7_190 : Upper (oddPrimorial 7) 190 77 :=
  upper_step 6 17 190 78 1
    (by decide) prime_6 upper_6_190 lower_6_11

theorem upper_8_190 : Upper (oddPrimorial 8) 190 77 :=
  upper_step 7 19 190 77 0
    (by decide) prime_7 upper_7_190 lower_7_10

theorem upper_9_190 : Upper (oddPrimorial 9) 190 77 :=
  upper_step 8 23 190 77 0
    (by decide) prime_8 upper_8_190 lower_8_8

theorem upper_10_190 : Upper (oddPrimorial 10) 190 77 :=
  upper_step 9 29 190 77 0
    (by decide) prime_9 upper_9_190 lower_9_6

theorem upper_11_190 : Upper (oddPrimorial 11) 190 77 :=
  upper_step 10 31 190 77 0
    (by decide) prime_10 upper_10_190 lower_10_6

theorem upper_12_190 : Upper (oddPrimorial 12) 190 77 :=
  upper_step 11 37 190 77 0
    (by decide) prime_11 upper_11_190 lower_11_5

theorem upper_13_190 : Upper (oddPrimorial 13) 190 77 :=
  upper_step 12 41 190 77 0
    (by decide) prime_12 upper_12_190 lower_12_4

theorem upper_14_190 : Upper (oddPrimorial 14) 190 77 :=
  upper_step 13 43 190 77 0
    (by decide) prime_13 upper_13_190 lower_13_4

theorem upper_15_190 : Upper (oddPrimorial 15) 190 77 :=
  upper_step 14 47 190 77 0
    (by decide) prime_14 upper_14_190 lower_14_4

theorem upper_16_190 : Upper (oddPrimorial 16) 190 77 :=
  upper_step 15 53 190 77 0
    (by decide) prime_15 upper_15_190 lower_15_3

theorem upper_17_190 : Upper (oddPrimorial 17) 190 77 :=
  upper_step 16 59 190 77 0
    (by decide) prime_16 upper_16_190 lower_16_3

theorem upper_18_190 : Upper (oddPrimorial 18) 190 77 :=
  upper_step 17 61 190 77 0
    (by decide) prime_17 upper_17_190 lower_17_3

theorem upper_19_190 : Upper (oddPrimorial 19) 190 77 :=
  upper_step 18 67 190 77 0
    (by decide) prime_18 upper_18_190 lower_18_2

theorem upper_20_190 : Upper (oddPrimorial 20) 190 77 :=
  upper_step 19 71 190 77 0
    (by decide) prime_19 upper_19_190 lower_19_2

theorem upper_21_190 : Upper (oddPrimorial 21) 190 77 :=
  upper_step 20 73 190 77 0
    (by decide) prime_20 upper_20_190 lower_20_2

theorem upper_22_190 : Upper (oddPrimorial 22) 190 77 :=
  upper_step 21 79 190 77 0
    (by decide) prime_21 upper_21_190 lower_21_2

theorem upper_23_190 : Upper (oddPrimorial 23) 190 77 :=
  upper_step 22 83 190 77 0
    (by decide) prime_22 upper_22_190 lower_22_2

theorem upper_24_190 : Upper (oddPrimorial 24) 190 77 :=
  upper_step 23 89 190 77 0
    (by decide) prime_23 upper_23_190 lower_23_2

theorem upper_25_190 : Upper (oddPrimorial 25) 190 77 :=
  upper_step 24 97 190 77 0
    (by decide) prime_24 upper_24_190 lower_24_1

theorem upper_26_190 : Upper (oddPrimorial 26) 190 77 :=
  upper_step 25 101 190 77 0
    (by decide) prime_25 upper_25_190 lower_25_1

theorem upper_27_190 : Upper (oddPrimorial 27) 190 77 :=
  upper_step 26 103 190 77 0
    (by decide) prime_26 upper_26_190 lower_26_1

theorem upper_28_190 : Upper (oddPrimorial 28) 190 77 :=
  upper_step 27 107 190 77 0
    (by decide) prime_27 upper_27_190 lower_27_1

theorem upper_29_190 : Upper (oddPrimorial 29) 190 77 :=
  upper_step 28 109 190 77 0
    (by decide) prime_28 upper_28_190 lower_28_1

theorem upper_30_190 : Upper (oddPrimorial 30) 190 77 :=
  upper_step 29 113 190 77 0
    (by decide) prime_29 upper_29_190 lower_29_1

theorem upper_31_190 : Upper (oddPrimorial 31) 190 77 :=
  upper_step 30 127 190 77 0
    (by decide) prime_30 upper_30_190 lower_30_1

theorem upper_32_190 : Upper (oddPrimorial 32) 190 77 :=
  upper_step 31 131 190 77 0
    (by decide) prime_31 upper_31_190 lower_31_1

theorem upper_33_190 : Upper (oddPrimorial 33) 190 77 :=
  upper_step 32 137 190 77 0
    (by decide) prime_32 upper_32_190 lower_32_1

theorem upper_34_190 : Upper (oddPrimorial 34) 190 77 :=
  upper_step 33 139 190 77 0
    (by decide) prime_33 upper_33_190 lower_33_1

theorem upper_35_190 : Upper (oddPrimorial 35) 190 77 :=
  upper_step 34 149 190 77 0
    (by decide) prime_34 upper_34_190 lower_34_1

theorem upper_36_190 : Upper (oddPrimorial 36) 190 77 :=
  upper_step 35 151 190 77 0
    (by decide) prime_35 upper_35_190 lower_35_1

theorem upper_37_190 : Upper (oddPrimorial 37) 190 77 :=
  upper_step 36 157 190 77 0
    (by decide) prime_36 upper_36_190 lower_36_1

theorem upper_38_190 : Upper (oddPrimorial 38) 190 77 :=
  upper_step 37 163 190 77 0
    (by decide) prime_37 upper_37_190 lower_37_1

theorem upper_39_190 : Upper (oddPrimorial 39) 190 77 :=
  upper_step 38 167 190 77 0
    (by decide) prime_38 upper_38_190 lower_38_1

theorem upper_40_190 : Upper (oddPrimorial 40) 190 77 :=
  upper_step 39 173 190 77 0
    (by decide) prime_39 upper_39_190 lower_39_1

theorem upper_41_190 : Upper (oddPrimorial 41) 190 77 :=
  upper_step 40 179 190 77 0
    (by decide) prime_40 upper_40_190 lower_40_1

theorem upper_42_190 : Upper (oddPrimorial 42) 190 77 :=
  upper_step 41 181 190 77 0
    (by decide) prime_41 upper_41_190 lower_41_1

theorem upper_87_190 : Upper (oddPrimorial 87) 190 77 :=
  upper_divisor_mono (oddPrimorial_dvd (show 42 ≤ 87 by decide)) upper_42_190

theorem lower_88_86553 : Lower (oddPrimorial 88) 86553 10365 :=
  lower_step 87 457 86553 10442 77
    (by decide) prime_87 lower_87_86553 upper_87_190

theorem upper_6_188 : Upper (oddPrimorial 6) 188 77 :=
  upper_base 188 77 wheel_upper_188

theorem upper_7_188 : Upper (oddPrimorial 7) 188 76 :=
  upper_step 6 17 188 77 1
    (by decide) prime_6 upper_6_188 lower_6_11

theorem lower_7_9 : Lower (oddPrimorial 7) 9 0 :=
  lower_trivial _ _

theorem upper_8_188 : Upper (oddPrimorial 8) 188 76 :=
  upper_step 7 19 188 76 0
    (by decide) prime_7 upper_7_188 lower_7_9

theorem upper_9_188 : Upper (oddPrimorial 9) 188 76 :=
  upper_step 8 23 188 76 0
    (by decide) prime_8 upper_8_188 lower_8_8

theorem upper_10_188 : Upper (oddPrimorial 10) 188 76 :=
  upper_step 9 29 188 76 0
    (by decide) prime_9 upper_9_188 lower_9_6

theorem upper_11_188 : Upper (oddPrimorial 11) 188 76 :=
  upper_step 10 31 188 76 0
    (by decide) prime_10 upper_10_188 lower_10_6

theorem upper_12_188 : Upper (oddPrimorial 12) 188 76 :=
  upper_step 11 37 188 76 0
    (by decide) prime_11 upper_11_188 lower_11_5

theorem upper_13_188 : Upper (oddPrimorial 13) 188 76 :=
  upper_step 12 41 188 76 0
    (by decide) prime_12 upper_12_188 lower_12_4

theorem upper_14_188 : Upper (oddPrimorial 14) 188 76 :=
  upper_step 13 43 188 76 0
    (by decide) prime_13 upper_13_188 lower_13_4

theorem upper_15_188 : Upper (oddPrimorial 15) 188 76 :=
  upper_step 14 47 188 76 0
    (by decide) prime_14 upper_14_188 lower_14_4

theorem upper_16_188 : Upper (oddPrimorial 16) 188 76 :=
  upper_step 15 53 188 76 0
    (by decide) prime_15 upper_15_188 lower_15_3

theorem upper_17_188 : Upper (oddPrimorial 17) 188 76 :=
  upper_step 16 59 188 76 0
    (by decide) prime_16 upper_16_188 lower_16_3

theorem upper_18_188 : Upper (oddPrimorial 18) 188 76 :=
  upper_step 17 61 188 76 0
    (by decide) prime_17 upper_17_188 lower_17_3

theorem upper_19_188 : Upper (oddPrimorial 19) 188 76 :=
  upper_step 18 67 188 76 0
    (by decide) prime_18 upper_18_188 lower_18_2

theorem upper_20_188 : Upper (oddPrimorial 20) 188 76 :=
  upper_step 19 71 188 76 0
    (by decide) prime_19 upper_19_188 lower_19_2

theorem upper_21_188 : Upper (oddPrimorial 21) 188 76 :=
  upper_step 20 73 188 76 0
    (by decide) prime_20 upper_20_188 lower_20_2

theorem upper_22_188 : Upper (oddPrimorial 22) 188 76 :=
  upper_step 21 79 188 76 0
    (by decide) prime_21 upper_21_188 lower_21_2

theorem upper_23_188 : Upper (oddPrimorial 23) 188 76 :=
  upper_step 22 83 188 76 0
    (by decide) prime_22 upper_22_188 lower_22_2

theorem upper_24_188 : Upper (oddPrimorial 24) 188 76 :=
  upper_step 23 89 188 76 0
    (by decide) prime_23 upper_23_188 lower_23_2

theorem upper_25_188 : Upper (oddPrimorial 25) 188 76 :=
  upper_step 24 97 188 76 0
    (by decide) prime_24 upper_24_188 lower_24_1

theorem upper_26_188 : Upper (oddPrimorial 26) 188 76 :=
  upper_step 25 101 188 76 0
    (by decide) prime_25 upper_25_188 lower_25_1

theorem upper_27_188 : Upper (oddPrimorial 27) 188 76 :=
  upper_step 26 103 188 76 0
    (by decide) prime_26 upper_26_188 lower_26_1

theorem upper_28_188 : Upper (oddPrimorial 28) 188 76 :=
  upper_step 27 107 188 76 0
    (by decide) prime_27 upper_27_188 lower_27_1

theorem upper_29_188 : Upper (oddPrimorial 29) 188 76 :=
  upper_step 28 109 188 76 0
    (by decide) prime_28 upper_28_188 lower_28_1

theorem upper_30_188 : Upper (oddPrimorial 30) 188 76 :=
  upper_step 29 113 188 76 0
    (by decide) prime_29 upper_29_188 lower_29_1

theorem upper_31_188 : Upper (oddPrimorial 31) 188 76 :=
  upper_step 30 127 188 76 0
    (by decide) prime_30 upper_30_188 lower_30_1

theorem upper_32_188 : Upper (oddPrimorial 32) 188 76 :=
  upper_step 31 131 188 76 0
    (by decide) prime_31 upper_31_188 lower_31_1

theorem upper_33_188 : Upper (oddPrimorial 33) 188 76 :=
  upper_step 32 137 188 76 0
    (by decide) prime_32 upper_32_188 lower_32_1

theorem upper_34_188 : Upper (oddPrimorial 34) 188 76 :=
  upper_step 33 139 188 76 0
    (by decide) prime_33 upper_33_188 lower_33_1

theorem upper_35_188 : Upper (oddPrimorial 35) 188 76 :=
  upper_step 34 149 188 76 0
    (by decide) prime_34 upper_34_188 lower_34_1

theorem upper_36_188 : Upper (oddPrimorial 36) 188 76 :=
  upper_step 35 151 188 76 0
    (by decide) prime_35 upper_35_188 lower_35_1

theorem upper_37_188 : Upper (oddPrimorial 37) 188 76 :=
  upper_step 36 157 188 76 0
    (by decide) prime_36 upper_36_188 lower_36_1

theorem upper_38_188 : Upper (oddPrimorial 38) 188 76 :=
  upper_step 37 163 188 76 0
    (by decide) prime_37 upper_37_188 lower_37_1

theorem upper_39_188 : Upper (oddPrimorial 39) 188 76 :=
  upper_step 38 167 188 76 0
    (by decide) prime_38 upper_38_188 lower_38_1

theorem upper_40_188 : Upper (oddPrimorial 40) 188 76 :=
  upper_step 39 173 188 76 0
    (by decide) prime_39 upper_39_188 lower_39_1

theorem upper_41_188 : Upper (oddPrimorial 41) 188 76 :=
  upper_step 40 179 188 76 0
    (by decide) prime_40 upper_40_188 lower_40_1

theorem upper_42_188 : Upper (oddPrimorial 42) 188 76 :=
  upper_step 41 181 188 76 0
    (by decide) prime_41 upper_41_188 lower_41_1

theorem upper_88_188 : Upper (oddPrimorial 88) 188 76 :=
  upper_divisor_mono (oddPrimorial_dvd (show 42 ≤ 88 by decide)) upper_42_188

theorem lower_89_86553 : Lower (oddPrimorial 89) 86553 10289 :=
  lower_step 88 461 86553 10365 76
    (by decide) prime_88 lower_88_86553 upper_88_188

theorem upper_6_187 : Upper (oddPrimorial 6) 187 77 :=
  upper_base 187 77 wheel_upper_187

theorem upper_7_187 : Upper (oddPrimorial 7) 187 76 :=
  upper_step 6 17 187 77 1
    (by decide) prime_6 upper_6_187 lower_6_11

theorem upper_8_187 : Upper (oddPrimorial 8) 187 76 :=
  upper_step 7 19 187 76 0
    (by decide) prime_7 upper_7_187 lower_7_9

theorem upper_9_187 : Upper (oddPrimorial 9) 187 76 :=
  upper_step 8 23 187 76 0
    (by decide) prime_8 upper_8_187 lower_8_8

theorem upper_10_187 : Upper (oddPrimorial 10) 187 76 :=
  upper_step 9 29 187 76 0
    (by decide) prime_9 upper_9_187 lower_9_6

theorem upper_11_187 : Upper (oddPrimorial 11) 187 76 :=
  upper_step 10 31 187 76 0
    (by decide) prime_10 upper_10_187 lower_10_6

theorem upper_12_187 : Upper (oddPrimorial 12) 187 76 :=
  upper_step 11 37 187 76 0
    (by decide) prime_11 upper_11_187 lower_11_5

theorem upper_13_187 : Upper (oddPrimorial 13) 187 76 :=
  upper_step 12 41 187 76 0
    (by decide) prime_12 upper_12_187 lower_12_4

theorem upper_14_187 : Upper (oddPrimorial 14) 187 76 :=
  upper_step 13 43 187 76 0
    (by decide) prime_13 upper_13_187 lower_13_4

theorem lower_14_3 : Lower (oddPrimorial 14) 3 0 :=
  lower_trivial _ _

theorem upper_15_187 : Upper (oddPrimorial 15) 187 76 :=
  upper_step 14 47 187 76 0
    (by decide) prime_14 upper_14_187 lower_14_3

theorem upper_16_187 : Upper (oddPrimorial 16) 187 76 :=
  upper_step 15 53 187 76 0
    (by decide) prime_15 upper_15_187 lower_15_3

theorem upper_17_187 : Upper (oddPrimorial 17) 187 76 :=
  upper_step 16 59 187 76 0
    (by decide) prime_16 upper_16_187 lower_16_3

theorem upper_18_187 : Upper (oddPrimorial 18) 187 76 :=
  upper_step 17 61 187 76 0
    (by decide) prime_17 upper_17_187 lower_17_3

theorem upper_19_187 : Upper (oddPrimorial 19) 187 76 :=
  upper_step 18 67 187 76 0
    (by decide) prime_18 upper_18_187 lower_18_2

theorem upper_20_187 : Upper (oddPrimorial 20) 187 76 :=
  upper_step 19 71 187 76 0
    (by decide) prime_19 upper_19_187 lower_19_2

theorem upper_21_187 : Upper (oddPrimorial 21) 187 76 :=
  upper_step 20 73 187 76 0
    (by decide) prime_20 upper_20_187 lower_20_2

theorem upper_22_187 : Upper (oddPrimorial 22) 187 76 :=
  upper_step 21 79 187 76 0
    (by decide) prime_21 upper_21_187 lower_21_2

theorem upper_23_187 : Upper (oddPrimorial 23) 187 76 :=
  upper_step 22 83 187 76 0
    (by decide) prime_22 upper_22_187 lower_22_2

theorem upper_24_187 : Upper (oddPrimorial 24) 187 76 :=
  upper_step 23 89 187 76 0
    (by decide) prime_23 upper_23_187 lower_23_2

theorem upper_25_187 : Upper (oddPrimorial 25) 187 76 :=
  upper_step 24 97 187 76 0
    (by decide) prime_24 upper_24_187 lower_24_1

theorem upper_26_187 : Upper (oddPrimorial 26) 187 76 :=
  upper_step 25 101 187 76 0
    (by decide) prime_25 upper_25_187 lower_25_1

theorem upper_27_187 : Upper (oddPrimorial 27) 187 76 :=
  upper_step 26 103 187 76 0
    (by decide) prime_26 upper_26_187 lower_26_1

theorem upper_28_187 : Upper (oddPrimorial 28) 187 76 :=
  upper_step 27 107 187 76 0
    (by decide) prime_27 upper_27_187 lower_27_1

theorem upper_29_187 : Upper (oddPrimorial 29) 187 76 :=
  upper_step 28 109 187 76 0
    (by decide) prime_28 upper_28_187 lower_28_1

theorem upper_30_187 : Upper (oddPrimorial 30) 187 76 :=
  upper_step 29 113 187 76 0
    (by decide) prime_29 upper_29_187 lower_29_1

theorem upper_31_187 : Upper (oddPrimorial 31) 187 76 :=
  upper_step 30 127 187 76 0
    (by decide) prime_30 upper_30_187 lower_30_1

theorem upper_32_187 : Upper (oddPrimorial 32) 187 76 :=
  upper_step 31 131 187 76 0
    (by decide) prime_31 upper_31_187 lower_31_1

theorem upper_33_187 : Upper (oddPrimorial 33) 187 76 :=
  upper_step 32 137 187 76 0
    (by decide) prime_32 upper_32_187 lower_32_1

theorem upper_34_187 : Upper (oddPrimorial 34) 187 76 :=
  upper_step 33 139 187 76 0
    (by decide) prime_33 upper_33_187 lower_33_1

theorem upper_35_187 : Upper (oddPrimorial 35) 187 76 :=
  upper_step 34 149 187 76 0
    (by decide) prime_34 upper_34_187 lower_34_1

theorem upper_36_187 : Upper (oddPrimorial 36) 187 76 :=
  upper_step 35 151 187 76 0
    (by decide) prime_35 upper_35_187 lower_35_1

theorem upper_37_187 : Upper (oddPrimorial 37) 187 76 :=
  upper_step 36 157 187 76 0
    (by decide) prime_36 upper_36_187 lower_36_1

theorem upper_38_187 : Upper (oddPrimorial 38) 187 76 :=
  upper_step 37 163 187 76 0
    (by decide) prime_37 upper_37_187 lower_37_1

theorem upper_39_187 : Upper (oddPrimorial 39) 187 76 :=
  upper_step 38 167 187 76 0
    (by decide) prime_38 upper_38_187 lower_38_1

theorem upper_40_187 : Upper (oddPrimorial 40) 187 76 :=
  upper_step 39 173 187 76 0
    (by decide) prime_39 upper_39_187 lower_39_1

theorem upper_41_187 : Upper (oddPrimorial 41) 187 76 :=
  upper_step 40 179 187 76 0
    (by decide) prime_40 upper_40_187 lower_40_1

theorem upper_42_187 : Upper (oddPrimorial 42) 187 76 :=
  upper_step 41 181 187 76 0
    (by decide) prime_41 upper_41_187 lower_41_1

theorem upper_89_187 : Upper (oddPrimorial 89) 187 76 :=
  upper_divisor_mono (oddPrimorial_dvd (show 42 ≤ 89 by decide)) upper_42_187

theorem lower_90_86553 : Lower (oddPrimorial 90) 86553 10213 :=
  lower_step 89 463 86553 10289 76
    (by decide) prime_89 lower_89_86553 upper_89_187

theorem upper_6_186 : Upper (oddPrimorial 6) 186 77 :=
  upper_base 186 77 wheel_upper_186

theorem lower_6_10 : Lower (oddPrimorial 6) 10 0 :=
  lower_trivial _ _

theorem upper_7_186 : Upper (oddPrimorial 7) 186 77 :=
  upper_step 6 17 186 77 0
    (by decide) prime_6 upper_6_186 lower_6_10

theorem upper_8_186 : Upper (oddPrimorial 8) 186 77 :=
  upper_step 7 19 186 77 0
    (by decide) prime_7 upper_7_186 lower_7_9

theorem upper_9_186 : Upper (oddPrimorial 9) 186 77 :=
  upper_step 8 23 186 77 0
    (by decide) prime_8 upper_8_186 lower_8_8

theorem upper_10_186 : Upper (oddPrimorial 10) 186 77 :=
  upper_step 9 29 186 77 0
    (by decide) prime_9 upper_9_186 lower_9_6

theorem upper_11_186 : Upper (oddPrimorial 11) 186 77 :=
  upper_step 10 31 186 77 0
    (by decide) prime_10 upper_10_186 lower_10_6

theorem upper_12_186 : Upper (oddPrimorial 12) 186 77 :=
  upper_step 11 37 186 77 0
    (by decide) prime_11 upper_11_186 lower_11_5

theorem upper_13_186 : Upper (oddPrimorial 13) 186 77 :=
  upper_step 12 41 186 77 0
    (by decide) prime_12 upper_12_186 lower_12_4

theorem upper_14_186 : Upper (oddPrimorial 14) 186 77 :=
  upper_step 13 43 186 77 0
    (by decide) prime_13 upper_13_186 lower_13_4

theorem upper_15_186 : Upper (oddPrimorial 15) 186 77 :=
  upper_step 14 47 186 77 0
    (by decide) prime_14 upper_14_186 lower_14_3

theorem upper_16_186 : Upper (oddPrimorial 16) 186 77 :=
  upper_step 15 53 186 77 0
    (by decide) prime_15 upper_15_186 lower_15_3

theorem upper_17_186 : Upper (oddPrimorial 17) 186 77 :=
  upper_step 16 59 186 77 0
    (by decide) prime_16 upper_16_186 lower_16_3

theorem upper_18_186 : Upper (oddPrimorial 18) 186 77 :=
  upper_step 17 61 186 77 0
    (by decide) prime_17 upper_17_186 lower_17_3

theorem upper_19_186 : Upper (oddPrimorial 19) 186 77 :=
  upper_step 18 67 186 77 0
    (by decide) prime_18 upper_18_186 lower_18_2

theorem upper_20_186 : Upper (oddPrimorial 20) 186 77 :=
  upper_step 19 71 186 77 0
    (by decide) prime_19 upper_19_186 lower_19_2

theorem upper_21_186 : Upper (oddPrimorial 21) 186 77 :=
  upper_step 20 73 186 77 0
    (by decide) prime_20 upper_20_186 lower_20_2

theorem upper_22_186 : Upper (oddPrimorial 22) 186 77 :=
  upper_step 21 79 186 77 0
    (by decide) prime_21 upper_21_186 lower_21_2

theorem upper_23_186 : Upper (oddPrimorial 23) 186 77 :=
  upper_step 22 83 186 77 0
    (by decide) prime_22 upper_22_186 lower_22_2

theorem upper_24_186 : Upper (oddPrimorial 24) 186 77 :=
  upper_step 23 89 186 77 0
    (by decide) prime_23 upper_23_186 lower_23_2

theorem upper_25_186 : Upper (oddPrimorial 25) 186 77 :=
  upper_step 24 97 186 77 0
    (by decide) prime_24 upper_24_186 lower_24_1

theorem upper_26_186 : Upper (oddPrimorial 26) 186 77 :=
  upper_step 25 101 186 77 0
    (by decide) prime_25 upper_25_186 lower_25_1

theorem upper_27_186 : Upper (oddPrimorial 27) 186 77 :=
  upper_step 26 103 186 77 0
    (by decide) prime_26 upper_26_186 lower_26_1

theorem upper_28_186 : Upper (oddPrimorial 28) 186 77 :=
  upper_step 27 107 186 77 0
    (by decide) prime_27 upper_27_186 lower_27_1

theorem upper_29_186 : Upper (oddPrimorial 29) 186 77 :=
  upper_step 28 109 186 77 0
    (by decide) prime_28 upper_28_186 lower_28_1

theorem upper_30_186 : Upper (oddPrimorial 30) 186 77 :=
  upper_step 29 113 186 77 0
    (by decide) prime_29 upper_29_186 lower_29_1

theorem upper_31_186 : Upper (oddPrimorial 31) 186 77 :=
  upper_step 30 127 186 77 0
    (by decide) prime_30 upper_30_186 lower_30_1

theorem upper_32_186 : Upper (oddPrimorial 32) 186 77 :=
  upper_step 31 131 186 77 0
    (by decide) prime_31 upper_31_186 lower_31_1

theorem upper_33_186 : Upper (oddPrimorial 33) 186 77 :=
  upper_step 32 137 186 77 0
    (by decide) prime_32 upper_32_186 lower_32_1

theorem upper_34_186 : Upper (oddPrimorial 34) 186 77 :=
  upper_step 33 139 186 77 0
    (by decide) prime_33 upper_33_186 lower_33_1

theorem upper_35_186 : Upper (oddPrimorial 35) 186 77 :=
  upper_step 34 149 186 77 0
    (by decide) prime_34 upper_34_186 lower_34_1

theorem upper_36_186 : Upper (oddPrimorial 36) 186 77 :=
  upper_step 35 151 186 77 0
    (by decide) prime_35 upper_35_186 lower_35_1

theorem upper_37_186 : Upper (oddPrimorial 37) 186 77 :=
  upper_step 36 157 186 77 0
    (by decide) prime_36 upper_36_186 lower_36_1

theorem upper_38_186 : Upper (oddPrimorial 38) 186 77 :=
  upper_step 37 163 186 77 0
    (by decide) prime_37 upper_37_186 lower_37_1

theorem upper_39_186 : Upper (oddPrimorial 39) 186 77 :=
  upper_step 38 167 186 77 0
    (by decide) prime_38 upper_38_186 lower_38_1

theorem upper_40_186 : Upper (oddPrimorial 40) 186 77 :=
  upper_step 39 173 186 77 0
    (by decide) prime_39 upper_39_186 lower_39_1

theorem upper_41_186 : Upper (oddPrimorial 41) 186 77 :=
  upper_step 40 179 186 77 0
    (by decide) prime_40 upper_40_186 lower_40_1

theorem upper_42_186 : Upper (oddPrimorial 42) 186 77 :=
  upper_step 41 181 186 77 0
    (by decide) prime_41 upper_41_186 lower_41_1

theorem upper_90_186 : Upper (oddPrimorial 90) 186 77 :=
  upper_divisor_mono (oddPrimorial_dvd (show 42 ≤ 90 by decide)) upper_42_186

theorem lower_91_86553 : Lower (oddPrimorial 91) 86553 10136 :=
  lower_step 90 467 86553 10213 77
    (by decide) prime_90 lower_90_86553 upper_90_186

theorem upper_6_181 : Upper (oddPrimorial 6) 181 73 :=
  upper_base 181 73 wheel_upper_181

theorem upper_7_181 : Upper (oddPrimorial 7) 181 73 :=
  upper_step 6 17 181 73 0
    (by decide) prime_6 upper_6_181 lower_6_10

theorem upper_8_181 : Upper (oddPrimorial 8) 181 73 :=
  upper_step 7 19 181 73 0
    (by decide) prime_7 upper_7_181 lower_7_9

theorem lower_8_7 : Lower (oddPrimorial 8) 7 0 :=
  lower_trivial _ _

theorem upper_9_181 : Upper (oddPrimorial 9) 181 73 :=
  upper_step 8 23 181 73 0
    (by decide) prime_8 upper_8_181 lower_8_7

theorem upper_10_181 : Upper (oddPrimorial 10) 181 73 :=
  upper_step 9 29 181 73 0
    (by decide) prime_9 upper_9_181 lower_9_6

theorem lower_10_5 : Lower (oddPrimorial 10) 5 0 :=
  lower_trivial _ _

theorem upper_11_181 : Upper (oddPrimorial 11) 181 73 :=
  upper_step 10 31 181 73 0
    (by decide) prime_10 upper_10_181 lower_10_5

theorem lower_11_4 : Lower (oddPrimorial 11) 4 0 :=
  lower_trivial _ _

theorem upper_12_181 : Upper (oddPrimorial 12) 181 73 :=
  upper_step 11 37 181 73 0
    (by decide) prime_11 upper_11_181 lower_11_4

theorem upper_13_181 : Upper (oddPrimorial 13) 181 73 :=
  upper_step 12 41 181 73 0
    (by decide) prime_12 upper_12_181 lower_12_4

theorem upper_14_181 : Upper (oddPrimorial 14) 181 73 :=
  upper_step 13 43 181 73 0
    (by decide) prime_13 upper_13_181 lower_13_4

theorem upper_15_181 : Upper (oddPrimorial 15) 181 73 :=
  upper_step 14 47 181 73 0
    (by decide) prime_14 upper_14_181 lower_14_3

theorem upper_16_181 : Upper (oddPrimorial 16) 181 73 :=
  upper_step 15 53 181 73 0
    (by decide) prime_15 upper_15_181 lower_15_3

theorem upper_17_181 : Upper (oddPrimorial 17) 181 73 :=
  upper_step 16 59 181 73 0
    (by decide) prime_16 upper_16_181 lower_16_3

theorem lower_17_2 : Lower (oddPrimorial 17) 2 0 :=
  lower_trivial _ _

theorem upper_18_181 : Upper (oddPrimorial 18) 181 73 :=
  upper_step 17 61 181 73 0
    (by decide) prime_17 upper_17_181 lower_17_2

theorem upper_19_181 : Upper (oddPrimorial 19) 181 73 :=
  upper_step 18 67 181 73 0
    (by decide) prime_18 upper_18_181 lower_18_2

theorem upper_20_181 : Upper (oddPrimorial 20) 181 73 :=
  upper_step 19 71 181 73 0
    (by decide) prime_19 upper_19_181 lower_19_2

theorem upper_21_181 : Upper (oddPrimorial 21) 181 73 :=
  upper_step 20 73 181 73 0
    (by decide) prime_20 upper_20_181 lower_20_2

theorem upper_22_181 : Upper (oddPrimorial 22) 181 73 :=
  upper_step 21 79 181 73 0
    (by decide) prime_21 upper_21_181 lower_21_2

theorem upper_23_181 : Upper (oddPrimorial 23) 181 73 :=
  upper_step 22 83 181 73 0
    (by decide) prime_22 upper_22_181 lower_22_2

theorem upper_24_181 : Upper (oddPrimorial 24) 181 73 :=
  upper_step 23 89 181 73 0
    (by decide) prime_23 upper_23_181 lower_23_2

theorem upper_25_181 : Upper (oddPrimorial 25) 181 73 :=
  upper_step 24 97 181 73 0
    (by decide) prime_24 upper_24_181 lower_24_1

theorem upper_26_181 : Upper (oddPrimorial 26) 181 73 :=
  upper_step 25 101 181 73 0
    (by decide) prime_25 upper_25_181 lower_25_1

theorem upper_27_181 : Upper (oddPrimorial 27) 181 73 :=
  upper_step 26 103 181 73 0
    (by decide) prime_26 upper_26_181 lower_26_1

theorem upper_28_181 : Upper (oddPrimorial 28) 181 73 :=
  upper_step 27 107 181 73 0
    (by decide) prime_27 upper_27_181 lower_27_1

theorem upper_29_181 : Upper (oddPrimorial 29) 181 73 :=
  upper_step 28 109 181 73 0
    (by decide) prime_28 upper_28_181 lower_28_1

theorem upper_30_181 : Upper (oddPrimorial 30) 181 73 :=
  upper_step 29 113 181 73 0
    (by decide) prime_29 upper_29_181 lower_29_1

theorem upper_31_181 : Upper (oddPrimorial 31) 181 73 :=
  upper_step 30 127 181 73 0
    (by decide) prime_30 upper_30_181 lower_30_1

theorem upper_32_181 : Upper (oddPrimorial 32) 181 73 :=
  upper_step 31 131 181 73 0
    (by decide) prime_31 upper_31_181 lower_31_1

theorem upper_33_181 : Upper (oddPrimorial 33) 181 73 :=
  upper_step 32 137 181 73 0
    (by decide) prime_32 upper_32_181 lower_32_1

theorem upper_34_181 : Upper (oddPrimorial 34) 181 73 :=
  upper_step 33 139 181 73 0
    (by decide) prime_33 upper_33_181 lower_33_1

theorem upper_35_181 : Upper (oddPrimorial 35) 181 73 :=
  upper_step 34 149 181 73 0
    (by decide) prime_34 upper_34_181 lower_34_1

theorem upper_36_181 : Upper (oddPrimorial 36) 181 73 :=
  upper_step 35 151 181 73 0
    (by decide) prime_35 upper_35_181 lower_35_1

theorem upper_37_181 : Upper (oddPrimorial 37) 181 73 :=
  upper_step 36 157 181 73 0
    (by decide) prime_36 upper_36_181 lower_36_1

theorem upper_38_181 : Upper (oddPrimorial 38) 181 73 :=
  upper_step 37 163 181 73 0
    (by decide) prime_37 upper_37_181 lower_37_1

theorem upper_39_181 : Upper (oddPrimorial 39) 181 73 :=
  upper_step 38 167 181 73 0
    (by decide) prime_38 upper_38_181 lower_38_1

theorem upper_40_181 : Upper (oddPrimorial 40) 181 73 :=
  upper_step 39 173 181 73 0
    (by decide) prime_39 upper_39_181 lower_39_1

theorem upper_41_181 : Upper (oddPrimorial 41) 181 73 :=
  upper_step 40 179 181 73 0
    (by decide) prime_40 upper_40_181 lower_40_1

theorem upper_42_181 : Upper (oddPrimorial 42) 181 73 :=
  upper_step 41 181 181 73 0
    (by decide) prime_41 upper_41_181 lower_41_1

theorem upper_91_181 : Upper (oddPrimorial 91) 181 73 :=
  upper_divisor_mono (oddPrimorial_dvd (show 42 ≤ 91 by decide)) upper_42_181

theorem lower_92_86553 : Lower (oddPrimorial 92) 86553 10063 :=
  lower_step 91 479 86553 10136 73
    (by decide) prime_91 lower_91_86553 upper_91_181

theorem upper_6_178 : Upper (oddPrimorial 6) 178 74 :=
  upper_base 178 74 wheel_upper_178

theorem upper_7_178 : Upper (oddPrimorial 7) 178 74 :=
  upper_step 6 17 178 74 0
    (by decide) prime_6 upper_6_178 lower_6_10

theorem upper_8_178 : Upper (oddPrimorial 8) 178 74 :=
  upper_step 7 19 178 74 0
    (by decide) prime_7 upper_7_178 lower_7_9

theorem upper_9_178 : Upper (oddPrimorial 9) 178 74 :=
  upper_step 8 23 178 74 0
    (by decide) prime_8 upper_8_178 lower_8_7

theorem upper_10_178 : Upper (oddPrimorial 10) 178 74 :=
  upper_step 9 29 178 74 0
    (by decide) prime_9 upper_9_178 lower_9_6

theorem upper_11_178 : Upper (oddPrimorial 11) 178 74 :=
  upper_step 10 31 178 74 0
    (by decide) prime_10 upper_10_178 lower_10_5

theorem upper_12_178 : Upper (oddPrimorial 12) 178 74 :=
  upper_step 11 37 178 74 0
    (by decide) prime_11 upper_11_178 lower_11_4

theorem upper_13_178 : Upper (oddPrimorial 13) 178 74 :=
  upper_step 12 41 178 74 0
    (by decide) prime_12 upper_12_178 lower_12_4

theorem upper_14_178 : Upper (oddPrimorial 14) 178 74 :=
  upper_step 13 43 178 74 0
    (by decide) prime_13 upper_13_178 lower_13_4

theorem upper_15_178 : Upper (oddPrimorial 15) 178 74 :=
  upper_step 14 47 178 74 0
    (by decide) prime_14 upper_14_178 lower_14_3

theorem upper_16_178 : Upper (oddPrimorial 16) 178 74 :=
  upper_step 15 53 178 74 0
    (by decide) prime_15 upper_15_178 lower_15_3

theorem upper_17_178 : Upper (oddPrimorial 17) 178 74 :=
  upper_step 16 59 178 74 0
    (by decide) prime_16 upper_16_178 lower_16_3

theorem upper_18_178 : Upper (oddPrimorial 18) 178 74 :=
  upper_step 17 61 178 74 0
    (by decide) prime_17 upper_17_178 lower_17_2

theorem upper_19_178 : Upper (oddPrimorial 19) 178 74 :=
  upper_step 18 67 178 74 0
    (by decide) prime_18 upper_18_178 lower_18_2

theorem upper_20_178 : Upper (oddPrimorial 20) 178 74 :=
  upper_step 19 71 178 74 0
    (by decide) prime_19 upper_19_178 lower_19_2

theorem upper_21_178 : Upper (oddPrimorial 21) 178 74 :=
  upper_step 20 73 178 74 0
    (by decide) prime_20 upper_20_178 lower_20_2

theorem upper_22_178 : Upper (oddPrimorial 22) 178 74 :=
  upper_step 21 79 178 74 0
    (by decide) prime_21 upper_21_178 lower_21_2

theorem upper_23_178 : Upper (oddPrimorial 23) 178 74 :=
  upper_step 22 83 178 74 0
    (by decide) prime_22 upper_22_178 lower_22_2

theorem upper_24_178 : Upper (oddPrimorial 24) 178 74 :=
  upper_step 23 89 178 74 0
    (by decide) prime_23 upper_23_178 lower_23_2

theorem upper_25_178 : Upper (oddPrimorial 25) 178 74 :=
  upper_step 24 97 178 74 0
    (by decide) prime_24 upper_24_178 lower_24_1

theorem upper_26_178 : Upper (oddPrimorial 26) 178 74 :=
  upper_step 25 101 178 74 0
    (by decide) prime_25 upper_25_178 lower_25_1

theorem upper_27_178 : Upper (oddPrimorial 27) 178 74 :=
  upper_step 26 103 178 74 0
    (by decide) prime_26 upper_26_178 lower_26_1

theorem upper_28_178 : Upper (oddPrimorial 28) 178 74 :=
  upper_step 27 107 178 74 0
    (by decide) prime_27 upper_27_178 lower_27_1

theorem upper_29_178 : Upper (oddPrimorial 29) 178 74 :=
  upper_step 28 109 178 74 0
    (by decide) prime_28 upper_28_178 lower_28_1

theorem upper_30_178 : Upper (oddPrimorial 30) 178 74 :=
  upper_step 29 113 178 74 0
    (by decide) prime_29 upper_29_178 lower_29_1

theorem upper_31_178 : Upper (oddPrimorial 31) 178 74 :=
  upper_step 30 127 178 74 0
    (by decide) prime_30 upper_30_178 lower_30_1

theorem upper_32_178 : Upper (oddPrimorial 32) 178 74 :=
  upper_step 31 131 178 74 0
    (by decide) prime_31 upper_31_178 lower_31_1

theorem upper_33_178 : Upper (oddPrimorial 33) 178 74 :=
  upper_step 32 137 178 74 0
    (by decide) prime_32 upper_32_178 lower_32_1

theorem upper_34_178 : Upper (oddPrimorial 34) 178 74 :=
  upper_step 33 139 178 74 0
    (by decide) prime_33 upper_33_178 lower_33_1

theorem upper_35_178 : Upper (oddPrimorial 35) 178 74 :=
  upper_step 34 149 178 74 0
    (by decide) prime_34 upper_34_178 lower_34_1

theorem upper_36_178 : Upper (oddPrimorial 36) 178 74 :=
  upper_step 35 151 178 74 0
    (by decide) prime_35 upper_35_178 lower_35_1

theorem upper_37_178 : Upper (oddPrimorial 37) 178 74 :=
  upper_step 36 157 178 74 0
    (by decide) prime_36 upper_36_178 lower_36_1

theorem upper_38_178 : Upper (oddPrimorial 38) 178 74 :=
  upper_step 37 163 178 74 0
    (by decide) prime_37 upper_37_178 lower_37_1

theorem upper_39_178 : Upper (oddPrimorial 39) 178 74 :=
  upper_step 38 167 178 74 0
    (by decide) prime_38 upper_38_178 lower_38_1

theorem upper_40_178 : Upper (oddPrimorial 40) 178 74 :=
  upper_step 39 173 178 74 0
    (by decide) prime_39 upper_39_178 lower_39_1

theorem upper_92_178 : Upper (oddPrimorial 92) 178 74 :=
  upper_divisor_mono (oddPrimorial_dvd (show 40 ≤ 92 by decide)) upper_40_178

theorem lower_93_86553 : Lower (oddPrimorial 93) 86553 9989 :=
  lower_step 92 487 86553 10063 74
    (by decide) prime_92 lower_92_86553 upper_92_178

theorem upper_6_177 : Upper (oddPrimorial 6) 177 73 :=
  upper_base 177 73 wheel_upper_177

end JacobsthalH434
