import H434.Sieve12


namespace JacobsthalH434
open JacobsthalFormal

theorem upper_7_206 : Upper (oddPrimorial 7) 206 83 :=
  upper_step 6 17 206 84 1
    (by decide) prime_6 upper_6_206 lower_6_12

theorem upper_8_206 : Upper (oddPrimorial 8) 206 83 :=
  upper_step 7 19 206 83 0
    (by decide) prime_7 upper_7_206 lower_7_10

theorem lower_8_8 : Lower (oddPrimorial 8) 8 0 :=
  lower_trivial _ _

theorem upper_9_206 : Upper (oddPrimorial 9) 206 83 :=
  upper_step 8 23 206 83 0
    (by decide) prime_8 upper_8_206 lower_8_8

theorem upper_10_206 : Upper (oddPrimorial 10) 206 83 :=
  upper_step 9 29 206 83 0
    (by decide) prime_9 upper_9_206 lower_9_7

theorem upper_11_206 : Upper (oddPrimorial 11) 206 83 :=
  upper_step 10 31 206 83 0
    (by decide) prime_10 upper_10_206 lower_10_6

theorem upper_12_206 : Upper (oddPrimorial 12) 206 83 :=
  upper_step 11 37 206 83 0
    (by decide) prime_11 upper_11_206 lower_11_5

theorem upper_13_206 : Upper (oddPrimorial 13) 206 83 :=
  upper_step 12 41 206 83 0
    (by decide) prime_12 upper_12_206 lower_12_5

theorem upper_14_206 : Upper (oddPrimorial 14) 206 83 :=
  upper_step 13 43 206 83 0
    (by decide) prime_13 upper_13_206 lower_13_4

theorem upper_15_206 : Upper (oddPrimorial 15) 206 83 :=
  upper_step 14 47 206 83 0
    (by decide) prime_14 upper_14_206 lower_14_4

theorem upper_16_206 : Upper (oddPrimorial 16) 206 83 :=
  upper_step 15 53 206 83 0
    (by decide) prime_15 upper_15_206 lower_15_3

theorem upper_17_206 : Upper (oddPrimorial 17) 206 83 :=
  upper_step 16 59 206 83 0
    (by decide) prime_16 upper_16_206 lower_16_3

theorem upper_18_206 : Upper (oddPrimorial 18) 206 83 :=
  upper_step 17 61 206 83 0
    (by decide) prime_17 upper_17_206 lower_17_3

theorem upper_19_206 : Upper (oddPrimorial 19) 206 83 :=
  upper_step 18 67 206 83 0
    (by decide) prime_18 upper_18_206 lower_18_3

theorem upper_20_206 : Upper (oddPrimorial 20) 206 83 :=
  upper_step 19 71 206 83 0
    (by decide) prime_19 upper_19_206 lower_19_2

theorem upper_21_206 : Upper (oddPrimorial 21) 206 83 :=
  upper_step 20 73 206 83 0
    (by decide) prime_20 upper_20_206 lower_20_2

theorem upper_22_206 : Upper (oddPrimorial 22) 206 83 :=
  upper_step 21 79 206 83 0
    (by decide) prime_21 upper_21_206 lower_21_2

theorem upper_23_206 : Upper (oddPrimorial 23) 206 83 :=
  upper_step 22 83 206 83 0
    (by decide) prime_22 upper_22_206 lower_22_2

theorem upper_24_206 : Upper (oddPrimorial 24) 206 83 :=
  upper_step 23 89 206 83 0
    (by decide) prime_23 upper_23_206 lower_23_2

theorem upper_25_206 : Upper (oddPrimorial 25) 206 83 :=
  upper_step 24 97 206 83 0
    (by decide) prime_24 upper_24_206 lower_24_2

theorem upper_26_206 : Upper (oddPrimorial 26) 206 83 :=
  upper_step 25 101 206 83 0
    (by decide) prime_25 upper_25_206 lower_25_2

theorem upper_27_206 : Upper (oddPrimorial 27) 206 83 :=
  upper_step 26 103 206 83 0
    (by decide) prime_26 upper_26_206 lower_26_2

theorem upper_28_206 : Upper (oddPrimorial 28) 206 83 :=
  upper_step 27 107 206 83 0
    (by decide) prime_27 upper_27_206 lower_27_1

theorem upper_29_206 : Upper (oddPrimorial 29) 206 83 :=
  upper_step 28 109 206 83 0
    (by decide) prime_28 upper_28_206 lower_28_1

theorem upper_30_206 : Upper (oddPrimorial 30) 206 83 :=
  upper_step 29 113 206 83 0
    (by decide) prime_29 upper_29_206 lower_29_1

theorem upper_31_206 : Upper (oddPrimorial 31) 206 83 :=
  upper_step 30 127 206 83 0
    (by decide) prime_30 upper_30_206 lower_30_1

theorem upper_32_206 : Upper (oddPrimorial 32) 206 83 :=
  upper_step 31 131 206 83 0
    (by decide) prime_31 upper_31_206 lower_31_1

theorem upper_33_206 : Upper (oddPrimorial 33) 206 83 :=
  upper_step 32 137 206 83 0
    (by decide) prime_32 upper_32_206 lower_32_1

theorem upper_34_206 : Upper (oddPrimorial 34) 206 83 :=
  upper_step 33 139 206 83 0
    (by decide) prime_33 upper_33_206 lower_33_1

theorem upper_35_206 : Upper (oddPrimorial 35) 206 83 :=
  upper_step 34 149 206 83 0
    (by decide) prime_34 upper_34_206 lower_34_1

theorem upper_36_206 : Upper (oddPrimorial 36) 206 83 :=
  upper_step 35 151 206 83 0
    (by decide) prime_35 upper_35_206 lower_35_1

theorem upper_37_206 : Upper (oddPrimorial 37) 206 83 :=
  upper_step 36 157 206 83 0
    (by decide) prime_36 upper_36_206 lower_36_1

theorem upper_38_206 : Upper (oddPrimorial 38) 206 83 :=
  upper_step 37 163 206 83 0
    (by decide) prime_37 upper_37_206 lower_37_1

theorem upper_39_206 : Upper (oddPrimorial 39) 206 83 :=
  upper_step 38 167 206 83 0
    (by decide) prime_38 upper_38_206 lower_38_1

theorem upper_40_206 : Upper (oddPrimorial 40) 206 83 :=
  upper_step 39 173 206 83 0
    (by decide) prime_39 upper_39_206 lower_39_1

theorem upper_41_206 : Upper (oddPrimorial 41) 206 83 :=
  upper_step 40 179 206 83 0
    (by decide) prime_40 upper_40_206 lower_40_1

theorem upper_42_206 : Upper (oddPrimorial 42) 206 83 :=
  upper_step 41 181 206 83 0
    (by decide) prime_41 upper_41_206 lower_41_1

theorem upper_43_206 : Upper (oddPrimorial 43) 206 83 :=
  upper_step 42 191 206 83 0
    (by decide) prime_42 upper_42_206 lower_42_1

theorem upper_44_206 : Upper (oddPrimorial 44) 206 83 :=
  upper_step 43 193 206 83 0
    (by decide) prime_43 upper_43_206 lower_43_1

theorem upper_45_206 : Upper (oddPrimorial 45) 206 83 :=
  upper_step 44 197 206 83 0
    (by decide) prime_44 upper_44_206 lower_44_1

theorem upper_46_206 : Upper (oddPrimorial 46) 206 83 :=
  upper_step 45 199 206 83 0
    (by decide) prime_45 upper_45_206 lower_45_1

theorem upper_81_206 : Upper (oddPrimorial 81) 206 83 :=
  upper_divisor_mono (oddPrimorial_dvd (show 46 ≤ 81 by decide)) upper_46_206

theorem lower_82_86553 : Lower (oddPrimorial 82) 86553 10840 :=
  lower_step 81 421 86553 10923 83
    (by decide) prime_81 lower_81_86553 upper_81_206

theorem upper_6_201 : Upper (oddPrimorial 6) 201 82 :=
  upper_base 201 82 wheel_upper_201

theorem lower_6_11 : Lower (oddPrimorial 6) 11 1 :=
  lower_base 11 1 wheel_lower_11

theorem upper_7_201 : Upper (oddPrimorial 7) 201 81 :=
  upper_step 6 17 201 82 1
    (by decide) prime_6 upper_6_201 lower_6_11

theorem upper_8_201 : Upper (oddPrimorial 8) 201 81 :=
  upper_step 7 19 201 81 0
    (by decide) prime_7 upper_7_201 lower_7_10

theorem upper_9_201 : Upper (oddPrimorial 9) 201 81 :=
  upper_step 8 23 201 81 0
    (by decide) prime_8 upper_8_201 lower_8_8

theorem lower_9_6 : Lower (oddPrimorial 9) 6 0 :=
  lower_trivial _ _

theorem upper_10_201 : Upper (oddPrimorial 10) 201 81 :=
  upper_step 9 29 201 81 0
    (by decide) prime_9 upper_9_201 lower_9_6

theorem upper_11_201 : Upper (oddPrimorial 11) 201 81 :=
  upper_step 10 31 201 81 0
    (by decide) prime_10 upper_10_201 lower_10_6

theorem upper_12_201 : Upper (oddPrimorial 12) 201 81 :=
  upper_step 11 37 201 81 0
    (by decide) prime_11 upper_11_201 lower_11_5

theorem lower_12_4 : Lower (oddPrimorial 12) 4 0 :=
  lower_trivial _ _

theorem upper_13_201 : Upper (oddPrimorial 13) 201 81 :=
  upper_step 12 41 201 81 0
    (by decide) prime_12 upper_12_201 lower_12_4

theorem upper_14_201 : Upper (oddPrimorial 14) 201 81 :=
  upper_step 13 43 201 81 0
    (by decide) prime_13 upper_13_201 lower_13_4

theorem upper_15_201 : Upper (oddPrimorial 15) 201 81 :=
  upper_step 14 47 201 81 0
    (by decide) prime_14 upper_14_201 lower_14_4

theorem upper_16_201 : Upper (oddPrimorial 16) 201 81 :=
  upper_step 15 53 201 81 0
    (by decide) prime_15 upper_15_201 lower_15_3

theorem upper_17_201 : Upper (oddPrimorial 17) 201 81 :=
  upper_step 16 59 201 81 0
    (by decide) prime_16 upper_16_201 lower_16_3

theorem upper_18_201 : Upper (oddPrimorial 18) 201 81 :=
  upper_step 17 61 201 81 0
    (by decide) prime_17 upper_17_201 lower_17_3

theorem upper_19_201 : Upper (oddPrimorial 19) 201 81 :=
  upper_step 18 67 201 81 0
    (by decide) prime_18 upper_18_201 lower_18_3

theorem upper_20_201 : Upper (oddPrimorial 20) 201 81 :=
  upper_step 19 71 201 81 0
    (by decide) prime_19 upper_19_201 lower_19_2

theorem upper_21_201 : Upper (oddPrimorial 21) 201 81 :=
  upper_step 20 73 201 81 0
    (by decide) prime_20 upper_20_201 lower_20_2

theorem upper_22_201 : Upper (oddPrimorial 22) 201 81 :=
  upper_step 21 79 201 81 0
    (by decide) prime_21 upper_21_201 lower_21_2

theorem upper_23_201 : Upper (oddPrimorial 23) 201 81 :=
  upper_step 22 83 201 81 0
    (by decide) prime_22 upper_22_201 lower_22_2

theorem upper_24_201 : Upper (oddPrimorial 24) 201 81 :=
  upper_step 23 89 201 81 0
    (by decide) prime_23 upper_23_201 lower_23_2

theorem upper_25_201 : Upper (oddPrimorial 25) 201 81 :=
  upper_step 24 97 201 81 0
    (by decide) prime_24 upper_24_201 lower_24_2

theorem lower_25_1 : Lower (oddPrimorial 25) 1 0 :=
  lower_trivial _ _

theorem upper_26_201 : Upper (oddPrimorial 26) 201 81 :=
  upper_step 25 101 201 81 0
    (by decide) prime_25 upper_25_201 lower_25_1

theorem lower_26_1 : Lower (oddPrimorial 26) 1 0 :=
  lower_trivial _ _

theorem upper_27_201 : Upper (oddPrimorial 27) 201 81 :=
  upper_step 26 103 201 81 0
    (by decide) prime_26 upper_26_201 lower_26_1

theorem upper_28_201 : Upper (oddPrimorial 28) 201 81 :=
  upper_step 27 107 201 81 0
    (by decide) prime_27 upper_27_201 lower_27_1

theorem upper_29_201 : Upper (oddPrimorial 29) 201 81 :=
  upper_step 28 109 201 81 0
    (by decide) prime_28 upper_28_201 lower_28_1

theorem upper_30_201 : Upper (oddPrimorial 30) 201 81 :=
  upper_step 29 113 201 81 0
    (by decide) prime_29 upper_29_201 lower_29_1

theorem upper_31_201 : Upper (oddPrimorial 31) 201 81 :=
  upper_step 30 127 201 81 0
    (by decide) prime_30 upper_30_201 lower_30_1

theorem upper_32_201 : Upper (oddPrimorial 32) 201 81 :=
  upper_step 31 131 201 81 0
    (by decide) prime_31 upper_31_201 lower_31_1

theorem upper_33_201 : Upper (oddPrimorial 33) 201 81 :=
  upper_step 32 137 201 81 0
    (by decide) prime_32 upper_32_201 lower_32_1

theorem upper_34_201 : Upper (oddPrimorial 34) 201 81 :=
  upper_step 33 139 201 81 0
    (by decide) prime_33 upper_33_201 lower_33_1

theorem upper_35_201 : Upper (oddPrimorial 35) 201 81 :=
  upper_step 34 149 201 81 0
    (by decide) prime_34 upper_34_201 lower_34_1

theorem upper_36_201 : Upper (oddPrimorial 36) 201 81 :=
  upper_step 35 151 201 81 0
    (by decide) prime_35 upper_35_201 lower_35_1

theorem upper_37_201 : Upper (oddPrimorial 37) 201 81 :=
  upper_step 36 157 201 81 0
    (by decide) prime_36 upper_36_201 lower_36_1

theorem upper_38_201 : Upper (oddPrimorial 38) 201 81 :=
  upper_step 37 163 201 81 0
    (by decide) prime_37 upper_37_201 lower_37_1

theorem upper_39_201 : Upper (oddPrimorial 39) 201 81 :=
  upper_step 38 167 201 81 0
    (by decide) prime_38 upper_38_201 lower_38_1

theorem upper_40_201 : Upper (oddPrimorial 40) 201 81 :=
  upper_step 39 173 201 81 0
    (by decide) prime_39 upper_39_201 lower_39_1

theorem upper_41_201 : Upper (oddPrimorial 41) 201 81 :=
  upper_step 40 179 201 81 0
    (by decide) prime_40 upper_40_201 lower_40_1

theorem upper_42_201 : Upper (oddPrimorial 42) 201 81 :=
  upper_step 41 181 201 81 0
    (by decide) prime_41 upper_41_201 lower_41_1

theorem upper_43_201 : Upper (oddPrimorial 43) 201 81 :=
  upper_step 42 191 201 81 0
    (by decide) prime_42 upper_42_201 lower_42_1

theorem upper_44_201 : Upper (oddPrimorial 44) 201 81 :=
  upper_step 43 193 201 81 0
    (by decide) prime_43 upper_43_201 lower_43_1

theorem upper_45_201 : Upper (oddPrimorial 45) 201 81 :=
  upper_step 44 197 201 81 0
    (by decide) prime_44 upper_44_201 lower_44_1

theorem upper_46_201 : Upper (oddPrimorial 46) 201 81 :=
  upper_step 45 199 201 81 0
    (by decide) prime_45 upper_45_201 lower_45_1

theorem upper_82_201 : Upper (oddPrimorial 82) 201 81 :=
  upper_divisor_mono (oddPrimorial_dvd (show 46 ≤ 82 by decide)) upper_46_201

theorem lower_83_86553 : Lower (oddPrimorial 83) 86553 10759 :=
  lower_step 82 431 86553 10840 81
    (by decide) prime_82 lower_82_86553 upper_82_201

theorem upper_6_200 : Upper (oddPrimorial 6) 200 82 :=
  upper_base 200 82 wheel_upper_200

theorem upper_7_200 : Upper (oddPrimorial 7) 200 81 :=
  upper_step 6 17 200 82 1
    (by decide) prime_6 upper_6_200 lower_6_11

theorem upper_8_200 : Upper (oddPrimorial 8) 200 81 :=
  upper_step 7 19 200 81 0
    (by decide) prime_7 upper_7_200 lower_7_10

theorem upper_9_200 : Upper (oddPrimorial 9) 200 81 :=
  upper_step 8 23 200 81 0
    (by decide) prime_8 upper_8_200 lower_8_8

theorem upper_10_200 : Upper (oddPrimorial 10) 200 81 :=
  upper_step 9 29 200 81 0
    (by decide) prime_9 upper_9_200 lower_9_6

theorem upper_11_200 : Upper (oddPrimorial 11) 200 81 :=
  upper_step 10 31 200 81 0
    (by decide) prime_10 upper_10_200 lower_10_6

theorem upper_12_200 : Upper (oddPrimorial 12) 200 81 :=
  upper_step 11 37 200 81 0
    (by decide) prime_11 upper_11_200 lower_11_5

theorem upper_13_200 : Upper (oddPrimorial 13) 200 81 :=
  upper_step 12 41 200 81 0
    (by decide) prime_12 upper_12_200 lower_12_4

theorem upper_14_200 : Upper (oddPrimorial 14) 200 81 :=
  upper_step 13 43 200 81 0
    (by decide) prime_13 upper_13_200 lower_13_4

theorem upper_15_200 : Upper (oddPrimorial 15) 200 81 :=
  upper_step 14 47 200 81 0
    (by decide) prime_14 upper_14_200 lower_14_4

theorem upper_16_200 : Upper (oddPrimorial 16) 200 81 :=
  upper_step 15 53 200 81 0
    (by decide) prime_15 upper_15_200 lower_15_3

theorem upper_17_200 : Upper (oddPrimorial 17) 200 81 :=
  upper_step 16 59 200 81 0
    (by decide) prime_16 upper_16_200 lower_16_3

theorem upper_18_200 : Upper (oddPrimorial 18) 200 81 :=
  upper_step 17 61 200 81 0
    (by decide) prime_17 upper_17_200 lower_17_3

theorem lower_18_2 : Lower (oddPrimorial 18) 2 0 :=
  lower_trivial _ _

theorem upper_19_200 : Upper (oddPrimorial 19) 200 81 :=
  upper_step 18 67 200 81 0
    (by decide) prime_18 upper_18_200 lower_18_2

theorem upper_20_200 : Upper (oddPrimorial 20) 200 81 :=
  upper_step 19 71 200 81 0
    (by decide) prime_19 upper_19_200 lower_19_2

theorem upper_21_200 : Upper (oddPrimorial 21) 200 81 :=
  upper_step 20 73 200 81 0
    (by decide) prime_20 upper_20_200 lower_20_2

theorem upper_22_200 : Upper (oddPrimorial 22) 200 81 :=
  upper_step 21 79 200 81 0
    (by decide) prime_21 upper_21_200 lower_21_2

theorem upper_23_200 : Upper (oddPrimorial 23) 200 81 :=
  upper_step 22 83 200 81 0
    (by decide) prime_22 upper_22_200 lower_22_2

theorem upper_24_200 : Upper (oddPrimorial 24) 200 81 :=
  upper_step 23 89 200 81 0
    (by decide) prime_23 upper_23_200 lower_23_2

theorem upper_25_200 : Upper (oddPrimorial 25) 200 81 :=
  upper_step 24 97 200 81 0
    (by decide) prime_24 upper_24_200 lower_24_2

theorem upper_26_200 : Upper (oddPrimorial 26) 200 81 :=
  upper_step 25 101 200 81 0
    (by decide) prime_25 upper_25_200 lower_25_1

theorem upper_27_200 : Upper (oddPrimorial 27) 200 81 :=
  upper_step 26 103 200 81 0
    (by decide) prime_26 upper_26_200 lower_26_1

theorem upper_28_200 : Upper (oddPrimorial 28) 200 81 :=
  upper_step 27 107 200 81 0
    (by decide) prime_27 upper_27_200 lower_27_1

theorem upper_29_200 : Upper (oddPrimorial 29) 200 81 :=
  upper_step 28 109 200 81 0
    (by decide) prime_28 upper_28_200 lower_28_1

theorem upper_30_200 : Upper (oddPrimorial 30) 200 81 :=
  upper_step 29 113 200 81 0
    (by decide) prime_29 upper_29_200 lower_29_1

theorem upper_31_200 : Upper (oddPrimorial 31) 200 81 :=
  upper_step 30 127 200 81 0
    (by decide) prime_30 upper_30_200 lower_30_1

theorem upper_32_200 : Upper (oddPrimorial 32) 200 81 :=
  upper_step 31 131 200 81 0
    (by decide) prime_31 upper_31_200 lower_31_1

theorem upper_33_200 : Upper (oddPrimorial 33) 200 81 :=
  upper_step 32 137 200 81 0
    (by decide) prime_32 upper_32_200 lower_32_1

theorem upper_34_200 : Upper (oddPrimorial 34) 200 81 :=
  upper_step 33 139 200 81 0
    (by decide) prime_33 upper_33_200 lower_33_1

theorem upper_35_200 : Upper (oddPrimorial 35) 200 81 :=
  upper_step 34 149 200 81 0
    (by decide) prime_34 upper_34_200 lower_34_1

theorem upper_36_200 : Upper (oddPrimorial 36) 200 81 :=
  upper_step 35 151 200 81 0
    (by decide) prime_35 upper_35_200 lower_35_1

theorem upper_37_200 : Upper (oddPrimorial 37) 200 81 :=
  upper_step 36 157 200 81 0
    (by decide) prime_36 upper_36_200 lower_36_1

theorem upper_38_200 : Upper (oddPrimorial 38) 200 81 :=
  upper_step 37 163 200 81 0
    (by decide) prime_37 upper_37_200 lower_37_1

theorem upper_39_200 : Upper (oddPrimorial 39) 200 81 :=
  upper_step 38 167 200 81 0
    (by decide) prime_38 upper_38_200 lower_38_1

theorem upper_40_200 : Upper (oddPrimorial 40) 200 81 :=
  upper_step 39 173 200 81 0
    (by decide) prime_39 upper_39_200 lower_39_1

theorem upper_41_200 : Upper (oddPrimorial 41) 200 81 :=
  upper_step 40 179 200 81 0
    (by decide) prime_40 upper_40_200 lower_40_1

theorem upper_42_200 : Upper (oddPrimorial 42) 200 81 :=
  upper_step 41 181 200 81 0
    (by decide) prime_41 upper_41_200 lower_41_1

theorem upper_43_200 : Upper (oddPrimorial 43) 200 81 :=
  upper_step 42 191 200 81 0
    (by decide) prime_42 upper_42_200 lower_42_1

theorem upper_44_200 : Upper (oddPrimorial 44) 200 81 :=
  upper_step 43 193 200 81 0
    (by decide) prime_43 upper_43_200 lower_43_1

theorem upper_45_200 : Upper (oddPrimorial 45) 200 81 :=
  upper_step 44 197 200 81 0
    (by decide) prime_44 upper_44_200 lower_44_1

theorem upper_46_200 : Upper (oddPrimorial 46) 200 81 :=
  upper_step 45 199 200 81 0
    (by decide) prime_45 upper_45_200 lower_45_1

theorem upper_83_200 : Upper (oddPrimorial 83) 200 81 :=
  upper_divisor_mono (oddPrimorial_dvd (show 46 ≤ 83 by decide)) upper_46_200

theorem lower_84_86553 : Lower (oddPrimorial 84) 86553 10678 :=
  lower_step 83 433 86553 10759 81
    (by decide) prime_83 lower_83_86553 upper_83_200

theorem upper_6_198 : Upper (oddPrimorial 6) 198 81 :=
  upper_base 198 81 wheel_upper_198

theorem upper_7_198 : Upper (oddPrimorial 7) 198 80 :=
  upper_step 6 17 198 81 1
    (by decide) prime_6 upper_6_198 lower_6_11

theorem upper_8_198 : Upper (oddPrimorial 8) 198 80 :=
  upper_step 7 19 198 80 0
    (by decide) prime_7 upper_7_198 lower_7_10

theorem upper_9_198 : Upper (oddPrimorial 9) 198 80 :=
  upper_step 8 23 198 80 0
    (by decide) prime_8 upper_8_198 lower_8_8

theorem upper_10_198 : Upper (oddPrimorial 10) 198 80 :=
  upper_step 9 29 198 80 0
    (by decide) prime_9 upper_9_198 lower_9_6

theorem upper_11_198 : Upper (oddPrimorial 11) 198 80 :=
  upper_step 10 31 198 80 0
    (by decide) prime_10 upper_10_198 lower_10_6

theorem upper_12_198 : Upper (oddPrimorial 12) 198 80 :=
  upper_step 11 37 198 80 0
    (by decide) prime_11 upper_11_198 lower_11_5

theorem upper_13_198 : Upper (oddPrimorial 13) 198 80 :=
  upper_step 12 41 198 80 0
    (by decide) prime_12 upper_12_198 lower_12_4

theorem upper_14_198 : Upper (oddPrimorial 14) 198 80 :=
  upper_step 13 43 198 80 0
    (by decide) prime_13 upper_13_198 lower_13_4

theorem upper_15_198 : Upper (oddPrimorial 15) 198 80 :=
  upper_step 14 47 198 80 0
    (by decide) prime_14 upper_14_198 lower_14_4

theorem upper_16_198 : Upper (oddPrimorial 16) 198 80 :=
  upper_step 15 53 198 80 0
    (by decide) prime_15 upper_15_198 lower_15_3

theorem upper_17_198 : Upper (oddPrimorial 17) 198 80 :=
  upper_step 16 59 198 80 0
    (by decide) prime_16 upper_16_198 lower_16_3

theorem upper_18_198 : Upper (oddPrimorial 18) 198 80 :=
  upper_step 17 61 198 80 0
    (by decide) prime_17 upper_17_198 lower_17_3

theorem upper_19_198 : Upper (oddPrimorial 19) 198 80 :=
  upper_step 18 67 198 80 0
    (by decide) prime_18 upper_18_198 lower_18_2

theorem upper_20_198 : Upper (oddPrimorial 20) 198 80 :=
  upper_step 19 71 198 80 0
    (by decide) prime_19 upper_19_198 lower_19_2

theorem upper_21_198 : Upper (oddPrimorial 21) 198 80 :=
  upper_step 20 73 198 80 0
    (by decide) prime_20 upper_20_198 lower_20_2

theorem upper_22_198 : Upper (oddPrimorial 22) 198 80 :=
  upper_step 21 79 198 80 0
    (by decide) prime_21 upper_21_198 lower_21_2

theorem upper_23_198 : Upper (oddPrimorial 23) 198 80 :=
  upper_step 22 83 198 80 0
    (by decide) prime_22 upper_22_198 lower_22_2

theorem upper_24_198 : Upper (oddPrimorial 24) 198 80 :=
  upper_step 23 89 198 80 0
    (by decide) prime_23 upper_23_198 lower_23_2

theorem upper_25_198 : Upper (oddPrimorial 25) 198 80 :=
  upper_step 24 97 198 80 0
    (by decide) prime_24 upper_24_198 lower_24_2

theorem upper_26_198 : Upper (oddPrimorial 26) 198 80 :=
  upper_step 25 101 198 80 0
    (by decide) prime_25 upper_25_198 lower_25_1

theorem upper_27_198 : Upper (oddPrimorial 27) 198 80 :=
  upper_step 26 103 198 80 0
    (by decide) prime_26 upper_26_198 lower_26_1

theorem upper_28_198 : Upper (oddPrimorial 28) 198 80 :=
  upper_step 27 107 198 80 0
    (by decide) prime_27 upper_27_198 lower_27_1

theorem upper_29_198 : Upper (oddPrimorial 29) 198 80 :=
  upper_step 28 109 198 80 0
    (by decide) prime_28 upper_28_198 lower_28_1

theorem upper_30_198 : Upper (oddPrimorial 30) 198 80 :=
  upper_step 29 113 198 80 0
    (by decide) prime_29 upper_29_198 lower_29_1

theorem upper_31_198 : Upper (oddPrimorial 31) 198 80 :=
  upper_step 30 127 198 80 0
    (by decide) prime_30 upper_30_198 lower_30_1

theorem upper_32_198 : Upper (oddPrimorial 32) 198 80 :=
  upper_step 31 131 198 80 0
    (by decide) prime_31 upper_31_198 lower_31_1

theorem upper_33_198 : Upper (oddPrimorial 33) 198 80 :=
  upper_step 32 137 198 80 0
    (by decide) prime_32 upper_32_198 lower_32_1

theorem upper_34_198 : Upper (oddPrimorial 34) 198 80 :=
  upper_step 33 139 198 80 0
    (by decide) prime_33 upper_33_198 lower_33_1

theorem upper_35_198 : Upper (oddPrimorial 35) 198 80 :=
  upper_step 34 149 198 80 0
    (by decide) prime_34 upper_34_198 lower_34_1

theorem upper_36_198 : Upper (oddPrimorial 36) 198 80 :=
  upper_step 35 151 198 80 0
    (by decide) prime_35 upper_35_198 lower_35_1

theorem upper_37_198 : Upper (oddPrimorial 37) 198 80 :=
  upper_step 36 157 198 80 0
    (by decide) prime_36 upper_36_198 lower_36_1

theorem upper_38_198 : Upper (oddPrimorial 38) 198 80 :=
  upper_step 37 163 198 80 0
    (by decide) prime_37 upper_37_198 lower_37_1

theorem upper_39_198 : Upper (oddPrimorial 39) 198 80 :=
  upper_step 38 167 198 80 0
    (by decide) prime_38 upper_38_198 lower_38_1

theorem upper_40_198 : Upper (oddPrimorial 40) 198 80 :=
  upper_step 39 173 198 80 0
    (by decide) prime_39 upper_39_198 lower_39_1

theorem upper_41_198 : Upper (oddPrimorial 41) 198 80 :=
  upper_step 40 179 198 80 0
    (by decide) prime_40 upper_40_198 lower_40_1

theorem upper_42_198 : Upper (oddPrimorial 42) 198 80 :=
  upper_step 41 181 198 80 0
    (by decide) prime_41 upper_41_198 lower_41_1

theorem upper_43_198 : Upper (oddPrimorial 43) 198 80 :=
  upper_step 42 191 198 80 0
    (by decide) prime_42 upper_42_198 lower_42_1

theorem upper_44_198 : Upper (oddPrimorial 44) 198 80 :=
  upper_step 43 193 198 80 0
    (by decide) prime_43 upper_43_198 lower_43_1

theorem upper_45_198 : Upper (oddPrimorial 45) 198 80 :=
  upper_step 44 197 198 80 0
    (by decide) prime_44 upper_44_198 lower_44_1

theorem upper_84_198 : Upper (oddPrimorial 84) 198 80 :=
  upper_divisor_mono (oddPrimorial_dvd (show 45 ≤ 84 by decide)) upper_45_198

theorem lower_85_86553 : Lower (oddPrimorial 85) 86553 10598 :=
  lower_step 84 439 86553 10678 80
    (by decide) prime_84 lower_84_86553 upper_84_198

theorem upper_6_196 : Upper (oddPrimorial 6) 196 80 :=
  upper_base 196 80 wheel_upper_196

theorem upper_7_196 : Upper (oddPrimorial 7) 196 79 :=
  upper_step 6 17 196 80 1
    (by decide) prime_6 upper_6_196 lower_6_11

theorem upper_8_196 : Upper (oddPrimorial 8) 196 79 :=
  upper_step 7 19 196 79 0
    (by decide) prime_7 upper_7_196 lower_7_10

theorem upper_9_196 : Upper (oddPrimorial 9) 196 79 :=
  upper_step 8 23 196 79 0
    (by decide) prime_8 upper_8_196 lower_8_8

theorem upper_10_196 : Upper (oddPrimorial 10) 196 79 :=
  upper_step 9 29 196 79 0
    (by decide) prime_9 upper_9_196 lower_9_6

theorem upper_11_196 : Upper (oddPrimorial 11) 196 79 :=
  upper_step 10 31 196 79 0
    (by decide) prime_10 upper_10_196 lower_10_6

theorem upper_12_196 : Upper (oddPrimorial 12) 196 79 :=
  upper_step 11 37 196 79 0
    (by decide) prime_11 upper_11_196 lower_11_5

theorem upper_13_196 : Upper (oddPrimorial 13) 196 79 :=
  upper_step 12 41 196 79 0
    (by decide) prime_12 upper_12_196 lower_12_4

theorem upper_14_196 : Upper (oddPrimorial 14) 196 79 :=
  upper_step 13 43 196 79 0
    (by decide) prime_13 upper_13_196 lower_13_4

theorem upper_15_196 : Upper (oddPrimorial 15) 196 79 :=
  upper_step 14 47 196 79 0
    (by decide) prime_14 upper_14_196 lower_14_4

theorem upper_16_196 : Upper (oddPrimorial 16) 196 79 :=
  upper_step 15 53 196 79 0
    (by decide) prime_15 upper_15_196 lower_15_3

theorem upper_17_196 : Upper (oddPrimorial 17) 196 79 :=
  upper_step 16 59 196 79 0
    (by decide) prime_16 upper_16_196 lower_16_3

theorem upper_18_196 : Upper (oddPrimorial 18) 196 79 :=
  upper_step 17 61 196 79 0
    (by decide) prime_17 upper_17_196 lower_17_3

theorem upper_19_196 : Upper (oddPrimorial 19) 196 79 :=
  upper_step 18 67 196 79 0
    (by decide) prime_18 upper_18_196 lower_18_2

theorem upper_20_196 : Upper (oddPrimorial 20) 196 79 :=
  upper_step 19 71 196 79 0
    (by decide) prime_19 upper_19_196 lower_19_2

theorem upper_21_196 : Upper (oddPrimorial 21) 196 79 :=
  upper_step 20 73 196 79 0
    (by decide) prime_20 upper_20_196 lower_20_2

theorem upper_22_196 : Upper (oddPrimorial 22) 196 79 :=
  upper_step 21 79 196 79 0
    (by decide) prime_21 upper_21_196 lower_21_2

theorem upper_23_196 : Upper (oddPrimorial 23) 196 79 :=
  upper_step 22 83 196 79 0
    (by decide) prime_22 upper_22_196 lower_22_2

theorem upper_24_196 : Upper (oddPrimorial 24) 196 79 :=
  upper_step 23 89 196 79 0
    (by decide) prime_23 upper_23_196 lower_23_2

theorem upper_25_196 : Upper (oddPrimorial 25) 196 79 :=
  upper_step 24 97 196 79 0
    (by decide) prime_24 upper_24_196 lower_24_2

theorem upper_26_196 : Upper (oddPrimorial 26) 196 79 :=
  upper_step 25 101 196 79 0
    (by decide) prime_25 upper_25_196 lower_25_1

theorem upper_27_196 : Upper (oddPrimorial 27) 196 79 :=
  upper_step 26 103 196 79 0
    (by decide) prime_26 upper_26_196 lower_26_1

theorem upper_28_196 : Upper (oddPrimorial 28) 196 79 :=
  upper_step 27 107 196 79 0
    (by decide) prime_27 upper_27_196 lower_27_1

theorem upper_29_196 : Upper (oddPrimorial 29) 196 79 :=
  upper_step 28 109 196 79 0
    (by decide) prime_28 upper_28_196 lower_28_1

theorem upper_30_196 : Upper (oddPrimorial 30) 196 79 :=
  upper_step 29 113 196 79 0
    (by decide) prime_29 upper_29_196 lower_29_1

theorem upper_31_196 : Upper (oddPrimorial 31) 196 79 :=
  upper_step 30 127 196 79 0
    (by decide) prime_30 upper_30_196 lower_30_1

theorem upper_32_196 : Upper (oddPrimorial 32) 196 79 :=
  upper_step 31 131 196 79 0
    (by decide) prime_31 upper_31_196 lower_31_1

theorem upper_33_196 : Upper (oddPrimorial 33) 196 79 :=
  upper_step 32 137 196 79 0
    (by decide) prime_32 upper_32_196 lower_32_1

theorem upper_34_196 : Upper (oddPrimorial 34) 196 79 :=
  upper_step 33 139 196 79 0
    (by decide) prime_33 upper_33_196 lower_33_1

theorem upper_35_196 : Upper (oddPrimorial 35) 196 79 :=
  upper_step 34 149 196 79 0
    (by decide) prime_34 upper_34_196 lower_34_1

theorem upper_36_196 : Upper (oddPrimorial 36) 196 79 :=
  upper_step 35 151 196 79 0
    (by decide) prime_35 upper_35_196 lower_35_1

theorem upper_37_196 : Upper (oddPrimorial 37) 196 79 :=
  upper_step 36 157 196 79 0
    (by decide) prime_36 upper_36_196 lower_36_1

theorem upper_38_196 : Upper (oddPrimorial 38) 196 79 :=
  upper_step 37 163 196 79 0
    (by decide) prime_37 upper_37_196 lower_37_1

theorem upper_39_196 : Upper (oddPrimorial 39) 196 79 :=
  upper_step 38 167 196 79 0
    (by decide) prime_38 upper_38_196 lower_38_1

theorem upper_40_196 : Upper (oddPrimorial 40) 196 79 :=
  upper_step 39 173 196 79 0
    (by decide) prime_39 upper_39_196 lower_39_1

theorem upper_41_196 : Upper (oddPrimorial 41) 196 79 :=
  upper_step 40 179 196 79 0
    (by decide) prime_40 upper_40_196 lower_40_1

theorem upper_42_196 : Upper (oddPrimorial 42) 196 79 :=
  upper_step 41 181 196 79 0
    (by decide) prime_41 upper_41_196 lower_41_1

theorem upper_43_196 : Upper (oddPrimorial 43) 196 79 :=
  upper_step 42 191 196 79 0
    (by decide) prime_42 upper_42_196 lower_42_1

theorem upper_44_196 : Upper (oddPrimorial 44) 196 79 :=
  upper_step 43 193 196 79 0
    (by decide) prime_43 upper_43_196 lower_43_1

theorem upper_85_196 : Upper (oddPrimorial 85) 196 79 :=
  upper_divisor_mono (oddPrimorial_dvd (show 44 ≤ 85 by decide)) upper_44_196

theorem lower_86_86553 : Lower (oddPrimorial 86) 86553 10519 :=
  lower_step 85 443 86553 10598 79
    (by decide) prime_85 lower_85_86553 upper_85_196

theorem upper_6_193 : Upper (oddPrimorial 6) 193 78 :=
  upper_base 193 78 wheel_upper_193

theorem upper_7_193 : Upper (oddPrimorial 7) 193 77 :=
  upper_step 6 17 193 78 1
    (by decide) prime_6 upper_6_193 lower_6_11

theorem upper_8_193 : Upper (oddPrimorial 8) 193 77 :=
  upper_step 7 19 193 77 0
    (by decide) prime_7 upper_7_193 lower_7_10

theorem upper_9_193 : Upper (oddPrimorial 9) 193 77 :=
  upper_step 8 23 193 77 0
    (by decide) prime_8 upper_8_193 lower_8_8

theorem upper_10_193 : Upper (oddPrimorial 10) 193 77 :=
  upper_step 9 29 193 77 0
    (by decide) prime_9 upper_9_193 lower_9_6

theorem upper_11_193 : Upper (oddPrimorial 11) 193 77 :=
  upper_step 10 31 193 77 0
    (by decide) prime_10 upper_10_193 lower_10_6

theorem upper_12_193 : Upper (oddPrimorial 12) 193 77 :=
  upper_step 11 37 193 77 0
    (by decide) prime_11 upper_11_193 lower_11_5

theorem upper_13_193 : Upper (oddPrimorial 13) 193 77 :=
  upper_step 12 41 193 77 0
    (by decide) prime_12 upper_12_193 lower_12_4

theorem upper_14_193 : Upper (oddPrimorial 14) 193 77 :=
  upper_step 13 43 193 77 0
    (by decide) prime_13 upper_13_193 lower_13_4

theorem upper_15_193 : Upper (oddPrimorial 15) 193 77 :=
  upper_step 14 47 193 77 0
    (by decide) prime_14 upper_14_193 lower_14_4

theorem upper_16_193 : Upper (oddPrimorial 16) 193 77 :=
  upper_step 15 53 193 77 0
    (by decide) prime_15 upper_15_193 lower_15_3

theorem upper_17_193 : Upper (oddPrimorial 17) 193 77 :=
  upper_step 16 59 193 77 0
    (by decide) prime_16 upper_16_193 lower_16_3

theorem upper_18_193 : Upper (oddPrimorial 18) 193 77 :=
  upper_step 17 61 193 77 0
    (by decide) prime_17 upper_17_193 lower_17_3

theorem upper_19_193 : Upper (oddPrimorial 19) 193 77 :=
  upper_step 18 67 193 77 0
    (by decide) prime_18 upper_18_193 lower_18_2

theorem upper_20_193 : Upper (oddPrimorial 20) 193 77 :=
  upper_step 19 71 193 77 0
    (by decide) prime_19 upper_19_193 lower_19_2

theorem upper_21_193 : Upper (oddPrimorial 21) 193 77 :=
  upper_step 20 73 193 77 0
    (by decide) prime_20 upper_20_193 lower_20_2

theorem upper_22_193 : Upper (oddPrimorial 22) 193 77 :=
  upper_step 21 79 193 77 0
    (by decide) prime_21 upper_21_193 lower_21_2

theorem upper_23_193 : Upper (oddPrimorial 23) 193 77 :=
  upper_step 22 83 193 77 0
    (by decide) prime_22 upper_22_193 lower_22_2

theorem upper_24_193 : Upper (oddPrimorial 24) 193 77 :=
  upper_step 23 89 193 77 0
    (by decide) prime_23 upper_23_193 lower_23_2

theorem lower_24_1 : Lower (oddPrimorial 24) 1 0 :=
  lower_trivial _ _

theorem upper_25_193 : Upper (oddPrimorial 25) 193 77 :=
  upper_step 24 97 193 77 0
    (by decide) prime_24 upper_24_193 lower_24_1

theorem upper_26_193 : Upper (oddPrimorial 26) 193 77 :=
  upper_step 25 101 193 77 0
    (by decide) prime_25 upper_25_193 lower_25_1

theorem upper_27_193 : Upper (oddPrimorial 27) 193 77 :=
  upper_step 26 103 193 77 0
    (by decide) prime_26 upper_26_193 lower_26_1

theorem upper_28_193 : Upper (oddPrimorial 28) 193 77 :=
  upper_step 27 107 193 77 0
    (by decide) prime_27 upper_27_193 lower_27_1

theorem upper_29_193 : Upper (oddPrimorial 29) 193 77 :=
  upper_step 28 109 193 77 0
    (by decide) prime_28 upper_28_193 lower_28_1

theorem upper_30_193 : Upper (oddPrimorial 30) 193 77 :=
  upper_step 29 113 193 77 0
    (by decide) prime_29 upper_29_193 lower_29_1

theorem upper_31_193 : Upper (oddPrimorial 31) 193 77 :=
  upper_step 30 127 193 77 0
    (by decide) prime_30 upper_30_193 lower_30_1

theorem upper_32_193 : Upper (oddPrimorial 32) 193 77 :=
  upper_step 31 131 193 77 0
    (by decide) prime_31 upper_31_193 lower_31_1

theorem upper_33_193 : Upper (oddPrimorial 33) 193 77 :=
  upper_step 32 137 193 77 0
    (by decide) prime_32 upper_32_193 lower_32_1

theorem upper_34_193 : Upper (oddPrimorial 34) 193 77 :=
  upper_step 33 139 193 77 0
    (by decide) prime_33 upper_33_193 lower_33_1

theorem upper_35_193 : Upper (oddPrimorial 35) 193 77 :=
  upper_step 34 149 193 77 0
    (by decide) prime_34 upper_34_193 lower_34_1

theorem upper_36_193 : Upper (oddPrimorial 36) 193 77 :=
  upper_step 35 151 193 77 0
    (by decide) prime_35 upper_35_193 lower_35_1

end JacobsthalH434
