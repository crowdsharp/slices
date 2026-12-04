import H335.Sieve04


namespace JacobsthalH335
open JacobsthalFormal

theorem lower_8_8 : Lower (oddPrimorial 8) 8 0 :=
  lower_trivial _ _

theorem upper_9_206 : Upper (oddPrimorial 9) 206 82 :=
  upper_step 8 23 206 82 0
    (by decide) prime_8 upper_8_206 lower_8_8

theorem upper_10_206 : Upper (oddPrimorial 10) 206 82 :=
  upper_step 9 29 206 82 0
    (by decide) prime_9 upper_9_206 lower_9_7

theorem lower_10_6 : Lower (oddPrimorial 10) 6 0 :=
  lower_trivial _ _

theorem upper_11_206 : Upper (oddPrimorial 11) 206 82 :=
  upper_step 10 31 206 82 0
    (by decide) prime_10 upper_10_206 lower_10_6

theorem upper_12_206 : Upper (oddPrimorial 12) 206 82 :=
  upper_step 11 37 206 82 0
    (by decide) prime_11 upper_11_206 lower_11_5

theorem upper_13_206 : Upper (oddPrimorial 13) 206 82 :=
  upper_step 12 41 206 82 0
    (by decide) prime_12 upper_12_206 lower_12_5

theorem lower_13_4 : Lower (oddPrimorial 13) 4 0 :=
  lower_trivial _ _

theorem upper_14_206 : Upper (oddPrimorial 14) 206 82 :=
  upper_step 13 43 206 82 0
    (by decide) prime_13 upper_13_206 lower_13_4

theorem upper_15_206 : Upper (oddPrimorial 15) 206 82 :=
  upper_step 14 47 206 82 0
    (by decide) prime_14 upper_14_206 lower_14_4

theorem lower_15_3 : Lower (oddPrimorial 15) 3 0 :=
  lower_trivial _ _

theorem upper_16_206 : Upper (oddPrimorial 16) 206 82 :=
  upper_step 15 53 206 82 0
    (by decide) prime_15 upper_15_206 lower_15_3

theorem upper_17_206 : Upper (oddPrimorial 17) 206 82 :=
  upper_step 16 59 206 82 0
    (by decide) prime_16 upper_16_206 lower_16_3

theorem upper_18_206 : Upper (oddPrimorial 18) 206 82 :=
  upper_step 17 61 206 82 0
    (by decide) prime_17 upper_17_206 lower_17_3

theorem upper_19_206 : Upper (oddPrimorial 19) 206 82 :=
  upper_step 18 67 206 82 0
    (by decide) prime_18 upper_18_206 lower_18_3

theorem lower_19_2 : Lower (oddPrimorial 19) 2 0 :=
  lower_trivial _ _

theorem upper_20_206 : Upper (oddPrimorial 20) 206 82 :=
  upper_step 19 71 206 82 0
    (by decide) prime_19 upper_19_206 lower_19_2

theorem upper_21_206 : Upper (oddPrimorial 21) 206 82 :=
  upper_step 20 73 206 82 0
    (by decide) prime_20 upper_20_206 lower_20_2

theorem upper_22_206 : Upper (oddPrimorial 22) 206 82 :=
  upper_step 21 79 206 82 0
    (by decide) prime_21 upper_21_206 lower_21_2

theorem upper_23_206 : Upper (oddPrimorial 23) 206 82 :=
  upper_step 22 83 206 82 0
    (by decide) prime_22 upper_22_206 lower_22_2

theorem upper_24_206 : Upper (oddPrimorial 24) 206 82 :=
  upper_step 23 89 206 82 0
    (by decide) prime_23 upper_23_206 lower_23_2

theorem upper_25_206 : Upper (oddPrimorial 25) 206 82 :=
  upper_step 24 97 206 82 0
    (by decide) prime_24 upper_24_206 lower_24_2

theorem upper_26_206 : Upper (oddPrimorial 26) 206 82 :=
  upper_step 25 101 206 82 0
    (by decide) prime_25 upper_25_206 lower_25_2

theorem upper_27_206 : Upper (oddPrimorial 27) 206 82 :=
  upper_step 26 103 206 82 0
    (by decide) prime_26 upper_26_206 lower_26_2

theorem lower_27_1 : Lower (oddPrimorial 27) 1 0 :=
  lower_trivial _ _

theorem upper_28_206 : Upper (oddPrimorial 28) 206 82 :=
  upper_step 27 107 206 82 0
    (by decide) prime_27 upper_27_206 lower_27_1

theorem lower_28_1 : Lower (oddPrimorial 28) 1 0 :=
  lower_trivial _ _

theorem upper_29_206 : Upper (oddPrimorial 29) 206 82 :=
  upper_step 28 109 206 82 0
    (by decide) prime_28 upper_28_206 lower_28_1

theorem upper_30_206 : Upper (oddPrimorial 30) 206 82 :=
  upper_step 29 113 206 82 0
    (by decide) prime_29 upper_29_206 lower_29_1

theorem upper_31_206 : Upper (oddPrimorial 31) 206 82 :=
  upper_step 30 127 206 82 0
    (by decide) prime_30 upper_30_206 lower_30_1

theorem upper_32_206 : Upper (oddPrimorial 32) 206 82 :=
  upper_step 31 131 206 82 0
    (by decide) prime_31 upper_31_206 lower_31_1

theorem upper_33_206 : Upper (oddPrimorial 33) 206 82 :=
  upper_step 32 137 206 82 0
    (by decide) prime_32 upper_32_206 lower_32_1

theorem upper_34_206 : Upper (oddPrimorial 34) 206 82 :=
  upper_step 33 139 206 82 0
    (by decide) prime_33 upper_33_206 lower_33_1

theorem upper_35_206 : Upper (oddPrimorial 35) 206 82 :=
  upper_step 34 149 206 82 0
    (by decide) prime_34 upper_34_206 lower_34_1

theorem upper_36_206 : Upper (oddPrimorial 36) 206 82 :=
  upper_step 35 151 206 82 0
    (by decide) prime_35 upper_35_206 lower_35_1

theorem upper_37_206 : Upper (oddPrimorial 37) 206 82 :=
  upper_step 36 157 206 82 0
    (by decide) prime_36 upper_36_206 lower_36_1

theorem upper_38_206 : Upper (oddPrimorial 38) 206 82 :=
  upper_step 37 163 206 82 0
    (by decide) prime_37 upper_37_206 lower_37_1

theorem upper_39_206 : Upper (oddPrimorial 39) 206 82 :=
  upper_step 38 167 206 82 0
    (by decide) prime_38 upper_38_206 lower_38_1

theorem upper_40_206 : Upper (oddPrimorial 40) 206 82 :=
  upper_step 39 173 206 82 0
    (by decide) prime_39 upper_39_206 lower_39_1

theorem upper_41_206 : Upper (oddPrimorial 41) 206 82 :=
  upper_step 40 179 206 82 0
    (by decide) prime_40 upper_40_206 lower_40_1

theorem upper_42_206 : Upper (oddPrimorial 42) 206 82 :=
  upper_step 41 181 206 82 0
    (by decide) prime_41 upper_41_206 lower_41_1

theorem upper_43_206 : Upper (oddPrimorial 43) 206 82 :=
  upper_step 42 191 206 82 0
    (by decide) prime_42 upper_42_206 lower_42_1

theorem upper_44_206 : Upper (oddPrimorial 44) 206 82 :=
  upper_step 43 193 206 82 0
    (by decide) prime_43 upper_43_206 lower_43_1

theorem upper_45_206 : Upper (oddPrimorial 45) 206 82 :=
  upper_step 44 197 206 82 0
    (by decide) prime_44 upper_44_206 lower_44_1

theorem upper_46_206 : Upper (oddPrimorial 46) 206 82 :=
  upper_step 45 199 206 82 0
    (by decide) prime_45 upper_45_206 lower_45_1

theorem upper_47_206 : Upper (oddPrimorial 47) 206 82 :=
  upper_divisor_mono (oddPrimorial_dvd (show 46 ≤ 47 by decide)) upper_46_206

theorem lower_48_45831 : Lower (oddPrimorial 48) 45831 7356 :=
  lower_step 47 223 45831 7438 82
    (by decide) prime_47 lower_47_45831 upper_47_206

theorem upper_6_202 : Upper (oddPrimorial 6) 202 82 :=
  upper_base 202 82 wheel_upper_202

theorem lower_6_11 : Lower (oddPrimorial 6) 11 1 :=
  lower_base 11 1 wheel_lower_11

theorem upper_7_202 : Upper (oddPrimorial 7) 202 81 :=
  upper_step 6 17 202 82 1
    (by decide) prime_6 upper_6_202 lower_6_11

theorem upper_8_202 : Upper (oddPrimorial 8) 202 81 :=
  upper_step 7 19 202 81 0
    (by decide) prime_7 upper_7_202 lower_7_10

theorem upper_9_202 : Upper (oddPrimorial 9) 202 81 :=
  upper_step 8 23 202 81 0
    (by decide) prime_8 upper_8_202 lower_8_8

theorem lower_9_6 : Lower (oddPrimorial 9) 6 0 :=
  lower_trivial _ _

theorem upper_10_202 : Upper (oddPrimorial 10) 202 81 :=
  upper_step 9 29 202 81 0
    (by decide) prime_9 upper_9_202 lower_9_6

theorem upper_11_202 : Upper (oddPrimorial 11) 202 81 :=
  upper_step 10 31 202 81 0
    (by decide) prime_10 upper_10_202 lower_10_6

theorem upper_12_202 : Upper (oddPrimorial 12) 202 81 :=
  upper_step 11 37 202 81 0
    (by decide) prime_11 upper_11_202 lower_11_5

theorem lower_12_4 : Lower (oddPrimorial 12) 4 0 :=
  lower_trivial _ _

theorem upper_13_202 : Upper (oddPrimorial 13) 202 81 :=
  upper_step 12 41 202 81 0
    (by decide) prime_12 upper_12_202 lower_12_4

theorem upper_14_202 : Upper (oddPrimorial 14) 202 81 :=
  upper_step 13 43 202 81 0
    (by decide) prime_13 upper_13_202 lower_13_4

theorem upper_15_202 : Upper (oddPrimorial 15) 202 81 :=
  upper_step 14 47 202 81 0
    (by decide) prime_14 upper_14_202 lower_14_4

theorem upper_16_202 : Upper (oddPrimorial 16) 202 81 :=
  upper_step 15 53 202 81 0
    (by decide) prime_15 upper_15_202 lower_15_3

theorem upper_17_202 : Upper (oddPrimorial 17) 202 81 :=
  upper_step 16 59 202 81 0
    (by decide) prime_16 upper_16_202 lower_16_3

theorem upper_18_202 : Upper (oddPrimorial 18) 202 81 :=
  upper_step 17 61 202 81 0
    (by decide) prime_17 upper_17_202 lower_17_3

theorem upper_19_202 : Upper (oddPrimorial 19) 202 81 :=
  upper_step 18 67 202 81 0
    (by decide) prime_18 upper_18_202 lower_18_3

theorem upper_20_202 : Upper (oddPrimorial 20) 202 81 :=
  upper_step 19 71 202 81 0
    (by decide) prime_19 upper_19_202 lower_19_2

theorem upper_21_202 : Upper (oddPrimorial 21) 202 81 :=
  upper_step 20 73 202 81 0
    (by decide) prime_20 upper_20_202 lower_20_2

theorem upper_22_202 : Upper (oddPrimorial 22) 202 81 :=
  upper_step 21 79 202 81 0
    (by decide) prime_21 upper_21_202 lower_21_2

theorem upper_23_202 : Upper (oddPrimorial 23) 202 81 :=
  upper_step 22 83 202 81 0
    (by decide) prime_22 upper_22_202 lower_22_2

theorem upper_24_202 : Upper (oddPrimorial 24) 202 81 :=
  upper_step 23 89 202 81 0
    (by decide) prime_23 upper_23_202 lower_23_2

theorem upper_25_202 : Upper (oddPrimorial 25) 202 81 :=
  upper_step 24 97 202 81 0
    (by decide) prime_24 upper_24_202 lower_24_2

theorem upper_26_202 : Upper (oddPrimorial 26) 202 81 :=
  upper_step 25 101 202 81 0
    (by decide) prime_25 upper_25_202 lower_25_2

theorem lower_26_1 : Lower (oddPrimorial 26) 1 0 :=
  lower_trivial _ _

theorem upper_27_202 : Upper (oddPrimorial 27) 202 81 :=
  upper_step 26 103 202 81 0
    (by decide) prime_26 upper_26_202 lower_26_1

theorem upper_28_202 : Upper (oddPrimorial 28) 202 81 :=
  upper_step 27 107 202 81 0
    (by decide) prime_27 upper_27_202 lower_27_1

theorem upper_29_202 : Upper (oddPrimorial 29) 202 81 :=
  upper_step 28 109 202 81 0
    (by decide) prime_28 upper_28_202 lower_28_1

theorem upper_30_202 : Upper (oddPrimorial 30) 202 81 :=
  upper_step 29 113 202 81 0
    (by decide) prime_29 upper_29_202 lower_29_1

theorem upper_31_202 : Upper (oddPrimorial 31) 202 81 :=
  upper_step 30 127 202 81 0
    (by decide) prime_30 upper_30_202 lower_30_1

theorem upper_32_202 : Upper (oddPrimorial 32) 202 81 :=
  upper_step 31 131 202 81 0
    (by decide) prime_31 upper_31_202 lower_31_1

theorem upper_33_202 : Upper (oddPrimorial 33) 202 81 :=
  upper_step 32 137 202 81 0
    (by decide) prime_32 upper_32_202 lower_32_1

theorem upper_34_202 : Upper (oddPrimorial 34) 202 81 :=
  upper_step 33 139 202 81 0
    (by decide) prime_33 upper_33_202 lower_33_1

theorem upper_35_202 : Upper (oddPrimorial 35) 202 81 :=
  upper_step 34 149 202 81 0
    (by decide) prime_34 upper_34_202 lower_34_1

theorem upper_36_202 : Upper (oddPrimorial 36) 202 81 :=
  upper_step 35 151 202 81 0
    (by decide) prime_35 upper_35_202 lower_35_1

theorem upper_37_202 : Upper (oddPrimorial 37) 202 81 :=
  upper_step 36 157 202 81 0
    (by decide) prime_36 upper_36_202 lower_36_1

theorem upper_38_202 : Upper (oddPrimorial 38) 202 81 :=
  upper_step 37 163 202 81 0
    (by decide) prime_37 upper_37_202 lower_37_1

theorem upper_39_202 : Upper (oddPrimorial 39) 202 81 :=
  upper_step 38 167 202 81 0
    (by decide) prime_38 upper_38_202 lower_38_1

theorem upper_40_202 : Upper (oddPrimorial 40) 202 81 :=
  upper_step 39 173 202 81 0
    (by decide) prime_39 upper_39_202 lower_39_1

theorem upper_41_202 : Upper (oddPrimorial 41) 202 81 :=
  upper_step 40 179 202 81 0
    (by decide) prime_40 upper_40_202 lower_40_1

theorem upper_42_202 : Upper (oddPrimorial 42) 202 81 :=
  upper_step 41 181 202 81 0
    (by decide) prime_41 upper_41_202 lower_41_1

theorem upper_43_202 : Upper (oddPrimorial 43) 202 81 :=
  upper_step 42 191 202 81 0
    (by decide) prime_42 upper_42_202 lower_42_1

theorem upper_44_202 : Upper (oddPrimorial 44) 202 81 :=
  upper_step 43 193 202 81 0
    (by decide) prime_43 upper_43_202 lower_43_1

theorem upper_45_202 : Upper (oddPrimorial 45) 202 81 :=
  upper_step 44 197 202 81 0
    (by decide) prime_44 upper_44_202 lower_44_1

theorem upper_46_202 : Upper (oddPrimorial 46) 202 81 :=
  upper_step 45 199 202 81 0
    (by decide) prime_45 upper_45_202 lower_45_1

theorem upper_48_202 : Upper (oddPrimorial 48) 202 81 :=
  upper_divisor_mono (oddPrimorial_dvd (show 46 ≤ 48 by decide)) upper_46_202

theorem lower_49_45831 : Lower (oddPrimorial 49) 45831 7275 :=
  lower_step 48 227 45831 7356 81
    (by decide) prime_48 lower_48_45831 upper_48_202

theorem upper_6_201 : Upper (oddPrimorial 6) 201 82 :=
  upper_base 201 82 wheel_upper_201

theorem upper_7_201 : Upper (oddPrimorial 7) 201 81 :=
  upper_step 6 17 201 82 1
    (by decide) prime_6 upper_6_201 lower_6_11

theorem upper_8_201 : Upper (oddPrimorial 8) 201 81 :=
  upper_step 7 19 201 81 0
    (by decide) prime_7 upper_7_201 lower_7_10

theorem upper_9_201 : Upper (oddPrimorial 9) 201 81 :=
  upper_step 8 23 201 81 0
    (by decide) prime_8 upper_8_201 lower_8_8

theorem upper_10_201 : Upper (oddPrimorial 10) 201 81 :=
  upper_step 9 29 201 81 0
    (by decide) prime_9 upper_9_201 lower_9_6

theorem upper_11_201 : Upper (oddPrimorial 11) 201 81 :=
  upper_step 10 31 201 81 0
    (by decide) prime_10 upper_10_201 lower_10_6

theorem upper_12_201 : Upper (oddPrimorial 12) 201 81 :=
  upper_step 11 37 201 81 0
    (by decide) prime_11 upper_11_201 lower_11_5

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

theorem upper_49_201 : Upper (oddPrimorial 49) 201 81 :=
  upper_divisor_mono (oddPrimorial_dvd (show 46 ≤ 49 by decide)) upper_46_201

theorem lower_50_45831 : Lower (oddPrimorial 50) 45831 7194 :=
  lower_step 49 229 45831 7275 81
    (by decide) prime_49 lower_49_45831 upper_49_201

theorem upper_6_197 : Upper (oddPrimorial 6) 197 80 :=
  upper_base 197 80 wheel_upper_197

theorem upper_7_197 : Upper (oddPrimorial 7) 197 79 :=
  upper_step 6 17 197 80 1
    (by decide) prime_6 upper_6_197 lower_6_11

theorem upper_8_197 : Upper (oddPrimorial 8) 197 79 :=
  upper_step 7 19 197 79 0
    (by decide) prime_7 upper_7_197 lower_7_10

theorem upper_9_197 : Upper (oddPrimorial 9) 197 79 :=
  upper_step 8 23 197 79 0
    (by decide) prime_8 upper_8_197 lower_8_8

theorem upper_10_197 : Upper (oddPrimorial 10) 197 79 :=
  upper_step 9 29 197 79 0
    (by decide) prime_9 upper_9_197 lower_9_6

theorem upper_11_197 : Upper (oddPrimorial 11) 197 79 :=
  upper_step 10 31 197 79 0
    (by decide) prime_10 upper_10_197 lower_10_6

theorem upper_12_197 : Upper (oddPrimorial 12) 197 79 :=
  upper_step 11 37 197 79 0
    (by decide) prime_11 upper_11_197 lower_11_5

theorem upper_13_197 : Upper (oddPrimorial 13) 197 79 :=
  upper_step 12 41 197 79 0
    (by decide) prime_12 upper_12_197 lower_12_4

theorem upper_14_197 : Upper (oddPrimorial 14) 197 79 :=
  upper_step 13 43 197 79 0
    (by decide) prime_13 upper_13_197 lower_13_4

theorem upper_15_197 : Upper (oddPrimorial 15) 197 79 :=
  upper_step 14 47 197 79 0
    (by decide) prime_14 upper_14_197 lower_14_4

theorem upper_16_197 : Upper (oddPrimorial 16) 197 79 :=
  upper_step 15 53 197 79 0
    (by decide) prime_15 upper_15_197 lower_15_3

theorem upper_17_197 : Upper (oddPrimorial 17) 197 79 :=
  upper_step 16 59 197 79 0
    (by decide) prime_16 upper_16_197 lower_16_3

theorem upper_18_197 : Upper (oddPrimorial 18) 197 79 :=
  upper_step 17 61 197 79 0
    (by decide) prime_17 upper_17_197 lower_17_3

theorem lower_18_2 : Lower (oddPrimorial 18) 2 0 :=
  lower_trivial _ _

theorem upper_19_197 : Upper (oddPrimorial 19) 197 79 :=
  upper_step 18 67 197 79 0
    (by decide) prime_18 upper_18_197 lower_18_2

theorem upper_20_197 : Upper (oddPrimorial 20) 197 79 :=
  upper_step 19 71 197 79 0
    (by decide) prime_19 upper_19_197 lower_19_2

theorem upper_21_197 : Upper (oddPrimorial 21) 197 79 :=
  upper_step 20 73 197 79 0
    (by decide) prime_20 upper_20_197 lower_20_2

theorem upper_22_197 : Upper (oddPrimorial 22) 197 79 :=
  upper_step 21 79 197 79 0
    (by decide) prime_21 upper_21_197 lower_21_2

theorem upper_23_197 : Upper (oddPrimorial 23) 197 79 :=
  upper_step 22 83 197 79 0
    (by decide) prime_22 upper_22_197 lower_22_2

theorem upper_24_197 : Upper (oddPrimorial 24) 197 79 :=
  upper_step 23 89 197 79 0
    (by decide) prime_23 upper_23_197 lower_23_2

theorem upper_25_197 : Upper (oddPrimorial 25) 197 79 :=
  upper_step 24 97 197 79 0
    (by decide) prime_24 upper_24_197 lower_24_2

theorem upper_26_197 : Upper (oddPrimorial 26) 197 79 :=
  upper_step 25 101 197 79 0
    (by decide) prime_25 upper_25_197 lower_25_1

theorem upper_27_197 : Upper (oddPrimorial 27) 197 79 :=
  upper_step 26 103 197 79 0
    (by decide) prime_26 upper_26_197 lower_26_1

theorem upper_28_197 : Upper (oddPrimorial 28) 197 79 :=
  upper_step 27 107 197 79 0
    (by decide) prime_27 upper_27_197 lower_27_1

theorem upper_29_197 : Upper (oddPrimorial 29) 197 79 :=
  upper_step 28 109 197 79 0
    (by decide) prime_28 upper_28_197 lower_28_1

theorem upper_30_197 : Upper (oddPrimorial 30) 197 79 :=
  upper_step 29 113 197 79 0
    (by decide) prime_29 upper_29_197 lower_29_1

theorem upper_31_197 : Upper (oddPrimorial 31) 197 79 :=
  upper_step 30 127 197 79 0
    (by decide) prime_30 upper_30_197 lower_30_1

theorem upper_32_197 : Upper (oddPrimorial 32) 197 79 :=
  upper_step 31 131 197 79 0
    (by decide) prime_31 upper_31_197 lower_31_1

theorem upper_33_197 : Upper (oddPrimorial 33) 197 79 :=
  upper_step 32 137 197 79 0
    (by decide) prime_32 upper_32_197 lower_32_1

theorem upper_34_197 : Upper (oddPrimorial 34) 197 79 :=
  upper_step 33 139 197 79 0
    (by decide) prime_33 upper_33_197 lower_33_1

theorem upper_35_197 : Upper (oddPrimorial 35) 197 79 :=
  upper_step 34 149 197 79 0
    (by decide) prime_34 upper_34_197 lower_34_1

theorem upper_36_197 : Upper (oddPrimorial 36) 197 79 :=
  upper_step 35 151 197 79 0
    (by decide) prime_35 upper_35_197 lower_35_1

theorem upper_37_197 : Upper (oddPrimorial 37) 197 79 :=
  upper_step 36 157 197 79 0
    (by decide) prime_36 upper_36_197 lower_36_1

theorem upper_38_197 : Upper (oddPrimorial 38) 197 79 :=
  upper_step 37 163 197 79 0
    (by decide) prime_37 upper_37_197 lower_37_1

theorem upper_39_197 : Upper (oddPrimorial 39) 197 79 :=
  upper_step 38 167 197 79 0
    (by decide) prime_38 upper_38_197 lower_38_1

theorem upper_40_197 : Upper (oddPrimorial 40) 197 79 :=
  upper_step 39 173 197 79 0
    (by decide) prime_39 upper_39_197 lower_39_1

theorem upper_41_197 : Upper (oddPrimorial 41) 197 79 :=
  upper_step 40 179 197 79 0
    (by decide) prime_40 upper_40_197 lower_40_1

theorem upper_42_197 : Upper (oddPrimorial 42) 197 79 :=
  upper_step 41 181 197 79 0
    (by decide) prime_41 upper_41_197 lower_41_1

theorem upper_43_197 : Upper (oddPrimorial 43) 197 79 :=
  upper_step 42 191 197 79 0
    (by decide) prime_42 upper_42_197 lower_42_1

theorem upper_44_197 : Upper (oddPrimorial 44) 197 79 :=
  upper_step 43 193 197 79 0
    (by decide) prime_43 upper_43_197 lower_43_1

theorem upper_45_197 : Upper (oddPrimorial 45) 197 79 :=
  upper_step 44 197 197 79 0
    (by decide) prime_44 upper_44_197 lower_44_1

theorem upper_50_197 : Upper (oddPrimorial 50) 197 79 :=
  upper_divisor_mono (oddPrimorial_dvd (show 45 ≤ 50 by decide)) upper_45_197

theorem lower_51_45831 : Lower (oddPrimorial 51) 45831 7115 :=
  lower_step 50 233 45831 7194 79
    (by decide) prime_50 lower_50_45831 upper_50_197

theorem upper_6_192 : Upper (oddPrimorial 6) 192 78 :=
  upper_base 192 78 wheel_upper_192

theorem upper_7_192 : Upper (oddPrimorial 7) 192 77 :=
  upper_step 6 17 192 78 1
    (by decide) prime_6 upper_6_192 lower_6_11

theorem upper_8_192 : Upper (oddPrimorial 8) 192 77 :=
  upper_step 7 19 192 77 0
    (by decide) prime_7 upper_7_192 lower_7_10

theorem upper_9_192 : Upper (oddPrimorial 9) 192 77 :=
  upper_step 8 23 192 77 0
    (by decide) prime_8 upper_8_192 lower_8_8

theorem upper_10_192 : Upper (oddPrimorial 10) 192 77 :=
  upper_step 9 29 192 77 0
    (by decide) prime_9 upper_9_192 lower_9_6

theorem upper_11_192 : Upper (oddPrimorial 11) 192 77 :=
  upper_step 10 31 192 77 0
    (by decide) prime_10 upper_10_192 lower_10_6

theorem upper_12_192 : Upper (oddPrimorial 12) 192 77 :=
  upper_step 11 37 192 77 0
    (by decide) prime_11 upper_11_192 lower_11_5

theorem upper_13_192 : Upper (oddPrimorial 13) 192 77 :=
  upper_step 12 41 192 77 0
    (by decide) prime_12 upper_12_192 lower_12_4

theorem upper_14_192 : Upper (oddPrimorial 14) 192 77 :=
  upper_step 13 43 192 77 0
    (by decide) prime_13 upper_13_192 lower_13_4

theorem upper_15_192 : Upper (oddPrimorial 15) 192 77 :=
  upper_step 14 47 192 77 0
    (by decide) prime_14 upper_14_192 lower_14_4

theorem upper_16_192 : Upper (oddPrimorial 16) 192 77 :=
  upper_step 15 53 192 77 0
    (by decide) prime_15 upper_15_192 lower_15_3

theorem upper_17_192 : Upper (oddPrimorial 17) 192 77 :=
  upper_step 16 59 192 77 0
    (by decide) prime_16 upper_16_192 lower_16_3

theorem upper_18_192 : Upper (oddPrimorial 18) 192 77 :=
  upper_step 17 61 192 77 0
    (by decide) prime_17 upper_17_192 lower_17_3

theorem upper_19_192 : Upper (oddPrimorial 19) 192 77 :=
  upper_step 18 67 192 77 0
    (by decide) prime_18 upper_18_192 lower_18_2

theorem upper_20_192 : Upper (oddPrimorial 20) 192 77 :=
  upper_step 19 71 192 77 0
    (by decide) prime_19 upper_19_192 lower_19_2

theorem upper_21_192 : Upper (oddPrimorial 21) 192 77 :=
  upper_step 20 73 192 77 0
    (by decide) prime_20 upper_20_192 lower_20_2

theorem upper_22_192 : Upper (oddPrimorial 22) 192 77 :=
  upper_step 21 79 192 77 0
    (by decide) prime_21 upper_21_192 lower_21_2

theorem upper_23_192 : Upper (oddPrimorial 23) 192 77 :=
  upper_step 22 83 192 77 0
    (by decide) prime_22 upper_22_192 lower_22_2

theorem upper_24_192 : Upper (oddPrimorial 24) 192 77 :=
  upper_step 23 89 192 77 0
    (by decide) prime_23 upper_23_192 lower_23_2

theorem lower_24_1 : Lower (oddPrimorial 24) 1 0 :=
  lower_trivial _ _

theorem upper_25_192 : Upper (oddPrimorial 25) 192 77 :=
  upper_step 24 97 192 77 0
    (by decide) prime_24 upper_24_192 lower_24_1

theorem upper_26_192 : Upper (oddPrimorial 26) 192 77 :=
  upper_step 25 101 192 77 0
    (by decide) prime_25 upper_25_192 lower_25_1

theorem upper_27_192 : Upper (oddPrimorial 27) 192 77 :=
  upper_step 26 103 192 77 0
    (by decide) prime_26 upper_26_192 lower_26_1

theorem upper_28_192 : Upper (oddPrimorial 28) 192 77 :=
  upper_step 27 107 192 77 0
    (by decide) prime_27 upper_27_192 lower_27_1

theorem upper_29_192 : Upper (oddPrimorial 29) 192 77 :=
  upper_step 28 109 192 77 0
    (by decide) prime_28 upper_28_192 lower_28_1

theorem upper_30_192 : Upper (oddPrimorial 30) 192 77 :=
  upper_step 29 113 192 77 0
    (by decide) prime_29 upper_29_192 lower_29_1

theorem upper_31_192 : Upper (oddPrimorial 31) 192 77 :=
  upper_step 30 127 192 77 0
    (by decide) prime_30 upper_30_192 lower_30_1

theorem upper_32_192 : Upper (oddPrimorial 32) 192 77 :=
  upper_step 31 131 192 77 0
    (by decide) prime_31 upper_31_192 lower_31_1

theorem upper_33_192 : Upper (oddPrimorial 33) 192 77 :=
  upper_step 32 137 192 77 0
    (by decide) prime_32 upper_32_192 lower_32_1

theorem upper_34_192 : Upper (oddPrimorial 34) 192 77 :=
  upper_step 33 139 192 77 0
    (by decide) prime_33 upper_33_192 lower_33_1

theorem upper_35_192 : Upper (oddPrimorial 35) 192 77 :=
  upper_step 34 149 192 77 0
    (by decide) prime_34 upper_34_192 lower_34_1

theorem upper_36_192 : Upper (oddPrimorial 36) 192 77 :=
  upper_step 35 151 192 77 0
    (by decide) prime_35 upper_35_192 lower_35_1

theorem upper_37_192 : Upper (oddPrimorial 37) 192 77 :=
  upper_step 36 157 192 77 0
    (by decide) prime_36 upper_36_192 lower_36_1

theorem upper_38_192 : Upper (oddPrimorial 38) 192 77 :=
  upper_step 37 163 192 77 0
    (by decide) prime_37 upper_37_192 lower_37_1

theorem upper_39_192 : Upper (oddPrimorial 39) 192 77 :=
  upper_step 38 167 192 77 0
    (by decide) prime_38 upper_38_192 lower_38_1

theorem upper_40_192 : Upper (oddPrimorial 40) 192 77 :=
  upper_step 39 173 192 77 0
    (by decide) prime_39 upper_39_192 lower_39_1

theorem upper_41_192 : Upper (oddPrimorial 41) 192 77 :=
  upper_step 40 179 192 77 0
    (by decide) prime_40 upper_40_192 lower_40_1

theorem upper_42_192 : Upper (oddPrimorial 42) 192 77 :=
  upper_step 41 181 192 77 0
    (by decide) prime_41 upper_41_192 lower_41_1

theorem upper_43_192 : Upper (oddPrimorial 43) 192 77 :=
  upper_step 42 191 192 77 0
    (by decide) prime_42 upper_42_192 lower_42_1

theorem upper_51_192 : Upper (oddPrimorial 51) 192 77 :=
  upper_divisor_mono (oddPrimorial_dvd (show 43 ≤ 51 by decide)) upper_43_192

theorem lower_52_45831 : Lower (oddPrimorial 52) 45831 7038 :=
  lower_step 51 239 45831 7115 77
    (by decide) prime_51 lower_51_45831 upper_51_192

theorem upper_6_191 : Upper (oddPrimorial 6) 191 78 :=
  upper_base 191 78 wheel_upper_191

theorem upper_7_191 : Upper (oddPrimorial 7) 191 77 :=
  upper_step 6 17 191 78 1
    (by decide) prime_6 upper_6_191 lower_6_11

theorem upper_8_191 : Upper (oddPrimorial 8) 191 77 :=
  upper_step 7 19 191 77 0
    (by decide) prime_7 upper_7_191 lower_7_10

theorem upper_9_191 : Upper (oddPrimorial 9) 191 77 :=
  upper_step 8 23 191 77 0
    (by decide) prime_8 upper_8_191 lower_8_8

theorem upper_10_191 : Upper (oddPrimorial 10) 191 77 :=
  upper_step 9 29 191 77 0
    (by decide) prime_9 upper_9_191 lower_9_6

theorem upper_11_191 : Upper (oddPrimorial 11) 191 77 :=
  upper_step 10 31 191 77 0
    (by decide) prime_10 upper_10_191 lower_10_6

theorem upper_12_191 : Upper (oddPrimorial 12) 191 77 :=
  upper_step 11 37 191 77 0
    (by decide) prime_11 upper_11_191 lower_11_5

theorem upper_13_191 : Upper (oddPrimorial 13) 191 77 :=
  upper_step 12 41 191 77 0
    (by decide) prime_12 upper_12_191 lower_12_4

theorem upper_14_191 : Upper (oddPrimorial 14) 191 77 :=
  upper_step 13 43 191 77 0
    (by decide) prime_13 upper_13_191 lower_13_4

theorem upper_15_191 : Upper (oddPrimorial 15) 191 77 :=
  upper_step 14 47 191 77 0
    (by decide) prime_14 upper_14_191 lower_14_4

theorem upper_16_191 : Upper (oddPrimorial 16) 191 77 :=
  upper_step 15 53 191 77 0
    (by decide) prime_15 upper_15_191 lower_15_3

theorem upper_17_191 : Upper (oddPrimorial 17) 191 77 :=
  upper_step 16 59 191 77 0
    (by decide) prime_16 upper_16_191 lower_16_3

theorem upper_18_191 : Upper (oddPrimorial 18) 191 77 :=
  upper_step 17 61 191 77 0
    (by decide) prime_17 upper_17_191 lower_17_3

theorem upper_19_191 : Upper (oddPrimorial 19) 191 77 :=
  upper_step 18 67 191 77 0
    (by decide) prime_18 upper_18_191 lower_18_2

theorem upper_20_191 : Upper (oddPrimorial 20) 191 77 :=
  upper_step 19 71 191 77 0
    (by decide) prime_19 upper_19_191 lower_19_2

theorem upper_21_191 : Upper (oddPrimorial 21) 191 77 :=
  upper_step 20 73 191 77 0
    (by decide) prime_20 upper_20_191 lower_20_2

theorem upper_22_191 : Upper (oddPrimorial 22) 191 77 :=
  upper_step 21 79 191 77 0
    (by decide) prime_21 upper_21_191 lower_21_2

theorem upper_23_191 : Upper (oddPrimorial 23) 191 77 :=
  upper_step 22 83 191 77 0
    (by decide) prime_22 upper_22_191 lower_22_2

theorem upper_24_191 : Upper (oddPrimorial 24) 191 77 :=
  upper_step 23 89 191 77 0
    (by decide) prime_23 upper_23_191 lower_23_2

theorem upper_25_191 : Upper (oddPrimorial 25) 191 77 :=
  upper_step 24 97 191 77 0
    (by decide) prime_24 upper_24_191 lower_24_1

theorem upper_26_191 : Upper (oddPrimorial 26) 191 77 :=
  upper_step 25 101 191 77 0
    (by decide) prime_25 upper_25_191 lower_25_1

theorem upper_27_191 : Upper (oddPrimorial 27) 191 77 :=
  upper_step 26 103 191 77 0
    (by decide) prime_26 upper_26_191 lower_26_1

theorem upper_28_191 : Upper (oddPrimorial 28) 191 77 :=
  upper_step 27 107 191 77 0
    (by decide) prime_27 upper_27_191 lower_27_1

theorem upper_29_191 : Upper (oddPrimorial 29) 191 77 :=
  upper_step 28 109 191 77 0
    (by decide) prime_28 upper_28_191 lower_28_1

theorem upper_30_191 : Upper (oddPrimorial 30) 191 77 :=
  upper_step 29 113 191 77 0
    (by decide) prime_29 upper_29_191 lower_29_1

theorem upper_31_191 : Upper (oddPrimorial 31) 191 77 :=
  upper_step 30 127 191 77 0
    (by decide) prime_30 upper_30_191 lower_30_1

theorem upper_32_191 : Upper (oddPrimorial 32) 191 77 :=
  upper_step 31 131 191 77 0
    (by decide) prime_31 upper_31_191 lower_31_1

theorem upper_33_191 : Upper (oddPrimorial 33) 191 77 :=
  upper_step 32 137 191 77 0
    (by decide) prime_32 upper_32_191 lower_32_1

end JacobsthalH335
