import H434.Sieve09


namespace JacobsthalH434
open JacobsthalFormal

theorem upper_65_274 : Upper (oddPrimorial 65) 274 109 :=
  upper_divisor_mono (oddPrimorial_dvd (show 58 ≤ 65 by decide)) upper_58_274

theorem lower_66_86553 : Lower (oddPrimorial 66) 86553 12321 :=
  lower_step 65 317 86553 12430 109
    (by decide) prime_65 lower_65_86553 upper_65_274

theorem upper_6_262 : Upper (oddPrimorial 6) 262 106 :=
  upper_base 262 106 wheel_upper_262

theorem upper_7_262 : Upper (oddPrimorial 7) 262 104 :=
  upper_step 6 17 262 106 2
    (by decide) prime_6 upper_6_262 lower_6_15

theorem lower_6_13 : Lower (oddPrimorial 6) 13 2 :=
  lower_base 13 2 wheel_lower_13

theorem lower_7_13 : Lower (oddPrimorial 7) 13 1 :=
  lower_step 6 17 13 2 1
    (by decide) prime_6 lower_6_13 upper_6_1

theorem upper_8_262 : Upper (oddPrimorial 8) 262 103 :=
  upper_step 7 19 262 104 1
    (by decide) prime_7 upper_7_262 lower_7_13

theorem upper_9_262 : Upper (oddPrimorial 9) 262 103 :=
  upper_step 8 23 262 103 0
    (by decide) prime_8 upper_8_262 lower_8_11

theorem upper_10_262 : Upper (oddPrimorial 10) 262 103 :=
  upper_step 9 29 262 103 0
    (by decide) prime_9 upper_9_262 lower_9_9

theorem upper_11_262 : Upper (oddPrimorial 11) 262 103 :=
  upper_step 10 31 262 103 0
    (by decide) prime_10 upper_10_262 lower_10_8

theorem upper_12_262 : Upper (oddPrimorial 12) 262 103 :=
  upper_step 11 37 262 103 0
    (by decide) prime_11 upper_11_262 lower_11_7

theorem upper_13_262 : Upper (oddPrimorial 13) 262 103 :=
  upper_step 12 41 262 103 0
    (by decide) prime_12 upper_12_262 lower_12_6

theorem upper_14_262 : Upper (oddPrimorial 14) 262 103 :=
  upper_step 13 43 262 103 0
    (by decide) prime_13 upper_13_262 lower_13_6

theorem upper_15_262 : Upper (oddPrimorial 15) 262 103 :=
  upper_step 14 47 262 103 0
    (by decide) prime_14 upper_14_262 lower_14_5

theorem lower_15_4 : Lower (oddPrimorial 15) 4 0 :=
  lower_trivial _ _

theorem upper_16_262 : Upper (oddPrimorial 16) 262 103 :=
  upper_step 15 53 262 103 0
    (by decide) prime_15 upper_15_262 lower_15_4

theorem upper_17_262 : Upper (oddPrimorial 17) 262 103 :=
  upper_step 16 59 262 103 0
    (by decide) prime_16 upper_16_262 lower_16_4

theorem upper_18_262 : Upper (oddPrimorial 18) 262 103 :=
  upper_step 17 61 262 103 0
    (by decide) prime_17 upper_17_262 lower_17_4

theorem lower_18_3 : Lower (oddPrimorial 18) 3 0 :=
  lower_trivial _ _

theorem upper_19_262 : Upper (oddPrimorial 19) 262 103 :=
  upper_step 18 67 262 103 0
    (by decide) prime_18 upper_18_262 lower_18_3

theorem upper_20_262 : Upper (oddPrimorial 20) 262 103 :=
  upper_step 19 71 262 103 0
    (by decide) prime_19 upper_19_262 lower_19_3

theorem upper_21_262 : Upper (oddPrimorial 21) 262 103 :=
  upper_step 20 73 262 103 0
    (by decide) prime_20 upper_20_262 lower_20_3

theorem upper_22_262 : Upper (oddPrimorial 22) 262 103 :=
  upper_step 21 79 262 103 0
    (by decide) prime_21 upper_21_262 lower_21_3

theorem upper_23_262 : Upper (oddPrimorial 23) 262 103 :=
  upper_step 22 83 262 103 0
    (by decide) prime_22 upper_22_262 lower_22_3

theorem lower_23_2 : Lower (oddPrimorial 23) 2 0 :=
  lower_trivial _ _

theorem upper_24_262 : Upper (oddPrimorial 24) 262 103 :=
  upper_step 23 89 262 103 0
    (by decide) prime_23 upper_23_262 lower_23_2

theorem upper_25_262 : Upper (oddPrimorial 25) 262 103 :=
  upper_step 24 97 262 103 0
    (by decide) prime_24 upper_24_262 lower_24_2

theorem upper_26_262 : Upper (oddPrimorial 26) 262 103 :=
  upper_step 25 101 262 103 0
    (by decide) prime_25 upper_25_262 lower_25_2

theorem upper_27_262 : Upper (oddPrimorial 27) 262 103 :=
  upper_step 26 103 262 103 0
    (by decide) prime_26 upper_26_262 lower_26_2

theorem upper_28_262 : Upper (oddPrimorial 28) 262 103 :=
  upper_step 27 107 262 103 0
    (by decide) prime_27 upper_27_262 lower_27_2

theorem upper_29_262 : Upper (oddPrimorial 29) 262 103 :=
  upper_step 28 109 262 103 0
    (by decide) prime_28 upper_28_262 lower_28_2

theorem upper_30_262 : Upper (oddPrimorial 30) 262 103 :=
  upper_step 29 113 262 103 0
    (by decide) prime_29 upper_29_262 lower_29_2

theorem upper_31_262 : Upper (oddPrimorial 31) 262 103 :=
  upper_step 30 127 262 103 0
    (by decide) prime_30 upper_30_262 lower_30_2

theorem upper_32_262 : Upper (oddPrimorial 32) 262 103 :=
  upper_step 31 131 262 103 0
    (by decide) prime_31 upper_31_262 lower_31_2

theorem lower_32_1 : Lower (oddPrimorial 32) 1 0 :=
  lower_trivial _ _

theorem upper_33_262 : Upper (oddPrimorial 33) 262 103 :=
  upper_step 32 137 262 103 0
    (by decide) prime_32 upper_32_262 lower_32_1

theorem upper_34_262 : Upper (oddPrimorial 34) 262 103 :=
  upper_step 33 139 262 103 0
    (by decide) prime_33 upper_33_262 lower_33_1

theorem upper_35_262 : Upper (oddPrimorial 35) 262 103 :=
  upper_step 34 149 262 103 0
    (by decide) prime_34 upper_34_262 lower_34_1

theorem upper_36_262 : Upper (oddPrimorial 36) 262 103 :=
  upper_step 35 151 262 103 0
    (by decide) prime_35 upper_35_262 lower_35_1

theorem upper_37_262 : Upper (oddPrimorial 37) 262 103 :=
  upper_step 36 157 262 103 0
    (by decide) prime_36 upper_36_262 lower_36_1

theorem upper_38_262 : Upper (oddPrimorial 38) 262 103 :=
  upper_step 37 163 262 103 0
    (by decide) prime_37 upper_37_262 lower_37_1

theorem upper_39_262 : Upper (oddPrimorial 39) 262 103 :=
  upper_step 38 167 262 103 0
    (by decide) prime_38 upper_38_262 lower_38_1

theorem upper_40_262 : Upper (oddPrimorial 40) 262 103 :=
  upper_step 39 173 262 103 0
    (by decide) prime_39 upper_39_262 lower_39_1

theorem upper_41_262 : Upper (oddPrimorial 41) 262 103 :=
  upper_step 40 179 262 103 0
    (by decide) prime_40 upper_40_262 lower_40_1

theorem upper_42_262 : Upper (oddPrimorial 42) 262 103 :=
  upper_step 41 181 262 103 0
    (by decide) prime_41 upper_41_262 lower_41_1

theorem upper_43_262 : Upper (oddPrimorial 43) 262 103 :=
  upper_step 42 191 262 103 0
    (by decide) prime_42 upper_42_262 lower_42_1

theorem upper_44_262 : Upper (oddPrimorial 44) 262 103 :=
  upper_step 43 193 262 103 0
    (by decide) prime_43 upper_43_262 lower_43_1

theorem upper_45_262 : Upper (oddPrimorial 45) 262 103 :=
  upper_step 44 197 262 103 0
    (by decide) prime_44 upper_44_262 lower_44_1

theorem upper_46_262 : Upper (oddPrimorial 46) 262 103 :=
  upper_step 45 199 262 103 0
    (by decide) prime_45 upper_45_262 lower_45_1

theorem upper_47_262 : Upper (oddPrimorial 47) 262 103 :=
  upper_step 46 211 262 103 0
    (by decide) prime_46 upper_46_262 lower_46_1

theorem upper_48_262 : Upper (oddPrimorial 48) 262 103 :=
  upper_step 47 223 262 103 0
    (by decide) prime_47 upper_47_262 lower_47_1

theorem upper_49_262 : Upper (oddPrimorial 49) 262 103 :=
  upper_step 48 227 262 103 0
    (by decide) prime_48 upper_48_262 lower_48_1

theorem upper_50_262 : Upper (oddPrimorial 50) 262 103 :=
  upper_step 49 229 262 103 0
    (by decide) prime_49 upper_49_262 lower_49_1

theorem upper_51_262 : Upper (oddPrimorial 51) 262 103 :=
  upper_step 50 233 262 103 0
    (by decide) prime_50 upper_50_262 lower_50_1

theorem upper_52_262 : Upper (oddPrimorial 52) 262 103 :=
  upper_step 51 239 262 103 0
    (by decide) prime_51 upper_51_262 lower_51_1

theorem upper_53_262 : Upper (oddPrimorial 53) 262 103 :=
  upper_step 52 241 262 103 0
    (by decide) prime_52 upper_52_262 lower_52_1

theorem upper_54_262 : Upper (oddPrimorial 54) 262 103 :=
  upper_step 53 251 262 103 0
    (by decide) prime_53 upper_53_262 lower_53_1

theorem upper_55_262 : Upper (oddPrimorial 55) 262 103 :=
  upper_step 54 257 262 103 0
    (by decide) prime_54 upper_54_262 lower_54_1

theorem upper_66_262 : Upper (oddPrimorial 66) 262 103 :=
  upper_divisor_mono (oddPrimorial_dvd (show 55 ≤ 66 by decide)) upper_55_262

theorem lower_67_86553 : Lower (oddPrimorial 67) 86553 12218 :=
  lower_step 66 331 86553 12321 103
    (by decide) prime_66 lower_66_86553 upper_66_262

theorem upper_6_257 : Upper (oddPrimorial 6) 257 105 :=
  upper_base 257 105 wheel_upper_257

theorem upper_7_257 : Upper (oddPrimorial 7) 257 103 :=
  upper_step 6 17 257 105 2
    (by decide) prime_6 upper_6_257 lower_6_15

theorem upper_8_257 : Upper (oddPrimorial 8) 257 102 :=
  upper_step 7 19 257 103 1
    (by decide) prime_7 upper_7_257 lower_7_13

theorem upper_9_257 : Upper (oddPrimorial 9) 257 102 :=
  upper_step 8 23 257 102 0
    (by decide) prime_8 upper_8_257 lower_8_11

theorem lower_9_8 : Lower (oddPrimorial 9) 8 0 :=
  lower_trivial _ _

theorem upper_10_257 : Upper (oddPrimorial 10) 257 102 :=
  upper_step 9 29 257 102 0
    (by decide) prime_9 upper_9_257 lower_9_8

theorem upper_11_257 : Upper (oddPrimorial 11) 257 102 :=
  upper_step 10 31 257 102 0
    (by decide) prime_10 upper_10_257 lower_10_8

theorem lower_11_6 : Lower (oddPrimorial 11) 6 0 :=
  lower_trivial _ _

theorem upper_12_257 : Upper (oddPrimorial 12) 257 102 :=
  upper_step 11 37 257 102 0
    (by decide) prime_11 upper_11_257 lower_11_6

theorem upper_13_257 : Upper (oddPrimorial 13) 257 102 :=
  upper_step 12 41 257 102 0
    (by decide) prime_12 upper_12_257 lower_12_6

theorem lower_13_5 : Lower (oddPrimorial 13) 5 0 :=
  lower_trivial _ _

theorem upper_14_257 : Upper (oddPrimorial 14) 257 102 :=
  upper_step 13 43 257 102 0
    (by decide) prime_13 upper_13_257 lower_13_5

theorem upper_15_257 : Upper (oddPrimorial 15) 257 102 :=
  upper_step 14 47 257 102 0
    (by decide) prime_14 upper_14_257 lower_14_5

theorem upper_16_257 : Upper (oddPrimorial 16) 257 102 :=
  upper_step 15 53 257 102 0
    (by decide) prime_15 upper_15_257 lower_15_4

theorem upper_17_257 : Upper (oddPrimorial 17) 257 102 :=
  upper_step 16 59 257 102 0
    (by decide) prime_16 upper_16_257 lower_16_4

theorem upper_18_257 : Upper (oddPrimorial 18) 257 102 :=
  upper_step 17 61 257 102 0
    (by decide) prime_17 upper_17_257 lower_17_4

theorem upper_19_257 : Upper (oddPrimorial 19) 257 102 :=
  upper_step 18 67 257 102 0
    (by decide) prime_18 upper_18_257 lower_18_3

theorem upper_20_257 : Upper (oddPrimorial 20) 257 102 :=
  upper_step 19 71 257 102 0
    (by decide) prime_19 upper_19_257 lower_19_3

theorem upper_21_257 : Upper (oddPrimorial 21) 257 102 :=
  upper_step 20 73 257 102 0
    (by decide) prime_20 upper_20_257 lower_20_3

theorem upper_22_257 : Upper (oddPrimorial 22) 257 102 :=
  upper_step 21 79 257 102 0
    (by decide) prime_21 upper_21_257 lower_21_3

theorem upper_23_257 : Upper (oddPrimorial 23) 257 102 :=
  upper_step 22 83 257 102 0
    (by decide) prime_22 upper_22_257 lower_22_3

theorem upper_24_257 : Upper (oddPrimorial 24) 257 102 :=
  upper_step 23 89 257 102 0
    (by decide) prime_23 upper_23_257 lower_23_2

theorem upper_25_257 : Upper (oddPrimorial 25) 257 102 :=
  upper_step 24 97 257 102 0
    (by decide) prime_24 upper_24_257 lower_24_2

theorem upper_26_257 : Upper (oddPrimorial 26) 257 102 :=
  upper_step 25 101 257 102 0
    (by decide) prime_25 upper_25_257 lower_25_2

theorem upper_27_257 : Upper (oddPrimorial 27) 257 102 :=
  upper_step 26 103 257 102 0
    (by decide) prime_26 upper_26_257 lower_26_2

theorem upper_28_257 : Upper (oddPrimorial 28) 257 102 :=
  upper_step 27 107 257 102 0
    (by decide) prime_27 upper_27_257 lower_27_2

theorem upper_29_257 : Upper (oddPrimorial 29) 257 102 :=
  upper_step 28 109 257 102 0
    (by decide) prime_28 upper_28_257 lower_28_2

theorem upper_30_257 : Upper (oddPrimorial 30) 257 102 :=
  upper_step 29 113 257 102 0
    (by decide) prime_29 upper_29_257 lower_29_2

theorem upper_31_257 : Upper (oddPrimorial 31) 257 102 :=
  upper_step 30 127 257 102 0
    (by decide) prime_30 upper_30_257 lower_30_2

theorem lower_31_1 : Lower (oddPrimorial 31) 1 0 :=
  lower_trivial _ _

theorem upper_32_257 : Upper (oddPrimorial 32) 257 102 :=
  upper_step 31 131 257 102 0
    (by decide) prime_31 upper_31_257 lower_31_1

theorem upper_33_257 : Upper (oddPrimorial 33) 257 102 :=
  upper_step 32 137 257 102 0
    (by decide) prime_32 upper_32_257 lower_32_1

theorem upper_34_257 : Upper (oddPrimorial 34) 257 102 :=
  upper_step 33 139 257 102 0
    (by decide) prime_33 upper_33_257 lower_33_1

theorem upper_35_257 : Upper (oddPrimorial 35) 257 102 :=
  upper_step 34 149 257 102 0
    (by decide) prime_34 upper_34_257 lower_34_1

theorem upper_36_257 : Upper (oddPrimorial 36) 257 102 :=
  upper_step 35 151 257 102 0
    (by decide) prime_35 upper_35_257 lower_35_1

theorem upper_37_257 : Upper (oddPrimorial 37) 257 102 :=
  upper_step 36 157 257 102 0
    (by decide) prime_36 upper_36_257 lower_36_1

theorem upper_38_257 : Upper (oddPrimorial 38) 257 102 :=
  upper_step 37 163 257 102 0
    (by decide) prime_37 upper_37_257 lower_37_1

theorem upper_39_257 : Upper (oddPrimorial 39) 257 102 :=
  upper_step 38 167 257 102 0
    (by decide) prime_38 upper_38_257 lower_38_1

theorem upper_40_257 : Upper (oddPrimorial 40) 257 102 :=
  upper_step 39 173 257 102 0
    (by decide) prime_39 upper_39_257 lower_39_1

theorem upper_41_257 : Upper (oddPrimorial 41) 257 102 :=
  upper_step 40 179 257 102 0
    (by decide) prime_40 upper_40_257 lower_40_1

theorem upper_42_257 : Upper (oddPrimorial 42) 257 102 :=
  upper_step 41 181 257 102 0
    (by decide) prime_41 upper_41_257 lower_41_1

theorem upper_43_257 : Upper (oddPrimorial 43) 257 102 :=
  upper_step 42 191 257 102 0
    (by decide) prime_42 upper_42_257 lower_42_1

theorem upper_44_257 : Upper (oddPrimorial 44) 257 102 :=
  upper_step 43 193 257 102 0
    (by decide) prime_43 upper_43_257 lower_43_1

theorem upper_45_257 : Upper (oddPrimorial 45) 257 102 :=
  upper_step 44 197 257 102 0
    (by decide) prime_44 upper_44_257 lower_44_1

theorem upper_46_257 : Upper (oddPrimorial 46) 257 102 :=
  upper_step 45 199 257 102 0
    (by decide) prime_45 upper_45_257 lower_45_1

theorem upper_47_257 : Upper (oddPrimorial 47) 257 102 :=
  upper_step 46 211 257 102 0
    (by decide) prime_46 upper_46_257 lower_46_1

theorem upper_48_257 : Upper (oddPrimorial 48) 257 102 :=
  upper_step 47 223 257 102 0
    (by decide) prime_47 upper_47_257 lower_47_1

theorem upper_49_257 : Upper (oddPrimorial 49) 257 102 :=
  upper_step 48 227 257 102 0
    (by decide) prime_48 upper_48_257 lower_48_1

theorem upper_50_257 : Upper (oddPrimorial 50) 257 102 :=
  upper_step 49 229 257 102 0
    (by decide) prime_49 upper_49_257 lower_49_1

theorem upper_51_257 : Upper (oddPrimorial 51) 257 102 :=
  upper_step 50 233 257 102 0
    (by decide) prime_50 upper_50_257 lower_50_1

theorem upper_52_257 : Upper (oddPrimorial 52) 257 102 :=
  upper_step 51 239 257 102 0
    (by decide) prime_51 upper_51_257 lower_51_1

theorem upper_53_257 : Upper (oddPrimorial 53) 257 102 :=
  upper_step 52 241 257 102 0
    (by decide) prime_52 upper_52_257 lower_52_1

theorem upper_54_257 : Upper (oddPrimorial 54) 257 102 :=
  upper_step 53 251 257 102 0
    (by decide) prime_53 upper_53_257 lower_53_1

theorem upper_55_257 : Upper (oddPrimorial 55) 257 102 :=
  upper_step 54 257 257 102 0
    (by decide) prime_54 upper_54_257 lower_54_1

theorem upper_67_257 : Upper (oddPrimorial 67) 257 102 :=
  upper_divisor_mono (oddPrimorial_dvd (show 55 ≤ 67 by decide)) upper_55_257

theorem lower_68_86553 : Lower (oddPrimorial 68) 86553 12116 :=
  lower_step 67 337 86553 12218 102
    (by decide) prime_67 lower_67_86553 upper_67_257

theorem upper_6_250 : Upper (oddPrimorial 6) 250 102 :=
  upper_base 250 102 wheel_upper_250

theorem lower_6_14 : Lower (oddPrimorial 6) 14 1 :=
  lower_base 14 1 wheel_lower_14

theorem upper_7_250 : Upper (oddPrimorial 7) 250 101 :=
  upper_step 6 17 250 102 1
    (by decide) prime_6 upper_6_250 lower_6_14

theorem upper_8_250 : Upper (oddPrimorial 8) 250 100 :=
  upper_step 7 19 250 101 1
    (by decide) prime_7 upper_7_250 lower_7_13

theorem lower_8_10 : Lower (oddPrimorial 8) 10 0 :=
  lower_trivial _ _

theorem upper_9_250 : Upper (oddPrimorial 9) 250 100 :=
  upper_step 8 23 250 100 0
    (by decide) prime_8 upper_8_250 lower_8_10

theorem upper_10_250 : Upper (oddPrimorial 10) 250 100 :=
  upper_step 9 29 250 100 0
    (by decide) prime_9 upper_9_250 lower_9_8

theorem upper_11_250 : Upper (oddPrimorial 11) 250 100 :=
  upper_step 10 31 250 100 0
    (by decide) prime_10 upper_10_250 lower_10_8

theorem upper_12_250 : Upper (oddPrimorial 12) 250 100 :=
  upper_step 11 37 250 100 0
    (by decide) prime_11 upper_11_250 lower_11_6

theorem upper_13_250 : Upper (oddPrimorial 13) 250 100 :=
  upper_step 12 41 250 100 0
    (by decide) prime_12 upper_12_250 lower_12_6

theorem upper_14_250 : Upper (oddPrimorial 14) 250 100 :=
  upper_step 13 43 250 100 0
    (by decide) prime_13 upper_13_250 lower_13_5

theorem upper_15_250 : Upper (oddPrimorial 15) 250 100 :=
  upper_step 14 47 250 100 0
    (by decide) prime_14 upper_14_250 lower_14_5

theorem upper_16_250 : Upper (oddPrimorial 16) 250 100 :=
  upper_step 15 53 250 100 0
    (by decide) prime_15 upper_15_250 lower_15_4

theorem upper_17_250 : Upper (oddPrimorial 17) 250 100 :=
  upper_step 16 59 250 100 0
    (by decide) prime_16 upper_16_250 lower_16_4

theorem upper_18_250 : Upper (oddPrimorial 18) 250 100 :=
  upper_step 17 61 250 100 0
    (by decide) prime_17 upper_17_250 lower_17_4

theorem upper_19_250 : Upper (oddPrimorial 19) 250 100 :=
  upper_step 18 67 250 100 0
    (by decide) prime_18 upper_18_250 lower_18_3

theorem upper_20_250 : Upper (oddPrimorial 20) 250 100 :=
  upper_step 19 71 250 100 0
    (by decide) prime_19 upper_19_250 lower_19_3

theorem upper_21_250 : Upper (oddPrimorial 21) 250 100 :=
  upper_step 20 73 250 100 0
    (by decide) prime_20 upper_20_250 lower_20_3

theorem upper_22_250 : Upper (oddPrimorial 22) 250 100 :=
  upper_step 21 79 250 100 0
    (by decide) prime_21 upper_21_250 lower_21_3

theorem upper_23_250 : Upper (oddPrimorial 23) 250 100 :=
  upper_step 22 83 250 100 0
    (by decide) prime_22 upper_22_250 lower_22_3

theorem upper_24_250 : Upper (oddPrimorial 24) 250 100 :=
  upper_step 23 89 250 100 0
    (by decide) prime_23 upper_23_250 lower_23_2

theorem upper_25_250 : Upper (oddPrimorial 25) 250 100 :=
  upper_step 24 97 250 100 0
    (by decide) prime_24 upper_24_250 lower_24_2

theorem upper_26_250 : Upper (oddPrimorial 26) 250 100 :=
  upper_step 25 101 250 100 0
    (by decide) prime_25 upper_25_250 lower_25_2

theorem upper_27_250 : Upper (oddPrimorial 27) 250 100 :=
  upper_step 26 103 250 100 0
    (by decide) prime_26 upper_26_250 lower_26_2

theorem upper_28_250 : Upper (oddPrimorial 28) 250 100 :=
  upper_step 27 107 250 100 0
    (by decide) prime_27 upper_27_250 lower_27_2

theorem upper_29_250 : Upper (oddPrimorial 29) 250 100 :=
  upper_step 28 109 250 100 0
    (by decide) prime_28 upper_28_250 lower_28_2

theorem upper_30_250 : Upper (oddPrimorial 30) 250 100 :=
  upper_step 29 113 250 100 0
    (by decide) prime_29 upper_29_250 lower_29_2

theorem lower_30_1 : Lower (oddPrimorial 30) 1 0 :=
  lower_trivial _ _

theorem upper_31_250 : Upper (oddPrimorial 31) 250 100 :=
  upper_step 30 127 250 100 0
    (by decide) prime_30 upper_30_250 lower_30_1

theorem upper_32_250 : Upper (oddPrimorial 32) 250 100 :=
  upper_step 31 131 250 100 0
    (by decide) prime_31 upper_31_250 lower_31_1

theorem upper_33_250 : Upper (oddPrimorial 33) 250 100 :=
  upper_step 32 137 250 100 0
    (by decide) prime_32 upper_32_250 lower_32_1

theorem upper_34_250 : Upper (oddPrimorial 34) 250 100 :=
  upper_step 33 139 250 100 0
    (by decide) prime_33 upper_33_250 lower_33_1

theorem upper_35_250 : Upper (oddPrimorial 35) 250 100 :=
  upper_step 34 149 250 100 0
    (by decide) prime_34 upper_34_250 lower_34_1

theorem upper_36_250 : Upper (oddPrimorial 36) 250 100 :=
  upper_step 35 151 250 100 0
    (by decide) prime_35 upper_35_250 lower_35_1

theorem upper_37_250 : Upper (oddPrimorial 37) 250 100 :=
  upper_step 36 157 250 100 0
    (by decide) prime_36 upper_36_250 lower_36_1

theorem upper_38_250 : Upper (oddPrimorial 38) 250 100 :=
  upper_step 37 163 250 100 0
    (by decide) prime_37 upper_37_250 lower_37_1

theorem upper_39_250 : Upper (oddPrimorial 39) 250 100 :=
  upper_step 38 167 250 100 0
    (by decide) prime_38 upper_38_250 lower_38_1

theorem upper_40_250 : Upper (oddPrimorial 40) 250 100 :=
  upper_step 39 173 250 100 0
    (by decide) prime_39 upper_39_250 lower_39_1

theorem upper_41_250 : Upper (oddPrimorial 41) 250 100 :=
  upper_step 40 179 250 100 0
    (by decide) prime_40 upper_40_250 lower_40_1

theorem upper_42_250 : Upper (oddPrimorial 42) 250 100 :=
  upper_step 41 181 250 100 0
    (by decide) prime_41 upper_41_250 lower_41_1

theorem upper_43_250 : Upper (oddPrimorial 43) 250 100 :=
  upper_step 42 191 250 100 0
    (by decide) prime_42 upper_42_250 lower_42_1

theorem upper_44_250 : Upper (oddPrimorial 44) 250 100 :=
  upper_step 43 193 250 100 0
    (by decide) prime_43 upper_43_250 lower_43_1

theorem upper_45_250 : Upper (oddPrimorial 45) 250 100 :=
  upper_step 44 197 250 100 0
    (by decide) prime_44 upper_44_250 lower_44_1

theorem upper_46_250 : Upper (oddPrimorial 46) 250 100 :=
  upper_step 45 199 250 100 0
    (by decide) prime_45 upper_45_250 lower_45_1

theorem upper_47_250 : Upper (oddPrimorial 47) 250 100 :=
  upper_step 46 211 250 100 0
    (by decide) prime_46 upper_46_250 lower_46_1

theorem upper_48_250 : Upper (oddPrimorial 48) 250 100 :=
  upper_step 47 223 250 100 0
    (by decide) prime_47 upper_47_250 lower_47_1

theorem upper_49_250 : Upper (oddPrimorial 49) 250 100 :=
  upper_step 48 227 250 100 0
    (by decide) prime_48 upper_48_250 lower_48_1

theorem upper_50_250 : Upper (oddPrimorial 50) 250 100 :=
  upper_step 49 229 250 100 0
    (by decide) prime_49 upper_49_250 lower_49_1

theorem upper_51_250 : Upper (oddPrimorial 51) 250 100 :=
  upper_step 50 233 250 100 0
    (by decide) prime_50 upper_50_250 lower_50_1

theorem upper_52_250 : Upper (oddPrimorial 52) 250 100 :=
  upper_step 51 239 250 100 0
    (by decide) prime_51 upper_51_250 lower_51_1

theorem upper_53_250 : Upper (oddPrimorial 53) 250 100 :=
  upper_step 52 241 250 100 0
    (by decide) prime_52 upper_52_250 lower_52_1

theorem upper_68_250 : Upper (oddPrimorial 68) 250 100 :=
  upper_divisor_mono (oddPrimorial_dvd (show 53 ≤ 68 by decide)) upper_53_250

theorem lower_69_86553 : Lower (oddPrimorial 69) 86553 12016 :=
  lower_step 68 347 86553 12116 100
    (by decide) prime_68 lower_68_86553 upper_68_250

theorem upper_6_249 : Upper (oddPrimorial 6) 249 101 :=
  upper_base 249 101 wheel_upper_249

theorem upper_7_249 : Upper (oddPrimorial 7) 249 100 :=
  upper_step 6 17 249 101 1
    (by decide) prime_6 upper_6_249 lower_6_14

theorem upper_8_249 : Upper (oddPrimorial 8) 249 99 :=
  upper_step 7 19 249 100 1
    (by decide) prime_7 upper_7_249 lower_7_13

theorem upper_9_249 : Upper (oddPrimorial 9) 249 99 :=
  upper_step 8 23 249 99 0
    (by decide) prime_8 upper_8_249 lower_8_10

theorem upper_10_249 : Upper (oddPrimorial 10) 249 99 :=
  upper_step 9 29 249 99 0
    (by decide) prime_9 upper_9_249 lower_9_8

theorem upper_11_249 : Upper (oddPrimorial 11) 249 99 :=
  upper_step 10 31 249 99 0
    (by decide) prime_10 upper_10_249 lower_10_8

theorem upper_12_249 : Upper (oddPrimorial 12) 249 99 :=
  upper_step 11 37 249 99 0
    (by decide) prime_11 upper_11_249 lower_11_6

theorem upper_13_249 : Upper (oddPrimorial 13) 249 99 :=
  upper_step 12 41 249 99 0
    (by decide) prime_12 upper_12_249 lower_12_6

theorem upper_14_249 : Upper (oddPrimorial 14) 249 99 :=
  upper_step 13 43 249 99 0
    (by decide) prime_13 upper_13_249 lower_13_5

theorem upper_15_249 : Upper (oddPrimorial 15) 249 99 :=
  upper_step 14 47 249 99 0
    (by decide) prime_14 upper_14_249 lower_14_5

theorem upper_16_249 : Upper (oddPrimorial 16) 249 99 :=
  upper_step 15 53 249 99 0
    (by decide) prime_15 upper_15_249 lower_15_4

theorem upper_17_249 : Upper (oddPrimorial 17) 249 99 :=
  upper_step 16 59 249 99 0
    (by decide) prime_16 upper_16_249 lower_16_4

theorem upper_18_249 : Upper (oddPrimorial 18) 249 99 :=
  upper_step 17 61 249 99 0
    (by decide) prime_17 upper_17_249 lower_17_4

theorem upper_19_249 : Upper (oddPrimorial 19) 249 99 :=
  upper_step 18 67 249 99 0
    (by decide) prime_18 upper_18_249 lower_18_3

theorem upper_20_249 : Upper (oddPrimorial 20) 249 99 :=
  upper_step 19 71 249 99 0
    (by decide) prime_19 upper_19_249 lower_19_3

theorem upper_21_249 : Upper (oddPrimorial 21) 249 99 :=
  upper_step 20 73 249 99 0
    (by decide) prime_20 upper_20_249 lower_20_3

theorem upper_22_249 : Upper (oddPrimorial 22) 249 99 :=
  upper_step 21 79 249 99 0
    (by decide) prime_21 upper_21_249 lower_21_3

theorem upper_23_249 : Upper (oddPrimorial 23) 249 99 :=
  upper_step 22 83 249 99 0
    (by decide) prime_22 upper_22_249 lower_22_3

theorem upper_24_249 : Upper (oddPrimorial 24) 249 99 :=
  upper_step 23 89 249 99 0
    (by decide) prime_23 upper_23_249 lower_23_2

theorem upper_25_249 : Upper (oddPrimorial 25) 249 99 :=
  upper_step 24 97 249 99 0
    (by decide) prime_24 upper_24_249 lower_24_2

theorem upper_26_249 : Upper (oddPrimorial 26) 249 99 :=
  upper_step 25 101 249 99 0
    (by decide) prime_25 upper_25_249 lower_25_2

theorem upper_27_249 : Upper (oddPrimorial 27) 249 99 :=
  upper_step 26 103 249 99 0
    (by decide) prime_26 upper_26_249 lower_26_2

theorem upper_28_249 : Upper (oddPrimorial 28) 249 99 :=
  upper_step 27 107 249 99 0
    (by decide) prime_27 upper_27_249 lower_27_2

theorem upper_29_249 : Upper (oddPrimorial 29) 249 99 :=
  upper_step 28 109 249 99 0
    (by decide) prime_28 upper_28_249 lower_28_2

theorem upper_30_249 : Upper (oddPrimorial 30) 249 99 :=
  upper_step 29 113 249 99 0
    (by decide) prime_29 upper_29_249 lower_29_2

theorem upper_31_249 : Upper (oddPrimorial 31) 249 99 :=
  upper_step 30 127 249 99 0
    (by decide) prime_30 upper_30_249 lower_30_1

theorem upper_32_249 : Upper (oddPrimorial 32) 249 99 :=
  upper_step 31 131 249 99 0
    (by decide) prime_31 upper_31_249 lower_31_1

theorem upper_33_249 : Upper (oddPrimorial 33) 249 99 :=
  upper_step 32 137 249 99 0
    (by decide) prime_32 upper_32_249 lower_32_1

theorem upper_34_249 : Upper (oddPrimorial 34) 249 99 :=
  upper_step 33 139 249 99 0
    (by decide) prime_33 upper_33_249 lower_33_1

theorem upper_35_249 : Upper (oddPrimorial 35) 249 99 :=
  upper_step 34 149 249 99 0
    (by decide) prime_34 upper_34_249 lower_34_1

theorem upper_36_249 : Upper (oddPrimorial 36) 249 99 :=
  upper_step 35 151 249 99 0
    (by decide) prime_35 upper_35_249 lower_35_1

theorem upper_37_249 : Upper (oddPrimorial 37) 249 99 :=
  upper_step 36 157 249 99 0
    (by decide) prime_36 upper_36_249 lower_36_1

theorem upper_38_249 : Upper (oddPrimorial 38) 249 99 :=
  upper_step 37 163 249 99 0
    (by decide) prime_37 upper_37_249 lower_37_1

theorem upper_39_249 : Upper (oddPrimorial 39) 249 99 :=
  upper_step 38 167 249 99 0
    (by decide) prime_38 upper_38_249 lower_38_1

theorem upper_40_249 : Upper (oddPrimorial 40) 249 99 :=
  upper_step 39 173 249 99 0
    (by decide) prime_39 upper_39_249 lower_39_1

theorem upper_41_249 : Upper (oddPrimorial 41) 249 99 :=
  upper_step 40 179 249 99 0
    (by decide) prime_40 upper_40_249 lower_40_1

theorem upper_42_249 : Upper (oddPrimorial 42) 249 99 :=
  upper_step 41 181 249 99 0
    (by decide) prime_41 upper_41_249 lower_41_1

theorem upper_43_249 : Upper (oddPrimorial 43) 249 99 :=
  upper_step 42 191 249 99 0
    (by decide) prime_42 upper_42_249 lower_42_1

theorem upper_44_249 : Upper (oddPrimorial 44) 249 99 :=
  upper_step 43 193 249 99 0
    (by decide) prime_43 upper_43_249 lower_43_1

theorem upper_45_249 : Upper (oddPrimorial 45) 249 99 :=
  upper_step 44 197 249 99 0
    (by decide) prime_44 upper_44_249 lower_44_1

theorem upper_46_249 : Upper (oddPrimorial 46) 249 99 :=
  upper_step 45 199 249 99 0
    (by decide) prime_45 upper_45_249 lower_45_1

theorem upper_47_249 : Upper (oddPrimorial 47) 249 99 :=
  upper_step 46 211 249 99 0
    (by decide) prime_46 upper_46_249 lower_46_1

theorem upper_48_249 : Upper (oddPrimorial 48) 249 99 :=
  upper_step 47 223 249 99 0
    (by decide) prime_47 upper_47_249 lower_47_1

theorem upper_49_249 : Upper (oddPrimorial 49) 249 99 :=
  upper_step 48 227 249 99 0
    (by decide) prime_48 upper_48_249 lower_48_1

theorem upper_50_249 : Upper (oddPrimorial 50) 249 99 :=
  upper_step 49 229 249 99 0
    (by decide) prime_49 upper_49_249 lower_49_1

theorem upper_51_249 : Upper (oddPrimorial 51) 249 99 :=
  upper_step 50 233 249 99 0
    (by decide) prime_50 upper_50_249 lower_50_1

theorem upper_52_249 : Upper (oddPrimorial 52) 249 99 :=
  upper_step 51 239 249 99 0
    (by decide) prime_51 upper_51_249 lower_51_1

theorem upper_53_249 : Upper (oddPrimorial 53) 249 99 :=
  upper_step 52 241 249 99 0
    (by decide) prime_52 upper_52_249 lower_52_1

theorem upper_69_249 : Upper (oddPrimorial 69) 249 99 :=
  upper_divisor_mono (oddPrimorial_dvd (show 53 ≤ 69 by decide)) upper_53_249

theorem lower_70_86553 : Lower (oddPrimorial 70) 86553 11917 :=
  lower_step 69 349 86553 12016 99
    (by decide) prime_69 lower_69_86553 upper_69_249

theorem upper_6_246 : Upper (oddPrimorial 6) 246 100 :=
  upper_base 246 100 wheel_upper_246

theorem upper_7_246 : Upper (oddPrimorial 7) 246 99 :=
  upper_step 6 17 246 100 1
    (by decide) prime_6 upper_6_246 lower_6_14

theorem lower_7_12 : Lower (oddPrimorial 7) 12 0 :=
  lower_trivial _ _

theorem upper_8_246 : Upper (oddPrimorial 8) 246 99 :=
  upper_step 7 19 246 99 0
    (by decide) prime_7 upper_7_246 lower_7_12

theorem upper_9_246 : Upper (oddPrimorial 9) 246 99 :=
  upper_step 8 23 246 99 0
    (by decide) prime_8 upper_8_246 lower_8_10

theorem upper_10_246 : Upper (oddPrimorial 10) 246 99 :=
  upper_step 9 29 246 99 0
    (by decide) prime_9 upper_9_246 lower_9_8

theorem lower_10_7 : Lower (oddPrimorial 10) 7 0 :=
  lower_trivial _ _

theorem upper_11_246 : Upper (oddPrimorial 11) 246 99 :=
  upper_step 10 31 246 99 0
    (by decide) prime_10 upper_10_246 lower_10_7

theorem upper_12_246 : Upper (oddPrimorial 12) 246 99 :=
  upper_step 11 37 246 99 0
    (by decide) prime_11 upper_11_246 lower_11_6

theorem upper_13_246 : Upper (oddPrimorial 13) 246 99 :=
  upper_step 12 41 246 99 0
    (by decide) prime_12 upper_12_246 lower_12_6

theorem upper_14_246 : Upper (oddPrimorial 14) 246 99 :=
  upper_step 13 43 246 99 0
    (by decide) prime_13 upper_13_246 lower_13_5

theorem upper_15_246 : Upper (oddPrimorial 15) 246 99 :=
  upper_step 14 47 246 99 0
    (by decide) prime_14 upper_14_246 lower_14_5

theorem upper_16_246 : Upper (oddPrimorial 16) 246 99 :=
  upper_step 15 53 246 99 0
    (by decide) prime_15 upper_15_246 lower_15_4

theorem upper_17_246 : Upper (oddPrimorial 17) 246 99 :=
  upper_step 16 59 246 99 0
    (by decide) prime_16 upper_16_246 lower_16_4

theorem upper_18_246 : Upper (oddPrimorial 18) 246 99 :=
  upper_step 17 61 246 99 0
    (by decide) prime_17 upper_17_246 lower_17_4

theorem upper_19_246 : Upper (oddPrimorial 19) 246 99 :=
  upper_step 18 67 246 99 0
    (by decide) prime_18 upper_18_246 lower_18_3

theorem upper_20_246 : Upper (oddPrimorial 20) 246 99 :=
  upper_step 19 71 246 99 0
    (by decide) prime_19 upper_19_246 lower_19_3

theorem upper_21_246 : Upper (oddPrimorial 21) 246 99 :=
  upper_step 20 73 246 99 0
    (by decide) prime_20 upper_20_246 lower_20_3

theorem upper_22_246 : Upper (oddPrimorial 22) 246 99 :=
  upper_step 21 79 246 99 0
    (by decide) prime_21 upper_21_246 lower_21_3

theorem lower_22_2 : Lower (oddPrimorial 22) 2 0 :=
  lower_trivial _ _

theorem upper_23_246 : Upper (oddPrimorial 23) 246 99 :=
  upper_step 22 83 246 99 0
    (by decide) prime_22 upper_22_246 lower_22_2

theorem upper_24_246 : Upper (oddPrimorial 24) 246 99 :=
  upper_step 23 89 246 99 0
    (by decide) prime_23 upper_23_246 lower_23_2

theorem upper_25_246 : Upper (oddPrimorial 25) 246 99 :=
  upper_step 24 97 246 99 0
    (by decide) prime_24 upper_24_246 lower_24_2

theorem upper_26_246 : Upper (oddPrimorial 26) 246 99 :=
  upper_step 25 101 246 99 0
    (by decide) prime_25 upper_25_246 lower_25_2

theorem upper_27_246 : Upper (oddPrimorial 27) 246 99 :=
  upper_step 26 103 246 99 0
    (by decide) prime_26 upper_26_246 lower_26_2

theorem upper_28_246 : Upper (oddPrimorial 28) 246 99 :=
  upper_step 27 107 246 99 0
    (by decide) prime_27 upper_27_246 lower_27_2

theorem upper_29_246 : Upper (oddPrimorial 29) 246 99 :=
  upper_step 28 109 246 99 0
    (by decide) prime_28 upper_28_246 lower_28_2

theorem upper_30_246 : Upper (oddPrimorial 30) 246 99 :=
  upper_step 29 113 246 99 0
    (by decide) prime_29 upper_29_246 lower_29_2

theorem upper_31_246 : Upper (oddPrimorial 31) 246 99 :=
  upper_step 30 127 246 99 0
    (by decide) prime_30 upper_30_246 lower_30_1

theorem upper_32_246 : Upper (oddPrimorial 32) 246 99 :=
  upper_step 31 131 246 99 0
    (by decide) prime_31 upper_31_246 lower_31_1

theorem upper_33_246 : Upper (oddPrimorial 33) 246 99 :=
  upper_step 32 137 246 99 0
    (by decide) prime_32 upper_32_246 lower_32_1

end JacobsthalH434
