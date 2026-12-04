import H434.Sieve10


namespace JacobsthalH434
open JacobsthalFormal

theorem upper_34_246 : Upper (oddPrimorial 34) 246 99 :=
  upper_step 33 139 246 99 0
    (by decide) prime_33 upper_33_246 lower_33_1

theorem upper_35_246 : Upper (oddPrimorial 35) 246 99 :=
  upper_step 34 149 246 99 0
    (by decide) prime_34 upper_34_246 lower_34_1

theorem upper_36_246 : Upper (oddPrimorial 36) 246 99 :=
  upper_step 35 151 246 99 0
    (by decide) prime_35 upper_35_246 lower_35_1

theorem upper_37_246 : Upper (oddPrimorial 37) 246 99 :=
  upper_step 36 157 246 99 0
    (by decide) prime_36 upper_36_246 lower_36_1

theorem upper_38_246 : Upper (oddPrimorial 38) 246 99 :=
  upper_step 37 163 246 99 0
    (by decide) prime_37 upper_37_246 lower_37_1

theorem upper_39_246 : Upper (oddPrimorial 39) 246 99 :=
  upper_step 38 167 246 99 0
    (by decide) prime_38 upper_38_246 lower_38_1

theorem upper_40_246 : Upper (oddPrimorial 40) 246 99 :=
  upper_step 39 173 246 99 0
    (by decide) prime_39 upper_39_246 lower_39_1

theorem upper_41_246 : Upper (oddPrimorial 41) 246 99 :=
  upper_step 40 179 246 99 0
    (by decide) prime_40 upper_40_246 lower_40_1

theorem upper_42_246 : Upper (oddPrimorial 42) 246 99 :=
  upper_step 41 181 246 99 0
    (by decide) prime_41 upper_41_246 lower_41_1

theorem upper_43_246 : Upper (oddPrimorial 43) 246 99 :=
  upper_step 42 191 246 99 0
    (by decide) prime_42 upper_42_246 lower_42_1

theorem upper_44_246 : Upper (oddPrimorial 44) 246 99 :=
  upper_step 43 193 246 99 0
    (by decide) prime_43 upper_43_246 lower_43_1

theorem upper_45_246 : Upper (oddPrimorial 45) 246 99 :=
  upper_step 44 197 246 99 0
    (by decide) prime_44 upper_44_246 lower_44_1

theorem upper_46_246 : Upper (oddPrimorial 46) 246 99 :=
  upper_step 45 199 246 99 0
    (by decide) prime_45 upper_45_246 lower_45_1

theorem upper_47_246 : Upper (oddPrimorial 47) 246 99 :=
  upper_step 46 211 246 99 0
    (by decide) prime_46 upper_46_246 lower_46_1

theorem upper_48_246 : Upper (oddPrimorial 48) 246 99 :=
  upper_step 47 223 246 99 0
    (by decide) prime_47 upper_47_246 lower_47_1

theorem upper_49_246 : Upper (oddPrimorial 49) 246 99 :=
  upper_step 48 227 246 99 0
    (by decide) prime_48 upper_48_246 lower_48_1

theorem upper_50_246 : Upper (oddPrimorial 50) 246 99 :=
  upper_step 49 229 246 99 0
    (by decide) prime_49 upper_49_246 lower_49_1

theorem upper_51_246 : Upper (oddPrimorial 51) 246 99 :=
  upper_step 50 233 246 99 0
    (by decide) prime_50 upper_50_246 lower_50_1

theorem upper_52_246 : Upper (oddPrimorial 52) 246 99 :=
  upper_step 51 239 246 99 0
    (by decide) prime_51 upper_51_246 lower_51_1

theorem upper_53_246 : Upper (oddPrimorial 53) 246 99 :=
  upper_step 52 241 246 99 0
    (by decide) prime_52 upper_52_246 lower_52_1

theorem upper_70_246 : Upper (oddPrimorial 70) 246 99 :=
  upper_divisor_mono (oddPrimorial_dvd (show 53 ≤ 70 by decide)) upper_53_246

theorem lower_71_86553 : Lower (oddPrimorial 71) 86553 11818 :=
  lower_step 70 353 86553 11917 99
    (by decide) prime_70 lower_70_86553 upper_70_246

theorem upper_6_242 : Upper (oddPrimorial 6) 242 99 :=
  upper_base 242 99 wheel_upper_242

theorem upper_7_242 : Upper (oddPrimorial 7) 242 98 :=
  upper_step 6 17 242 99 1
    (by decide) prime_6 upper_6_242 lower_6_14

theorem upper_8_242 : Upper (oddPrimorial 8) 242 98 :=
  upper_step 7 19 242 98 0
    (by decide) prime_7 upper_7_242 lower_7_12

theorem upper_9_242 : Upper (oddPrimorial 9) 242 98 :=
  upper_step 8 23 242 98 0
    (by decide) prime_8 upper_8_242 lower_8_10

theorem upper_10_242 : Upper (oddPrimorial 10) 242 98 :=
  upper_step 9 29 242 98 0
    (by decide) prime_9 upper_9_242 lower_9_8

theorem upper_11_242 : Upper (oddPrimorial 11) 242 98 :=
  upper_step 10 31 242 98 0
    (by decide) prime_10 upper_10_242 lower_10_7

theorem upper_12_242 : Upper (oddPrimorial 12) 242 98 :=
  upper_step 11 37 242 98 0
    (by decide) prime_11 upper_11_242 lower_11_6

theorem lower_12_5 : Lower (oddPrimorial 12) 5 0 :=
  lower_trivial _ _

theorem upper_13_242 : Upper (oddPrimorial 13) 242 98 :=
  upper_step 12 41 242 98 0
    (by decide) prime_12 upper_12_242 lower_12_5

theorem upper_14_242 : Upper (oddPrimorial 14) 242 98 :=
  upper_step 13 43 242 98 0
    (by decide) prime_13 upper_13_242 lower_13_5

theorem upper_15_242 : Upper (oddPrimorial 15) 242 98 :=
  upper_step 14 47 242 98 0
    (by decide) prime_14 upper_14_242 lower_14_5

theorem upper_16_242 : Upper (oddPrimorial 16) 242 98 :=
  upper_step 15 53 242 98 0
    (by decide) prime_15 upper_15_242 lower_15_4

theorem upper_17_242 : Upper (oddPrimorial 17) 242 98 :=
  upper_step 16 59 242 98 0
    (by decide) prime_16 upper_16_242 lower_16_4

theorem lower_17_3 : Lower (oddPrimorial 17) 3 0 :=
  lower_trivial _ _

theorem upper_18_242 : Upper (oddPrimorial 18) 242 98 :=
  upper_step 17 61 242 98 0
    (by decide) prime_17 upper_17_242 lower_17_3

theorem upper_19_242 : Upper (oddPrimorial 19) 242 98 :=
  upper_step 18 67 242 98 0
    (by decide) prime_18 upper_18_242 lower_18_3

theorem upper_20_242 : Upper (oddPrimorial 20) 242 98 :=
  upper_step 19 71 242 98 0
    (by decide) prime_19 upper_19_242 lower_19_3

theorem upper_21_242 : Upper (oddPrimorial 21) 242 98 :=
  upper_step 20 73 242 98 0
    (by decide) prime_20 upper_20_242 lower_20_3

theorem upper_22_242 : Upper (oddPrimorial 22) 242 98 :=
  upper_step 21 79 242 98 0
    (by decide) prime_21 upper_21_242 lower_21_3

theorem upper_23_242 : Upper (oddPrimorial 23) 242 98 :=
  upper_step 22 83 242 98 0
    (by decide) prime_22 upper_22_242 lower_22_2

theorem upper_24_242 : Upper (oddPrimorial 24) 242 98 :=
  upper_step 23 89 242 98 0
    (by decide) prime_23 upper_23_242 lower_23_2

theorem upper_25_242 : Upper (oddPrimorial 25) 242 98 :=
  upper_step 24 97 242 98 0
    (by decide) prime_24 upper_24_242 lower_24_2

theorem upper_26_242 : Upper (oddPrimorial 26) 242 98 :=
  upper_step 25 101 242 98 0
    (by decide) prime_25 upper_25_242 lower_25_2

theorem upper_27_242 : Upper (oddPrimorial 27) 242 98 :=
  upper_step 26 103 242 98 0
    (by decide) prime_26 upper_26_242 lower_26_2

theorem upper_28_242 : Upper (oddPrimorial 28) 242 98 :=
  upper_step 27 107 242 98 0
    (by decide) prime_27 upper_27_242 lower_27_2

theorem upper_29_242 : Upper (oddPrimorial 29) 242 98 :=
  upper_step 28 109 242 98 0
    (by decide) prime_28 upper_28_242 lower_28_2

theorem upper_30_242 : Upper (oddPrimorial 30) 242 98 :=
  upper_step 29 113 242 98 0
    (by decide) prime_29 upper_29_242 lower_29_2

theorem upper_31_242 : Upper (oddPrimorial 31) 242 98 :=
  upper_step 30 127 242 98 0
    (by decide) prime_30 upper_30_242 lower_30_1

theorem upper_32_242 : Upper (oddPrimorial 32) 242 98 :=
  upper_step 31 131 242 98 0
    (by decide) prime_31 upper_31_242 lower_31_1

theorem upper_33_242 : Upper (oddPrimorial 33) 242 98 :=
  upper_step 32 137 242 98 0
    (by decide) prime_32 upper_32_242 lower_32_1

theorem upper_34_242 : Upper (oddPrimorial 34) 242 98 :=
  upper_step 33 139 242 98 0
    (by decide) prime_33 upper_33_242 lower_33_1

theorem upper_35_242 : Upper (oddPrimorial 35) 242 98 :=
  upper_step 34 149 242 98 0
    (by decide) prime_34 upper_34_242 lower_34_1

theorem upper_36_242 : Upper (oddPrimorial 36) 242 98 :=
  upper_step 35 151 242 98 0
    (by decide) prime_35 upper_35_242 lower_35_1

theorem upper_37_242 : Upper (oddPrimorial 37) 242 98 :=
  upper_step 36 157 242 98 0
    (by decide) prime_36 upper_36_242 lower_36_1

theorem upper_38_242 : Upper (oddPrimorial 38) 242 98 :=
  upper_step 37 163 242 98 0
    (by decide) prime_37 upper_37_242 lower_37_1

theorem upper_39_242 : Upper (oddPrimorial 39) 242 98 :=
  upper_step 38 167 242 98 0
    (by decide) prime_38 upper_38_242 lower_38_1

theorem upper_40_242 : Upper (oddPrimorial 40) 242 98 :=
  upper_step 39 173 242 98 0
    (by decide) prime_39 upper_39_242 lower_39_1

theorem upper_41_242 : Upper (oddPrimorial 41) 242 98 :=
  upper_step 40 179 242 98 0
    (by decide) prime_40 upper_40_242 lower_40_1

theorem upper_42_242 : Upper (oddPrimorial 42) 242 98 :=
  upper_step 41 181 242 98 0
    (by decide) prime_41 upper_41_242 lower_41_1

theorem upper_43_242 : Upper (oddPrimorial 43) 242 98 :=
  upper_step 42 191 242 98 0
    (by decide) prime_42 upper_42_242 lower_42_1

theorem upper_44_242 : Upper (oddPrimorial 44) 242 98 :=
  upper_step 43 193 242 98 0
    (by decide) prime_43 upper_43_242 lower_43_1

theorem upper_45_242 : Upper (oddPrimorial 45) 242 98 :=
  upper_step 44 197 242 98 0
    (by decide) prime_44 upper_44_242 lower_44_1

theorem upper_46_242 : Upper (oddPrimorial 46) 242 98 :=
  upper_step 45 199 242 98 0
    (by decide) prime_45 upper_45_242 lower_45_1

theorem upper_47_242 : Upper (oddPrimorial 47) 242 98 :=
  upper_step 46 211 242 98 0
    (by decide) prime_46 upper_46_242 lower_46_1

theorem upper_48_242 : Upper (oddPrimorial 48) 242 98 :=
  upper_step 47 223 242 98 0
    (by decide) prime_47 upper_47_242 lower_47_1

theorem upper_49_242 : Upper (oddPrimorial 49) 242 98 :=
  upper_step 48 227 242 98 0
    (by decide) prime_48 upper_48_242 lower_48_1

theorem upper_50_242 : Upper (oddPrimorial 50) 242 98 :=
  upper_step 49 229 242 98 0
    (by decide) prime_49 upper_49_242 lower_49_1

theorem upper_51_242 : Upper (oddPrimorial 51) 242 98 :=
  upper_step 50 233 242 98 0
    (by decide) prime_50 upper_50_242 lower_50_1

theorem upper_52_242 : Upper (oddPrimorial 52) 242 98 :=
  upper_step 51 239 242 98 0
    (by decide) prime_51 upper_51_242 lower_51_1

theorem upper_53_242 : Upper (oddPrimorial 53) 242 98 :=
  upper_step 52 241 242 98 0
    (by decide) prime_52 upper_52_242 lower_52_1

theorem upper_71_242 : Upper (oddPrimorial 71) 242 98 :=
  upper_divisor_mono (oddPrimorial_dvd (show 53 ≤ 71 by decide)) upper_53_242

theorem lower_72_86553 : Lower (oddPrimorial 72) 86553 11720 :=
  lower_step 71 359 86553 11818 98
    (by decide) prime_71 lower_71_86553 upper_71_242

theorem upper_6_236 : Upper (oddPrimorial 6) 236 96 :=
  upper_base 236 96 wheel_upper_236

theorem upper_7_236 : Upper (oddPrimorial 7) 236 94 :=
  upper_step 6 17 236 96 2
    (by decide) prime_6 upper_6_236 lower_6_13

theorem upper_8_236 : Upper (oddPrimorial 8) 236 94 :=
  upper_step 7 19 236 94 0
    (by decide) prime_7 upper_7_236 lower_7_12

theorem upper_9_236 : Upper (oddPrimorial 9) 236 94 :=
  upper_step 8 23 236 94 0
    (by decide) prime_8 upper_8_236 lower_8_10

theorem upper_10_236 : Upper (oddPrimorial 10) 236 94 :=
  upper_step 9 29 236 94 0
    (by decide) prime_9 upper_9_236 lower_9_8

theorem upper_11_236 : Upper (oddPrimorial 11) 236 94 :=
  upper_step 10 31 236 94 0
    (by decide) prime_10 upper_10_236 lower_10_7

theorem upper_12_236 : Upper (oddPrimorial 12) 236 94 :=
  upper_step 11 37 236 94 0
    (by decide) prime_11 upper_11_236 lower_11_6

theorem upper_13_236 : Upper (oddPrimorial 13) 236 94 :=
  upper_step 12 41 236 94 0
    (by decide) prime_12 upper_12_236 lower_12_5

theorem upper_14_236 : Upper (oddPrimorial 14) 236 94 :=
  upper_step 13 43 236 94 0
    (by decide) prime_13 upper_13_236 lower_13_5

theorem upper_15_236 : Upper (oddPrimorial 15) 236 94 :=
  upper_step 14 47 236 94 0
    (by decide) prime_14 upper_14_236 lower_14_5

theorem upper_16_236 : Upper (oddPrimorial 16) 236 94 :=
  upper_step 15 53 236 94 0
    (by decide) prime_15 upper_15_236 lower_15_4

theorem upper_17_236 : Upper (oddPrimorial 17) 236 94 :=
  upper_step 16 59 236 94 0
    (by decide) prime_16 upper_16_236 lower_16_4

theorem upper_18_236 : Upper (oddPrimorial 18) 236 94 :=
  upper_step 17 61 236 94 0
    (by decide) prime_17 upper_17_236 lower_17_3

theorem upper_19_236 : Upper (oddPrimorial 19) 236 94 :=
  upper_step 18 67 236 94 0
    (by decide) prime_18 upper_18_236 lower_18_3

theorem upper_20_236 : Upper (oddPrimorial 20) 236 94 :=
  upper_step 19 71 236 94 0
    (by decide) prime_19 upper_19_236 lower_19_3

theorem upper_21_236 : Upper (oddPrimorial 21) 236 94 :=
  upper_step 20 73 236 94 0
    (by decide) prime_20 upper_20_236 lower_20_3

theorem lower_21_2 : Lower (oddPrimorial 21) 2 0 :=
  lower_trivial _ _

theorem upper_22_236 : Upper (oddPrimorial 22) 236 94 :=
  upper_step 21 79 236 94 0
    (by decide) prime_21 upper_21_236 lower_21_2

theorem upper_23_236 : Upper (oddPrimorial 23) 236 94 :=
  upper_step 22 83 236 94 0
    (by decide) prime_22 upper_22_236 lower_22_2

theorem upper_24_236 : Upper (oddPrimorial 24) 236 94 :=
  upper_step 23 89 236 94 0
    (by decide) prime_23 upper_23_236 lower_23_2

theorem upper_25_236 : Upper (oddPrimorial 25) 236 94 :=
  upper_step 24 97 236 94 0
    (by decide) prime_24 upper_24_236 lower_24_2

theorem upper_26_236 : Upper (oddPrimorial 26) 236 94 :=
  upper_step 25 101 236 94 0
    (by decide) prime_25 upper_25_236 lower_25_2

theorem upper_27_236 : Upper (oddPrimorial 27) 236 94 :=
  upper_step 26 103 236 94 0
    (by decide) prime_26 upper_26_236 lower_26_2

theorem upper_28_236 : Upper (oddPrimorial 28) 236 94 :=
  upper_step 27 107 236 94 0
    (by decide) prime_27 upper_27_236 lower_27_2

theorem upper_29_236 : Upper (oddPrimorial 29) 236 94 :=
  upper_step 28 109 236 94 0
    (by decide) prime_28 upper_28_236 lower_28_2

theorem upper_30_236 : Upper (oddPrimorial 30) 236 94 :=
  upper_step 29 113 236 94 0
    (by decide) prime_29 upper_29_236 lower_29_2

theorem upper_31_236 : Upper (oddPrimorial 31) 236 94 :=
  upper_step 30 127 236 94 0
    (by decide) prime_30 upper_30_236 lower_30_1

theorem upper_32_236 : Upper (oddPrimorial 32) 236 94 :=
  upper_step 31 131 236 94 0
    (by decide) prime_31 upper_31_236 lower_31_1

theorem upper_33_236 : Upper (oddPrimorial 33) 236 94 :=
  upper_step 32 137 236 94 0
    (by decide) prime_32 upper_32_236 lower_32_1

theorem upper_34_236 : Upper (oddPrimorial 34) 236 94 :=
  upper_step 33 139 236 94 0
    (by decide) prime_33 upper_33_236 lower_33_1

theorem upper_35_236 : Upper (oddPrimorial 35) 236 94 :=
  upper_step 34 149 236 94 0
    (by decide) prime_34 upper_34_236 lower_34_1

theorem upper_36_236 : Upper (oddPrimorial 36) 236 94 :=
  upper_step 35 151 236 94 0
    (by decide) prime_35 upper_35_236 lower_35_1

theorem upper_37_236 : Upper (oddPrimorial 37) 236 94 :=
  upper_step 36 157 236 94 0
    (by decide) prime_36 upper_36_236 lower_36_1

theorem upper_38_236 : Upper (oddPrimorial 38) 236 94 :=
  upper_step 37 163 236 94 0
    (by decide) prime_37 upper_37_236 lower_37_1

theorem upper_39_236 : Upper (oddPrimorial 39) 236 94 :=
  upper_step 38 167 236 94 0
    (by decide) prime_38 upper_38_236 lower_38_1

theorem upper_40_236 : Upper (oddPrimorial 40) 236 94 :=
  upper_step 39 173 236 94 0
    (by decide) prime_39 upper_39_236 lower_39_1

theorem upper_41_236 : Upper (oddPrimorial 41) 236 94 :=
  upper_step 40 179 236 94 0
    (by decide) prime_40 upper_40_236 lower_40_1

theorem upper_42_236 : Upper (oddPrimorial 42) 236 94 :=
  upper_step 41 181 236 94 0
    (by decide) prime_41 upper_41_236 lower_41_1

theorem upper_43_236 : Upper (oddPrimorial 43) 236 94 :=
  upper_step 42 191 236 94 0
    (by decide) prime_42 upper_42_236 lower_42_1

theorem upper_44_236 : Upper (oddPrimorial 44) 236 94 :=
  upper_step 43 193 236 94 0
    (by decide) prime_43 upper_43_236 lower_43_1

theorem upper_45_236 : Upper (oddPrimorial 45) 236 94 :=
  upper_step 44 197 236 94 0
    (by decide) prime_44 upper_44_236 lower_44_1

theorem upper_46_236 : Upper (oddPrimorial 46) 236 94 :=
  upper_step 45 199 236 94 0
    (by decide) prime_45 upper_45_236 lower_45_1

theorem upper_47_236 : Upper (oddPrimorial 47) 236 94 :=
  upper_step 46 211 236 94 0
    (by decide) prime_46 upper_46_236 lower_46_1

theorem upper_48_236 : Upper (oddPrimorial 48) 236 94 :=
  upper_step 47 223 236 94 0
    (by decide) prime_47 upper_47_236 lower_47_1

theorem upper_49_236 : Upper (oddPrimorial 49) 236 94 :=
  upper_step 48 227 236 94 0
    (by decide) prime_48 upper_48_236 lower_48_1

theorem upper_50_236 : Upper (oddPrimorial 50) 236 94 :=
  upper_step 49 229 236 94 0
    (by decide) prime_49 upper_49_236 lower_49_1

theorem upper_51_236 : Upper (oddPrimorial 51) 236 94 :=
  upper_step 50 233 236 94 0
    (by decide) prime_50 upper_50_236 lower_50_1

theorem upper_72_236 : Upper (oddPrimorial 72) 236 94 :=
  upper_divisor_mono (oddPrimorial_dvd (show 51 ≤ 72 by decide)) upper_51_236

theorem lower_73_86553 : Lower (oddPrimorial 73) 86553 11626 :=
  lower_step 72 367 86553 11720 94
    (by decide) prime_72 lower_72_86553 upper_72_236

theorem upper_6_233 : Upper (oddPrimorial 6) 233 94 :=
  upper_base 233 94 wheel_upper_233

theorem upper_7_233 : Upper (oddPrimorial 7) 233 92 :=
  upper_step 6 17 233 94 2
    (by decide) prime_6 upper_6_233 lower_6_13

theorem upper_8_233 : Upper (oddPrimorial 8) 233 92 :=
  upper_step 7 19 233 92 0
    (by decide) prime_7 upper_7_233 lower_7_12

theorem upper_9_233 : Upper (oddPrimorial 9) 233 92 :=
  upper_step 8 23 233 92 0
    (by decide) prime_8 upper_8_233 lower_8_10

theorem upper_10_233 : Upper (oddPrimorial 10) 233 92 :=
  upper_step 9 29 233 92 0
    (by decide) prime_9 upper_9_233 lower_9_8

theorem upper_11_233 : Upper (oddPrimorial 11) 233 92 :=
  upper_step 10 31 233 92 0
    (by decide) prime_10 upper_10_233 lower_10_7

theorem upper_12_233 : Upper (oddPrimorial 12) 233 92 :=
  upper_step 11 37 233 92 0
    (by decide) prime_11 upper_11_233 lower_11_6

theorem upper_13_233 : Upper (oddPrimorial 13) 233 92 :=
  upper_step 12 41 233 92 0
    (by decide) prime_12 upper_12_233 lower_12_5

theorem upper_14_233 : Upper (oddPrimorial 14) 233 92 :=
  upper_step 13 43 233 92 0
    (by decide) prime_13 upper_13_233 lower_13_5

theorem lower_14_4 : Lower (oddPrimorial 14) 4 0 :=
  lower_trivial _ _

theorem upper_15_233 : Upper (oddPrimorial 15) 233 92 :=
  upper_step 14 47 233 92 0
    (by decide) prime_14 upper_14_233 lower_14_4

theorem upper_16_233 : Upper (oddPrimorial 16) 233 92 :=
  upper_step 15 53 233 92 0
    (by decide) prime_15 upper_15_233 lower_15_4

theorem lower_16_3 : Lower (oddPrimorial 16) 3 0 :=
  lower_trivial _ _

theorem upper_17_233 : Upper (oddPrimorial 17) 233 92 :=
  upper_step 16 59 233 92 0
    (by decide) prime_16 upper_16_233 lower_16_3

theorem upper_18_233 : Upper (oddPrimorial 18) 233 92 :=
  upper_step 17 61 233 92 0
    (by decide) prime_17 upper_17_233 lower_17_3

theorem upper_19_233 : Upper (oddPrimorial 19) 233 92 :=
  upper_step 18 67 233 92 0
    (by decide) prime_18 upper_18_233 lower_18_3

theorem upper_20_233 : Upper (oddPrimorial 20) 233 92 :=
  upper_step 19 71 233 92 0
    (by decide) prime_19 upper_19_233 lower_19_3

theorem upper_21_233 : Upper (oddPrimorial 21) 233 92 :=
  upper_step 20 73 233 92 0
    (by decide) prime_20 upper_20_233 lower_20_3

theorem upper_22_233 : Upper (oddPrimorial 22) 233 92 :=
  upper_step 21 79 233 92 0
    (by decide) prime_21 upper_21_233 lower_21_2

theorem upper_23_233 : Upper (oddPrimorial 23) 233 92 :=
  upper_step 22 83 233 92 0
    (by decide) prime_22 upper_22_233 lower_22_2

theorem upper_24_233 : Upper (oddPrimorial 24) 233 92 :=
  upper_step 23 89 233 92 0
    (by decide) prime_23 upper_23_233 lower_23_2

theorem upper_25_233 : Upper (oddPrimorial 25) 233 92 :=
  upper_step 24 97 233 92 0
    (by decide) prime_24 upper_24_233 lower_24_2

theorem upper_26_233 : Upper (oddPrimorial 26) 233 92 :=
  upper_step 25 101 233 92 0
    (by decide) prime_25 upper_25_233 lower_25_2

theorem upper_27_233 : Upper (oddPrimorial 27) 233 92 :=
  upper_step 26 103 233 92 0
    (by decide) prime_26 upper_26_233 lower_26_2

theorem upper_28_233 : Upper (oddPrimorial 28) 233 92 :=
  upper_step 27 107 233 92 0
    (by decide) prime_27 upper_27_233 lower_27_2

theorem upper_29_233 : Upper (oddPrimorial 29) 233 92 :=
  upper_step 28 109 233 92 0
    (by decide) prime_28 upper_28_233 lower_28_2

theorem upper_30_233 : Upper (oddPrimorial 30) 233 92 :=
  upper_step 29 113 233 92 0
    (by decide) prime_29 upper_29_233 lower_29_2

theorem upper_31_233 : Upper (oddPrimorial 31) 233 92 :=
  upper_step 30 127 233 92 0
    (by decide) prime_30 upper_30_233 lower_30_1

theorem upper_32_233 : Upper (oddPrimorial 32) 233 92 :=
  upper_step 31 131 233 92 0
    (by decide) prime_31 upper_31_233 lower_31_1

theorem upper_33_233 : Upper (oddPrimorial 33) 233 92 :=
  upper_step 32 137 233 92 0
    (by decide) prime_32 upper_32_233 lower_32_1

theorem upper_34_233 : Upper (oddPrimorial 34) 233 92 :=
  upper_step 33 139 233 92 0
    (by decide) prime_33 upper_33_233 lower_33_1

theorem upper_35_233 : Upper (oddPrimorial 35) 233 92 :=
  upper_step 34 149 233 92 0
    (by decide) prime_34 upper_34_233 lower_34_1

theorem upper_36_233 : Upper (oddPrimorial 36) 233 92 :=
  upper_step 35 151 233 92 0
    (by decide) prime_35 upper_35_233 lower_35_1

theorem upper_37_233 : Upper (oddPrimorial 37) 233 92 :=
  upper_step 36 157 233 92 0
    (by decide) prime_36 upper_36_233 lower_36_1

theorem upper_38_233 : Upper (oddPrimorial 38) 233 92 :=
  upper_step 37 163 233 92 0
    (by decide) prime_37 upper_37_233 lower_37_1

theorem upper_39_233 : Upper (oddPrimorial 39) 233 92 :=
  upper_step 38 167 233 92 0
    (by decide) prime_38 upper_38_233 lower_38_1

theorem upper_40_233 : Upper (oddPrimorial 40) 233 92 :=
  upper_step 39 173 233 92 0
    (by decide) prime_39 upper_39_233 lower_39_1

theorem upper_41_233 : Upper (oddPrimorial 41) 233 92 :=
  upper_step 40 179 233 92 0
    (by decide) prime_40 upper_40_233 lower_40_1

theorem upper_42_233 : Upper (oddPrimorial 42) 233 92 :=
  upper_step 41 181 233 92 0
    (by decide) prime_41 upper_41_233 lower_41_1

theorem upper_43_233 : Upper (oddPrimorial 43) 233 92 :=
  upper_step 42 191 233 92 0
    (by decide) prime_42 upper_42_233 lower_42_1

theorem upper_44_233 : Upper (oddPrimorial 44) 233 92 :=
  upper_step 43 193 233 92 0
    (by decide) prime_43 upper_43_233 lower_43_1

theorem upper_45_233 : Upper (oddPrimorial 45) 233 92 :=
  upper_step 44 197 233 92 0
    (by decide) prime_44 upper_44_233 lower_44_1

theorem upper_46_233 : Upper (oddPrimorial 46) 233 92 :=
  upper_step 45 199 233 92 0
    (by decide) prime_45 upper_45_233 lower_45_1

theorem upper_47_233 : Upper (oddPrimorial 47) 233 92 :=
  upper_step 46 211 233 92 0
    (by decide) prime_46 upper_46_233 lower_46_1

theorem upper_48_233 : Upper (oddPrimorial 48) 233 92 :=
  upper_step 47 223 233 92 0
    (by decide) prime_47 upper_47_233 lower_47_1

theorem upper_49_233 : Upper (oddPrimorial 49) 233 92 :=
  upper_step 48 227 233 92 0
    (by decide) prime_48 upper_48_233 lower_48_1

theorem upper_50_233 : Upper (oddPrimorial 50) 233 92 :=
  upper_step 49 229 233 92 0
    (by decide) prime_49 upper_49_233 lower_49_1

theorem upper_51_233 : Upper (oddPrimorial 51) 233 92 :=
  upper_step 50 233 233 92 0
    (by decide) prime_50 upper_50_233 lower_50_1

theorem upper_73_233 : Upper (oddPrimorial 73) 233 92 :=
  upper_divisor_mono (oddPrimorial_dvd (show 51 ≤ 73 by decide)) upper_51_233

theorem lower_74_86553 : Lower (oddPrimorial 74) 86553 11534 :=
  lower_step 73 373 86553 11626 92
    (by decide) prime_73 lower_73_86553 upper_73_233

theorem upper_6_229 : Upper (oddPrimorial 6) 229 94 :=
  upper_base 229 94 wheel_upper_229

theorem upper_7_229 : Upper (oddPrimorial 7) 229 92 :=
  upper_step 6 17 229 94 2
    (by decide) prime_6 upper_6_229 lower_6_13

theorem upper_8_229 : Upper (oddPrimorial 8) 229 92 :=
  upper_step 7 19 229 92 0
    (by decide) prime_7 upper_7_229 lower_7_12

theorem lower_8_9 : Lower (oddPrimorial 8) 9 0 :=
  lower_trivial _ _

theorem upper_9_229 : Upper (oddPrimorial 9) 229 92 :=
  upper_step 8 23 229 92 0
    (by decide) prime_8 upper_8_229 lower_8_9

theorem lower_9_7 : Lower (oddPrimorial 9) 7 0 :=
  lower_trivial _ _

theorem upper_10_229 : Upper (oddPrimorial 10) 229 92 :=
  upper_step 9 29 229 92 0
    (by decide) prime_9 upper_9_229 lower_9_7

theorem upper_11_229 : Upper (oddPrimorial 11) 229 92 :=
  upper_step 10 31 229 92 0
    (by decide) prime_10 upper_10_229 lower_10_7

theorem upper_12_229 : Upper (oddPrimorial 12) 229 92 :=
  upper_step 11 37 229 92 0
    (by decide) prime_11 upper_11_229 lower_11_6

theorem upper_13_229 : Upper (oddPrimorial 13) 229 92 :=
  upper_step 12 41 229 92 0
    (by decide) prime_12 upper_12_229 lower_12_5

theorem upper_14_229 : Upper (oddPrimorial 14) 229 92 :=
  upper_step 13 43 229 92 0
    (by decide) prime_13 upper_13_229 lower_13_5

theorem upper_15_229 : Upper (oddPrimorial 15) 229 92 :=
  upper_step 14 47 229 92 0
    (by decide) prime_14 upper_14_229 lower_14_4

theorem upper_16_229 : Upper (oddPrimorial 16) 229 92 :=
  upper_step 15 53 229 92 0
    (by decide) prime_15 upper_15_229 lower_15_4

theorem upper_17_229 : Upper (oddPrimorial 17) 229 92 :=
  upper_step 16 59 229 92 0
    (by decide) prime_16 upper_16_229 lower_16_3

theorem upper_18_229 : Upper (oddPrimorial 18) 229 92 :=
  upper_step 17 61 229 92 0
    (by decide) prime_17 upper_17_229 lower_17_3

theorem upper_19_229 : Upper (oddPrimorial 19) 229 92 :=
  upper_step 18 67 229 92 0
    (by decide) prime_18 upper_18_229 lower_18_3

theorem upper_20_229 : Upper (oddPrimorial 20) 229 92 :=
  upper_step 19 71 229 92 0
    (by decide) prime_19 upper_19_229 lower_19_3

theorem upper_21_229 : Upper (oddPrimorial 21) 229 92 :=
  upper_step 20 73 229 92 0
    (by decide) prime_20 upper_20_229 lower_20_3

theorem upper_22_229 : Upper (oddPrimorial 22) 229 92 :=
  upper_step 21 79 229 92 0
    (by decide) prime_21 upper_21_229 lower_21_2

theorem upper_23_229 : Upper (oddPrimorial 23) 229 92 :=
  upper_step 22 83 229 92 0
    (by decide) prime_22 upper_22_229 lower_22_2

theorem upper_24_229 : Upper (oddPrimorial 24) 229 92 :=
  upper_step 23 89 229 92 0
    (by decide) prime_23 upper_23_229 lower_23_2

theorem upper_25_229 : Upper (oddPrimorial 25) 229 92 :=
  upper_step 24 97 229 92 0
    (by decide) prime_24 upper_24_229 lower_24_2

theorem upper_26_229 : Upper (oddPrimorial 26) 229 92 :=
  upper_step 25 101 229 92 0
    (by decide) prime_25 upper_25_229 lower_25_2

theorem upper_27_229 : Upper (oddPrimorial 27) 229 92 :=
  upper_step 26 103 229 92 0
    (by decide) prime_26 upper_26_229 lower_26_2

theorem upper_28_229 : Upper (oddPrimorial 28) 229 92 :=
  upper_step 27 107 229 92 0
    (by decide) prime_27 upper_27_229 lower_27_2

theorem upper_29_229 : Upper (oddPrimorial 29) 229 92 :=
  upper_step 28 109 229 92 0
    (by decide) prime_28 upper_28_229 lower_28_2

theorem upper_30_229 : Upper (oddPrimorial 30) 229 92 :=
  upper_step 29 113 229 92 0
    (by decide) prime_29 upper_29_229 lower_29_2

theorem upper_31_229 : Upper (oddPrimorial 31) 229 92 :=
  upper_step 30 127 229 92 0
    (by decide) prime_30 upper_30_229 lower_30_1

theorem upper_32_229 : Upper (oddPrimorial 32) 229 92 :=
  upper_step 31 131 229 92 0
    (by decide) prime_31 upper_31_229 lower_31_1

theorem upper_33_229 : Upper (oddPrimorial 33) 229 92 :=
  upper_step 32 137 229 92 0
    (by decide) prime_32 upper_32_229 lower_32_1

theorem upper_34_229 : Upper (oddPrimorial 34) 229 92 :=
  upper_step 33 139 229 92 0
    (by decide) prime_33 upper_33_229 lower_33_1

theorem upper_35_229 : Upper (oddPrimorial 35) 229 92 :=
  upper_step 34 149 229 92 0
    (by decide) prime_34 upper_34_229 lower_34_1

theorem upper_36_229 : Upper (oddPrimorial 36) 229 92 :=
  upper_step 35 151 229 92 0
    (by decide) prime_35 upper_35_229 lower_35_1

theorem upper_37_229 : Upper (oddPrimorial 37) 229 92 :=
  upper_step 36 157 229 92 0
    (by decide) prime_36 upper_36_229 lower_36_1

theorem upper_38_229 : Upper (oddPrimorial 38) 229 92 :=
  upper_step 37 163 229 92 0
    (by decide) prime_37 upper_37_229 lower_37_1

theorem upper_39_229 : Upper (oddPrimorial 39) 229 92 :=
  upper_step 38 167 229 92 0
    (by decide) prime_38 upper_38_229 lower_38_1

theorem upper_40_229 : Upper (oddPrimorial 40) 229 92 :=
  upper_step 39 173 229 92 0
    (by decide) prime_39 upper_39_229 lower_39_1

theorem upper_41_229 : Upper (oddPrimorial 41) 229 92 :=
  upper_step 40 179 229 92 0
    (by decide) prime_40 upper_40_229 lower_40_1

theorem upper_42_229 : Upper (oddPrimorial 42) 229 92 :=
  upper_step 41 181 229 92 0
    (by decide) prime_41 upper_41_229 lower_41_1

theorem upper_43_229 : Upper (oddPrimorial 43) 229 92 :=
  upper_step 42 191 229 92 0
    (by decide) prime_42 upper_42_229 lower_42_1

theorem upper_44_229 : Upper (oddPrimorial 44) 229 92 :=
  upper_step 43 193 229 92 0
    (by decide) prime_43 upper_43_229 lower_43_1

theorem upper_45_229 : Upper (oddPrimorial 45) 229 92 :=
  upper_step 44 197 229 92 0
    (by decide) prime_44 upper_44_229 lower_44_1

theorem upper_46_229 : Upper (oddPrimorial 46) 229 92 :=
  upper_step 45 199 229 92 0
    (by decide) prime_45 upper_45_229 lower_45_1

theorem upper_47_229 : Upper (oddPrimorial 47) 229 92 :=
  upper_step 46 211 229 92 0
    (by decide) prime_46 upper_46_229 lower_46_1

theorem upper_48_229 : Upper (oddPrimorial 48) 229 92 :=
  upper_step 47 223 229 92 0
    (by decide) prime_47 upper_47_229 lower_47_1

theorem upper_49_229 : Upper (oddPrimorial 49) 229 92 :=
  upper_step 48 227 229 92 0
    (by decide) prime_48 upper_48_229 lower_48_1

theorem upper_50_229 : Upper (oddPrimorial 50) 229 92 :=
  upper_step 49 229 229 92 0
    (by decide) prime_49 upper_49_229 lower_49_1

theorem upper_74_229 : Upper (oddPrimorial 74) 229 92 :=
  upper_divisor_mono (oddPrimorial_dvd (show 50 ≤ 74 by decide)) upper_50_229

theorem lower_75_86553 : Lower (oddPrimorial 75) 86553 11442 :=
  lower_step 74 379 86553 11534 92
    (by decide) prime_74 lower_74_86553 upper_74_229

theorem upper_6_226 : Upper (oddPrimorial 6) 226 93 :=
  upper_base 226 93 wheel_upper_226

theorem upper_7_226 : Upper (oddPrimorial 7) 226 91 :=
  upper_step 6 17 226 93 2
    (by decide) prime_6 upper_6_226 lower_6_13

theorem lower_7_11 : Lower (oddPrimorial 7) 11 0 :=
  lower_trivial _ _

theorem upper_8_226 : Upper (oddPrimorial 8) 226 91 :=
  upper_step 7 19 226 91 0
    (by decide) prime_7 upper_7_226 lower_7_11

theorem upper_9_226 : Upper (oddPrimorial 9) 226 91 :=
  upper_step 8 23 226 91 0
    (by decide) prime_8 upper_8_226 lower_8_9

theorem upper_10_226 : Upper (oddPrimorial 10) 226 91 :=
  upper_step 9 29 226 91 0
    (by decide) prime_9 upper_9_226 lower_9_7

theorem upper_11_226 : Upper (oddPrimorial 11) 226 91 :=
  upper_step 10 31 226 91 0
    (by decide) prime_10 upper_10_226 lower_10_7

theorem upper_12_226 : Upper (oddPrimorial 12) 226 91 :=
  upper_step 11 37 226 91 0
    (by decide) prime_11 upper_11_226 lower_11_6

theorem upper_13_226 : Upper (oddPrimorial 13) 226 91 :=
  upper_step 12 41 226 91 0
    (by decide) prime_12 upper_12_226 lower_12_5

theorem upper_14_226 : Upper (oddPrimorial 14) 226 91 :=
  upper_step 13 43 226 91 0
    (by decide) prime_13 upper_13_226 lower_13_5

theorem upper_15_226 : Upper (oddPrimorial 15) 226 91 :=
  upper_step 14 47 226 91 0
    (by decide) prime_14 upper_14_226 lower_14_4

theorem upper_16_226 : Upper (oddPrimorial 16) 226 91 :=
  upper_step 15 53 226 91 0
    (by decide) prime_15 upper_15_226 lower_15_4

theorem upper_17_226 : Upper (oddPrimorial 17) 226 91 :=
  upper_step 16 59 226 91 0
    (by decide) prime_16 upper_16_226 lower_16_3

theorem upper_18_226 : Upper (oddPrimorial 18) 226 91 :=
  upper_step 17 61 226 91 0
    (by decide) prime_17 upper_17_226 lower_17_3

theorem upper_19_226 : Upper (oddPrimorial 19) 226 91 :=
  upper_step 18 67 226 91 0
    (by decide) prime_18 upper_18_226 lower_18_3

theorem upper_20_226 : Upper (oddPrimorial 20) 226 91 :=
  upper_step 19 71 226 91 0
    (by decide) prime_19 upper_19_226 lower_19_3

theorem upper_21_226 : Upper (oddPrimorial 21) 226 91 :=
  upper_step 20 73 226 91 0
    (by decide) prime_20 upper_20_226 lower_20_3

theorem upper_22_226 : Upper (oddPrimorial 22) 226 91 :=
  upper_step 21 79 226 91 0
    (by decide) prime_21 upper_21_226 lower_21_2

theorem upper_23_226 : Upper (oddPrimorial 23) 226 91 :=
  upper_step 22 83 226 91 0
    (by decide) prime_22 upper_22_226 lower_22_2

theorem upper_24_226 : Upper (oddPrimorial 24) 226 91 :=
  upper_step 23 89 226 91 0
    (by decide) prime_23 upper_23_226 lower_23_2

theorem upper_25_226 : Upper (oddPrimorial 25) 226 91 :=
  upper_step 24 97 226 91 0
    (by decide) prime_24 upper_24_226 lower_24_2

theorem upper_26_226 : Upper (oddPrimorial 26) 226 91 :=
  upper_step 25 101 226 91 0
    (by decide) prime_25 upper_25_226 lower_25_2

theorem upper_27_226 : Upper (oddPrimorial 27) 226 91 :=
  upper_step 26 103 226 91 0
    (by decide) prime_26 upper_26_226 lower_26_2

theorem upper_28_226 : Upper (oddPrimorial 28) 226 91 :=
  upper_step 27 107 226 91 0
    (by decide) prime_27 upper_27_226 lower_27_2

theorem upper_29_226 : Upper (oddPrimorial 29) 226 91 :=
  upper_step 28 109 226 91 0
    (by decide) prime_28 upper_28_226 lower_28_2

theorem upper_30_226 : Upper (oddPrimorial 30) 226 91 :=
  upper_step 29 113 226 91 0
    (by decide) prime_29 upper_29_226 lower_29_2

theorem upper_31_226 : Upper (oddPrimorial 31) 226 91 :=
  upper_step 30 127 226 91 0
    (by decide) prime_30 upper_30_226 lower_30_1

theorem upper_32_226 : Upper (oddPrimorial 32) 226 91 :=
  upper_step 31 131 226 91 0
    (by decide) prime_31 upper_31_226 lower_31_1

end JacobsthalH434
