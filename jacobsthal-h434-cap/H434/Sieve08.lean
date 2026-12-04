import H434.Sieve07


namespace JacobsthalH434
open JacobsthalFormal

theorem upper_34_320 : Upper (oddPrimorial 34) 320 125 :=
  upper_step 33 139 320 125 0
    (by decide) prime_33 upper_33_320 lower_33_2

theorem upper_35_320 : Upper (oddPrimorial 35) 320 125 :=
  upper_step 34 149 320 125 0
    (by decide) prime_34 upper_34_320 lower_34_2

theorem upper_36_320 : Upper (oddPrimorial 36) 320 125 :=
  upper_step 35 151 320 125 0
    (by decide) prime_35 upper_35_320 lower_35_2

theorem upper_37_320 : Upper (oddPrimorial 37) 320 125 :=
  upper_step 36 157 320 125 0
    (by decide) prime_36 upper_36_320 lower_36_2

theorem upper_38_320 : Upper (oddPrimorial 38) 320 125 :=
  upper_step 37 163 320 125 0
    (by decide) prime_37 upper_37_320 lower_37_1

theorem upper_39_320 : Upper (oddPrimorial 39) 320 125 :=
  upper_step 38 167 320 125 0
    (by decide) prime_38 upper_38_320 lower_38_1

theorem upper_40_320 : Upper (oddPrimorial 40) 320 125 :=
  upper_step 39 173 320 125 0
    (by decide) prime_39 upper_39_320 lower_39_1

theorem upper_41_320 : Upper (oddPrimorial 41) 320 125 :=
  upper_step 40 179 320 125 0
    (by decide) prime_40 upper_40_320 lower_40_1

theorem upper_42_320 : Upper (oddPrimorial 42) 320 125 :=
  upper_step 41 181 320 125 0
    (by decide) prime_41 upper_41_320 lower_41_1

theorem upper_43_320 : Upper (oddPrimorial 43) 320 125 :=
  upper_step 42 191 320 125 0
    (by decide) prime_42 upper_42_320 lower_42_1

theorem upper_44_320 : Upper (oddPrimorial 44) 320 125 :=
  upper_step 43 193 320 125 0
    (by decide) prime_43 upper_43_320 lower_43_1

theorem upper_45_320 : Upper (oddPrimorial 45) 320 125 :=
  upper_step 44 197 320 125 0
    (by decide) prime_44 upper_44_320 lower_44_1

theorem upper_46_320 : Upper (oddPrimorial 46) 320 125 :=
  upper_step 45 199 320 125 0
    (by decide) prime_45 upper_45_320 lower_45_1

theorem upper_47_320 : Upper (oddPrimorial 47) 320 125 :=
  upper_step 46 211 320 125 0
    (by decide) prime_46 upper_46_320 lower_46_1

theorem upper_48_320 : Upper (oddPrimorial 48) 320 125 :=
  upper_step 47 223 320 125 0
    (by decide) prime_47 upper_47_320 lower_47_1

theorem upper_49_320 : Upper (oddPrimorial 49) 320 125 :=
  upper_step 48 227 320 125 0
    (by decide) prime_48 upper_48_320 lower_48_1

theorem upper_50_320 : Upper (oddPrimorial 50) 320 125 :=
  upper_step 49 229 320 125 0
    (by decide) prime_49 upper_49_320 lower_49_1

theorem upper_51_320 : Upper (oddPrimorial 51) 320 125 :=
  upper_step 50 233 320 125 0
    (by decide) prime_50 upper_50_320 lower_50_1

theorem upper_52_320 : Upper (oddPrimorial 52) 320 125 :=
  upper_step 51 239 320 125 0
    (by decide) prime_51 upper_51_320 lower_51_1

theorem upper_53_320 : Upper (oddPrimorial 53) 320 125 :=
  upper_step 52 241 320 125 0
    (by decide) prime_52 upper_52_320 lower_52_1

theorem upper_54_320 : Upper (oddPrimorial 54) 320 125 :=
  upper_step 53 251 320 125 0
    (by decide) prime_53 upper_53_320 lower_53_1

theorem upper_55_320 : Upper (oddPrimorial 55) 320 125 :=
  upper_step 54 257 320 125 0
    (by decide) prime_54 upper_54_320 lower_54_1

theorem upper_56_320 : Upper (oddPrimorial 56) 320 125 :=
  upper_step 55 263 320 125 0
    (by decide) prime_55 upper_55_320 lower_55_1

theorem lower_56_1 : Lower (oddPrimorial 56) 1 0 :=
  lower_trivial _ _

theorem upper_57_320 : Upper (oddPrimorial 57) 320 125 :=
  upper_step 56 269 320 125 0
    (by decide) prime_56 upper_56_320 lower_56_1

theorem lower_58_86553 : Lower (oddPrimorial 58) 86553 13240 :=
  lower_step 57 271 86553 13365 125
    (by decide) prime_57 lower_57_86553 upper_57_320

theorem upper_6_313 : Upper (oddPrimorial 6) 313 126 :=
  upper_base 313 126 wheel_upper_313

theorem upper_7_313 : Upper (oddPrimorial 7) 313 123 :=
  upper_step 6 17 313 126 3
    (by decide) prime_6 upper_6_313 lower_6_18

theorem upper_8_313 : Upper (oddPrimorial 8) 313 122 :=
  upper_step 7 19 313 123 1
    (by decide) prime_7 upper_7_313 lower_7_16

theorem upper_9_313 : Upper (oddPrimorial 9) 313 122 :=
  upper_step 8 23 313 122 0
    (by decide) prime_8 upper_8_313 lower_8_13

theorem lower_9_10 : Lower (oddPrimorial 9) 10 0 :=
  lower_trivial _ _

theorem upper_10_313 : Upper (oddPrimorial 10) 313 122 :=
  upper_step 9 29 313 122 0
    (by decide) prime_9 upper_9_313 lower_9_10

theorem upper_11_313 : Upper (oddPrimorial 11) 313 122 :=
  upper_step 10 31 313 122 0
    (by decide) prime_10 upper_10_313 lower_10_10

theorem upper_12_313 : Upper (oddPrimorial 12) 313 122 :=
  upper_step 11 37 313 122 0
    (by decide) prime_11 upper_11_313 lower_11_8

theorem upper_13_313 : Upper (oddPrimorial 13) 313 122 :=
  upper_step 12 41 313 122 0
    (by decide) prime_12 upper_12_313 lower_12_7

theorem upper_14_313 : Upper (oddPrimorial 14) 313 122 :=
  upper_step 13 43 313 122 0
    (by decide) prime_13 upper_13_313 lower_13_7

theorem upper_15_313 : Upper (oddPrimorial 15) 313 122 :=
  upper_step 14 47 313 122 0
    (by decide) prime_14 upper_14_313 lower_14_6

theorem lower_15_5 : Lower (oddPrimorial 15) 5 0 :=
  lower_trivial _ _

theorem upper_16_313 : Upper (oddPrimorial 16) 313 122 :=
  upper_step 15 53 313 122 0
    (by decide) prime_15 upper_15_313 lower_15_5

theorem upper_17_313 : Upper (oddPrimorial 17) 313 122 :=
  upper_step 16 59 313 122 0
    (by decide) prime_16 upper_16_313 lower_16_5

theorem upper_18_313 : Upper (oddPrimorial 18) 313 122 :=
  upper_step 17 61 313 122 0
    (by decide) prime_17 upper_17_313 lower_17_5

theorem upper_19_313 : Upper (oddPrimorial 19) 313 122 :=
  upper_step 18 67 313 122 0
    (by decide) prime_18 upper_18_313 lower_18_4

theorem upper_20_313 : Upper (oddPrimorial 20) 313 122 :=
  upper_step 19 71 313 122 0
    (by decide) prime_19 upper_19_313 lower_19_4

theorem upper_21_313 : Upper (oddPrimorial 21) 313 122 :=
  upper_step 20 73 313 122 0
    (by decide) prime_20 upper_20_313 lower_20_4

theorem lower_21_3 : Lower (oddPrimorial 21) 3 0 :=
  lower_trivial _ _

theorem upper_22_313 : Upper (oddPrimorial 22) 313 122 :=
  upper_step 21 79 313 122 0
    (by decide) prime_21 upper_21_313 lower_21_3

theorem upper_23_313 : Upper (oddPrimorial 23) 313 122 :=
  upper_step 22 83 313 122 0
    (by decide) prime_22 upper_22_313 lower_22_3

theorem upper_24_313 : Upper (oddPrimorial 24) 313 122 :=
  upper_step 23 89 313 122 0
    (by decide) prime_23 upper_23_313 lower_23_3

theorem upper_25_313 : Upper (oddPrimorial 25) 313 122 :=
  upper_step 24 97 313 122 0
    (by decide) prime_24 upper_24_313 lower_24_3

theorem upper_26_313 : Upper (oddPrimorial 26) 313 122 :=
  upper_step 25 101 313 122 0
    (by decide) prime_25 upper_25_313 lower_25_3

theorem upper_27_313 : Upper (oddPrimorial 27) 313 122 :=
  upper_step 26 103 313 122 0
    (by decide) prime_26 upper_26_313 lower_26_3

theorem upper_28_313 : Upper (oddPrimorial 28) 313 122 :=
  upper_step 27 107 313 122 0
    (by decide) prime_27 upper_27_313 lower_27_2

theorem upper_29_313 : Upper (oddPrimorial 29) 313 122 :=
  upper_step 28 109 313 122 0
    (by decide) prime_28 upper_28_313 lower_28_2

theorem upper_30_313 : Upper (oddPrimorial 30) 313 122 :=
  upper_step 29 113 313 122 0
    (by decide) prime_29 upper_29_313 lower_29_2

theorem upper_31_313 : Upper (oddPrimorial 31) 313 122 :=
  upper_step 30 127 313 122 0
    (by decide) prime_30 upper_30_313 lower_30_2

theorem upper_32_313 : Upper (oddPrimorial 32) 313 122 :=
  upper_step 31 131 313 122 0
    (by decide) prime_31 upper_31_313 lower_31_2

theorem upper_33_313 : Upper (oddPrimorial 33) 313 122 :=
  upper_step 32 137 313 122 0
    (by decide) prime_32 upper_32_313 lower_32_2

theorem upper_34_313 : Upper (oddPrimorial 34) 313 122 :=
  upper_step 33 139 313 122 0
    (by decide) prime_33 upper_33_313 lower_33_2

theorem upper_35_313 : Upper (oddPrimorial 35) 313 122 :=
  upper_step 34 149 313 122 0
    (by decide) prime_34 upper_34_313 lower_34_2

theorem upper_36_313 : Upper (oddPrimorial 36) 313 122 :=
  upper_step 35 151 313 122 0
    (by decide) prime_35 upper_35_313 lower_35_2

theorem lower_36_1 : Lower (oddPrimorial 36) 1 0 :=
  lower_trivial _ _

theorem upper_37_313 : Upper (oddPrimorial 37) 313 122 :=
  upper_step 36 157 313 122 0
    (by decide) prime_36 upper_36_313 lower_36_1

theorem upper_38_313 : Upper (oddPrimorial 38) 313 122 :=
  upper_step 37 163 313 122 0
    (by decide) prime_37 upper_37_313 lower_37_1

theorem upper_39_313 : Upper (oddPrimorial 39) 313 122 :=
  upper_step 38 167 313 122 0
    (by decide) prime_38 upper_38_313 lower_38_1

theorem upper_40_313 : Upper (oddPrimorial 40) 313 122 :=
  upper_step 39 173 313 122 0
    (by decide) prime_39 upper_39_313 lower_39_1

theorem upper_41_313 : Upper (oddPrimorial 41) 313 122 :=
  upper_step 40 179 313 122 0
    (by decide) prime_40 upper_40_313 lower_40_1

theorem upper_42_313 : Upper (oddPrimorial 42) 313 122 :=
  upper_step 41 181 313 122 0
    (by decide) prime_41 upper_41_313 lower_41_1

theorem upper_43_313 : Upper (oddPrimorial 43) 313 122 :=
  upper_step 42 191 313 122 0
    (by decide) prime_42 upper_42_313 lower_42_1

theorem upper_44_313 : Upper (oddPrimorial 44) 313 122 :=
  upper_step 43 193 313 122 0
    (by decide) prime_43 upper_43_313 lower_43_1

theorem upper_45_313 : Upper (oddPrimorial 45) 313 122 :=
  upper_step 44 197 313 122 0
    (by decide) prime_44 upper_44_313 lower_44_1

theorem upper_46_313 : Upper (oddPrimorial 46) 313 122 :=
  upper_step 45 199 313 122 0
    (by decide) prime_45 upper_45_313 lower_45_1

theorem upper_47_313 : Upper (oddPrimorial 47) 313 122 :=
  upper_step 46 211 313 122 0
    (by decide) prime_46 upper_46_313 lower_46_1

theorem upper_48_313 : Upper (oddPrimorial 48) 313 122 :=
  upper_step 47 223 313 122 0
    (by decide) prime_47 upper_47_313 lower_47_1

theorem upper_49_313 : Upper (oddPrimorial 49) 313 122 :=
  upper_step 48 227 313 122 0
    (by decide) prime_48 upper_48_313 lower_48_1

theorem upper_50_313 : Upper (oddPrimorial 50) 313 122 :=
  upper_step 49 229 313 122 0
    (by decide) prime_49 upper_49_313 lower_49_1

theorem upper_51_313 : Upper (oddPrimorial 51) 313 122 :=
  upper_step 50 233 313 122 0
    (by decide) prime_50 upper_50_313 lower_50_1

theorem upper_52_313 : Upper (oddPrimorial 52) 313 122 :=
  upper_step 51 239 313 122 0
    (by decide) prime_51 upper_51_313 lower_51_1

theorem upper_53_313 : Upper (oddPrimorial 53) 313 122 :=
  upper_step 52 241 313 122 0
    (by decide) prime_52 upper_52_313 lower_52_1

theorem upper_54_313 : Upper (oddPrimorial 54) 313 122 :=
  upper_step 53 251 313 122 0
    (by decide) prime_53 upper_53_313 lower_53_1

theorem upper_55_313 : Upper (oddPrimorial 55) 313 122 :=
  upper_step 54 257 313 122 0
    (by decide) prime_54 upper_54_313 lower_54_1

theorem upper_56_313 : Upper (oddPrimorial 56) 313 122 :=
  upper_step 55 263 313 122 0
    (by decide) prime_55 upper_55_313 lower_55_1

theorem upper_57_313 : Upper (oddPrimorial 57) 313 122 :=
  upper_step 56 269 313 122 0
    (by decide) prime_56 upper_56_313 lower_56_1

theorem lower_57_1 : Lower (oddPrimorial 57) 1 0 :=
  lower_trivial _ _

theorem upper_58_313 : Upper (oddPrimorial 58) 313 122 :=
  upper_step 57 271 313 122 0
    (by decide) prime_57 upper_57_313 lower_57_1

theorem lower_59_86553 : Lower (oddPrimorial 59) 86553 13118 :=
  lower_step 58 277 86553 13240 122
    (by decide) prime_58 lower_58_86553 upper_58_313

theorem upper_6_309 : Upper (oddPrimorial 6) 309 124 :=
  upper_base 309 124 wheel_upper_309

theorem upper_7_309 : Upper (oddPrimorial 7) 309 121 :=
  upper_step 6 17 309 124 3
    (by decide) prime_6 upper_6_309 lower_6_18

theorem upper_8_309 : Upper (oddPrimorial 8) 309 120 :=
  upper_step 7 19 309 121 1
    (by decide) prime_7 upper_7_309 lower_7_16

theorem upper_9_309 : Upper (oddPrimorial 9) 309 120 :=
  upper_step 8 23 309 120 0
    (by decide) prime_8 upper_8_309 lower_8_13

theorem upper_10_309 : Upper (oddPrimorial 10) 309 120 :=
  upper_step 9 29 309 120 0
    (by decide) prime_9 upper_9_309 lower_9_10

theorem lower_10_9 : Lower (oddPrimorial 10) 9 0 :=
  lower_trivial _ _

theorem upper_11_309 : Upper (oddPrimorial 11) 309 120 :=
  upper_step 10 31 309 120 0
    (by decide) prime_10 upper_10_309 lower_10_9

theorem upper_12_309 : Upper (oddPrimorial 12) 309 120 :=
  upper_step 11 37 309 120 0
    (by decide) prime_11 upper_11_309 lower_11_8

theorem upper_13_309 : Upper (oddPrimorial 13) 309 120 :=
  upper_step 12 41 309 120 0
    (by decide) prime_12 upper_12_309 lower_12_7

theorem upper_14_309 : Upper (oddPrimorial 14) 309 120 :=
  upper_step 13 43 309 120 0
    (by decide) prime_13 upper_13_309 lower_13_7

theorem upper_15_309 : Upper (oddPrimorial 15) 309 120 :=
  upper_step 14 47 309 120 0
    (by decide) prime_14 upper_14_309 lower_14_6

theorem upper_16_309 : Upper (oddPrimorial 16) 309 120 :=
  upper_step 15 53 309 120 0
    (by decide) prime_15 upper_15_309 lower_15_5

theorem upper_17_309 : Upper (oddPrimorial 17) 309 120 :=
  upper_step 16 59 309 120 0
    (by decide) prime_16 upper_16_309 lower_16_5

theorem upper_18_309 : Upper (oddPrimorial 18) 309 120 :=
  upper_step 17 61 309 120 0
    (by decide) prime_17 upper_17_309 lower_17_5

theorem upper_19_309 : Upper (oddPrimorial 19) 309 120 :=
  upper_step 18 67 309 120 0
    (by decide) prime_18 upper_18_309 lower_18_4

theorem upper_20_309 : Upper (oddPrimorial 20) 309 120 :=
  upper_step 19 71 309 120 0
    (by decide) prime_19 upper_19_309 lower_19_4

theorem upper_21_309 : Upper (oddPrimorial 21) 309 120 :=
  upper_step 20 73 309 120 0
    (by decide) prime_20 upper_20_309 lower_20_4

theorem upper_22_309 : Upper (oddPrimorial 22) 309 120 :=
  upper_step 21 79 309 120 0
    (by decide) prime_21 upper_21_309 lower_21_3

theorem upper_23_309 : Upper (oddPrimorial 23) 309 120 :=
  upper_step 22 83 309 120 0
    (by decide) prime_22 upper_22_309 lower_22_3

theorem upper_24_309 : Upper (oddPrimorial 24) 309 120 :=
  upper_step 23 89 309 120 0
    (by decide) prime_23 upper_23_309 lower_23_3

theorem upper_25_309 : Upper (oddPrimorial 25) 309 120 :=
  upper_step 24 97 309 120 0
    (by decide) prime_24 upper_24_309 lower_24_3

theorem upper_26_309 : Upper (oddPrimorial 26) 309 120 :=
  upper_step 25 101 309 120 0
    (by decide) prime_25 upper_25_309 lower_25_3

theorem upper_27_309 : Upper (oddPrimorial 27) 309 120 :=
  upper_step 26 103 309 120 0
    (by decide) prime_26 upper_26_309 lower_26_3

theorem upper_28_309 : Upper (oddPrimorial 28) 309 120 :=
  upper_step 27 107 309 120 0
    (by decide) prime_27 upper_27_309 lower_27_2

theorem upper_29_309 : Upper (oddPrimorial 29) 309 120 :=
  upper_step 28 109 309 120 0
    (by decide) prime_28 upper_28_309 lower_28_2

theorem upper_30_309 : Upper (oddPrimorial 30) 309 120 :=
  upper_step 29 113 309 120 0
    (by decide) prime_29 upper_29_309 lower_29_2

theorem upper_31_309 : Upper (oddPrimorial 31) 309 120 :=
  upper_step 30 127 309 120 0
    (by decide) prime_30 upper_30_309 lower_30_2

theorem upper_32_309 : Upper (oddPrimorial 32) 309 120 :=
  upper_step 31 131 309 120 0
    (by decide) prime_31 upper_31_309 lower_31_2

theorem upper_33_309 : Upper (oddPrimorial 33) 309 120 :=
  upper_step 32 137 309 120 0
    (by decide) prime_32 upper_32_309 lower_32_2

theorem upper_34_309 : Upper (oddPrimorial 34) 309 120 :=
  upper_step 33 139 309 120 0
    (by decide) prime_33 upper_33_309 lower_33_2

theorem upper_35_309 : Upper (oddPrimorial 35) 309 120 :=
  upper_step 34 149 309 120 0
    (by decide) prime_34 upper_34_309 lower_34_2

theorem upper_36_309 : Upper (oddPrimorial 36) 309 120 :=
  upper_step 35 151 309 120 0
    (by decide) prime_35 upper_35_309 lower_35_2

theorem upper_37_309 : Upper (oddPrimorial 37) 309 120 :=
  upper_step 36 157 309 120 0
    (by decide) prime_36 upper_36_309 lower_36_1

theorem upper_38_309 : Upper (oddPrimorial 38) 309 120 :=
  upper_step 37 163 309 120 0
    (by decide) prime_37 upper_37_309 lower_37_1

theorem upper_39_309 : Upper (oddPrimorial 39) 309 120 :=
  upper_step 38 167 309 120 0
    (by decide) prime_38 upper_38_309 lower_38_1

theorem upper_40_309 : Upper (oddPrimorial 40) 309 120 :=
  upper_step 39 173 309 120 0
    (by decide) prime_39 upper_39_309 lower_39_1

theorem upper_41_309 : Upper (oddPrimorial 41) 309 120 :=
  upper_step 40 179 309 120 0
    (by decide) prime_40 upper_40_309 lower_40_1

theorem upper_42_309 : Upper (oddPrimorial 42) 309 120 :=
  upper_step 41 181 309 120 0
    (by decide) prime_41 upper_41_309 lower_41_1

theorem upper_43_309 : Upper (oddPrimorial 43) 309 120 :=
  upper_step 42 191 309 120 0
    (by decide) prime_42 upper_42_309 lower_42_1

theorem upper_44_309 : Upper (oddPrimorial 44) 309 120 :=
  upper_step 43 193 309 120 0
    (by decide) prime_43 upper_43_309 lower_43_1

theorem upper_45_309 : Upper (oddPrimorial 45) 309 120 :=
  upper_step 44 197 309 120 0
    (by decide) prime_44 upper_44_309 lower_44_1

theorem upper_46_309 : Upper (oddPrimorial 46) 309 120 :=
  upper_step 45 199 309 120 0
    (by decide) prime_45 upper_45_309 lower_45_1

theorem upper_47_309 : Upper (oddPrimorial 47) 309 120 :=
  upper_step 46 211 309 120 0
    (by decide) prime_46 upper_46_309 lower_46_1

theorem upper_48_309 : Upper (oddPrimorial 48) 309 120 :=
  upper_step 47 223 309 120 0
    (by decide) prime_47 upper_47_309 lower_47_1

theorem upper_49_309 : Upper (oddPrimorial 49) 309 120 :=
  upper_step 48 227 309 120 0
    (by decide) prime_48 upper_48_309 lower_48_1

theorem upper_50_309 : Upper (oddPrimorial 50) 309 120 :=
  upper_step 49 229 309 120 0
    (by decide) prime_49 upper_49_309 lower_49_1

theorem upper_51_309 : Upper (oddPrimorial 51) 309 120 :=
  upper_step 50 233 309 120 0
    (by decide) prime_50 upper_50_309 lower_50_1

theorem upper_52_309 : Upper (oddPrimorial 52) 309 120 :=
  upper_step 51 239 309 120 0
    (by decide) prime_51 upper_51_309 lower_51_1

theorem upper_53_309 : Upper (oddPrimorial 53) 309 120 :=
  upper_step 52 241 309 120 0
    (by decide) prime_52 upper_52_309 lower_52_1

theorem upper_54_309 : Upper (oddPrimorial 54) 309 120 :=
  upper_step 53 251 309 120 0
    (by decide) prime_53 upper_53_309 lower_53_1

theorem upper_55_309 : Upper (oddPrimorial 55) 309 120 :=
  upper_step 54 257 309 120 0
    (by decide) prime_54 upper_54_309 lower_54_1

theorem upper_56_309 : Upper (oddPrimorial 56) 309 120 :=
  upper_step 55 263 309 120 0
    (by decide) prime_55 upper_55_309 lower_55_1

theorem upper_57_309 : Upper (oddPrimorial 57) 309 120 :=
  upper_step 56 269 309 120 0
    (by decide) prime_56 upper_56_309 lower_56_1

theorem upper_58_309 : Upper (oddPrimorial 58) 309 120 :=
  upper_step 57 271 309 120 0
    (by decide) prime_57 upper_57_309 lower_57_1

theorem lower_58_1 : Lower (oddPrimorial 58) 1 0 :=
  lower_trivial _ _

theorem upper_59_309 : Upper (oddPrimorial 59) 309 120 :=
  upper_step 58 277 309 120 0
    (by decide) prime_58 upper_58_309 lower_58_1

theorem lower_60_86553 : Lower (oddPrimorial 60) 86553 12998 :=
  lower_step 59 281 86553 13118 120
    (by decide) prime_59 lower_59_86553 upper_59_309

theorem upper_6_306 : Upper (oddPrimorial 6) 306 123 :=
  upper_base 306 123 wheel_upper_306

theorem upper_7_306 : Upper (oddPrimorial 7) 306 120 :=
  upper_step 6 17 306 123 3
    (by decide) prime_6 upper_6_306 lower_6_18

theorem upper_8_306 : Upper (oddPrimorial 8) 306 119 :=
  upper_step 7 19 306 120 1
    (by decide) prime_7 upper_7_306 lower_7_16

theorem upper_9_306 : Upper (oddPrimorial 9) 306 119 :=
  upper_step 8 23 306 119 0
    (by decide) prime_8 upper_8_306 lower_8_13

theorem upper_10_306 : Upper (oddPrimorial 10) 306 119 :=
  upper_step 9 29 306 119 0
    (by decide) prime_9 upper_9_306 lower_9_10

theorem upper_11_306 : Upper (oddPrimorial 11) 306 119 :=
  upper_step 10 31 306 119 0
    (by decide) prime_10 upper_10_306 lower_10_9

theorem upper_12_306 : Upper (oddPrimorial 12) 306 119 :=
  upper_step 11 37 306 119 0
    (by decide) prime_11 upper_11_306 lower_11_8

theorem upper_13_306 : Upper (oddPrimorial 13) 306 119 :=
  upper_step 12 41 306 119 0
    (by decide) prime_12 upper_12_306 lower_12_7

theorem upper_14_306 : Upper (oddPrimorial 14) 306 119 :=
  upper_step 13 43 306 119 0
    (by decide) prime_13 upper_13_306 lower_13_7

theorem upper_15_306 : Upper (oddPrimorial 15) 306 119 :=
  upper_step 14 47 306 119 0
    (by decide) prime_14 upper_14_306 lower_14_6

theorem upper_16_306 : Upper (oddPrimorial 16) 306 119 :=
  upper_step 15 53 306 119 0
    (by decide) prime_15 upper_15_306 lower_15_5

theorem upper_17_306 : Upper (oddPrimorial 17) 306 119 :=
  upper_step 16 59 306 119 0
    (by decide) prime_16 upper_16_306 lower_16_5

theorem upper_18_306 : Upper (oddPrimorial 18) 306 119 :=
  upper_step 17 61 306 119 0
    (by decide) prime_17 upper_17_306 lower_17_5

theorem upper_19_306 : Upper (oddPrimorial 19) 306 119 :=
  upper_step 18 67 306 119 0
    (by decide) prime_18 upper_18_306 lower_18_4

theorem upper_20_306 : Upper (oddPrimorial 20) 306 119 :=
  upper_step 19 71 306 119 0
    (by decide) prime_19 upper_19_306 lower_19_4

theorem upper_21_306 : Upper (oddPrimorial 21) 306 119 :=
  upper_step 20 73 306 119 0
    (by decide) prime_20 upper_20_306 lower_20_4

theorem upper_22_306 : Upper (oddPrimorial 22) 306 119 :=
  upper_step 21 79 306 119 0
    (by decide) prime_21 upper_21_306 lower_21_3

theorem upper_23_306 : Upper (oddPrimorial 23) 306 119 :=
  upper_step 22 83 306 119 0
    (by decide) prime_22 upper_22_306 lower_22_3

theorem upper_24_306 : Upper (oddPrimorial 24) 306 119 :=
  upper_step 23 89 306 119 0
    (by decide) prime_23 upper_23_306 lower_23_3

theorem upper_25_306 : Upper (oddPrimorial 25) 306 119 :=
  upper_step 24 97 306 119 0
    (by decide) prime_24 upper_24_306 lower_24_3

theorem upper_26_306 : Upper (oddPrimorial 26) 306 119 :=
  upper_step 25 101 306 119 0
    (by decide) prime_25 upper_25_306 lower_25_3

theorem lower_26_2 : Lower (oddPrimorial 26) 2 0 :=
  lower_trivial _ _

theorem upper_27_306 : Upper (oddPrimorial 27) 306 119 :=
  upper_step 26 103 306 119 0
    (by decide) prime_26 upper_26_306 lower_26_2

theorem upper_28_306 : Upper (oddPrimorial 28) 306 119 :=
  upper_step 27 107 306 119 0
    (by decide) prime_27 upper_27_306 lower_27_2

theorem upper_29_306 : Upper (oddPrimorial 29) 306 119 :=
  upper_step 28 109 306 119 0
    (by decide) prime_28 upper_28_306 lower_28_2

theorem upper_30_306 : Upper (oddPrimorial 30) 306 119 :=
  upper_step 29 113 306 119 0
    (by decide) prime_29 upper_29_306 lower_29_2

theorem upper_31_306 : Upper (oddPrimorial 31) 306 119 :=
  upper_step 30 127 306 119 0
    (by decide) prime_30 upper_30_306 lower_30_2

theorem upper_32_306 : Upper (oddPrimorial 32) 306 119 :=
  upper_step 31 131 306 119 0
    (by decide) prime_31 upper_31_306 lower_31_2

theorem upper_33_306 : Upper (oddPrimorial 33) 306 119 :=
  upper_step 32 137 306 119 0
    (by decide) prime_32 upper_32_306 lower_32_2

theorem upper_34_306 : Upper (oddPrimorial 34) 306 119 :=
  upper_step 33 139 306 119 0
    (by decide) prime_33 upper_33_306 lower_33_2

theorem upper_35_306 : Upper (oddPrimorial 35) 306 119 :=
  upper_step 34 149 306 119 0
    (by decide) prime_34 upper_34_306 lower_34_2

theorem upper_36_306 : Upper (oddPrimorial 36) 306 119 :=
  upper_step 35 151 306 119 0
    (by decide) prime_35 upper_35_306 lower_35_2

theorem upper_37_306 : Upper (oddPrimorial 37) 306 119 :=
  upper_step 36 157 306 119 0
    (by decide) prime_36 upper_36_306 lower_36_1

theorem upper_38_306 : Upper (oddPrimorial 38) 306 119 :=
  upper_step 37 163 306 119 0
    (by decide) prime_37 upper_37_306 lower_37_1

theorem upper_39_306 : Upper (oddPrimorial 39) 306 119 :=
  upper_step 38 167 306 119 0
    (by decide) prime_38 upper_38_306 lower_38_1

theorem upper_40_306 : Upper (oddPrimorial 40) 306 119 :=
  upper_step 39 173 306 119 0
    (by decide) prime_39 upper_39_306 lower_39_1

theorem upper_41_306 : Upper (oddPrimorial 41) 306 119 :=
  upper_step 40 179 306 119 0
    (by decide) prime_40 upper_40_306 lower_40_1

theorem upper_42_306 : Upper (oddPrimorial 42) 306 119 :=
  upper_step 41 181 306 119 0
    (by decide) prime_41 upper_41_306 lower_41_1

theorem upper_43_306 : Upper (oddPrimorial 43) 306 119 :=
  upper_step 42 191 306 119 0
    (by decide) prime_42 upper_42_306 lower_42_1

theorem upper_44_306 : Upper (oddPrimorial 44) 306 119 :=
  upper_step 43 193 306 119 0
    (by decide) prime_43 upper_43_306 lower_43_1

theorem upper_45_306 : Upper (oddPrimorial 45) 306 119 :=
  upper_step 44 197 306 119 0
    (by decide) prime_44 upper_44_306 lower_44_1

theorem upper_46_306 : Upper (oddPrimorial 46) 306 119 :=
  upper_step 45 199 306 119 0
    (by decide) prime_45 upper_45_306 lower_45_1

theorem upper_47_306 : Upper (oddPrimorial 47) 306 119 :=
  upper_step 46 211 306 119 0
    (by decide) prime_46 upper_46_306 lower_46_1

theorem upper_48_306 : Upper (oddPrimorial 48) 306 119 :=
  upper_step 47 223 306 119 0
    (by decide) prime_47 upper_47_306 lower_47_1

theorem upper_49_306 : Upper (oddPrimorial 49) 306 119 :=
  upper_step 48 227 306 119 0
    (by decide) prime_48 upper_48_306 lower_48_1

theorem upper_50_306 : Upper (oddPrimorial 50) 306 119 :=
  upper_step 49 229 306 119 0
    (by decide) prime_49 upper_49_306 lower_49_1

theorem upper_51_306 : Upper (oddPrimorial 51) 306 119 :=
  upper_step 50 233 306 119 0
    (by decide) prime_50 upper_50_306 lower_50_1

theorem upper_52_306 : Upper (oddPrimorial 52) 306 119 :=
  upper_step 51 239 306 119 0
    (by decide) prime_51 upper_51_306 lower_51_1

theorem upper_53_306 : Upper (oddPrimorial 53) 306 119 :=
  upper_step 52 241 306 119 0
    (by decide) prime_52 upper_52_306 lower_52_1

theorem upper_54_306 : Upper (oddPrimorial 54) 306 119 :=
  upper_step 53 251 306 119 0
    (by decide) prime_53 upper_53_306 lower_53_1

theorem upper_55_306 : Upper (oddPrimorial 55) 306 119 :=
  upper_step 54 257 306 119 0
    (by decide) prime_54 upper_54_306 lower_54_1

theorem upper_56_306 : Upper (oddPrimorial 56) 306 119 :=
  upper_step 55 263 306 119 0
    (by decide) prime_55 upper_55_306 lower_55_1

theorem upper_57_306 : Upper (oddPrimorial 57) 306 119 :=
  upper_step 56 269 306 119 0
    (by decide) prime_56 upper_56_306 lower_56_1

theorem upper_58_306 : Upper (oddPrimorial 58) 306 119 :=
  upper_step 57 271 306 119 0
    (by decide) prime_57 upper_57_306 lower_57_1

theorem upper_59_306 : Upper (oddPrimorial 59) 306 119 :=
  upper_step 58 277 306 119 0
    (by decide) prime_58 upper_58_306 lower_58_1

theorem lower_59_1 : Lower (oddPrimorial 59) 1 0 :=
  lower_trivial _ _

theorem upper_60_306 : Upper (oddPrimorial 60) 306 119 :=
  upper_step 59 281 306 119 0
    (by decide) prime_59 upper_59_306 lower_59_1

theorem lower_61_86553 : Lower (oddPrimorial 61) 86553 12879 :=
  lower_step 60 283 86553 12998 119
    (by decide) prime_60 lower_60_86553 upper_60_306

theorem upper_6_296 : Upper (oddPrimorial 6) 296 119 :=
  upper_base 296 119 wheel_upper_296

theorem upper_7_296 : Upper (oddPrimorial 7) 296 117 :=
  upper_step 6 17 296 119 2
    (by decide) prime_6 upper_6_296 lower_6_17

theorem lower_6_15 : Lower (oddPrimorial 6) 15 2 :=
  lower_base 15 2 wheel_lower_15

theorem lower_7_15 : Lower (oddPrimorial 7) 15 1 :=
  lower_step 6 17 15 2 1
    (by decide) prime_6 lower_6_15 upper_6_1

theorem upper_8_296 : Upper (oddPrimorial 8) 296 116 :=
  upper_step 7 19 296 117 1
    (by decide) prime_7 upper_7_296 lower_7_15

theorem lower_8_12 : Lower (oddPrimorial 8) 12 0 :=
  lower_trivial _ _

theorem upper_9_296 : Upper (oddPrimorial 9) 296 116 :=
  upper_step 8 23 296 116 0
    (by decide) prime_8 upper_8_296 lower_8_12

theorem upper_10_296 : Upper (oddPrimorial 10) 296 116 :=
  upper_step 9 29 296 116 0
    (by decide) prime_9 upper_9_296 lower_9_10

theorem upper_11_296 : Upper (oddPrimorial 11) 296 116 :=
  upper_step 10 31 296 116 0
    (by decide) prime_10 upper_10_296 lower_10_9

theorem upper_12_296 : Upper (oddPrimorial 12) 296 116 :=
  upper_step 11 37 296 116 0
    (by decide) prime_11 upper_11_296 lower_11_8

theorem upper_13_296 : Upper (oddPrimorial 13) 296 116 :=
  upper_step 12 41 296 116 0
    (by decide) prime_12 upper_12_296 lower_12_7

theorem lower_13_6 : Lower (oddPrimorial 13) 6 0 :=
  lower_trivial _ _

theorem upper_14_296 : Upper (oddPrimorial 14) 296 116 :=
  upper_step 13 43 296 116 0
    (by decide) prime_13 upper_13_296 lower_13_6

theorem upper_15_296 : Upper (oddPrimorial 15) 296 116 :=
  upper_step 14 47 296 116 0
    (by decide) prime_14 upper_14_296 lower_14_6

theorem upper_16_296 : Upper (oddPrimorial 16) 296 116 :=
  upper_step 15 53 296 116 0
    (by decide) prime_15 upper_15_296 lower_15_5

theorem upper_17_296 : Upper (oddPrimorial 17) 296 116 :=
  upper_step 16 59 296 116 0
    (by decide) prime_16 upper_16_296 lower_16_5

theorem lower_17_4 : Lower (oddPrimorial 17) 4 0 :=
  lower_trivial _ _

theorem upper_18_296 : Upper (oddPrimorial 18) 296 116 :=
  upper_step 17 61 296 116 0
    (by decide) prime_17 upper_17_296 lower_17_4

theorem upper_19_296 : Upper (oddPrimorial 19) 296 116 :=
  upper_step 18 67 296 116 0
    (by decide) prime_18 upper_18_296 lower_18_4

theorem upper_20_296 : Upper (oddPrimorial 20) 296 116 :=
  upper_step 19 71 296 116 0
    (by decide) prime_19 upper_19_296 lower_19_4

theorem upper_21_296 : Upper (oddPrimorial 21) 296 116 :=
  upper_step 20 73 296 116 0
    (by decide) prime_20 upper_20_296 lower_20_4

theorem upper_22_296 : Upper (oddPrimorial 22) 296 116 :=
  upper_step 21 79 296 116 0
    (by decide) prime_21 upper_21_296 lower_21_3

theorem upper_23_296 : Upper (oddPrimorial 23) 296 116 :=
  upper_step 22 83 296 116 0
    (by decide) prime_22 upper_22_296 lower_22_3

theorem upper_24_296 : Upper (oddPrimorial 24) 296 116 :=
  upper_step 23 89 296 116 0
    (by decide) prime_23 upper_23_296 lower_23_3

theorem upper_25_296 : Upper (oddPrimorial 25) 296 116 :=
  upper_step 24 97 296 116 0
    (by decide) prime_24 upper_24_296 lower_24_3

theorem lower_25_2 : Lower (oddPrimorial 25) 2 0 :=
  lower_trivial _ _

theorem upper_26_296 : Upper (oddPrimorial 26) 296 116 :=
  upper_step 25 101 296 116 0
    (by decide) prime_25 upper_25_296 lower_25_2

theorem upper_27_296 : Upper (oddPrimorial 27) 296 116 :=
  upper_step 26 103 296 116 0
    (by decide) prime_26 upper_26_296 lower_26_2

theorem upper_28_296 : Upper (oddPrimorial 28) 296 116 :=
  upper_step 27 107 296 116 0
    (by decide) prime_27 upper_27_296 lower_27_2

theorem upper_29_296 : Upper (oddPrimorial 29) 296 116 :=
  upper_step 28 109 296 116 0
    (by decide) prime_28 upper_28_296 lower_28_2

theorem upper_30_296 : Upper (oddPrimorial 30) 296 116 :=
  upper_step 29 113 296 116 0
    (by decide) prime_29 upper_29_296 lower_29_2

theorem upper_31_296 : Upper (oddPrimorial 31) 296 116 :=
  upper_step 30 127 296 116 0
    (by decide) prime_30 upper_30_296 lower_30_2

theorem upper_32_296 : Upper (oddPrimorial 32) 296 116 :=
  upper_step 31 131 296 116 0
    (by decide) prime_31 upper_31_296 lower_31_2

theorem upper_33_296 : Upper (oddPrimorial 33) 296 116 :=
  upper_step 32 137 296 116 0
    (by decide) prime_32 upper_32_296 lower_32_2

theorem upper_34_296 : Upper (oddPrimorial 34) 296 116 :=
  upper_step 33 139 296 116 0
    (by decide) prime_33 upper_33_296 lower_33_2

theorem lower_34_1 : Lower (oddPrimorial 34) 1 0 :=
  lower_trivial _ _

theorem upper_35_296 : Upper (oddPrimorial 35) 296 116 :=
  upper_step 34 149 296 116 0
    (by decide) prime_34 upper_34_296 lower_34_1

theorem lower_35_1 : Lower (oddPrimorial 35) 1 0 :=
  lower_trivial _ _

theorem upper_36_296 : Upper (oddPrimorial 36) 296 116 :=
  upper_step 35 151 296 116 0
    (by decide) prime_35 upper_35_296 lower_35_1

theorem upper_37_296 : Upper (oddPrimorial 37) 296 116 :=
  upper_step 36 157 296 116 0
    (by decide) prime_36 upper_36_296 lower_36_1

theorem upper_38_296 : Upper (oddPrimorial 38) 296 116 :=
  upper_step 37 163 296 116 0
    (by decide) prime_37 upper_37_296 lower_37_1

theorem upper_39_296 : Upper (oddPrimorial 39) 296 116 :=
  upper_step 38 167 296 116 0
    (by decide) prime_38 upper_38_296 lower_38_1

theorem upper_40_296 : Upper (oddPrimorial 40) 296 116 :=
  upper_step 39 173 296 116 0
    (by decide) prime_39 upper_39_296 lower_39_1

theorem upper_41_296 : Upper (oddPrimorial 41) 296 116 :=
  upper_step 40 179 296 116 0
    (by decide) prime_40 upper_40_296 lower_40_1

theorem upper_42_296 : Upper (oddPrimorial 42) 296 116 :=
  upper_step 41 181 296 116 0
    (by decide) prime_41 upper_41_296 lower_41_1

theorem upper_43_296 : Upper (oddPrimorial 43) 296 116 :=
  upper_step 42 191 296 116 0
    (by decide) prime_42 upper_42_296 lower_42_1

theorem upper_44_296 : Upper (oddPrimorial 44) 296 116 :=
  upper_step 43 193 296 116 0
    (by decide) prime_43 upper_43_296 lower_43_1

theorem upper_45_296 : Upper (oddPrimorial 45) 296 116 :=
  upper_step 44 197 296 116 0
    (by decide) prime_44 upper_44_296 lower_44_1

theorem upper_46_296 : Upper (oddPrimorial 46) 296 116 :=
  upper_step 45 199 296 116 0
    (by decide) prime_45 upper_45_296 lower_45_1

theorem upper_47_296 : Upper (oddPrimorial 47) 296 116 :=
  upper_step 46 211 296 116 0
    (by decide) prime_46 upper_46_296 lower_46_1

end JacobsthalH434
