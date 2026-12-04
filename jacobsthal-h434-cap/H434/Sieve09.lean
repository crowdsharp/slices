import H434.Sieve08


namespace JacobsthalH434
open JacobsthalFormal

theorem upper_48_296 : Upper (oddPrimorial 48) 296 116 :=
  upper_step 47 223 296 116 0
    (by decide) prime_47 upper_47_296 lower_47_1

theorem upper_49_296 : Upper (oddPrimorial 49) 296 116 :=
  upper_step 48 227 296 116 0
    (by decide) prime_48 upper_48_296 lower_48_1

theorem upper_50_296 : Upper (oddPrimorial 50) 296 116 :=
  upper_step 49 229 296 116 0
    (by decide) prime_49 upper_49_296 lower_49_1

theorem upper_51_296 : Upper (oddPrimorial 51) 296 116 :=
  upper_step 50 233 296 116 0
    (by decide) prime_50 upper_50_296 lower_50_1

theorem upper_52_296 : Upper (oddPrimorial 52) 296 116 :=
  upper_step 51 239 296 116 0
    (by decide) prime_51 upper_51_296 lower_51_1

theorem upper_53_296 : Upper (oddPrimorial 53) 296 116 :=
  upper_step 52 241 296 116 0
    (by decide) prime_52 upper_52_296 lower_52_1

theorem upper_54_296 : Upper (oddPrimorial 54) 296 116 :=
  upper_step 53 251 296 116 0
    (by decide) prime_53 upper_53_296 lower_53_1

theorem upper_55_296 : Upper (oddPrimorial 55) 296 116 :=
  upper_step 54 257 296 116 0
    (by decide) prime_54 upper_54_296 lower_54_1

theorem upper_56_296 : Upper (oddPrimorial 56) 296 116 :=
  upper_step 55 263 296 116 0
    (by decide) prime_55 upper_55_296 lower_55_1

theorem upper_57_296 : Upper (oddPrimorial 57) 296 116 :=
  upper_step 56 269 296 116 0
    (by decide) prime_56 upper_56_296 lower_56_1

theorem upper_58_296 : Upper (oddPrimorial 58) 296 116 :=
  upper_step 57 271 296 116 0
    (by decide) prime_57 upper_57_296 lower_57_1

theorem upper_59_296 : Upper (oddPrimorial 59) 296 116 :=
  upper_step 58 277 296 116 0
    (by decide) prime_58 upper_58_296 lower_58_1

theorem upper_60_296 : Upper (oddPrimorial 60) 296 116 :=
  upper_step 59 281 296 116 0
    (by decide) prime_59 upper_59_296 lower_59_1

theorem lower_60_1 : Lower (oddPrimorial 60) 1 0 :=
  lower_trivial _ _

theorem upper_61_296 : Upper (oddPrimorial 61) 296 116 :=
  upper_step 60 283 296 116 0
    (by decide) prime_60 upper_60_296 lower_60_1

theorem lower_62_86553 : Lower (oddPrimorial 62) 86553 12763 :=
  lower_step 61 293 86553 12879 116
    (by decide) prime_61 lower_61_86553 upper_61_296

theorem upper_6_282 : Upper (oddPrimorial 6) 282 114 :=
  upper_base 282 114 wheel_upper_282

theorem upper_7_282 : Upper (oddPrimorial 7) 282 112 :=
  upper_step 6 17 282 114 2
    (by decide) prime_6 upper_6_282 lower_6_16

theorem lower_7_14 : Lower (oddPrimorial 7) 14 0 :=
  lower_trivial _ _

theorem upper_8_282 : Upper (oddPrimorial 8) 282 112 :=
  upper_step 7 19 282 112 0
    (by decide) prime_7 upper_7_282 lower_7_14

theorem upper_9_282 : Upper (oddPrimorial 9) 282 112 :=
  upper_step 8 23 282 112 0
    (by decide) prime_8 upper_8_282 lower_8_12

theorem lower_9_9 : Lower (oddPrimorial 9) 9 0 :=
  lower_trivial _ _

theorem upper_10_282 : Upper (oddPrimorial 10) 282 112 :=
  upper_step 9 29 282 112 0
    (by decide) prime_9 upper_9_282 lower_9_9

theorem upper_11_282 : Upper (oddPrimorial 11) 282 112 :=
  upper_step 10 31 282 112 0
    (by decide) prime_10 upper_10_282 lower_10_9

theorem lower_11_7 : Lower (oddPrimorial 11) 7 0 :=
  lower_trivial _ _

theorem upper_12_282 : Upper (oddPrimorial 12) 282 112 :=
  upper_step 11 37 282 112 0
    (by decide) prime_11 upper_11_282 lower_11_7

theorem lower_12_6 : Lower (oddPrimorial 12) 6 0 :=
  lower_trivial _ _

theorem upper_13_282 : Upper (oddPrimorial 13) 282 112 :=
  upper_step 12 41 282 112 0
    (by decide) prime_12 upper_12_282 lower_12_6

theorem upper_14_282 : Upper (oddPrimorial 14) 282 112 :=
  upper_step 13 43 282 112 0
    (by decide) prime_13 upper_13_282 lower_13_6

theorem upper_15_282 : Upper (oddPrimorial 15) 282 112 :=
  upper_step 14 47 282 112 0
    (by decide) prime_14 upper_14_282 lower_14_6

theorem upper_16_282 : Upper (oddPrimorial 16) 282 112 :=
  upper_step 15 53 282 112 0
    (by decide) prime_15 upper_15_282 lower_15_5

theorem lower_16_4 : Lower (oddPrimorial 16) 4 0 :=
  lower_trivial _ _

theorem upper_17_282 : Upper (oddPrimorial 17) 282 112 :=
  upper_step 16 59 282 112 0
    (by decide) prime_16 upper_16_282 lower_16_4

theorem upper_18_282 : Upper (oddPrimorial 18) 282 112 :=
  upper_step 17 61 282 112 0
    (by decide) prime_17 upper_17_282 lower_17_4

theorem upper_19_282 : Upper (oddPrimorial 19) 282 112 :=
  upper_step 18 67 282 112 0
    (by decide) prime_18 upper_18_282 lower_18_4

theorem lower_19_3 : Lower (oddPrimorial 19) 3 0 :=
  lower_trivial _ _

theorem upper_20_282 : Upper (oddPrimorial 20) 282 112 :=
  upper_step 19 71 282 112 0
    (by decide) prime_19 upper_19_282 lower_19_3

theorem lower_20_3 : Lower (oddPrimorial 20) 3 0 :=
  lower_trivial _ _

theorem upper_21_282 : Upper (oddPrimorial 21) 282 112 :=
  upper_step 20 73 282 112 0
    (by decide) prime_20 upper_20_282 lower_20_3

theorem upper_22_282 : Upper (oddPrimorial 22) 282 112 :=
  upper_step 21 79 282 112 0
    (by decide) prime_21 upper_21_282 lower_21_3

theorem upper_23_282 : Upper (oddPrimorial 23) 282 112 :=
  upper_step 22 83 282 112 0
    (by decide) prime_22 upper_22_282 lower_22_3

theorem upper_24_282 : Upper (oddPrimorial 24) 282 112 :=
  upper_step 23 89 282 112 0
    (by decide) prime_23 upper_23_282 lower_23_3

theorem lower_24_2 : Lower (oddPrimorial 24) 2 0 :=
  lower_trivial _ _

theorem upper_25_282 : Upper (oddPrimorial 25) 282 112 :=
  upper_step 24 97 282 112 0
    (by decide) prime_24 upper_24_282 lower_24_2

theorem upper_26_282 : Upper (oddPrimorial 26) 282 112 :=
  upper_step 25 101 282 112 0
    (by decide) prime_25 upper_25_282 lower_25_2

theorem upper_27_282 : Upper (oddPrimorial 27) 282 112 :=
  upper_step 26 103 282 112 0
    (by decide) prime_26 upper_26_282 lower_26_2

theorem upper_28_282 : Upper (oddPrimorial 28) 282 112 :=
  upper_step 27 107 282 112 0
    (by decide) prime_27 upper_27_282 lower_27_2

theorem upper_29_282 : Upper (oddPrimorial 29) 282 112 :=
  upper_step 28 109 282 112 0
    (by decide) prime_28 upper_28_282 lower_28_2

theorem upper_30_282 : Upper (oddPrimorial 30) 282 112 :=
  upper_step 29 113 282 112 0
    (by decide) prime_29 upper_29_282 lower_29_2

theorem upper_31_282 : Upper (oddPrimorial 31) 282 112 :=
  upper_step 30 127 282 112 0
    (by decide) prime_30 upper_30_282 lower_30_2

theorem upper_32_282 : Upper (oddPrimorial 32) 282 112 :=
  upper_step 31 131 282 112 0
    (by decide) prime_31 upper_31_282 lower_31_2

theorem upper_33_282 : Upper (oddPrimorial 33) 282 112 :=
  upper_step 32 137 282 112 0
    (by decide) prime_32 upper_32_282 lower_32_2

theorem upper_34_282 : Upper (oddPrimorial 34) 282 112 :=
  upper_step 33 139 282 112 0
    (by decide) prime_33 upper_33_282 lower_33_2

theorem upper_35_282 : Upper (oddPrimorial 35) 282 112 :=
  upper_step 34 149 282 112 0
    (by decide) prime_34 upper_34_282 lower_34_1

theorem upper_36_282 : Upper (oddPrimorial 36) 282 112 :=
  upper_step 35 151 282 112 0
    (by decide) prime_35 upper_35_282 lower_35_1

theorem upper_37_282 : Upper (oddPrimorial 37) 282 112 :=
  upper_step 36 157 282 112 0
    (by decide) prime_36 upper_36_282 lower_36_1

theorem upper_38_282 : Upper (oddPrimorial 38) 282 112 :=
  upper_step 37 163 282 112 0
    (by decide) prime_37 upper_37_282 lower_37_1

theorem upper_39_282 : Upper (oddPrimorial 39) 282 112 :=
  upper_step 38 167 282 112 0
    (by decide) prime_38 upper_38_282 lower_38_1

theorem upper_40_282 : Upper (oddPrimorial 40) 282 112 :=
  upper_step 39 173 282 112 0
    (by decide) prime_39 upper_39_282 lower_39_1

theorem upper_41_282 : Upper (oddPrimorial 41) 282 112 :=
  upper_step 40 179 282 112 0
    (by decide) prime_40 upper_40_282 lower_40_1

theorem upper_42_282 : Upper (oddPrimorial 42) 282 112 :=
  upper_step 41 181 282 112 0
    (by decide) prime_41 upper_41_282 lower_41_1

theorem upper_43_282 : Upper (oddPrimorial 43) 282 112 :=
  upper_step 42 191 282 112 0
    (by decide) prime_42 upper_42_282 lower_42_1

theorem upper_44_282 : Upper (oddPrimorial 44) 282 112 :=
  upper_step 43 193 282 112 0
    (by decide) prime_43 upper_43_282 lower_43_1

theorem upper_45_282 : Upper (oddPrimorial 45) 282 112 :=
  upper_step 44 197 282 112 0
    (by decide) prime_44 upper_44_282 lower_44_1

theorem upper_46_282 : Upper (oddPrimorial 46) 282 112 :=
  upper_step 45 199 282 112 0
    (by decide) prime_45 upper_45_282 lower_45_1

theorem upper_47_282 : Upper (oddPrimorial 47) 282 112 :=
  upper_step 46 211 282 112 0
    (by decide) prime_46 upper_46_282 lower_46_1

theorem upper_48_282 : Upper (oddPrimorial 48) 282 112 :=
  upper_step 47 223 282 112 0
    (by decide) prime_47 upper_47_282 lower_47_1

theorem upper_49_282 : Upper (oddPrimorial 49) 282 112 :=
  upper_step 48 227 282 112 0
    (by decide) prime_48 upper_48_282 lower_48_1

theorem upper_50_282 : Upper (oddPrimorial 50) 282 112 :=
  upper_step 49 229 282 112 0
    (by decide) prime_49 upper_49_282 lower_49_1

theorem upper_51_282 : Upper (oddPrimorial 51) 282 112 :=
  upper_step 50 233 282 112 0
    (by decide) prime_50 upper_50_282 lower_50_1

theorem upper_52_282 : Upper (oddPrimorial 52) 282 112 :=
  upper_step 51 239 282 112 0
    (by decide) prime_51 upper_51_282 lower_51_1

theorem upper_53_282 : Upper (oddPrimorial 53) 282 112 :=
  upper_step 52 241 282 112 0
    (by decide) prime_52 upper_52_282 lower_52_1

theorem upper_54_282 : Upper (oddPrimorial 54) 282 112 :=
  upper_step 53 251 282 112 0
    (by decide) prime_53 upper_53_282 lower_53_1

theorem upper_55_282 : Upper (oddPrimorial 55) 282 112 :=
  upper_step 54 257 282 112 0
    (by decide) prime_54 upper_54_282 lower_54_1

theorem upper_56_282 : Upper (oddPrimorial 56) 282 112 :=
  upper_step 55 263 282 112 0
    (by decide) prime_55 upper_55_282 lower_55_1

theorem upper_57_282 : Upper (oddPrimorial 57) 282 112 :=
  upper_step 56 269 282 112 0
    (by decide) prime_56 upper_56_282 lower_56_1

theorem upper_58_282 : Upper (oddPrimorial 58) 282 112 :=
  upper_step 57 271 282 112 0
    (by decide) prime_57 upper_57_282 lower_57_1

theorem upper_59_282 : Upper (oddPrimorial 59) 282 112 :=
  upper_step 58 277 282 112 0
    (by decide) prime_58 upper_58_282 lower_58_1

theorem upper_60_282 : Upper (oddPrimorial 60) 282 112 :=
  upper_step 59 281 282 112 0
    (by decide) prime_59 upper_59_282 lower_59_1

theorem upper_62_282 : Upper (oddPrimorial 62) 282 112 :=
  upper_divisor_mono (oddPrimorial_dvd (show 60 ≤ 62 by decide)) upper_60_282

theorem lower_63_86553 : Lower (oddPrimorial 63) 86553 12651 :=
  lower_step 62 307 86553 12763 112
    (by decide) prime_62 lower_62_86553 upper_62_282

theorem upper_6_279 : Upper (oddPrimorial 6) 279 113 :=
  upper_base 279 113 wheel_upper_279

theorem upper_7_279 : Upper (oddPrimorial 7) 279 111 :=
  upper_step 6 17 279 113 2
    (by decide) prime_6 upper_6_279 lower_6_16

theorem upper_8_279 : Upper (oddPrimorial 8) 279 111 :=
  upper_step 7 19 279 111 0
    (by decide) prime_7 upper_7_279 lower_7_14

theorem upper_9_279 : Upper (oddPrimorial 9) 279 111 :=
  upper_step 8 23 279 111 0
    (by decide) prime_8 upper_8_279 lower_8_12

theorem upper_10_279 : Upper (oddPrimorial 10) 279 111 :=
  upper_step 9 29 279 111 0
    (by decide) prime_9 upper_9_279 lower_9_9

theorem upper_11_279 : Upper (oddPrimorial 11) 279 111 :=
  upper_step 10 31 279 111 0
    (by decide) prime_10 upper_10_279 lower_10_9

theorem upper_12_279 : Upper (oddPrimorial 12) 279 111 :=
  upper_step 11 37 279 111 0
    (by decide) prime_11 upper_11_279 lower_11_7

theorem upper_13_279 : Upper (oddPrimorial 13) 279 111 :=
  upper_step 12 41 279 111 0
    (by decide) prime_12 upper_12_279 lower_12_6

theorem upper_14_279 : Upper (oddPrimorial 14) 279 111 :=
  upper_step 13 43 279 111 0
    (by decide) prime_13 upper_13_279 lower_13_6

theorem lower_14_5 : Lower (oddPrimorial 14) 5 0 :=
  lower_trivial _ _

theorem upper_15_279 : Upper (oddPrimorial 15) 279 111 :=
  upper_step 14 47 279 111 0
    (by decide) prime_14 upper_14_279 lower_14_5

theorem upper_16_279 : Upper (oddPrimorial 16) 279 111 :=
  upper_step 15 53 279 111 0
    (by decide) prime_15 upper_15_279 lower_15_5

theorem upper_17_279 : Upper (oddPrimorial 17) 279 111 :=
  upper_step 16 59 279 111 0
    (by decide) prime_16 upper_16_279 lower_16_4

theorem upper_18_279 : Upper (oddPrimorial 18) 279 111 :=
  upper_step 17 61 279 111 0
    (by decide) prime_17 upper_17_279 lower_17_4

theorem upper_19_279 : Upper (oddPrimorial 19) 279 111 :=
  upper_step 18 67 279 111 0
    (by decide) prime_18 upper_18_279 lower_18_4

theorem upper_20_279 : Upper (oddPrimorial 20) 279 111 :=
  upper_step 19 71 279 111 0
    (by decide) prime_19 upper_19_279 lower_19_3

theorem upper_21_279 : Upper (oddPrimorial 21) 279 111 :=
  upper_step 20 73 279 111 0
    (by decide) prime_20 upper_20_279 lower_20_3

theorem upper_22_279 : Upper (oddPrimorial 22) 279 111 :=
  upper_step 21 79 279 111 0
    (by decide) prime_21 upper_21_279 lower_21_3

theorem upper_23_279 : Upper (oddPrimorial 23) 279 111 :=
  upper_step 22 83 279 111 0
    (by decide) prime_22 upper_22_279 lower_22_3

theorem upper_24_279 : Upper (oddPrimorial 24) 279 111 :=
  upper_step 23 89 279 111 0
    (by decide) prime_23 upper_23_279 lower_23_3

theorem upper_25_279 : Upper (oddPrimorial 25) 279 111 :=
  upper_step 24 97 279 111 0
    (by decide) prime_24 upper_24_279 lower_24_2

theorem upper_26_279 : Upper (oddPrimorial 26) 279 111 :=
  upper_step 25 101 279 111 0
    (by decide) prime_25 upper_25_279 lower_25_2

theorem upper_27_279 : Upper (oddPrimorial 27) 279 111 :=
  upper_step 26 103 279 111 0
    (by decide) prime_26 upper_26_279 lower_26_2

theorem upper_28_279 : Upper (oddPrimorial 28) 279 111 :=
  upper_step 27 107 279 111 0
    (by decide) prime_27 upper_27_279 lower_27_2

theorem upper_29_279 : Upper (oddPrimorial 29) 279 111 :=
  upper_step 28 109 279 111 0
    (by decide) prime_28 upper_28_279 lower_28_2

theorem upper_30_279 : Upper (oddPrimorial 30) 279 111 :=
  upper_step 29 113 279 111 0
    (by decide) prime_29 upper_29_279 lower_29_2

theorem upper_31_279 : Upper (oddPrimorial 31) 279 111 :=
  upper_step 30 127 279 111 0
    (by decide) prime_30 upper_30_279 lower_30_2

theorem upper_32_279 : Upper (oddPrimorial 32) 279 111 :=
  upper_step 31 131 279 111 0
    (by decide) prime_31 upper_31_279 lower_31_2

theorem upper_33_279 : Upper (oddPrimorial 33) 279 111 :=
  upper_step 32 137 279 111 0
    (by decide) prime_32 upper_32_279 lower_32_2

theorem upper_34_279 : Upper (oddPrimorial 34) 279 111 :=
  upper_step 33 139 279 111 0
    (by decide) prime_33 upper_33_279 lower_33_2

theorem upper_35_279 : Upper (oddPrimorial 35) 279 111 :=
  upper_step 34 149 279 111 0
    (by decide) prime_34 upper_34_279 lower_34_1

theorem upper_36_279 : Upper (oddPrimorial 36) 279 111 :=
  upper_step 35 151 279 111 0
    (by decide) prime_35 upper_35_279 lower_35_1

theorem upper_37_279 : Upper (oddPrimorial 37) 279 111 :=
  upper_step 36 157 279 111 0
    (by decide) prime_36 upper_36_279 lower_36_1

theorem upper_38_279 : Upper (oddPrimorial 38) 279 111 :=
  upper_step 37 163 279 111 0
    (by decide) prime_37 upper_37_279 lower_37_1

theorem upper_39_279 : Upper (oddPrimorial 39) 279 111 :=
  upper_step 38 167 279 111 0
    (by decide) prime_38 upper_38_279 lower_38_1

theorem upper_40_279 : Upper (oddPrimorial 40) 279 111 :=
  upper_step 39 173 279 111 0
    (by decide) prime_39 upper_39_279 lower_39_1

theorem upper_41_279 : Upper (oddPrimorial 41) 279 111 :=
  upper_step 40 179 279 111 0
    (by decide) prime_40 upper_40_279 lower_40_1

theorem upper_42_279 : Upper (oddPrimorial 42) 279 111 :=
  upper_step 41 181 279 111 0
    (by decide) prime_41 upper_41_279 lower_41_1

theorem upper_43_279 : Upper (oddPrimorial 43) 279 111 :=
  upper_step 42 191 279 111 0
    (by decide) prime_42 upper_42_279 lower_42_1

theorem upper_44_279 : Upper (oddPrimorial 44) 279 111 :=
  upper_step 43 193 279 111 0
    (by decide) prime_43 upper_43_279 lower_43_1

theorem upper_45_279 : Upper (oddPrimorial 45) 279 111 :=
  upper_step 44 197 279 111 0
    (by decide) prime_44 upper_44_279 lower_44_1

theorem upper_46_279 : Upper (oddPrimorial 46) 279 111 :=
  upper_step 45 199 279 111 0
    (by decide) prime_45 upper_45_279 lower_45_1

theorem upper_47_279 : Upper (oddPrimorial 47) 279 111 :=
  upper_step 46 211 279 111 0
    (by decide) prime_46 upper_46_279 lower_46_1

theorem upper_48_279 : Upper (oddPrimorial 48) 279 111 :=
  upper_step 47 223 279 111 0
    (by decide) prime_47 upper_47_279 lower_47_1

theorem upper_49_279 : Upper (oddPrimorial 49) 279 111 :=
  upper_step 48 227 279 111 0
    (by decide) prime_48 upper_48_279 lower_48_1

theorem upper_50_279 : Upper (oddPrimorial 50) 279 111 :=
  upper_step 49 229 279 111 0
    (by decide) prime_49 upper_49_279 lower_49_1

theorem upper_51_279 : Upper (oddPrimorial 51) 279 111 :=
  upper_step 50 233 279 111 0
    (by decide) prime_50 upper_50_279 lower_50_1

theorem upper_52_279 : Upper (oddPrimorial 52) 279 111 :=
  upper_step 51 239 279 111 0
    (by decide) prime_51 upper_51_279 lower_51_1

theorem upper_53_279 : Upper (oddPrimorial 53) 279 111 :=
  upper_step 52 241 279 111 0
    (by decide) prime_52 upper_52_279 lower_52_1

theorem upper_54_279 : Upper (oddPrimorial 54) 279 111 :=
  upper_step 53 251 279 111 0
    (by decide) prime_53 upper_53_279 lower_53_1

theorem upper_55_279 : Upper (oddPrimorial 55) 279 111 :=
  upper_step 54 257 279 111 0
    (by decide) prime_54 upper_54_279 lower_54_1

theorem upper_56_279 : Upper (oddPrimorial 56) 279 111 :=
  upper_step 55 263 279 111 0
    (by decide) prime_55 upper_55_279 lower_55_1

theorem upper_57_279 : Upper (oddPrimorial 57) 279 111 :=
  upper_step 56 269 279 111 0
    (by decide) prime_56 upper_56_279 lower_56_1

theorem upper_58_279 : Upper (oddPrimorial 58) 279 111 :=
  upper_step 57 271 279 111 0
    (by decide) prime_57 upper_57_279 lower_57_1

theorem upper_59_279 : Upper (oddPrimorial 59) 279 111 :=
  upper_step 58 277 279 111 0
    (by decide) prime_58 upper_58_279 lower_58_1

theorem upper_63_279 : Upper (oddPrimorial 63) 279 111 :=
  upper_divisor_mono (oddPrimorial_dvd (show 59 ≤ 63 by decide)) upper_59_279

theorem lower_64_86553 : Lower (oddPrimorial 64) 86553 12540 :=
  lower_step 63 311 86553 12651 111
    (by decide) prime_63 lower_63_86553 upper_63_279

theorem upper_6_277 : Upper (oddPrimorial 6) 277 112 :=
  upper_base 277 112 wheel_upper_277

theorem upper_7_277 : Upper (oddPrimorial 7) 277 110 :=
  upper_step 6 17 277 112 2
    (by decide) prime_6 upper_6_277 lower_6_16

theorem upper_8_277 : Upper (oddPrimorial 8) 277 110 :=
  upper_step 7 19 277 110 0
    (by decide) prime_7 upper_7_277 lower_7_14

theorem upper_9_277 : Upper (oddPrimorial 9) 277 110 :=
  upper_step 8 23 277 110 0
    (by decide) prime_8 upper_8_277 lower_8_12

theorem upper_10_277 : Upper (oddPrimorial 10) 277 110 :=
  upper_step 9 29 277 110 0
    (by decide) prime_9 upper_9_277 lower_9_9

theorem lower_10_8 : Lower (oddPrimorial 10) 8 0 :=
  lower_trivial _ _

theorem upper_11_277 : Upper (oddPrimorial 11) 277 110 :=
  upper_step 10 31 277 110 0
    (by decide) prime_10 upper_10_277 lower_10_8

theorem upper_12_277 : Upper (oddPrimorial 12) 277 110 :=
  upper_step 11 37 277 110 0
    (by decide) prime_11 upper_11_277 lower_11_7

theorem upper_13_277 : Upper (oddPrimorial 13) 277 110 :=
  upper_step 12 41 277 110 0
    (by decide) prime_12 upper_12_277 lower_12_6

theorem upper_14_277 : Upper (oddPrimorial 14) 277 110 :=
  upper_step 13 43 277 110 0
    (by decide) prime_13 upper_13_277 lower_13_6

theorem upper_15_277 : Upper (oddPrimorial 15) 277 110 :=
  upper_step 14 47 277 110 0
    (by decide) prime_14 upper_14_277 lower_14_5

theorem upper_16_277 : Upper (oddPrimorial 16) 277 110 :=
  upper_step 15 53 277 110 0
    (by decide) prime_15 upper_15_277 lower_15_5

theorem upper_17_277 : Upper (oddPrimorial 17) 277 110 :=
  upper_step 16 59 277 110 0
    (by decide) prime_16 upper_16_277 lower_16_4

theorem upper_18_277 : Upper (oddPrimorial 18) 277 110 :=
  upper_step 17 61 277 110 0
    (by decide) prime_17 upper_17_277 lower_17_4

theorem upper_19_277 : Upper (oddPrimorial 19) 277 110 :=
  upper_step 18 67 277 110 0
    (by decide) prime_18 upper_18_277 lower_18_4

theorem upper_20_277 : Upper (oddPrimorial 20) 277 110 :=
  upper_step 19 71 277 110 0
    (by decide) prime_19 upper_19_277 lower_19_3

theorem upper_21_277 : Upper (oddPrimorial 21) 277 110 :=
  upper_step 20 73 277 110 0
    (by decide) prime_20 upper_20_277 lower_20_3

theorem upper_22_277 : Upper (oddPrimorial 22) 277 110 :=
  upper_step 21 79 277 110 0
    (by decide) prime_21 upper_21_277 lower_21_3

theorem upper_23_277 : Upper (oddPrimorial 23) 277 110 :=
  upper_step 22 83 277 110 0
    (by decide) prime_22 upper_22_277 lower_22_3

theorem upper_24_277 : Upper (oddPrimorial 24) 277 110 :=
  upper_step 23 89 277 110 0
    (by decide) prime_23 upper_23_277 lower_23_3

theorem upper_25_277 : Upper (oddPrimorial 25) 277 110 :=
  upper_step 24 97 277 110 0
    (by decide) prime_24 upper_24_277 lower_24_2

theorem upper_26_277 : Upper (oddPrimorial 26) 277 110 :=
  upper_step 25 101 277 110 0
    (by decide) prime_25 upper_25_277 lower_25_2

theorem upper_27_277 : Upper (oddPrimorial 27) 277 110 :=
  upper_step 26 103 277 110 0
    (by decide) prime_26 upper_26_277 lower_26_2

theorem upper_28_277 : Upper (oddPrimorial 28) 277 110 :=
  upper_step 27 107 277 110 0
    (by decide) prime_27 upper_27_277 lower_27_2

theorem upper_29_277 : Upper (oddPrimorial 29) 277 110 :=
  upper_step 28 109 277 110 0
    (by decide) prime_28 upper_28_277 lower_28_2

theorem upper_30_277 : Upper (oddPrimorial 30) 277 110 :=
  upper_step 29 113 277 110 0
    (by decide) prime_29 upper_29_277 lower_29_2

theorem upper_31_277 : Upper (oddPrimorial 31) 277 110 :=
  upper_step 30 127 277 110 0
    (by decide) prime_30 upper_30_277 lower_30_2

theorem upper_32_277 : Upper (oddPrimorial 32) 277 110 :=
  upper_step 31 131 277 110 0
    (by decide) prime_31 upper_31_277 lower_31_2

theorem upper_33_277 : Upper (oddPrimorial 33) 277 110 :=
  upper_step 32 137 277 110 0
    (by decide) prime_32 upper_32_277 lower_32_2

theorem lower_33_1 : Lower (oddPrimorial 33) 1 0 :=
  lower_trivial _ _

theorem upper_34_277 : Upper (oddPrimorial 34) 277 110 :=
  upper_step 33 139 277 110 0
    (by decide) prime_33 upper_33_277 lower_33_1

theorem upper_35_277 : Upper (oddPrimorial 35) 277 110 :=
  upper_step 34 149 277 110 0
    (by decide) prime_34 upper_34_277 lower_34_1

theorem upper_36_277 : Upper (oddPrimorial 36) 277 110 :=
  upper_step 35 151 277 110 0
    (by decide) prime_35 upper_35_277 lower_35_1

theorem upper_37_277 : Upper (oddPrimorial 37) 277 110 :=
  upper_step 36 157 277 110 0
    (by decide) prime_36 upper_36_277 lower_36_1

theorem upper_38_277 : Upper (oddPrimorial 38) 277 110 :=
  upper_step 37 163 277 110 0
    (by decide) prime_37 upper_37_277 lower_37_1

theorem upper_39_277 : Upper (oddPrimorial 39) 277 110 :=
  upper_step 38 167 277 110 0
    (by decide) prime_38 upper_38_277 lower_38_1

theorem upper_40_277 : Upper (oddPrimorial 40) 277 110 :=
  upper_step 39 173 277 110 0
    (by decide) prime_39 upper_39_277 lower_39_1

theorem upper_41_277 : Upper (oddPrimorial 41) 277 110 :=
  upper_step 40 179 277 110 0
    (by decide) prime_40 upper_40_277 lower_40_1

theorem upper_42_277 : Upper (oddPrimorial 42) 277 110 :=
  upper_step 41 181 277 110 0
    (by decide) prime_41 upper_41_277 lower_41_1

theorem upper_43_277 : Upper (oddPrimorial 43) 277 110 :=
  upper_step 42 191 277 110 0
    (by decide) prime_42 upper_42_277 lower_42_1

theorem upper_44_277 : Upper (oddPrimorial 44) 277 110 :=
  upper_step 43 193 277 110 0
    (by decide) prime_43 upper_43_277 lower_43_1

theorem upper_45_277 : Upper (oddPrimorial 45) 277 110 :=
  upper_step 44 197 277 110 0
    (by decide) prime_44 upper_44_277 lower_44_1

theorem upper_46_277 : Upper (oddPrimorial 46) 277 110 :=
  upper_step 45 199 277 110 0
    (by decide) prime_45 upper_45_277 lower_45_1

theorem upper_47_277 : Upper (oddPrimorial 47) 277 110 :=
  upper_step 46 211 277 110 0
    (by decide) prime_46 upper_46_277 lower_46_1

theorem upper_48_277 : Upper (oddPrimorial 48) 277 110 :=
  upper_step 47 223 277 110 0
    (by decide) prime_47 upper_47_277 lower_47_1

theorem upper_49_277 : Upper (oddPrimorial 49) 277 110 :=
  upper_step 48 227 277 110 0
    (by decide) prime_48 upper_48_277 lower_48_1

theorem upper_50_277 : Upper (oddPrimorial 50) 277 110 :=
  upper_step 49 229 277 110 0
    (by decide) prime_49 upper_49_277 lower_49_1

theorem upper_51_277 : Upper (oddPrimorial 51) 277 110 :=
  upper_step 50 233 277 110 0
    (by decide) prime_50 upper_50_277 lower_50_1

theorem upper_52_277 : Upper (oddPrimorial 52) 277 110 :=
  upper_step 51 239 277 110 0
    (by decide) prime_51 upper_51_277 lower_51_1

theorem upper_53_277 : Upper (oddPrimorial 53) 277 110 :=
  upper_step 52 241 277 110 0
    (by decide) prime_52 upper_52_277 lower_52_1

theorem upper_54_277 : Upper (oddPrimorial 54) 277 110 :=
  upper_step 53 251 277 110 0
    (by decide) prime_53 upper_53_277 lower_53_1

theorem upper_55_277 : Upper (oddPrimorial 55) 277 110 :=
  upper_step 54 257 277 110 0
    (by decide) prime_54 upper_54_277 lower_54_1

theorem upper_56_277 : Upper (oddPrimorial 56) 277 110 :=
  upper_step 55 263 277 110 0
    (by decide) prime_55 upper_55_277 lower_55_1

theorem upper_57_277 : Upper (oddPrimorial 57) 277 110 :=
  upper_step 56 269 277 110 0
    (by decide) prime_56 upper_56_277 lower_56_1

theorem upper_58_277 : Upper (oddPrimorial 58) 277 110 :=
  upper_step 57 271 277 110 0
    (by decide) prime_57 upper_57_277 lower_57_1

theorem upper_59_277 : Upper (oddPrimorial 59) 277 110 :=
  upper_step 58 277 277 110 0
    (by decide) prime_58 upper_58_277 lower_58_1

theorem upper_64_277 : Upper (oddPrimorial 64) 277 110 :=
  upper_divisor_mono (oddPrimorial_dvd (show 59 ≤ 64 by decide)) upper_59_277

theorem lower_65_86553 : Lower (oddPrimorial 65) 86553 12430 :=
  lower_step 64 313 86553 12540 110
    (by decide) prime_64 lower_64_86553 upper_64_277

theorem upper_6_274 : Upper (oddPrimorial 6) 274 111 :=
  upper_base 274 111 wheel_upper_274

theorem upper_7_274 : Upper (oddPrimorial 7) 274 109 :=
  upper_step 6 17 274 111 2
    (by decide) prime_6 upper_6_274 lower_6_16

theorem upper_8_274 : Upper (oddPrimorial 8) 274 109 :=
  upper_step 7 19 274 109 0
    (by decide) prime_7 upper_7_274 lower_7_14

theorem lower_8_11 : Lower (oddPrimorial 8) 11 0 :=
  lower_trivial _ _

theorem upper_9_274 : Upper (oddPrimorial 9) 274 109 :=
  upper_step 8 23 274 109 0
    (by decide) prime_8 upper_8_274 lower_8_11

theorem upper_10_274 : Upper (oddPrimorial 10) 274 109 :=
  upper_step 9 29 274 109 0
    (by decide) prime_9 upper_9_274 lower_9_9

theorem upper_11_274 : Upper (oddPrimorial 11) 274 109 :=
  upper_step 10 31 274 109 0
    (by decide) prime_10 upper_10_274 lower_10_8

theorem upper_12_274 : Upper (oddPrimorial 12) 274 109 :=
  upper_step 11 37 274 109 0
    (by decide) prime_11 upper_11_274 lower_11_7

theorem upper_13_274 : Upper (oddPrimorial 13) 274 109 :=
  upper_step 12 41 274 109 0
    (by decide) prime_12 upper_12_274 lower_12_6

theorem upper_14_274 : Upper (oddPrimorial 14) 274 109 :=
  upper_step 13 43 274 109 0
    (by decide) prime_13 upper_13_274 lower_13_6

theorem upper_15_274 : Upper (oddPrimorial 15) 274 109 :=
  upper_step 14 47 274 109 0
    (by decide) prime_14 upper_14_274 lower_14_5

theorem upper_16_274 : Upper (oddPrimorial 16) 274 109 :=
  upper_step 15 53 274 109 0
    (by decide) prime_15 upper_15_274 lower_15_5

theorem upper_17_274 : Upper (oddPrimorial 17) 274 109 :=
  upper_step 16 59 274 109 0
    (by decide) prime_16 upper_16_274 lower_16_4

theorem upper_18_274 : Upper (oddPrimorial 18) 274 109 :=
  upper_step 17 61 274 109 0
    (by decide) prime_17 upper_17_274 lower_17_4

theorem upper_19_274 : Upper (oddPrimorial 19) 274 109 :=
  upper_step 18 67 274 109 0
    (by decide) prime_18 upper_18_274 lower_18_4

theorem upper_20_274 : Upper (oddPrimorial 20) 274 109 :=
  upper_step 19 71 274 109 0
    (by decide) prime_19 upper_19_274 lower_19_3

theorem upper_21_274 : Upper (oddPrimorial 21) 274 109 :=
  upper_step 20 73 274 109 0
    (by decide) prime_20 upper_20_274 lower_20_3

theorem upper_22_274 : Upper (oddPrimorial 22) 274 109 :=
  upper_step 21 79 274 109 0
    (by decide) prime_21 upper_21_274 lower_21_3

theorem upper_23_274 : Upper (oddPrimorial 23) 274 109 :=
  upper_step 22 83 274 109 0
    (by decide) prime_22 upper_22_274 lower_22_3

theorem upper_24_274 : Upper (oddPrimorial 24) 274 109 :=
  upper_step 23 89 274 109 0
    (by decide) prime_23 upper_23_274 lower_23_3

theorem upper_25_274 : Upper (oddPrimorial 25) 274 109 :=
  upper_step 24 97 274 109 0
    (by decide) prime_24 upper_24_274 lower_24_2

theorem upper_26_274 : Upper (oddPrimorial 26) 274 109 :=
  upper_step 25 101 274 109 0
    (by decide) prime_25 upper_25_274 lower_25_2

theorem upper_27_274 : Upper (oddPrimorial 27) 274 109 :=
  upper_step 26 103 274 109 0
    (by decide) prime_26 upper_26_274 lower_26_2

theorem upper_28_274 : Upper (oddPrimorial 28) 274 109 :=
  upper_step 27 107 274 109 0
    (by decide) prime_27 upper_27_274 lower_27_2

theorem upper_29_274 : Upper (oddPrimorial 29) 274 109 :=
  upper_step 28 109 274 109 0
    (by decide) prime_28 upper_28_274 lower_28_2

theorem upper_30_274 : Upper (oddPrimorial 30) 274 109 :=
  upper_step 29 113 274 109 0
    (by decide) prime_29 upper_29_274 lower_29_2

theorem upper_31_274 : Upper (oddPrimorial 31) 274 109 :=
  upper_step 30 127 274 109 0
    (by decide) prime_30 upper_30_274 lower_30_2

theorem upper_32_274 : Upper (oddPrimorial 32) 274 109 :=
  upper_step 31 131 274 109 0
    (by decide) prime_31 upper_31_274 lower_31_2

theorem upper_33_274 : Upper (oddPrimorial 33) 274 109 :=
  upper_step 32 137 274 109 0
    (by decide) prime_32 upper_32_274 lower_32_2

theorem upper_34_274 : Upper (oddPrimorial 34) 274 109 :=
  upper_step 33 139 274 109 0
    (by decide) prime_33 upper_33_274 lower_33_1

theorem upper_35_274 : Upper (oddPrimorial 35) 274 109 :=
  upper_step 34 149 274 109 0
    (by decide) prime_34 upper_34_274 lower_34_1

theorem upper_36_274 : Upper (oddPrimorial 36) 274 109 :=
  upper_step 35 151 274 109 0
    (by decide) prime_35 upper_35_274 lower_35_1

theorem upper_37_274 : Upper (oddPrimorial 37) 274 109 :=
  upper_step 36 157 274 109 0
    (by decide) prime_36 upper_36_274 lower_36_1

theorem upper_38_274 : Upper (oddPrimorial 38) 274 109 :=
  upper_step 37 163 274 109 0
    (by decide) prime_37 upper_37_274 lower_37_1

theorem upper_39_274 : Upper (oddPrimorial 39) 274 109 :=
  upper_step 38 167 274 109 0
    (by decide) prime_38 upper_38_274 lower_38_1

theorem upper_40_274 : Upper (oddPrimorial 40) 274 109 :=
  upper_step 39 173 274 109 0
    (by decide) prime_39 upper_39_274 lower_39_1

theorem upper_41_274 : Upper (oddPrimorial 41) 274 109 :=
  upper_step 40 179 274 109 0
    (by decide) prime_40 upper_40_274 lower_40_1

theorem upper_42_274 : Upper (oddPrimorial 42) 274 109 :=
  upper_step 41 181 274 109 0
    (by decide) prime_41 upper_41_274 lower_41_1

theorem upper_43_274 : Upper (oddPrimorial 43) 274 109 :=
  upper_step 42 191 274 109 0
    (by decide) prime_42 upper_42_274 lower_42_1

theorem upper_44_274 : Upper (oddPrimorial 44) 274 109 :=
  upper_step 43 193 274 109 0
    (by decide) prime_43 upper_43_274 lower_43_1

theorem upper_45_274 : Upper (oddPrimorial 45) 274 109 :=
  upper_step 44 197 274 109 0
    (by decide) prime_44 upper_44_274 lower_44_1

theorem upper_46_274 : Upper (oddPrimorial 46) 274 109 :=
  upper_step 45 199 274 109 0
    (by decide) prime_45 upper_45_274 lower_45_1

theorem upper_47_274 : Upper (oddPrimorial 47) 274 109 :=
  upper_step 46 211 274 109 0
    (by decide) prime_46 upper_46_274 lower_46_1

theorem upper_48_274 : Upper (oddPrimorial 48) 274 109 :=
  upper_step 47 223 274 109 0
    (by decide) prime_47 upper_47_274 lower_47_1

theorem upper_49_274 : Upper (oddPrimorial 49) 274 109 :=
  upper_step 48 227 274 109 0
    (by decide) prime_48 upper_48_274 lower_48_1

theorem upper_50_274 : Upper (oddPrimorial 50) 274 109 :=
  upper_step 49 229 274 109 0
    (by decide) prime_49 upper_49_274 lower_49_1

theorem upper_51_274 : Upper (oddPrimorial 51) 274 109 :=
  upper_step 50 233 274 109 0
    (by decide) prime_50 upper_50_274 lower_50_1

theorem upper_52_274 : Upper (oddPrimorial 52) 274 109 :=
  upper_step 51 239 274 109 0
    (by decide) prime_51 upper_51_274 lower_51_1

theorem upper_53_274 : Upper (oddPrimorial 53) 274 109 :=
  upper_step 52 241 274 109 0
    (by decide) prime_52 upper_52_274 lower_52_1

theorem upper_54_274 : Upper (oddPrimorial 54) 274 109 :=
  upper_step 53 251 274 109 0
    (by decide) prime_53 upper_53_274 lower_53_1

theorem upper_55_274 : Upper (oddPrimorial 55) 274 109 :=
  upper_step 54 257 274 109 0
    (by decide) prime_54 upper_54_274 lower_54_1

theorem upper_56_274 : Upper (oddPrimorial 56) 274 109 :=
  upper_step 55 263 274 109 0
    (by decide) prime_55 upper_55_274 lower_55_1

theorem upper_57_274 : Upper (oddPrimorial 57) 274 109 :=
  upper_step 56 269 274 109 0
    (by decide) prime_56 upper_56_274 lower_56_1

theorem upper_58_274 : Upper (oddPrimorial 58) 274 109 :=
  upper_step 57 271 274 109 0
    (by decide) prime_57 upper_57_274 lower_57_1

end JacobsthalH434
