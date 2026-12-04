import H612.Sieve1_0
import H612.Sieve1_1
import H612.Sieve1_2
import H612.Sieve1_3


namespace JacobsthalH612
open JacobsthalFormal

theorem upper_4_467 : Upper (oddPrimorial 4) 467 215 :=
  upper_base 467 23 wheel_upper_47

theorem upper_5_467 : Upper (oddPrimorial 5) 467 197 :=
  upper_step 4 11 467 215 18
    (by decide) prime_4 upper_4_467 lower_4_42

theorem upper_6_467 : Upper (oddPrimorial 6) 467 185 :=
  upper_step 5 13 467 197 12
    (by decide) prime_5 upper_5_467 lower_5_35

theorem upper_7_467 : Upper (oddPrimorial 7) 467 178 :=
  upper_step 6 17 467 185 7
    (by decide) prime_6 upper_6_467 lower_6_27

theorem upper_8_467 : Upper (oddPrimorial 8) 467 175 :=
  upper_step 7 19 467 178 3
    (by decide) prime_7 upper_7_467 lower_7_24

theorem upper_9_467 : Upper (oddPrimorial 9) 467 175 :=
  upper_step 8 23 467 175 0
    (by decide) prime_8 upper_8_467 (lower_trivial (oddPrimorial 8) 20)

theorem upper_10_467 : Upper (oddPrimorial 10) 467 175 :=
  upper_step 9 29 467 175 0
    (by decide) prime_9 upper_9_467 (lower_trivial (oddPrimorial 9) 16)

theorem upper_11_467 : Upper (oddPrimorial 11) 467 175 :=
  upper_step 10 31 467 175 0
    (by decide) prime_10 upper_10_467 (lower_trivial (oddPrimorial 10) 15)

theorem upper_12_467 : Upper (oddPrimorial 12) 467 175 :=
  upper_step 11 37 467 175 0
    (by decide) prime_11 upper_11_467 (lower_trivial (oddPrimorial 11) 12)

theorem upper_13_467 : Upper (oddPrimorial 13) 467 175 :=
  upper_step 12 41 467 175 0
    (by decide) prime_12 upper_12_467 (lower_trivial (oddPrimorial 12) 11)

theorem upper_14_467 : Upper (oddPrimorial 14) 467 175 :=
  upper_step 13 43 467 175 0
    (by decide) prime_13 upper_13_467 (lower_trivial (oddPrimorial 13) 10)

theorem upper_15_467 : Upper (oddPrimorial 15) 467 175 :=
  upper_step 14 47 467 175 0
    (by decide) prime_14 upper_14_467 (lower_trivial (oddPrimorial 14) 9)

theorem upper_16_467 : Upper (oddPrimorial 16) 467 175 :=
  upper_step 15 53 467 175 0
    (by decide) prime_15 upper_15_467 (lower_trivial (oddPrimorial 15) 8)

theorem upper_17_467 : Upper (oddPrimorial 17) 467 175 :=
  upper_step 16 59 467 175 0
    (by decide) prime_16 upper_16_467 (lower_trivial (oddPrimorial 16) 7)

theorem upper_18_467 : Upper (oddPrimorial 18) 467 175 :=
  upper_step 17 61 467 175 0
    (by decide) prime_17 upper_17_467 (lower_trivial (oddPrimorial 17) 7)

theorem upper_19_467 : Upper (oddPrimorial 19) 467 175 :=
  upper_step 18 67 467 175 0
    (by decide) prime_18 upper_18_467 (lower_trivial (oddPrimorial 18) 6)

theorem upper_20_467 : Upper (oddPrimorial 20) 467 175 :=
  upper_step 19 71 467 175 0
    (by decide) prime_19 upper_19_467 (lower_trivial (oddPrimorial 19) 6)

theorem upper_21_467 : Upper (oddPrimorial 21) 467 175 :=
  upper_step 20 73 467 175 0
    (by decide) prime_20 upper_20_467 (lower_trivial (oddPrimorial 20) 6)

theorem upper_22_467 : Upper (oddPrimorial 22) 467 175 :=
  upper_step 21 79 467 175 0
    (by decide) prime_21 upper_21_467 (lower_trivial (oddPrimorial 21) 5)

theorem upper_23_467 : Upper (oddPrimorial 23) 467 175 :=
  upper_step 22 83 467 175 0
    (by decide) prime_22 upper_22_467 (lower_trivial (oddPrimorial 22) 5)

theorem upper_24_467 : Upper (oddPrimorial 24) 467 175 :=
  upper_step 23 89 467 175 0
    (by decide) prime_23 upper_23_467 (lower_trivial (oddPrimorial 23) 5)

theorem upper_25_467 : Upper (oddPrimorial 25) 467 175 :=
  upper_step 24 97 467 175 0
    (by decide) prime_24 upper_24_467 (lower_trivial (oddPrimorial 24) 4)

theorem upper_26_467 : Upper (oddPrimorial 26) 467 175 :=
  upper_step 25 101 467 175 0
    (by decide) prime_25 upper_25_467 (lower_trivial (oddPrimorial 25) 4)

theorem upper_27_467 : Upper (oddPrimorial 27) 467 175 :=
  upper_step 26 103 467 175 0
    (by decide) prime_26 upper_26_467 (lower_trivial (oddPrimorial 26) 4)

theorem upper_28_467 : Upper (oddPrimorial 28) 467 175 :=
  upper_step 27 107 467 175 0
    (by decide) prime_27 upper_27_467 (lower_trivial (oddPrimorial 27) 4)

theorem upper_29_467 : Upper (oddPrimorial 29) 467 175 :=
  upper_step 28 109 467 175 0
    (by decide) prime_28 upper_28_467 (lower_trivial (oddPrimorial 28) 4)

theorem upper_30_467 : Upper (oddPrimorial 30) 467 175 :=
  upper_step 29 113 467 175 0
    (by decide) prime_29 upper_29_467 (lower_trivial (oddPrimorial 29) 4)

theorem upper_31_467 : Upper (oddPrimorial 31) 467 175 :=
  upper_step 30 127 467 175 0
    (by decide) prime_30 upper_30_467 (lower_trivial (oddPrimorial 30) 3)

theorem upper_32_467 : Upper (oddPrimorial 32) 467 175 :=
  upper_step 31 131 467 175 0
    (by decide) prime_31 upper_31_467 (lower_trivial (oddPrimorial 31) 3)

theorem upper_33_467 : Upper (oddPrimorial 33) 467 175 :=
  upper_step 32 137 467 175 0
    (by decide) prime_32 upper_32_467 (lower_trivial (oddPrimorial 32) 3)

theorem upper_34_467 : Upper (oddPrimorial 34) 467 175 :=
  upper_step 33 139 467 175 0
    (by decide) prime_33 upper_33_467 (lower_trivial (oddPrimorial 33) 3)

theorem upper_35_467 : Upper (oddPrimorial 35) 467 175 :=
  upper_step 34 149 467 175 0
    (by decide) prime_34 upper_34_467 (lower_trivial (oddPrimorial 34) 3)

theorem upper_36_467 : Upper (oddPrimorial 36) 467 175 :=
  upper_step 35 151 467 175 0
    (by decide) prime_35 upper_35_467 (lower_trivial (oddPrimorial 35) 3)

theorem upper_37_467 : Upper (oddPrimorial 37) 467 175 :=
  upper_step 36 157 467 175 0
    (by decide) prime_36 upper_36_467 (lower_trivial (oddPrimorial 36) 2)

theorem upper_38_467 : Upper (oddPrimorial 38) 467 175 :=
  upper_step 37 163 467 175 0
    (by decide) prime_37 upper_37_467 (lower_trivial (oddPrimorial 37) 2)

theorem upper_39_467 : Upper (oddPrimorial 39) 467 175 :=
  upper_step 38 167 467 175 0
    (by decide) prime_38 upper_38_467 (lower_trivial (oddPrimorial 38) 2)

theorem upper_40_467 : Upper (oddPrimorial 40) 467 175 :=
  upper_step 39 173 467 175 0
    (by decide) prime_39 upper_39_467 (lower_trivial (oddPrimorial 39) 2)

theorem upper_41_467 : Upper (oddPrimorial 41) 467 175 :=
  upper_step 40 179 467 175 0
    (by decide) prime_40 upper_40_467 (lower_trivial (oddPrimorial 40) 2)

theorem upper_42_467 : Upper (oddPrimorial 42) 467 175 :=
  upper_step 41 181 467 175 0
    (by decide) prime_41 upper_41_467 (lower_trivial (oddPrimorial 41) 2)

theorem upper_43_467 : Upper (oddPrimorial 43) 467 175 :=
  upper_step 42 191 467 175 0
    (by decide) prime_42 upper_42_467 (lower_trivial (oddPrimorial 42) 2)

theorem upper_44_467 : Upper (oddPrimorial 44) 467 175 :=
  upper_step 43 193 467 175 0
    (by decide) prime_43 upper_43_467 (lower_trivial (oddPrimorial 43) 2)

theorem upper_45_467 : Upper (oddPrimorial 45) 467 175 :=
  upper_step 44 197 467 175 0
    (by decide) prime_44 upper_44_467 (lower_trivial (oddPrimorial 44) 2)

theorem upper_46_467 : Upper (oddPrimorial 46) 467 175 :=
  upper_step 45 199 467 175 0
    (by decide) prime_45 upper_45_467 (lower_trivial (oddPrimorial 45) 2)

theorem upper_47_467 : Upper (oddPrimorial 47) 467 175 :=
  upper_step 46 211 467 175 0
    (by decide) prime_46 upper_46_467 (lower_trivial (oddPrimorial 46) 2)

theorem upper_48_467 : Upper (oddPrimorial 48) 467 175 :=
  upper_step 47 223 467 175 0
    (by decide) prime_47 upper_47_467 (lower_trivial (oddPrimorial 47) 2)

theorem upper_49_467 : Upper (oddPrimorial 49) 467 175 :=
  upper_step 48 227 467 175 0
    (by decide) prime_48 upper_48_467 (lower_trivial (oddPrimorial 48) 2)

theorem upper_50_467 : Upper (oddPrimorial 50) 467 175 :=
  upper_step 49 229 467 175 0
    (by decide) prime_49 upper_49_467 (lower_trivial (oddPrimorial 49) 2)

theorem upper_51_467 : Upper (oddPrimorial 51) 467 175 :=
  upper_step 50 233 467 175 0
    (by decide) prime_50 upper_50_467 (lower_trivial (oddPrimorial 50) 2)

theorem upper_52_467 : Upper (oddPrimorial 52) 467 175 :=
  upper_step 51 239 467 175 0
    (by decide) prime_51 upper_51_467 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_467 : Upper (oddPrimorial 53) 467 175 :=
  upper_step 52 241 467 175 0
    (by decide) prime_52 upper_52_467 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_467 : Upper (oddPrimorial 54) 467 175 :=
  upper_step 53 251 467 175 0
    (by decide) prime_53 upper_53_467 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_467 : Upper (oddPrimorial 55) 467 175 :=
  upper_step 54 257 467 175 0
    (by decide) prime_54 upper_54_467 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_467 : Upper (oddPrimorial 56) 467 175 :=
  upper_step 55 263 467 175 0
    (by decide) prime_55 upper_55_467 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_467 : Upper (oddPrimorial 57) 467 175 :=
  upper_step 56 269 467 175 0
    (by decide) prime_56 upper_56_467 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_467 : Upper (oddPrimorial 58) 467 175 :=
  upper_step 57 271 467 175 0
    (by decide) prime_57 upper_57_467 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_467 : Upper (oddPrimorial 59) 467 175 :=
  upper_step 58 277 467 175 0
    (by decide) prime_58 upper_58_467 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_467 : Upper (oddPrimorial 60) 467 175 :=
  upper_step 59 281 467 175 0
    (by decide) prime_59 upper_59_467 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_467 : Upper (oddPrimorial 61) 467 175 :=
  upper_step 60 283 467 175 0
    (by decide) prime_60 upper_60_467 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_467 : Upper (oddPrimorial 62) 467 175 :=
  upper_step 61 293 467 175 0
    (by decide) prime_61 upper_61_467 (lower_trivial (oddPrimorial 61) 1)

theorem upper_63_467 : Upper (oddPrimorial 63) 467 175 :=
  upper_step 62 307 467 175 0
    (by decide) prime_62 upper_62_467 (lower_trivial (oddPrimorial 62) 1)

theorem upper_64_467 : Upper (oddPrimorial 64) 467 175 :=
  upper_step 63 311 467 175 0
    (by decide) prime_63 upper_63_467 (lower_trivial (oddPrimorial 63) 1)

theorem upper_65_467 : Upper (oddPrimorial 65) 467 175 :=
  upper_step 64 313 467 175 0
    (by decide) prime_64 upper_64_467 (lower_trivial (oddPrimorial 64) 1)

theorem upper_66_467 : Upper (oddPrimorial 66) 467 175 :=
  upper_step 65 317 467 175 0
    (by decide) prime_65 upper_65_467 (lower_trivial (oddPrimorial 65) 1)

theorem upper_67_467 : Upper (oddPrimorial 67) 467 175 :=
  upper_step 66 331 467 175 0
    (by decide) prime_66 upper_66_467 (lower_trivial (oddPrimorial 66) 1)

theorem upper_68_467 : Upper (oddPrimorial 68) 467 175 :=
  upper_step 67 337 467 175 0
    (by decide) prime_67 upper_67_467 (lower_trivial (oddPrimorial 67) 1)

theorem upper_69_467 : Upper (oddPrimorial 69) 467 175 :=
  upper_step 68 347 467 175 0
    (by decide) prime_68 upper_68_467 (lower_trivial (oddPrimorial 68) 1)

theorem upper_70_467 : Upper (oddPrimorial 70) 467 175 :=
  upper_step 69 349 467 175 0
    (by decide) prime_69 upper_69_467 (lower_trivial (oddPrimorial 69) 1)

theorem upper_71_467 : Upper (oddPrimorial 71) 467 175 :=
  upper_step 70 353 467 175 0
    (by decide) prime_70 upper_70_467 (lower_trivial (oddPrimorial 70) 1)

theorem upper_72_467 : Upper (oddPrimorial 72) 467 175 :=
  upper_step 71 359 467 175 0
    (by decide) prime_71 upper_71_467 (lower_trivial (oddPrimorial 71) 1)

theorem upper_73_467 : Upper (oddPrimorial 73) 467 175 :=
  upper_step 72 367 467 175 0
    (by decide) prime_72 upper_72_467 (lower_trivial (oddPrimorial 72) 1)

theorem upper_74_467 : Upper (oddPrimorial 74) 467 175 :=
  upper_step 73 373 467 175 0
    (by decide) prime_73 upper_73_467 (lower_trivial (oddPrimorial 73) 1)

theorem upper_75_467 : Upper (oddPrimorial 75) 467 175 :=
  upper_step 74 379 467 175 0
    (by decide) prime_74 upper_74_467 (lower_trivial (oddPrimorial 74) 1)

theorem upper_76_467 : Upper (oddPrimorial 76) 467 175 :=
  upper_step 75 383 467 175 0
    (by decide) prime_75 upper_75_467 (lower_trivial (oddPrimorial 75) 1)

theorem upper_77_467 : Upper (oddPrimorial 77) 467 175 :=
  upper_step 76 389 467 175 0
    (by decide) prime_76 upper_76_467 (lower_trivial (oddPrimorial 76) 1)

theorem upper_78_467 : Upper (oddPrimorial 78) 467 175 :=
  upper_step 77 397 467 175 0
    (by decide) prime_77 upper_77_467 (lower_trivial (oddPrimorial 77) 1)

theorem upper_79_467 : Upper (oddPrimorial 79) 467 175 :=
  upper_step 78 401 467 175 0
    (by decide) prime_78 upper_78_467 (lower_trivial (oddPrimorial 78) 1)

theorem upper_80_467 : Upper (oddPrimorial 80) 467 175 :=
  upper_step 79 409 467 175 0
    (by decide) prime_79 upper_79_467 (lower_trivial (oddPrimorial 79) 1)

theorem upper_81_467 : Upper (oddPrimorial 81) 467 175 :=
  upper_step 80 419 467 175 0
    (by decide) prime_80 upper_80_467 (lower_trivial (oddPrimorial 80) 1)

theorem upper_82_467 : Upper (oddPrimorial 82) 467 175 :=
  upper_step 81 421 467 175 0
    (by decide) prime_81 upper_81_467 (lower_trivial (oddPrimorial 81) 1)

theorem upper_83_467 : Upper (oddPrimorial 83) 467 175 :=
  upper_step 82 431 467 175 0
    (by decide) prime_82 upper_82_467 (lower_trivial (oddPrimorial 82) 1)

theorem upper_84_467 : Upper (oddPrimorial 84) 467 175 :=
  upper_step 83 433 467 175 0
    (by decide) prime_83 upper_83_467 (lower_trivial (oddPrimorial 83) 1)

theorem upper_85_467 : Upper (oddPrimorial 85) 467 175 :=
  upper_step 84 439 467 175 0
    (by decide) prime_84 upper_84_467 (lower_trivial (oddPrimorial 84) 1)

theorem upper_86_467 : Upper (oddPrimorial 86) 467 175 :=
  upper_step 85 443 467 175 0
    (by decide) prime_85 upper_85_467 (lower_trivial (oddPrimorial 85) 1)

theorem upper_87_467 : Upper (oddPrimorial 87) 467 175 :=
  upper_step 86 449 467 175 0
    (by decide) prime_86 upper_86_467 (lower_trivial (oddPrimorial 86) 1)

theorem upper_88_467 : Upper (oddPrimorial 88) 467 175 :=
  upper_step 87 457 467 175 0
    (by decide) prime_87 upper_87_467 (lower_trivial (oddPrimorial 87) 1)

theorem upper_89_467 : Upper (oddPrimorial 89) 467 175 :=
  upper_step 88 461 467 175 0
    (by decide) prime_88 upper_88_467 (lower_trivial (oddPrimorial 88) 1)

theorem upper_90_467 : Upper (oddPrimorial 90) 467 175 :=
  upper_step 89 463 467 175 0
    (by decide) prime_89 upper_89_467 (lower_trivial (oddPrimorial 89) 1)

theorem upper_91_467 : Upper (oddPrimorial 91) 467 175 :=
  upper_step 90 467 467 175 0
    (by decide) prime_90 upper_90_467 (lower_trivial (oddPrimorial 90) 1)

theorem upper_4_449 : Upper (oddPrimorial 4) 449 207 :=
  upper_base 449 15 wheel_upper_29

theorem upper_5_449 : Upper (oddPrimorial 5) 449 190 :=
  upper_step 4 11 449 207 17
    (by decide) prime_4 upper_4_449 lower_4_40

theorem upper_6_449 : Upper (oddPrimorial 6) 449 179 :=
  upper_step 5 13 449 190 11
    (by decide) prime_5 upper_5_449 lower_5_34

theorem upper_7_449 : Upper (oddPrimorial 7) 449 173 :=
  upper_step 6 17 449 179 6
    (by decide) prime_6 upper_6_449 lower_6_26

theorem upper_8_449 : Upper (oddPrimorial 8) 449 170 :=
  upper_step 7 19 449 173 3
    (by decide) prime_7 upper_7_449 lower_7_23

theorem upper_9_449 : Upper (oddPrimorial 9) 449 170 :=
  upper_step 8 23 449 170 0
    (by decide) prime_8 upper_8_449 (lower_trivial (oddPrimorial 8) 19)

theorem upper_10_449 : Upper (oddPrimorial 10) 449 170 :=
  upper_step 9 29 449 170 0
    (by decide) prime_9 upper_9_449 (lower_trivial (oddPrimorial 9) 15)

theorem upper_11_449 : Upper (oddPrimorial 11) 449 170 :=
  upper_step 10 31 449 170 0
    (by decide) prime_10 upper_10_449 (lower_trivial (oddPrimorial 10) 14)

theorem upper_12_449 : Upper (oddPrimorial 12) 449 170 :=
  upper_step 11 37 449 170 0
    (by decide) prime_11 upper_11_449 (lower_trivial (oddPrimorial 11) 12)

theorem upper_13_449 : Upper (oddPrimorial 13) 449 170 :=
  upper_step 12 41 449 170 0
    (by decide) prime_12 upper_12_449 (lower_trivial (oddPrimorial 12) 10)

theorem upper_14_449 : Upper (oddPrimorial 14) 449 170 :=
  upper_step 13 43 449 170 0
    (by decide) prime_13 upper_13_449 (lower_trivial (oddPrimorial 13) 10)

theorem upper_15_449 : Upper (oddPrimorial 15) 449 170 :=
  upper_step 14 47 449 170 0
    (by decide) prime_14 upper_14_449 (lower_trivial (oddPrimorial 14) 9)

theorem upper_16_449 : Upper (oddPrimorial 16) 449 170 :=
  upper_step 15 53 449 170 0
    (by decide) prime_15 upper_15_449 (lower_trivial (oddPrimorial 15) 8)

theorem upper_17_449 : Upper (oddPrimorial 17) 449 170 :=
  upper_step 16 59 449 170 0
    (by decide) prime_16 upper_16_449 (lower_trivial (oddPrimorial 16) 7)

theorem upper_18_449 : Upper (oddPrimorial 18) 449 170 :=
  upper_step 17 61 449 170 0
    (by decide) prime_17 upper_17_449 (lower_trivial (oddPrimorial 17) 7)

theorem upper_19_449 : Upper (oddPrimorial 19) 449 170 :=
  upper_step 18 67 449 170 0
    (by decide) prime_18 upper_18_449 (lower_trivial (oddPrimorial 18) 6)

theorem upper_20_449 : Upper (oddPrimorial 20) 449 170 :=
  upper_step 19 71 449 170 0
    (by decide) prime_19 upper_19_449 (lower_trivial (oddPrimorial 19) 6)

theorem upper_21_449 : Upper (oddPrimorial 21) 449 170 :=
  upper_step 20 73 449 170 0
    (by decide) prime_20 upper_20_449 (lower_trivial (oddPrimorial 20) 6)

theorem upper_22_449 : Upper (oddPrimorial 22) 449 170 :=
  upper_step 21 79 449 170 0
    (by decide) prime_21 upper_21_449 (lower_trivial (oddPrimorial 21) 5)

theorem upper_23_449 : Upper (oddPrimorial 23) 449 170 :=
  upper_step 22 83 449 170 0
    (by decide) prime_22 upper_22_449 (lower_trivial (oddPrimorial 22) 5)

theorem upper_24_449 : Upper (oddPrimorial 24) 449 170 :=
  upper_step 23 89 449 170 0
    (by decide) prime_23 upper_23_449 (lower_trivial (oddPrimorial 23) 5)

theorem upper_25_449 : Upper (oddPrimorial 25) 449 170 :=
  upper_step 24 97 449 170 0
    (by decide) prime_24 upper_24_449 (lower_trivial (oddPrimorial 24) 4)

theorem upper_26_449 : Upper (oddPrimorial 26) 449 170 :=
  upper_step 25 101 449 170 0
    (by decide) prime_25 upper_25_449 (lower_trivial (oddPrimorial 25) 4)

theorem upper_27_449 : Upper (oddPrimorial 27) 449 170 :=
  upper_step 26 103 449 170 0
    (by decide) prime_26 upper_26_449 (lower_trivial (oddPrimorial 26) 4)

theorem upper_28_449 : Upper (oddPrimorial 28) 449 170 :=
  upper_step 27 107 449 170 0
    (by decide) prime_27 upper_27_449 (lower_trivial (oddPrimorial 27) 4)

theorem upper_29_449 : Upper (oddPrimorial 29) 449 170 :=
  upper_step 28 109 449 170 0
    (by decide) prime_28 upper_28_449 (lower_trivial (oddPrimorial 28) 4)

theorem upper_30_449 : Upper (oddPrimorial 30) 449 170 :=
  upper_step 29 113 449 170 0
    (by decide) prime_29 upper_29_449 (lower_trivial (oddPrimorial 29) 3)

theorem upper_31_449 : Upper (oddPrimorial 31) 449 170 :=
  upper_step 30 127 449 170 0
    (by decide) prime_30 upper_30_449 (lower_trivial (oddPrimorial 30) 3)

theorem upper_32_449 : Upper (oddPrimorial 32) 449 170 :=
  upper_step 31 131 449 170 0
    (by decide) prime_31 upper_31_449 (lower_trivial (oddPrimorial 31) 3)

theorem upper_33_449 : Upper (oddPrimorial 33) 449 170 :=
  upper_step 32 137 449 170 0
    (by decide) prime_32 upper_32_449 (lower_trivial (oddPrimorial 32) 3)

theorem upper_34_449 : Upper (oddPrimorial 34) 449 170 :=
  upper_step 33 139 449 170 0
    (by decide) prime_33 upper_33_449 (lower_trivial (oddPrimorial 33) 3)

theorem upper_35_449 : Upper (oddPrimorial 35) 449 170 :=
  upper_step 34 149 449 170 0
    (by decide) prime_34 upper_34_449 (lower_trivial (oddPrimorial 34) 3)

theorem upper_36_449 : Upper (oddPrimorial 36) 449 170 :=
  upper_step 35 151 449 170 0
    (by decide) prime_35 upper_35_449 (lower_trivial (oddPrimorial 35) 2)

theorem upper_37_449 : Upper (oddPrimorial 37) 449 170 :=
  upper_step 36 157 449 170 0
    (by decide) prime_36 upper_36_449 (lower_trivial (oddPrimorial 36) 2)

theorem upper_38_449 : Upper (oddPrimorial 38) 449 170 :=
  upper_step 37 163 449 170 0
    (by decide) prime_37 upper_37_449 (lower_trivial (oddPrimorial 37) 2)

theorem upper_39_449 : Upper (oddPrimorial 39) 449 170 :=
  upper_step 38 167 449 170 0
    (by decide) prime_38 upper_38_449 (lower_trivial (oddPrimorial 38) 2)

theorem upper_40_449 : Upper (oddPrimorial 40) 449 170 :=
  upper_step 39 173 449 170 0
    (by decide) prime_39 upper_39_449 (lower_trivial (oddPrimorial 39) 2)

theorem upper_41_449 : Upper (oddPrimorial 41) 449 170 :=
  upper_step 40 179 449 170 0
    (by decide) prime_40 upper_40_449 (lower_trivial (oddPrimorial 40) 2)

theorem upper_42_449 : Upper (oddPrimorial 42) 449 170 :=
  upper_step 41 181 449 170 0
    (by decide) prime_41 upper_41_449 (lower_trivial (oddPrimorial 41) 2)

theorem upper_43_449 : Upper (oddPrimorial 43) 449 170 :=
  upper_step 42 191 449 170 0
    (by decide) prime_42 upper_42_449 (lower_trivial (oddPrimorial 42) 2)

theorem upper_44_449 : Upper (oddPrimorial 44) 449 170 :=
  upper_step 43 193 449 170 0
    (by decide) prime_43 upper_43_449 (lower_trivial (oddPrimorial 43) 2)

theorem upper_45_449 : Upper (oddPrimorial 45) 449 170 :=
  upper_step 44 197 449 170 0
    (by decide) prime_44 upper_44_449 (lower_trivial (oddPrimorial 44) 2)

theorem upper_46_449 : Upper (oddPrimorial 46) 449 170 :=
  upper_step 45 199 449 170 0
    (by decide) prime_45 upper_45_449 (lower_trivial (oddPrimorial 45) 2)

theorem upper_47_449 : Upper (oddPrimorial 47) 449 170 :=
  upper_step 46 211 449 170 0
    (by decide) prime_46 upper_46_449 (lower_trivial (oddPrimorial 46) 2)

theorem upper_48_449 : Upper (oddPrimorial 48) 449 170 :=
  upper_step 47 223 449 170 0
    (by decide) prime_47 upper_47_449 (lower_trivial (oddPrimorial 47) 2)

theorem upper_49_449 : Upper (oddPrimorial 49) 449 170 :=
  upper_step 48 227 449 170 0
    (by decide) prime_48 upper_48_449 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_449 : Upper (oddPrimorial 50) 449 170 :=
  upper_step 49 229 449 170 0
    (by decide) prime_49 upper_49_449 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_449 : Upper (oddPrimorial 51) 449 170 :=
  upper_step 50 233 449 170 0
    (by decide) prime_50 upper_50_449 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_449 : Upper (oddPrimorial 52) 449 170 :=
  upper_step 51 239 449 170 0
    (by decide) prime_51 upper_51_449 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_449 : Upper (oddPrimorial 53) 449 170 :=
  upper_step 52 241 449 170 0
    (by decide) prime_52 upper_52_449 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_449 : Upper (oddPrimorial 54) 449 170 :=
  upper_step 53 251 449 170 0
    (by decide) prime_53 upper_53_449 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_449 : Upper (oddPrimorial 55) 449 170 :=
  upper_step 54 257 449 170 0
    (by decide) prime_54 upper_54_449 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_449 : Upper (oddPrimorial 56) 449 170 :=
  upper_step 55 263 449 170 0
    (by decide) prime_55 upper_55_449 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_449 : Upper (oddPrimorial 57) 449 170 :=
  upper_step 56 269 449 170 0
    (by decide) prime_56 upper_56_449 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_449 : Upper (oddPrimorial 58) 449 170 :=
  upper_step 57 271 449 170 0
    (by decide) prime_57 upper_57_449 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_449 : Upper (oddPrimorial 59) 449 170 :=
  upper_step 58 277 449 170 0
    (by decide) prime_58 upper_58_449 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_449 : Upper (oddPrimorial 60) 449 170 :=
  upper_step 59 281 449 170 0
    (by decide) prime_59 upper_59_449 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_449 : Upper (oddPrimorial 61) 449 170 :=
  upper_step 60 283 449 170 0
    (by decide) prime_60 upper_60_449 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_449 : Upper (oddPrimorial 62) 449 170 :=
  upper_step 61 293 449 170 0
    (by decide) prime_61 upper_61_449 (lower_trivial (oddPrimorial 61) 1)

theorem upper_63_449 : Upper (oddPrimorial 63) 449 170 :=
  upper_step 62 307 449 170 0
    (by decide) prime_62 upper_62_449 (lower_trivial (oddPrimorial 62) 1)

theorem upper_64_449 : Upper (oddPrimorial 64) 449 170 :=
  upper_step 63 311 449 170 0
    (by decide) prime_63 upper_63_449 (lower_trivial (oddPrimorial 63) 1)

theorem upper_65_449 : Upper (oddPrimorial 65) 449 170 :=
  upper_step 64 313 449 170 0
    (by decide) prime_64 upper_64_449 (lower_trivial (oddPrimorial 64) 1)

theorem upper_66_449 : Upper (oddPrimorial 66) 449 170 :=
  upper_step 65 317 449 170 0
    (by decide) prime_65 upper_65_449 (lower_trivial (oddPrimorial 65) 1)

theorem upper_67_449 : Upper (oddPrimorial 67) 449 170 :=
  upper_step 66 331 449 170 0
    (by decide) prime_66 upper_66_449 (lower_trivial (oddPrimorial 66) 1)

theorem upper_68_449 : Upper (oddPrimorial 68) 449 170 :=
  upper_step 67 337 449 170 0
    (by decide) prime_67 upper_67_449 (lower_trivial (oddPrimorial 67) 1)

theorem upper_69_449 : Upper (oddPrimorial 69) 449 170 :=
  upper_step 68 347 449 170 0
    (by decide) prime_68 upper_68_449 (lower_trivial (oddPrimorial 68) 1)

theorem upper_70_449 : Upper (oddPrimorial 70) 449 170 :=
  upper_step 69 349 449 170 0
    (by decide) prime_69 upper_69_449 (lower_trivial (oddPrimorial 69) 1)

theorem upper_71_449 : Upper (oddPrimorial 71) 449 170 :=
  upper_step 70 353 449 170 0
    (by decide) prime_70 upper_70_449 (lower_trivial (oddPrimorial 70) 1)

theorem upper_72_449 : Upper (oddPrimorial 72) 449 170 :=
  upper_step 71 359 449 170 0
    (by decide) prime_71 upper_71_449 (lower_trivial (oddPrimorial 71) 1)

theorem upper_73_449 : Upper (oddPrimorial 73) 449 170 :=
  upper_step 72 367 449 170 0
    (by decide) prime_72 upper_72_449 (lower_trivial (oddPrimorial 72) 1)

theorem upper_74_449 : Upper (oddPrimorial 74) 449 170 :=
  upper_step 73 373 449 170 0
    (by decide) prime_73 upper_73_449 (lower_trivial (oddPrimorial 73) 1)

theorem upper_75_449 : Upper (oddPrimorial 75) 449 170 :=
  upper_step 74 379 449 170 0
    (by decide) prime_74 upper_74_449 (lower_trivial (oddPrimorial 74) 1)

theorem upper_76_449 : Upper (oddPrimorial 76) 449 170 :=
  upper_step 75 383 449 170 0
    (by decide) prime_75 upper_75_449 (lower_trivial (oddPrimorial 75) 1)

theorem upper_77_449 : Upper (oddPrimorial 77) 449 170 :=
  upper_step 76 389 449 170 0
    (by decide) prime_76 upper_76_449 (lower_trivial (oddPrimorial 76) 1)

theorem upper_78_449 : Upper (oddPrimorial 78) 449 170 :=
  upper_step 77 397 449 170 0
    (by decide) prime_77 upper_77_449 (lower_trivial (oddPrimorial 77) 1)

theorem upper_79_449 : Upper (oddPrimorial 79) 449 170 :=
  upper_step 78 401 449 170 0
    (by decide) prime_78 upper_78_449 (lower_trivial (oddPrimorial 78) 1)

theorem upper_80_449 : Upper (oddPrimorial 80) 449 170 :=
  upper_step 79 409 449 170 0
    (by decide) prime_79 upper_79_449 (lower_trivial (oddPrimorial 79) 1)

theorem upper_81_449 : Upper (oddPrimorial 81) 449 170 :=
  upper_step 80 419 449 170 0
    (by decide) prime_80 upper_80_449 (lower_trivial (oddPrimorial 80) 1)

theorem upper_82_449 : Upper (oddPrimorial 82) 449 170 :=
  upper_step 81 421 449 170 0
    (by decide) prime_81 upper_81_449 (lower_trivial (oddPrimorial 81) 1)

theorem upper_83_449 : Upper (oddPrimorial 83) 449 170 :=
  upper_step 82 431 449 170 0
    (by decide) prime_82 upper_82_449 (lower_trivial (oddPrimorial 82) 1)

theorem upper_84_449 : Upper (oddPrimorial 84) 449 170 :=
  upper_step 83 433 449 170 0
    (by decide) prime_83 upper_83_449 (lower_trivial (oddPrimorial 83) 1)

theorem upper_85_449 : Upper (oddPrimorial 85) 449 170 :=
  upper_step 84 439 449 170 0
    (by decide) prime_84 upper_84_449 (lower_trivial (oddPrimorial 84) 1)

theorem upper_86_449 : Upper (oddPrimorial 86) 449 170 :=
  upper_step 85 443 449 170 0
    (by decide) prime_85 upper_85_449 (lower_trivial (oddPrimorial 85) 1)

theorem upper_87_449 : Upper (oddPrimorial 87) 449 170 :=
  upper_step 86 449 449 170 0
    (by decide) prime_86 upper_86_449 (lower_trivial (oddPrimorial 86) 1)

theorem upper_4_440 : Upper (oddPrimorial 4) 440 203 :=
  upper_base 440 11 wheel_upper_20

theorem upper_5_440 : Upper (oddPrimorial 5) 440 186 :=
  upper_step 4 11 440 203 17
    (by decide) prime_4 upper_4_440 lower_4_40

theorem upper_6_440 : Upper (oddPrimorial 6) 440 174 :=
  upper_step 5 13 440 186 12
    (by decide) prime_5 upper_5_440 lower_5_33

theorem upper_7_440 : Upper (oddPrimorial 7) 440 168 :=
  upper_step 6 17 440 174 6
    (by decide) prime_6 upper_6_440 lower_6_25

theorem upper_8_440 : Upper (oddPrimorial 8) 440 165 :=
  upper_step 7 19 440 168 3
    (by decide) prime_7 upper_7_440 lower_7_23

theorem upper_9_440 : Upper (oddPrimorial 9) 440 165 :=
  upper_step 8 23 440 165 0
    (by decide) prime_8 upper_8_440 (lower_trivial (oddPrimorial 8) 19)

theorem upper_10_440 : Upper (oddPrimorial 10) 440 165 :=
  upper_step 9 29 440 165 0
    (by decide) prime_9 upper_9_440 (lower_trivial (oddPrimorial 9) 15)

theorem upper_11_440 : Upper (oddPrimorial 11) 440 165 :=
  upper_step 10 31 440 165 0
    (by decide) prime_10 upper_10_440 (lower_trivial (oddPrimorial 10) 14)

theorem upper_12_440 : Upper (oddPrimorial 12) 440 165 :=
  upper_step 11 37 440 165 0
    (by decide) prime_11 upper_11_440 (lower_trivial (oddPrimorial 11) 11)

theorem upper_13_440 : Upper (oddPrimorial 13) 440 165 :=
  upper_step 12 41 440 165 0
    (by decide) prime_12 upper_12_440 (lower_trivial (oddPrimorial 12) 10)

theorem upper_14_440 : Upper (oddPrimorial 14) 440 165 :=
  upper_step 13 43 440 165 0
    (by decide) prime_13 upper_13_440 (lower_trivial (oddPrimorial 13) 10)

theorem upper_15_440 : Upper (oddPrimorial 15) 440 165 :=
  upper_step 14 47 440 165 0
    (by decide) prime_14 upper_14_440 (lower_trivial (oddPrimorial 14) 9)

theorem upper_16_440 : Upper (oddPrimorial 16) 440 165 :=
  upper_step 15 53 440 165 0
    (by decide) prime_15 upper_15_440 (lower_trivial (oddPrimorial 15) 8)

theorem upper_17_440 : Upper (oddPrimorial 17) 440 165 :=
  upper_step 16 59 440 165 0
    (by decide) prime_16 upper_16_440 (lower_trivial (oddPrimorial 16) 7)

theorem upper_18_440 : Upper (oddPrimorial 18) 440 165 :=
  upper_step 17 61 440 165 0
    (by decide) prime_17 upper_17_440 (lower_trivial (oddPrimorial 17) 7)

theorem upper_19_440 : Upper (oddPrimorial 19) 440 165 :=
  upper_step 18 67 440 165 0
    (by decide) prime_18 upper_18_440 (lower_trivial (oddPrimorial 18) 6)

theorem upper_20_440 : Upper (oddPrimorial 20) 440 165 :=
  upper_step 19 71 440 165 0
    (by decide) prime_19 upper_19_440 (lower_trivial (oddPrimorial 19) 6)

theorem upper_21_440 : Upper (oddPrimorial 21) 440 165 :=
  upper_step 20 73 440 165 0
    (by decide) prime_20 upper_20_440 (lower_trivial (oddPrimorial 20) 6)

theorem upper_22_440 : Upper (oddPrimorial 22) 440 165 :=
  upper_step 21 79 440 165 0
    (by decide) prime_21 upper_21_440 (lower_trivial (oddPrimorial 21) 5)

theorem upper_23_440 : Upper (oddPrimorial 23) 440 165 :=
  upper_step 22 83 440 165 0
    (by decide) prime_22 upper_22_440 (lower_trivial (oddPrimorial 22) 5)

theorem upper_24_440 : Upper (oddPrimorial 24) 440 165 :=
  upper_step 23 89 440 165 0
    (by decide) prime_23 upper_23_440 (lower_trivial (oddPrimorial 23) 4)

theorem upper_25_440 : Upper (oddPrimorial 25) 440 165 :=
  upper_step 24 97 440 165 0
    (by decide) prime_24 upper_24_440 (lower_trivial (oddPrimorial 24) 4)

theorem upper_26_440 : Upper (oddPrimorial 26) 440 165 :=
  upper_step 25 101 440 165 0
    (by decide) prime_25 upper_25_440 (lower_trivial (oddPrimorial 25) 4)

theorem upper_27_440 : Upper (oddPrimorial 27) 440 165 :=
  upper_step 26 103 440 165 0
    (by decide) prime_26 upper_26_440 (lower_trivial (oddPrimorial 26) 4)

theorem upper_28_440 : Upper (oddPrimorial 28) 440 165 :=
  upper_step 27 107 440 165 0
    (by decide) prime_27 upper_27_440 (lower_trivial (oddPrimorial 27) 4)

theorem upper_29_440 : Upper (oddPrimorial 29) 440 165 :=
  upper_step 28 109 440 165 0
    (by decide) prime_28 upper_28_440 (lower_trivial (oddPrimorial 28) 4)

theorem upper_30_440 : Upper (oddPrimorial 30) 440 165 :=
  upper_step 29 113 440 165 0
    (by decide) prime_29 upper_29_440 (lower_trivial (oddPrimorial 29) 3)

theorem upper_31_440 : Upper (oddPrimorial 31) 440 165 :=
  upper_step 30 127 440 165 0
    (by decide) prime_30 upper_30_440 (lower_trivial (oddPrimorial 30) 3)

theorem upper_32_440 : Upper (oddPrimorial 32) 440 165 :=
  upper_step 31 131 440 165 0
    (by decide) prime_31 upper_31_440 (lower_trivial (oddPrimorial 31) 3)

theorem upper_33_440 : Upper (oddPrimorial 33) 440 165 :=
  upper_step 32 137 440 165 0
    (by decide) prime_32 upper_32_440 (lower_trivial (oddPrimorial 32) 3)

theorem upper_34_440 : Upper (oddPrimorial 34) 440 165 :=
  upper_step 33 139 440 165 0
    (by decide) prime_33 upper_33_440 (lower_trivial (oddPrimorial 33) 3)

theorem upper_35_440 : Upper (oddPrimorial 35) 440 165 :=
  upper_step 34 149 440 165 0
    (by decide) prime_34 upper_34_440 (lower_trivial (oddPrimorial 34) 2)

theorem upper_36_440 : Upper (oddPrimorial 36) 440 165 :=
  upper_step 35 151 440 165 0
    (by decide) prime_35 upper_35_440 (lower_trivial (oddPrimorial 35) 2)

theorem upper_37_440 : Upper (oddPrimorial 37) 440 165 :=
  upper_step 36 157 440 165 0
    (by decide) prime_36 upper_36_440 (lower_trivial (oddPrimorial 36) 2)

theorem upper_38_440 : Upper (oddPrimorial 38) 440 165 :=
  upper_step 37 163 440 165 0
    (by decide) prime_37 upper_37_440 (lower_trivial (oddPrimorial 37) 2)

theorem upper_39_440 : Upper (oddPrimorial 39) 440 165 :=
  upper_step 38 167 440 165 0
    (by decide) prime_38 upper_38_440 (lower_trivial (oddPrimorial 38) 2)

theorem upper_40_440 : Upper (oddPrimorial 40) 440 165 :=
  upper_step 39 173 440 165 0
    (by decide) prime_39 upper_39_440 (lower_trivial (oddPrimorial 39) 2)

theorem upper_41_440 : Upper (oddPrimorial 41) 440 165 :=
  upper_step 40 179 440 165 0
    (by decide) prime_40 upper_40_440 (lower_trivial (oddPrimorial 40) 2)

theorem upper_42_440 : Upper (oddPrimorial 42) 440 165 :=
  upper_step 41 181 440 165 0
    (by decide) prime_41 upper_41_440 (lower_trivial (oddPrimorial 41) 2)

theorem upper_43_440 : Upper (oddPrimorial 43) 440 165 :=
  upper_step 42 191 440 165 0
    (by decide) prime_42 upper_42_440 (lower_trivial (oddPrimorial 42) 2)

theorem upper_44_440 : Upper (oddPrimorial 44) 440 165 :=
  upper_step 43 193 440 165 0
    (by decide) prime_43 upper_43_440 (lower_trivial (oddPrimorial 43) 2)

theorem upper_45_440 : Upper (oddPrimorial 45) 440 165 :=
  upper_step 44 197 440 165 0
    (by decide) prime_44 upper_44_440 (lower_trivial (oddPrimorial 44) 2)

theorem upper_46_440 : Upper (oddPrimorial 46) 440 165 :=
  upper_step 45 199 440 165 0
    (by decide) prime_45 upper_45_440 (lower_trivial (oddPrimorial 45) 2)

theorem upper_47_440 : Upper (oddPrimorial 47) 440 165 :=
  upper_step 46 211 440 165 0
    (by decide) prime_46 upper_46_440 (lower_trivial (oddPrimorial 46) 2)

theorem upper_48_440 : Upper (oddPrimorial 48) 440 165 :=
  upper_step 47 223 440 165 0
    (by decide) prime_47 upper_47_440 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_440 : Upper (oddPrimorial 49) 440 165 :=
  upper_step 48 227 440 165 0
    (by decide) prime_48 upper_48_440 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_440 : Upper (oddPrimorial 50) 440 165 :=
  upper_step 49 229 440 165 0
    (by decide) prime_49 upper_49_440 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_440 : Upper (oddPrimorial 51) 440 165 :=
  upper_step 50 233 440 165 0
    (by decide) prime_50 upper_50_440 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_440 : Upper (oddPrimorial 52) 440 165 :=
  upper_step 51 239 440 165 0
    (by decide) prime_51 upper_51_440 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_440 : Upper (oddPrimorial 53) 440 165 :=
  upper_step 52 241 440 165 0
    (by decide) prime_52 upper_52_440 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_440 : Upper (oddPrimorial 54) 440 165 :=
  upper_step 53 251 440 165 0
    (by decide) prime_53 upper_53_440 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_440 : Upper (oddPrimorial 55) 440 165 :=
  upper_step 54 257 440 165 0
    (by decide) prime_54 upper_54_440 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_440 : Upper (oddPrimorial 56) 440 165 :=
  upper_step 55 263 440 165 0
    (by decide) prime_55 upper_55_440 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_440 : Upper (oddPrimorial 57) 440 165 :=
  upper_step 56 269 440 165 0
    (by decide) prime_56 upper_56_440 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_440 : Upper (oddPrimorial 58) 440 165 :=
  upper_step 57 271 440 165 0
    (by decide) prime_57 upper_57_440 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_440 : Upper (oddPrimorial 59) 440 165 :=
  upper_step 58 277 440 165 0
    (by decide) prime_58 upper_58_440 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_440 : Upper (oddPrimorial 60) 440 165 :=
  upper_step 59 281 440 165 0
    (by decide) prime_59 upper_59_440 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_440 : Upper (oddPrimorial 61) 440 165 :=
  upper_step 60 283 440 165 0
    (by decide) prime_60 upper_60_440 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_440 : Upper (oddPrimorial 62) 440 165 :=
  upper_step 61 293 440 165 0
    (by decide) prime_61 upper_61_440 (lower_trivial (oddPrimorial 61) 1)

theorem upper_63_440 : Upper (oddPrimorial 63) 440 165 :=
  upper_step 62 307 440 165 0
    (by decide) prime_62 upper_62_440 (lower_trivial (oddPrimorial 62) 1)

theorem upper_64_440 : Upper (oddPrimorial 64) 440 165 :=
  upper_step 63 311 440 165 0
    (by decide) prime_63 upper_63_440 (lower_trivial (oddPrimorial 63) 1)

theorem upper_65_440 : Upper (oddPrimorial 65) 440 165 :=
  upper_step 64 313 440 165 0
    (by decide) prime_64 upper_64_440 (lower_trivial (oddPrimorial 64) 1)

theorem upper_66_440 : Upper (oddPrimorial 66) 440 165 :=
  upper_step 65 317 440 165 0
    (by decide) prime_65 upper_65_440 (lower_trivial (oddPrimorial 65) 1)

theorem upper_67_440 : Upper (oddPrimorial 67) 440 165 :=
  upper_step 66 331 440 165 0
    (by decide) prime_66 upper_66_440 (lower_trivial (oddPrimorial 66) 1)

theorem upper_68_440 : Upper (oddPrimorial 68) 440 165 :=
  upper_step 67 337 440 165 0
    (by decide) prime_67 upper_67_440 (lower_trivial (oddPrimorial 67) 1)

theorem upper_69_440 : Upper (oddPrimorial 69) 440 165 :=
  upper_step 68 347 440 165 0
    (by decide) prime_68 upper_68_440 (lower_trivial (oddPrimorial 68) 1)

theorem upper_70_440 : Upper (oddPrimorial 70) 440 165 :=
  upper_step 69 349 440 165 0
    (by decide) prime_69 upper_69_440 (lower_trivial (oddPrimorial 69) 1)

theorem upper_71_440 : Upper (oddPrimorial 71) 440 165 :=
  upper_step 70 353 440 165 0
    (by decide) prime_70 upper_70_440 (lower_trivial (oddPrimorial 70) 1)

theorem upper_72_440 : Upper (oddPrimorial 72) 440 165 :=
  upper_step 71 359 440 165 0
    (by decide) prime_71 upper_71_440 (lower_trivial (oddPrimorial 71) 1)

theorem upper_73_440 : Upper (oddPrimorial 73) 440 165 :=
  upper_step 72 367 440 165 0
    (by decide) prime_72 upper_72_440 (lower_trivial (oddPrimorial 72) 1)

theorem upper_74_440 : Upper (oddPrimorial 74) 440 165 :=
  upper_step 73 373 440 165 0
    (by decide) prime_73 upper_73_440 (lower_trivial (oddPrimorial 73) 1)

theorem upper_75_440 : Upper (oddPrimorial 75) 440 165 :=
  upper_step 74 379 440 165 0
    (by decide) prime_74 upper_74_440 (lower_trivial (oddPrimorial 74) 1)

theorem upper_76_440 : Upper (oddPrimorial 76) 440 165 :=
  upper_step 75 383 440 165 0
    (by decide) prime_75 upper_75_440 (lower_trivial (oddPrimorial 75) 1)

theorem upper_77_440 : Upper (oddPrimorial 77) 440 165 :=
  upper_step 76 389 440 165 0
    (by decide) prime_76 upper_76_440 (lower_trivial (oddPrimorial 76) 1)

theorem upper_78_440 : Upper (oddPrimorial 78) 440 165 :=
  upper_step 77 397 440 165 0
    (by decide) prime_77 upper_77_440 (lower_trivial (oddPrimorial 77) 1)

theorem upper_79_440 : Upper (oddPrimorial 79) 440 165 :=
  upper_step 78 401 440 165 0
    (by decide) prime_78 upper_78_440 (lower_trivial (oddPrimorial 78) 1)

theorem upper_80_440 : Upper (oddPrimorial 80) 440 165 :=
  upper_step 79 409 440 165 0
    (by decide) prime_79 upper_79_440 (lower_trivial (oddPrimorial 79) 1)

theorem upper_81_440 : Upper (oddPrimorial 81) 440 165 :=
  upper_step 80 419 440 165 0
    (by decide) prime_80 upper_80_440 (lower_trivial (oddPrimorial 80) 1)

theorem upper_82_440 : Upper (oddPrimorial 82) 440 165 :=
  upper_step 81 421 440 165 0
    (by decide) prime_81 upper_81_440 (lower_trivial (oddPrimorial 81) 1)

theorem upper_83_440 : Upper (oddPrimorial 83) 440 165 :=
  upper_step 82 431 440 165 0
    (by decide) prime_82 upper_82_440 (lower_trivial (oddPrimorial 82) 1)

theorem upper_84_440 : Upper (oddPrimorial 84) 440 165 :=
  upper_step 83 433 440 165 0
    (by decide) prime_83 upper_83_440 (lower_trivial (oddPrimorial 83) 1)

theorem upper_85_440 : Upper (oddPrimorial 85) 440 165 :=
  upper_step 84 439 440 165 0
    (by decide) prime_84 upper_84_440 (lower_trivial (oddPrimorial 84) 1)

theorem upper_4_430 : Upper (oddPrimorial 4) 430 198 :=
  upper_base 430 6 wheel_upper_10

theorem upper_5_430 : Upper (oddPrimorial 5) 430 182 :=
  upper_step 4 11 430 198 16
    (by decide) prime_4 upper_4_430 lower_4_39

theorem upper_6_430 : Upper (oddPrimorial 6) 430 170 :=
  upper_step 5 13 430 182 12
    (by decide) prime_5 upper_5_430 lower_5_33

theorem upper_7_430 : Upper (oddPrimorial 7) 430 164 :=
  upper_step 6 17 430 170 6
    (by decide) prime_6 upper_6_430 lower_6_25

theorem upper_8_430 : Upper (oddPrimorial 8) 430 161 :=
  upper_step 7 19 430 164 3
    (by decide) prime_7 upper_7_430 lower_7_22

theorem upper_9_430 : Upper (oddPrimorial 9) 430 161 :=
  upper_step 8 23 430 161 0
    (by decide) prime_8 upper_8_430 (lower_trivial (oddPrimorial 8) 18)

theorem upper_10_430 : Upper (oddPrimorial 10) 430 161 :=
  upper_step 9 29 430 161 0
    (by decide) prime_9 upper_9_430 (lower_trivial (oddPrimorial 9) 14)

theorem upper_11_430 : Upper (oddPrimorial 11) 430 161 :=
  upper_step 10 31 430 161 0
    (by decide) prime_10 upper_10_430 (lower_trivial (oddPrimorial 10) 13)

theorem upper_12_430 : Upper (oddPrimorial 12) 430 161 :=
  upper_step 11 37 430 161 0
    (by decide) prime_11 upper_11_430 (lower_trivial (oddPrimorial 11) 11)

theorem upper_13_430 : Upper (oddPrimorial 13) 430 161 :=
  upper_step 12 41 430 161 0
    (by decide) prime_12 upper_12_430 (lower_trivial (oddPrimorial 12) 10)

theorem upper_14_430 : Upper (oddPrimorial 14) 430 161 :=
  upper_step 13 43 430 161 0
    (by decide) prime_13 upper_13_430 (lower_trivial (oddPrimorial 13) 10)

theorem upper_15_430 : Upper (oddPrimorial 15) 430 161 :=
  upper_step 14 47 430 161 0
    (by decide) prime_14 upper_14_430 (lower_trivial (oddPrimorial 14) 9)

theorem upper_16_430 : Upper (oddPrimorial 16) 430 161 :=
  upper_step 15 53 430 161 0
    (by decide) prime_15 upper_15_430 (lower_trivial (oddPrimorial 15) 8)

theorem upper_17_430 : Upper (oddPrimorial 17) 430 161 :=
  upper_step 16 59 430 161 0
    (by decide) prime_16 upper_16_430 (lower_trivial (oddPrimorial 16) 7)

theorem upper_18_430 : Upper (oddPrimorial 18) 430 161 :=
  upper_step 17 61 430 161 0
    (by decide) prime_17 upper_17_430 (lower_trivial (oddPrimorial 17) 7)

theorem upper_19_430 : Upper (oddPrimorial 19) 430 161 :=
  upper_step 18 67 430 161 0
    (by decide) prime_18 upper_18_430 (lower_trivial (oddPrimorial 18) 6)

theorem upper_20_430 : Upper (oddPrimorial 20) 430 161 :=
  upper_step 19 71 430 161 0
    (by decide) prime_19 upper_19_430 (lower_trivial (oddPrimorial 19) 6)

theorem upper_21_430 : Upper (oddPrimorial 21) 430 161 :=
  upper_step 20 73 430 161 0
    (by decide) prime_20 upper_20_430 (lower_trivial (oddPrimorial 20) 5)

theorem upper_22_430 : Upper (oddPrimorial 22) 430 161 :=
  upper_step 21 79 430 161 0
    (by decide) prime_21 upper_21_430 (lower_trivial (oddPrimorial 21) 5)

theorem upper_23_430 : Upper (oddPrimorial 23) 430 161 :=
  upper_step 22 83 430 161 0
    (by decide) prime_22 upper_22_430 (lower_trivial (oddPrimorial 22) 5)

theorem upper_24_430 : Upper (oddPrimorial 24) 430 161 :=
  upper_step 23 89 430 161 0
    (by decide) prime_23 upper_23_430 (lower_trivial (oddPrimorial 23) 4)

theorem upper_25_430 : Upper (oddPrimorial 25) 430 161 :=
  upper_step 24 97 430 161 0
    (by decide) prime_24 upper_24_430 (lower_trivial (oddPrimorial 24) 4)

theorem upper_26_430 : Upper (oddPrimorial 26) 430 161 :=
  upper_step 25 101 430 161 0
    (by decide) prime_25 upper_25_430 (lower_trivial (oddPrimorial 25) 4)

theorem upper_27_430 : Upper (oddPrimorial 27) 430 161 :=
  upper_step 26 103 430 161 0
    (by decide) prime_26 upper_26_430 (lower_trivial (oddPrimorial 26) 4)

theorem upper_28_430 : Upper (oddPrimorial 28) 430 161 :=
  upper_step 27 107 430 161 0
    (by decide) prime_27 upper_27_430 (lower_trivial (oddPrimorial 27) 4)

theorem upper_29_430 : Upper (oddPrimorial 29) 430 161 :=
  upper_step 28 109 430 161 0
    (by decide) prime_28 upper_28_430 (lower_trivial (oddPrimorial 28) 3)

theorem upper_30_430 : Upper (oddPrimorial 30) 430 161 :=
  upper_step 29 113 430 161 0
    (by decide) prime_29 upper_29_430 (lower_trivial (oddPrimorial 29) 3)

theorem upper_31_430 : Upper (oddPrimorial 31) 430 161 :=
  upper_step 30 127 430 161 0
    (by decide) prime_30 upper_30_430 (lower_trivial (oddPrimorial 30) 3)

theorem upper_32_430 : Upper (oddPrimorial 32) 430 161 :=
  upper_step 31 131 430 161 0
    (by decide) prime_31 upper_31_430 (lower_trivial (oddPrimorial 31) 3)

theorem upper_33_430 : Upper (oddPrimorial 33) 430 161 :=
  upper_step 32 137 430 161 0
    (by decide) prime_32 upper_32_430 (lower_trivial (oddPrimorial 32) 3)

theorem upper_34_430 : Upper (oddPrimorial 34) 430 161 :=
  upper_step 33 139 430 161 0
    (by decide) prime_33 upper_33_430 (lower_trivial (oddPrimorial 33) 3)

theorem upper_35_430 : Upper (oddPrimorial 35) 430 161 :=
  upper_step 34 149 430 161 0
    (by decide) prime_34 upper_34_430 (lower_trivial (oddPrimorial 34) 2)

theorem upper_36_430 : Upper (oddPrimorial 36) 430 161 :=
  upper_step 35 151 430 161 0
    (by decide) prime_35 upper_35_430 (lower_trivial (oddPrimorial 35) 2)

theorem upper_37_430 : Upper (oddPrimorial 37) 430 161 :=
  upper_step 36 157 430 161 0
    (by decide) prime_36 upper_36_430 (lower_trivial (oddPrimorial 36) 2)

theorem upper_38_430 : Upper (oddPrimorial 38) 430 161 :=
  upper_step 37 163 430 161 0
    (by decide) prime_37 upper_37_430 (lower_trivial (oddPrimorial 37) 2)

theorem upper_39_430 : Upper (oddPrimorial 39) 430 161 :=
  upper_step 38 167 430 161 0
    (by decide) prime_38 upper_38_430 (lower_trivial (oddPrimorial 38) 2)

theorem upper_40_430 : Upper (oddPrimorial 40) 430 161 :=
  upper_step 39 173 430 161 0
    (by decide) prime_39 upper_39_430 (lower_trivial (oddPrimorial 39) 2)

theorem upper_41_430 : Upper (oddPrimorial 41) 430 161 :=
  upper_step 40 179 430 161 0
    (by decide) prime_40 upper_40_430 (lower_trivial (oddPrimorial 40) 2)

theorem upper_42_430 : Upper (oddPrimorial 42) 430 161 :=
  upper_step 41 181 430 161 0
    (by decide) prime_41 upper_41_430 (lower_trivial (oddPrimorial 41) 2)

theorem upper_43_430 : Upper (oddPrimorial 43) 430 161 :=
  upper_step 42 191 430 161 0
    (by decide) prime_42 upper_42_430 (lower_trivial (oddPrimorial 42) 2)

theorem upper_44_430 : Upper (oddPrimorial 44) 430 161 :=
  upper_step 43 193 430 161 0
    (by decide) prime_43 upper_43_430 (lower_trivial (oddPrimorial 43) 2)

theorem upper_45_430 : Upper (oddPrimorial 45) 430 161 :=
  upper_step 44 197 430 161 0
    (by decide) prime_44 upper_44_430 (lower_trivial (oddPrimorial 44) 2)

theorem upper_46_430 : Upper (oddPrimorial 46) 430 161 :=
  upper_step 45 199 430 161 0
    (by decide) prime_45 upper_45_430 (lower_trivial (oddPrimorial 45) 2)

theorem upper_47_430 : Upper (oddPrimorial 47) 430 161 :=
  upper_step 46 211 430 161 0
    (by decide) prime_46 upper_46_430 (lower_trivial (oddPrimorial 46) 2)

theorem upper_48_430 : Upper (oddPrimorial 48) 430 161 :=
  upper_step 47 223 430 161 0
    (by decide) prime_47 upper_47_430 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_430 : Upper (oddPrimorial 49) 430 161 :=
  upper_step 48 227 430 161 0
    (by decide) prime_48 upper_48_430 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_430 : Upper (oddPrimorial 50) 430 161 :=
  upper_step 49 229 430 161 0
    (by decide) prime_49 upper_49_430 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_430 : Upper (oddPrimorial 51) 430 161 :=
  upper_step 50 233 430 161 0
    (by decide) prime_50 upper_50_430 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_430 : Upper (oddPrimorial 52) 430 161 :=
  upper_step 51 239 430 161 0
    (by decide) prime_51 upper_51_430 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_430 : Upper (oddPrimorial 53) 430 161 :=
  upper_step 52 241 430 161 0
    (by decide) prime_52 upper_52_430 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_430 : Upper (oddPrimorial 54) 430 161 :=
  upper_step 53 251 430 161 0
    (by decide) prime_53 upper_53_430 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_430 : Upper (oddPrimorial 55) 430 161 :=
  upper_step 54 257 430 161 0
    (by decide) prime_54 upper_54_430 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_430 : Upper (oddPrimorial 56) 430 161 :=
  upper_step 55 263 430 161 0
    (by decide) prime_55 upper_55_430 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_430 : Upper (oddPrimorial 57) 430 161 :=
  upper_step 56 269 430 161 0
    (by decide) prime_56 upper_56_430 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_430 : Upper (oddPrimorial 58) 430 161 :=
  upper_step 57 271 430 161 0
    (by decide) prime_57 upper_57_430 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_430 : Upper (oddPrimorial 59) 430 161 :=
  upper_step 58 277 430 161 0
    (by decide) prime_58 upper_58_430 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_430 : Upper (oddPrimorial 60) 430 161 :=
  upper_step 59 281 430 161 0
    (by decide) prime_59 upper_59_430 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_430 : Upper (oddPrimorial 61) 430 161 :=
  upper_step 60 283 430 161 0
    (by decide) prime_60 upper_60_430 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_430 : Upper (oddPrimorial 62) 430 161 :=
  upper_step 61 293 430 161 0
    (by decide) prime_61 upper_61_430 (lower_trivial (oddPrimorial 61) 1)

theorem upper_63_430 : Upper (oddPrimorial 63) 430 161 :=
  upper_step 62 307 430 161 0
    (by decide) prime_62 upper_62_430 (lower_trivial (oddPrimorial 62) 1)

theorem upper_64_430 : Upper (oddPrimorial 64) 430 161 :=
  upper_step 63 311 430 161 0
    (by decide) prime_63 upper_63_430 (lower_trivial (oddPrimorial 63) 1)

theorem upper_65_430 : Upper (oddPrimorial 65) 430 161 :=
  upper_step 64 313 430 161 0
    (by decide) prime_64 upper_64_430 (lower_trivial (oddPrimorial 64) 1)

theorem upper_66_430 : Upper (oddPrimorial 66) 430 161 :=
  upper_step 65 317 430 161 0
    (by decide) prime_65 upper_65_430 (lower_trivial (oddPrimorial 65) 1)

theorem upper_67_430 : Upper (oddPrimorial 67) 430 161 :=
  upper_step 66 331 430 161 0
    (by decide) prime_66 upper_66_430 (lower_trivial (oddPrimorial 66) 1)

theorem upper_68_430 : Upper (oddPrimorial 68) 430 161 :=
  upper_step 67 337 430 161 0
    (by decide) prime_67 upper_67_430 (lower_trivial (oddPrimorial 67) 1)

theorem upper_69_430 : Upper (oddPrimorial 69) 430 161 :=
  upper_step 68 347 430 161 0
    (by decide) prime_68 upper_68_430 (lower_trivial (oddPrimorial 68) 1)

theorem upper_70_430 : Upper (oddPrimorial 70) 430 161 :=
  upper_step 69 349 430 161 0
    (by decide) prime_69 upper_69_430 (lower_trivial (oddPrimorial 69) 1)

theorem upper_71_430 : Upper (oddPrimorial 71) 430 161 :=
  upper_step 70 353 430 161 0
    (by decide) prime_70 upper_70_430 (lower_trivial (oddPrimorial 70) 1)

theorem upper_72_430 : Upper (oddPrimorial 72) 430 161 :=
  upper_step 71 359 430 161 0
    (by decide) prime_71 upper_71_430 (lower_trivial (oddPrimorial 71) 1)

theorem upper_73_430 : Upper (oddPrimorial 73) 430 161 :=
  upper_step 72 367 430 161 0
    (by decide) prime_72 upper_72_430 (lower_trivial (oddPrimorial 72) 1)

theorem upper_74_430 : Upper (oddPrimorial 74) 430 161 :=
  upper_step 73 373 430 161 0
    (by decide) prime_73 upper_73_430 (lower_trivial (oddPrimorial 73) 1)

theorem upper_75_430 : Upper (oddPrimorial 75) 430 161 :=
  upper_step 74 379 430 161 0
    (by decide) prime_74 upper_74_430 (lower_trivial (oddPrimorial 74) 1)

theorem upper_76_430 : Upper (oddPrimorial 76) 430 161 :=
  upper_step 75 383 430 161 0
    (by decide) prime_75 upper_75_430 (lower_trivial (oddPrimorial 75) 1)

theorem upper_77_430 : Upper (oddPrimorial 77) 430 161 :=
  upper_step 76 389 430 161 0
    (by decide) prime_76 upper_76_430 (lower_trivial (oddPrimorial 76) 1)

theorem upper_78_430 : Upper (oddPrimorial 78) 430 161 :=
  upper_step 77 397 430 161 0
    (by decide) prime_77 upper_77_430 (lower_trivial (oddPrimorial 77) 1)

theorem upper_79_430 : Upper (oddPrimorial 79) 430 161 :=
  upper_step 78 401 430 161 0
    (by decide) prime_78 upper_78_430 (lower_trivial (oddPrimorial 78) 1)

theorem upper_80_430 : Upper (oddPrimorial 80) 430 161 :=
  upper_step 79 409 430 161 0
    (by decide) prime_79 upper_79_430 (lower_trivial (oddPrimorial 79) 1)

theorem upper_81_430 : Upper (oddPrimorial 81) 430 161 :=
  upper_step 80 419 430 161 0
    (by decide) prime_80 upper_80_430 (lower_trivial (oddPrimorial 80) 1)

theorem upper_82_430 : Upper (oddPrimorial 82) 430 161 :=
  upper_step 81 421 430 161 0
    (by decide) prime_81 upper_81_430 (lower_trivial (oddPrimorial 81) 1)

theorem upper_4_532 : Upper (oddPrimorial 4) 532 245 :=
  upper_base 532 5 wheel_upper_7

theorem upper_5_532 : Upper (oddPrimorial 5) 532 224 :=
  upper_step 4 11 532 245 21
    (by decide) prime_4 upper_4_532 lower_4_48

theorem upper_6_532 : Upper (oddPrimorial 6) 532 210 :=
  upper_step 5 13 532 224 14
    (by decide) prime_5 upper_5_532 lower_5_40

theorem upper_7_532 : Upper (oddPrimorial 7) 532 202 :=
  upper_step 6 17 532 210 8
    (by decide) prime_6 upper_6_532 lower_6_31

theorem upper_8_532 : Upper (oddPrimorial 8) 532 197 :=
  upper_step 7 19 532 202 5
    (by decide) prime_7 upper_7_532 lower_7_28

theorem upper_9_532 : Upper (oddPrimorial 9) 532 196 :=
  upper_step 8 23 532 197 1
    (by decide) prime_8 upper_8_532 lower_8_23

theorem upper_10_532 : Upper (oddPrimorial 10) 532 196 :=
  upper_step 9 29 532 196 0
    (by decide) prime_9 upper_9_532 (lower_trivial (oddPrimorial 9) 18)

theorem upper_11_532 : Upper (oddPrimorial 11) 532 196 :=
  upper_step 10 31 532 196 0
    (by decide) prime_10 upper_10_532 (lower_trivial (oddPrimorial 10) 17)

theorem upper_12_532 : Upper (oddPrimorial 12) 532 196 :=
  upper_step 11 37 532 196 0
    (by decide) prime_11 upper_11_532 (lower_trivial (oddPrimorial 11) 14)

theorem upper_13_532 : Upper (oddPrimorial 13) 532 196 :=
  upper_step 12 41 532 196 0
    (by decide) prime_12 upper_12_532 (lower_trivial (oddPrimorial 12) 12)

theorem upper_14_532 : Upper (oddPrimorial 14) 532 196 :=
  upper_step 13 43 532 196 0
    (by decide) prime_13 upper_13_532 (lower_trivial (oddPrimorial 13) 12)

theorem upper_15_532 : Upper (oddPrimorial 15) 532 196 :=
  upper_step 14 47 532 196 0
    (by decide) prime_14 upper_14_532 (lower_trivial (oddPrimorial 14) 11)

theorem upper_16_532 : Upper (oddPrimorial 16) 532 196 :=
  upper_step 15 53 532 196 0
    (by decide) prime_15 upper_15_532 (lower_trivial (oddPrimorial 15) 10)

theorem upper_17_532 : Upper (oddPrimorial 17) 532 196 :=
  upper_step 16 59 532 196 0
    (by decide) prime_16 upper_16_532 (lower_trivial (oddPrimorial 16) 9)

theorem upper_18_532 : Upper (oddPrimorial 18) 532 196 :=
  upper_step 17 61 532 196 0
    (by decide) prime_17 upper_17_532 (lower_trivial (oddPrimorial 17) 8)

theorem upper_19_532 : Upper (oddPrimorial 19) 532 196 :=
  upper_step 18 67 532 196 0
    (by decide) prime_18 upper_18_532 (lower_trivial (oddPrimorial 18) 7)

theorem upper_20_532 : Upper (oddPrimorial 20) 532 196 :=
  upper_step 19 71 532 196 0
    (by decide) prime_19 upper_19_532 (lower_trivial (oddPrimorial 19) 7)

theorem upper_21_532 : Upper (oddPrimorial 21) 532 196 :=
  upper_step 20 73 532 196 0
    (by decide) prime_20 upper_20_532 (lower_trivial (oddPrimorial 20) 7)

theorem upper_22_532 : Upper (oddPrimorial 22) 532 196 :=
  upper_step 21 79 532 196 0
    (by decide) prime_21 upper_21_532 (lower_trivial (oddPrimorial 21) 6)

theorem upper_23_532 : Upper (oddPrimorial 23) 532 196 :=
  upper_step 22 83 532 196 0
    (by decide) prime_22 upper_22_532 (lower_trivial (oddPrimorial 22) 6)

theorem upper_24_532 : Upper (oddPrimorial 24) 532 196 :=
  upper_step 23 89 532 196 0
    (by decide) prime_23 upper_23_532 (lower_trivial (oddPrimorial 23) 5)

theorem upper_25_532 : Upper (oddPrimorial 25) 532 196 :=
  upper_step 24 97 532 196 0
    (by decide) prime_24 upper_24_532 (lower_trivial (oddPrimorial 24) 5)

theorem upper_26_532 : Upper (oddPrimorial 26) 532 196 :=
  upper_step 25 101 532 196 0
    (by decide) prime_25 upper_25_532 (lower_trivial (oddPrimorial 25) 5)

theorem upper_27_532 : Upper (oddPrimorial 27) 532 196 :=
  upper_step 26 103 532 196 0
    (by decide) prime_26 upper_26_532 (lower_trivial (oddPrimorial 26) 5)

theorem upper_28_532 : Upper (oddPrimorial 28) 532 196 :=
  upper_step 27 107 532 196 0
    (by decide) prime_27 upper_27_532 (lower_trivial (oddPrimorial 27) 4)

theorem upper_29_532 : Upper (oddPrimorial 29) 532 196 :=
  upper_step 28 109 532 196 0
    (by decide) prime_28 upper_28_532 (lower_trivial (oddPrimorial 28) 4)

theorem upper_30_532 : Upper (oddPrimorial 30) 532 196 :=
  upper_step 29 113 532 196 0
    (by decide) prime_29 upper_29_532 (lower_trivial (oddPrimorial 29) 4)

theorem upper_31_532 : Upper (oddPrimorial 31) 532 196 :=
  upper_step 30 127 532 196 0
    (by decide) prime_30 upper_30_532 (lower_trivial (oddPrimorial 30) 4)

theorem upper_32_532 : Upper (oddPrimorial 32) 532 196 :=
  upper_step 31 131 532 196 0
    (by decide) prime_31 upper_31_532 (lower_trivial (oddPrimorial 31) 4)

theorem upper_33_532 : Upper (oddPrimorial 33) 532 196 :=
  upper_step 32 137 532 196 0
    (by decide) prime_32 upper_32_532 (lower_trivial (oddPrimorial 32) 3)

theorem upper_34_532 : Upper (oddPrimorial 34) 532 196 :=
  upper_step 33 139 532 196 0
    (by decide) prime_33 upper_33_532 (lower_trivial (oddPrimorial 33) 3)

theorem upper_35_532 : Upper (oddPrimorial 35) 532 196 :=
  upper_step 34 149 532 196 0
    (by decide) prime_34 upper_34_532 (lower_trivial (oddPrimorial 34) 3)

theorem upper_36_532 : Upper (oddPrimorial 36) 532 196 :=
  upper_step 35 151 532 196 0
    (by decide) prime_35 upper_35_532 (lower_trivial (oddPrimorial 35) 3)

theorem upper_37_532 : Upper (oddPrimorial 37) 532 196 :=
  upper_step 36 157 532 196 0
    (by decide) prime_36 upper_36_532 (lower_trivial (oddPrimorial 36) 3)

theorem upper_38_532 : Upper (oddPrimorial 38) 532 196 :=
  upper_step 37 163 532 196 0
    (by decide) prime_37 upper_37_532 (lower_trivial (oddPrimorial 37) 3)

theorem upper_39_532 : Upper (oddPrimorial 39) 532 196 :=
  upper_step 38 167 532 196 0
    (by decide) prime_38 upper_38_532 (lower_trivial (oddPrimorial 38) 3)

theorem upper_40_532 : Upper (oddPrimorial 40) 532 196 :=
  upper_step 39 173 532 196 0
    (by decide) prime_39 upper_39_532 (lower_trivial (oddPrimorial 39) 3)

theorem upper_41_532 : Upper (oddPrimorial 41) 532 196 :=
  upper_step 40 179 532 196 0
    (by decide) prime_40 upper_40_532 (lower_trivial (oddPrimorial 40) 2)

theorem upper_42_532 : Upper (oddPrimorial 42) 532 196 :=
  upper_step 41 181 532 196 0
    (by decide) prime_41 upper_41_532 (lower_trivial (oddPrimorial 41) 2)

theorem upper_43_532 : Upper (oddPrimorial 43) 532 196 :=
  upper_step 42 191 532 196 0
    (by decide) prime_42 upper_42_532 (lower_trivial (oddPrimorial 42) 2)

theorem upper_44_532 : Upper (oddPrimorial 44) 532 196 :=
  upper_step 43 193 532 196 0
    (by decide) prime_43 upper_43_532 (lower_trivial (oddPrimorial 43) 2)

theorem upper_45_532 : Upper (oddPrimorial 45) 532 196 :=
  upper_step 44 197 532 196 0
    (by decide) prime_44 upper_44_532 (lower_trivial (oddPrimorial 44) 2)

theorem upper_46_532 : Upper (oddPrimorial 46) 532 196 :=
  upper_step 45 199 532 196 0
    (by decide) prime_45 upper_45_532 (lower_trivial (oddPrimorial 45) 2)

theorem upper_47_532 : Upper (oddPrimorial 47) 532 196 :=
  upper_step 46 211 532 196 0
    (by decide) prime_46 upper_46_532 (lower_trivial (oddPrimorial 46) 2)

theorem upper_48_532 : Upper (oddPrimorial 48) 532 196 :=
  upper_step 47 223 532 196 0
    (by decide) prime_47 upper_47_532 (lower_trivial (oddPrimorial 47) 2)

theorem upper_49_532 : Upper (oddPrimorial 49) 532 196 :=
  upper_step 48 227 532 196 0
    (by decide) prime_48 upper_48_532 (lower_trivial (oddPrimorial 48) 2)

theorem upper_50_532 : Upper (oddPrimorial 50) 532 196 :=
  upper_step 49 229 532 196 0
    (by decide) prime_49 upper_49_532 (lower_trivial (oddPrimorial 49) 2)

theorem upper_51_532 : Upper (oddPrimorial 51) 532 196 :=
  upper_step 50 233 532 196 0
    (by decide) prime_50 upper_50_532 (lower_trivial (oddPrimorial 50) 2)

theorem upper_52_532 : Upper (oddPrimorial 52) 532 196 :=
  upper_step 51 239 532 196 0
    (by decide) prime_51 upper_51_532 (lower_trivial (oddPrimorial 51) 2)

theorem upper_53_532 : Upper (oddPrimorial 53) 532 196 :=
  upper_step 52 241 532 196 0
    (by decide) prime_52 upper_52_532 (lower_trivial (oddPrimorial 52) 2)

theorem upper_54_532 : Upper (oddPrimorial 54) 532 196 :=
  upper_step 53 251 532 196 0
    (by decide) prime_53 upper_53_532 (lower_trivial (oddPrimorial 53) 2)

theorem upper_55_532 : Upper (oddPrimorial 55) 532 196 :=
  upper_step 54 257 532 196 0
    (by decide) prime_54 upper_54_532 (lower_trivial (oddPrimorial 54) 2)

theorem upper_56_532 : Upper (oddPrimorial 56) 532 196 :=
  upper_step 55 263 532 196 0
    (by decide) prime_55 upper_55_532 (lower_trivial (oddPrimorial 55) 2)

theorem upper_57_532 : Upper (oddPrimorial 57) 532 196 :=
  upper_step 56 269 532 196 0
    (by decide) prime_56 upper_56_532 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_532 : Upper (oddPrimorial 58) 532 196 :=
  upper_step 57 271 532 196 0
    (by decide) prime_57 upper_57_532 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_532 : Upper (oddPrimorial 59) 532 196 :=
  upper_step 58 277 532 196 0
    (by decide) prime_58 upper_58_532 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_532 : Upper (oddPrimorial 60) 532 196 :=
  upper_step 59 281 532 196 0
    (by decide) prime_59 upper_59_532 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_532 : Upper (oddPrimorial 61) 532 196 :=
  upper_step 60 283 532 196 0
    (by decide) prime_60 upper_60_532 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_532 : Upper (oddPrimorial 62) 532 196 :=
  upper_step 61 293 532 196 0
    (by decide) prime_61 upper_61_532 (lower_trivial (oddPrimorial 61) 1)

theorem upper_63_532 : Upper (oddPrimorial 63) 532 196 :=
  upper_step 62 307 532 196 0
    (by decide) prime_62 upper_62_532 (lower_trivial (oddPrimorial 62) 1)

theorem upper_64_532 : Upper (oddPrimorial 64) 532 196 :=
  upper_step 63 311 532 196 0
    (by decide) prime_63 upper_63_532 (lower_trivial (oddPrimorial 63) 1)

theorem upper_65_532 : Upper (oddPrimorial 65) 532 196 :=
  upper_step 64 313 532 196 0
    (by decide) prime_64 upper_64_532 (lower_trivial (oddPrimorial 64) 1)

theorem upper_66_532 : Upper (oddPrimorial 66) 532 196 :=
  upper_step 65 317 532 196 0
    (by decide) prime_65 upper_65_532 (lower_trivial (oddPrimorial 65) 1)

theorem upper_67_532 : Upper (oddPrimorial 67) 532 196 :=
  upper_step 66 331 532 196 0
    (by decide) prime_66 upper_66_532 (lower_trivial (oddPrimorial 66) 1)

theorem upper_68_532 : Upper (oddPrimorial 68) 532 196 :=
  upper_step 67 337 532 196 0
    (by decide) prime_67 upper_67_532 (lower_trivial (oddPrimorial 67) 1)

theorem upper_69_532 : Upper (oddPrimorial 69) 532 196 :=
  upper_step 68 347 532 196 0
    (by decide) prime_68 upper_68_532 (lower_trivial (oddPrimorial 68) 1)

theorem upper_70_532 : Upper (oddPrimorial 70) 532 196 :=
  upper_step 69 349 532 196 0
    (by decide) prime_69 upper_69_532 (lower_trivial (oddPrimorial 69) 1)

theorem upper_71_532 : Upper (oddPrimorial 71) 532 196 :=
  upper_step 70 353 532 196 0
    (by decide) prime_70 upper_70_532 (lower_trivial (oddPrimorial 70) 1)

theorem upper_72_532 : Upper (oddPrimorial 72) 532 196 :=
  upper_step 71 359 532 196 0
    (by decide) prime_71 upper_71_532 (lower_trivial (oddPrimorial 71) 1)

theorem upper_73_532 : Upper (oddPrimorial 73) 532 196 :=
  upper_step 72 367 532 196 0
    (by decide) prime_72 upper_72_532 (lower_trivial (oddPrimorial 72) 1)

theorem upper_74_532 : Upper (oddPrimorial 74) 532 196 :=
  upper_step 73 373 532 196 0
    (by decide) prime_73 upper_73_532 (lower_trivial (oddPrimorial 73) 1)

theorem upper_75_532 : Upper (oddPrimorial 75) 532 196 :=
  upper_step 74 379 532 196 0
    (by decide) prime_74 upper_74_532 (lower_trivial (oddPrimorial 74) 1)

theorem upper_76_532 : Upper (oddPrimorial 76) 532 196 :=
  upper_step 75 383 532 196 0
    (by decide) prime_75 upper_75_532 (lower_trivial (oddPrimorial 75) 1)

theorem upper_77_532 : Upper (oddPrimorial 77) 532 196 :=
  upper_step 76 389 532 196 0
    (by decide) prime_76 upper_76_532 (lower_trivial (oddPrimorial 76) 1)

theorem upper_78_532 : Upper (oddPrimorial 78) 532 196 :=
  upper_step 77 397 532 196 0
    (by decide) prime_77 upper_77_532 (lower_trivial (oddPrimorial 77) 1)

theorem upper_79_532 : Upper (oddPrimorial 79) 532 196 :=
  upper_step 78 401 532 196 0
    (by decide) prime_78 upper_78_532 (lower_trivial (oddPrimorial 78) 1)

theorem upper_80_532 : Upper (oddPrimorial 80) 532 196 :=
  upper_step 79 409 532 196 0
    (by decide) prime_79 upper_79_532 (lower_trivial (oddPrimorial 79) 1)

theorem upper_81_532 : Upper (oddPrimorial 81) 532 196 :=
  upper_step 80 419 532 196 0
    (by decide) prime_80 upper_80_532 (lower_trivial (oddPrimorial 80) 1)

theorem upper_4_547 : Upper (oddPrimorial 4) 547 252 :=
  upper_base 547 12 wheel_upper_22

theorem upper_5_547 : Upper (oddPrimorial 5) 547 231 :=
  upper_step 4 11 547 252 21
    (by decide) prime_4 upper_4_547 lower_4_49

theorem upper_6_547 : Upper (oddPrimorial 6) 547 216 :=
  upper_step 5 13 547 231 15
    (by decide) prime_5 upper_5_547 lower_5_42

theorem upper_7_547 : Upper (oddPrimorial 7) 547 207 :=
  upper_step 6 17 547 216 9
    (by decide) prime_6 upper_6_547 lower_6_32

theorem upper_8_547 : Upper (oddPrimorial 8) 547 202 :=
  upper_step 7 19 547 207 5
    (by decide) prime_7 upper_7_547 lower_7_28

theorem upper_9_547 : Upper (oddPrimorial 9) 547 201 :=
  upper_step 8 23 547 202 1
    (by decide) prime_8 upper_8_547 lower_8_23

theorem upper_10_547 : Upper (oddPrimorial 10) 547 201 :=
  upper_step 9 29 547 201 0
    (by decide) prime_9 upper_9_547 (lower_trivial (oddPrimorial 9) 18)

theorem upper_11_547 : Upper (oddPrimorial 11) 547 201 :=
  upper_step 10 31 547 201 0
    (by decide) prime_10 upper_10_547 (lower_trivial (oddPrimorial 10) 17)

theorem upper_12_547 : Upper (oddPrimorial 12) 547 201 :=
  upper_step 11 37 547 201 0
    (by decide) prime_11 upper_11_547 (lower_trivial (oddPrimorial 11) 14)

theorem upper_13_547 : Upper (oddPrimorial 13) 547 201 :=
  upper_step 12 41 547 201 0
    (by decide) prime_12 upper_12_547 (lower_trivial (oddPrimorial 12) 13)

theorem upper_14_547 : Upper (oddPrimorial 14) 547 201 :=
  upper_step 13 43 547 201 0
    (by decide) prime_13 upper_13_547 (lower_trivial (oddPrimorial 13) 12)

theorem upper_15_547 : Upper (oddPrimorial 15) 547 201 :=
  upper_step 14 47 547 201 0
    (by decide) prime_14 upper_14_547 (lower_trivial (oddPrimorial 14) 11)

theorem upper_16_547 : Upper (oddPrimorial 16) 547 201 :=
  upper_step 15 53 547 201 0
    (by decide) prime_15 upper_15_547 (lower_trivial (oddPrimorial 15) 10)

theorem upper_17_547 : Upper (oddPrimorial 17) 547 201 :=
  upper_step 16 59 547 201 0
    (by decide) prime_16 upper_16_547 (lower_trivial (oddPrimorial 16) 9)

theorem upper_18_547 : Upper (oddPrimorial 18) 547 201 :=
  upper_step 17 61 547 201 0
    (by decide) prime_17 upper_17_547 (lower_trivial (oddPrimorial 17) 8)

theorem upper_19_547 : Upper (oddPrimorial 19) 547 201 :=
  upper_step 18 67 547 201 0
    (by decide) prime_18 upper_18_547 (lower_trivial (oddPrimorial 18) 8)

theorem upper_20_547 : Upper (oddPrimorial 20) 547 201 :=
  upper_step 19 71 547 201 0
    (by decide) prime_19 upper_19_547 (lower_trivial (oddPrimorial 19) 7)

theorem upper_21_547 : Upper (oddPrimorial 21) 547 201 :=
  upper_step 20 73 547 201 0
    (by decide) prime_20 upper_20_547 (lower_trivial (oddPrimorial 20) 7)

theorem upper_22_547 : Upper (oddPrimorial 22) 547 201 :=
  upper_step 21 79 547 201 0
    (by decide) prime_21 upper_21_547 (lower_trivial (oddPrimorial 21) 6)

theorem upper_23_547 : Upper (oddPrimorial 23) 547 201 :=
  upper_step 22 83 547 201 0
    (by decide) prime_22 upper_22_547 (lower_trivial (oddPrimorial 22) 6)

theorem upper_24_547 : Upper (oddPrimorial 24) 547 201 :=
  upper_step 23 89 547 201 0
    (by decide) prime_23 upper_23_547 (lower_trivial (oddPrimorial 23) 6)

theorem upper_25_547 : Upper (oddPrimorial 25) 547 201 :=
  upper_step 24 97 547 201 0
    (by decide) prime_24 upper_24_547 (lower_trivial (oddPrimorial 24) 5)

theorem upper_26_547 : Upper (oddPrimorial 26) 547 201 :=
  upper_step 25 101 547 201 0
    (by decide) prime_25 upper_25_547 (lower_trivial (oddPrimorial 25) 5)

theorem upper_27_547 : Upper (oddPrimorial 27) 547 201 :=
  upper_step 26 103 547 201 0
    (by decide) prime_26 upper_26_547 (lower_trivial (oddPrimorial 26) 5)

theorem upper_28_547 : Upper (oddPrimorial 28) 547 201 :=
  upper_step 27 107 547 201 0
    (by decide) prime_27 upper_27_547 (lower_trivial (oddPrimorial 27) 5)

theorem upper_29_547 : Upper (oddPrimorial 29) 547 201 :=
  upper_step 28 109 547 201 0
    (by decide) prime_28 upper_28_547 (lower_trivial (oddPrimorial 28) 5)

theorem upper_30_547 : Upper (oddPrimorial 30) 547 201 :=
  upper_step 29 113 547 201 0
    (by decide) prime_29 upper_29_547 (lower_trivial (oddPrimorial 29) 4)

theorem upper_31_547 : Upper (oddPrimorial 31) 547 201 :=
  upper_step 30 127 547 201 0
    (by decide) prime_30 upper_30_547 (lower_trivial (oddPrimorial 30) 4)

theorem upper_32_547 : Upper (oddPrimorial 32) 547 201 :=
  upper_step 31 131 547 201 0
    (by decide) prime_31 upper_31_547 (lower_trivial (oddPrimorial 31) 4)

theorem upper_33_547 : Upper (oddPrimorial 33) 547 201 :=
  upper_step 32 137 547 201 0
    (by decide) prime_32 upper_32_547 (lower_trivial (oddPrimorial 32) 3)

theorem upper_34_547 : Upper (oddPrimorial 34) 547 201 :=
  upper_step 33 139 547 201 0
    (by decide) prime_33 upper_33_547 (lower_trivial (oddPrimorial 33) 3)

theorem upper_35_547 : Upper (oddPrimorial 35) 547 201 :=
  upper_step 34 149 547 201 0
    (by decide) prime_34 upper_34_547 (lower_trivial (oddPrimorial 34) 3)

theorem upper_36_547 : Upper (oddPrimorial 36) 547 201 :=
  upper_step 35 151 547 201 0
    (by decide) prime_35 upper_35_547 (lower_trivial (oddPrimorial 35) 3)

theorem upper_37_547 : Upper (oddPrimorial 37) 547 201 :=
  upper_step 36 157 547 201 0
    (by decide) prime_36 upper_36_547 (lower_trivial (oddPrimorial 36) 3)

theorem upper_38_547 : Upper (oddPrimorial 38) 547 201 :=
  upper_step 37 163 547 201 0
    (by decide) prime_37 upper_37_547 (lower_trivial (oddPrimorial 37) 3)

theorem upper_39_547 : Upper (oddPrimorial 39) 547 201 :=
  upper_step 38 167 547 201 0
    (by decide) prime_38 upper_38_547 (lower_trivial (oddPrimorial 38) 3)

theorem upper_40_547 : Upper (oddPrimorial 40) 547 201 :=
  upper_step 39 173 547 201 0
    (by decide) prime_39 upper_39_547 (lower_trivial (oddPrimorial 39) 3)

theorem upper_41_547 : Upper (oddPrimorial 41) 547 201 :=
  upper_step 40 179 547 201 0
    (by decide) prime_40 upper_40_547 (lower_trivial (oddPrimorial 40) 3)

theorem upper_42_547 : Upper (oddPrimorial 42) 547 201 :=
  upper_step 41 181 547 201 0
    (by decide) prime_41 upper_41_547 (lower_trivial (oddPrimorial 41) 3)

theorem upper_43_547 : Upper (oddPrimorial 43) 547 201 :=
  upper_step 42 191 547 201 0
    (by decide) prime_42 upper_42_547 (lower_trivial (oddPrimorial 42) 2)

theorem upper_44_547 : Upper (oddPrimorial 44) 547 201 :=
  upper_step 43 193 547 201 0
    (by decide) prime_43 upper_43_547 (lower_trivial (oddPrimorial 43) 2)

theorem upper_45_547 : Upper (oddPrimorial 45) 547 201 :=
  upper_step 44 197 547 201 0
    (by decide) prime_44 upper_44_547 (lower_trivial (oddPrimorial 44) 2)

theorem upper_46_547 : Upper (oddPrimorial 46) 547 201 :=
  upper_step 45 199 547 201 0
    (by decide) prime_45 upper_45_547 (lower_trivial (oddPrimorial 45) 2)

theorem upper_47_547 : Upper (oddPrimorial 47) 547 201 :=
  upper_step 46 211 547 201 0
    (by decide) prime_46 upper_46_547 (lower_trivial (oddPrimorial 46) 2)

theorem upper_48_547 : Upper (oddPrimorial 48) 547 201 :=
  upper_step 47 223 547 201 0
    (by decide) prime_47 upper_47_547 (lower_trivial (oddPrimorial 47) 2)

theorem upper_49_547 : Upper (oddPrimorial 49) 547 201 :=
  upper_step 48 227 547 201 0
    (by decide) prime_48 upper_48_547 (lower_trivial (oddPrimorial 48) 2)

theorem upper_50_547 : Upper (oddPrimorial 50) 547 201 :=
  upper_step 49 229 547 201 0
    (by decide) prime_49 upper_49_547 (lower_trivial (oddPrimorial 49) 2)

theorem upper_51_547 : Upper (oddPrimorial 51) 547 201 :=
  upper_step 50 233 547 201 0
    (by decide) prime_50 upper_50_547 (lower_trivial (oddPrimorial 50) 2)

theorem upper_52_547 : Upper (oddPrimorial 52) 547 201 :=
  upper_step 51 239 547 201 0
    (by decide) prime_51 upper_51_547 (lower_trivial (oddPrimorial 51) 2)

theorem upper_53_547 : Upper (oddPrimorial 53) 547 201 :=
  upper_step 52 241 547 201 0
    (by decide) prime_52 upper_52_547 (lower_trivial (oddPrimorial 52) 2)

theorem upper_54_547 : Upper (oddPrimorial 54) 547 201 :=
  upper_step 53 251 547 201 0
    (by decide) prime_53 upper_53_547 (lower_trivial (oddPrimorial 53) 2)

theorem upper_55_547 : Upper (oddPrimorial 55) 547 201 :=
  upper_step 54 257 547 201 0
    (by decide) prime_54 upper_54_547 (lower_trivial (oddPrimorial 54) 2)

theorem upper_56_547 : Upper (oddPrimorial 56) 547 201 :=
  upper_step 55 263 547 201 0
    (by decide) prime_55 upper_55_547 (lower_trivial (oddPrimorial 55) 2)

theorem upper_57_547 : Upper (oddPrimorial 57) 547 201 :=
  upper_step 56 269 547 201 0
    (by decide) prime_56 upper_56_547 (lower_trivial (oddPrimorial 56) 2)

theorem upper_58_547 : Upper (oddPrimorial 58) 547 201 :=
  upper_step 57 271 547 201 0
    (by decide) prime_57 upper_57_547 (lower_trivial (oddPrimorial 57) 2)

theorem upper_59_547 : Upper (oddPrimorial 59) 547 201 :=
  upper_step 58 277 547 201 0
    (by decide) prime_58 upper_58_547 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_547 : Upper (oddPrimorial 60) 547 201 :=
  upper_step 59 281 547 201 0
    (by decide) prime_59 upper_59_547 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_547 : Upper (oddPrimorial 61) 547 201 :=
  upper_step 60 283 547 201 0
    (by decide) prime_60 upper_60_547 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_547 : Upper (oddPrimorial 62) 547 201 :=
  upper_step 61 293 547 201 0
    (by decide) prime_61 upper_61_547 (lower_trivial (oddPrimorial 61) 1)

theorem upper_63_547 : Upper (oddPrimorial 63) 547 201 :=
  upper_step 62 307 547 201 0
    (by decide) prime_62 upper_62_547 (lower_trivial (oddPrimorial 62) 1)

theorem upper_64_547 : Upper (oddPrimorial 64) 547 201 :=
  upper_step 63 311 547 201 0
    (by decide) prime_63 upper_63_547 (lower_trivial (oddPrimorial 63) 1)

theorem upper_65_547 : Upper (oddPrimorial 65) 547 201 :=
  upper_step 64 313 547 201 0
    (by decide) prime_64 upper_64_547 (lower_trivial (oddPrimorial 64) 1)

theorem upper_66_547 : Upper (oddPrimorial 66) 547 201 :=
  upper_step 65 317 547 201 0
    (by decide) prime_65 upper_65_547 (lower_trivial (oddPrimorial 65) 1)

theorem upper_67_547 : Upper (oddPrimorial 67) 547 201 :=
  upper_step 66 331 547 201 0
    (by decide) prime_66 upper_66_547 (lower_trivial (oddPrimorial 66) 1)

theorem upper_68_547 : Upper (oddPrimorial 68) 547 201 :=
  upper_step 67 337 547 201 0
    (by decide) prime_67 upper_67_547 (lower_trivial (oddPrimorial 67) 1)

theorem upper_69_547 : Upper (oddPrimorial 69) 547 201 :=
  upper_step 68 347 547 201 0
    (by decide) prime_68 upper_68_547 (lower_trivial (oddPrimorial 68) 1)

theorem upper_70_547 : Upper (oddPrimorial 70) 547 201 :=
  upper_step 69 349 547 201 0
    (by decide) prime_69 upper_69_547 (lower_trivial (oddPrimorial 69) 1)

theorem upper_71_547 : Upper (oddPrimorial 71) 547 201 :=
  upper_step 70 353 547 201 0
    (by decide) prime_70 upper_70_547 (lower_trivial (oddPrimorial 70) 1)

theorem upper_72_547 : Upper (oddPrimorial 72) 547 201 :=
  upper_step 71 359 547 201 0
    (by decide) prime_71 upper_71_547 (lower_trivial (oddPrimorial 71) 1)

theorem upper_73_547 : Upper (oddPrimorial 73) 547 201 :=
  upper_step 72 367 547 201 0
    (by decide) prime_72 upper_72_547 (lower_trivial (oddPrimorial 72) 1)

theorem upper_74_547 : Upper (oddPrimorial 74) 547 201 :=
  upper_step 73 373 547 201 0
    (by decide) prime_73 upper_73_547 (lower_trivial (oddPrimorial 73) 1)

theorem upper_75_547 : Upper (oddPrimorial 75) 547 201 :=
  upper_step 74 379 547 201 0
    (by decide) prime_74 upper_74_547 (lower_trivial (oddPrimorial 74) 1)

theorem upper_76_547 : Upper (oddPrimorial 76) 547 201 :=
  upper_step 75 383 547 201 0
    (by decide) prime_75 upper_75_547 (lower_trivial (oddPrimorial 75) 1)

theorem upper_77_547 : Upper (oddPrimorial 77) 547 201 :=
  upper_step 76 389 547 201 0
    (by decide) prime_76 upper_76_547 (lower_trivial (oddPrimorial 76) 1)

theorem upper_78_547 : Upper (oddPrimorial 78) 547 201 :=
  upper_step 77 397 547 201 0
    (by decide) prime_77 upper_77_547 (lower_trivial (oddPrimorial 77) 1)

theorem upper_79_547 : Upper (oddPrimorial 79) 547 201 :=
  upper_step 78 401 547 201 0
    (by decide) prime_78 upper_78_547 (lower_trivial (oddPrimorial 78) 1)

theorem upper_4_564 : Upper (oddPrimorial 4) 564 259 :=
  upper_base 564 19 wheel_upper_39

theorem upper_5_564 : Upper (oddPrimorial 5) 564 237 :=
  upper_step 4 11 564 259 22
    (by decide) prime_4 upper_4_564 lower_4_51

theorem upper_6_564 : Upper (oddPrimorial 6) 564 222 :=
  upper_step 5 13 564 237 15
    (by decide) prime_5 upper_5_564 lower_5_43

theorem upper_7_564 : Upper (oddPrimorial 7) 564 212 :=
  upper_step 6 17 564 222 10
    (by decide) prime_6 upper_6_564 lower_6_33

theorem upper_8_564 : Upper (oddPrimorial 8) 564 206 :=
  upper_step 7 19 564 212 6
    (by decide) prime_7 upper_7_564 lower_7_29

theorem upper_9_564 : Upper (oddPrimorial 9) 564 205 :=
  upper_step 8 23 564 206 1
    (by decide) prime_8 upper_8_564 lower_8_24

theorem upper_10_564 : Upper (oddPrimorial 10) 564 205 :=
  upper_step 9 29 564 205 0
    (by decide) prime_9 upper_9_564 (lower_trivial (oddPrimorial 9) 19)

theorem upper_11_564 : Upper (oddPrimorial 11) 564 205 :=
  upper_step 10 31 564 205 0
    (by decide) prime_10 upper_10_564 (lower_trivial (oddPrimorial 10) 18)

theorem upper_12_564 : Upper (oddPrimorial 12) 564 205 :=
  upper_step 11 37 564 205 0
    (by decide) prime_11 upper_11_564 (lower_trivial (oddPrimorial 11) 15)

theorem upper_13_564 : Upper (oddPrimorial 13) 564 205 :=
  upper_step 12 41 564 205 0
    (by decide) prime_12 upper_12_564 (lower_trivial (oddPrimorial 12) 13)

theorem upper_14_564 : Upper (oddPrimorial 14) 564 205 :=
  upper_step 13 43 564 205 0
    (by decide) prime_13 upper_13_564 (lower_trivial (oddPrimorial 13) 13)

theorem upper_15_564 : Upper (oddPrimorial 15) 564 205 :=
  upper_step 14 47 564 205 0
    (by decide) prime_14 upper_14_564 (lower_trivial (oddPrimorial 14) 12)

theorem upper_16_564 : Upper (oddPrimorial 16) 564 205 :=
  upper_step 15 53 564 205 0
    (by decide) prime_15 upper_15_564 (lower_trivial (oddPrimorial 15) 10)

theorem upper_17_564 : Upper (oddPrimorial 17) 564 205 :=
  upper_step 16 59 564 205 0
    (by decide) prime_16 upper_16_564 (lower_trivial (oddPrimorial 16) 9)

theorem upper_18_564 : Upper (oddPrimorial 18) 564 205 :=
  upper_step 17 61 564 205 0
    (by decide) prime_17 upper_17_564 (lower_trivial (oddPrimorial 17) 9)

theorem upper_19_564 : Upper (oddPrimorial 19) 564 205 :=
  upper_step 18 67 564 205 0
    (by decide) prime_18 upper_18_564 (lower_trivial (oddPrimorial 18) 8)

theorem upper_20_564 : Upper (oddPrimorial 20) 564 205 :=
  upper_step 19 71 564 205 0
    (by decide) prime_19 upper_19_564 (lower_trivial (oddPrimorial 19) 7)

theorem upper_21_564 : Upper (oddPrimorial 21) 564 205 :=
  upper_step 20 73 564 205 0
    (by decide) prime_20 upper_20_564 (lower_trivial (oddPrimorial 20) 7)

theorem upper_22_564 : Upper (oddPrimorial 22) 564 205 :=
  upper_step 21 79 564 205 0
    (by decide) prime_21 upper_21_564 (lower_trivial (oddPrimorial 21) 7)

theorem upper_23_564 : Upper (oddPrimorial 23) 564 205 :=
  upper_step 22 83 564 205 0
    (by decide) prime_22 upper_22_564 (lower_trivial (oddPrimorial 22) 6)

theorem upper_24_564 : Upper (oddPrimorial 24) 564 205 :=
  upper_step 23 89 564 205 0
    (by decide) prime_23 upper_23_564 (lower_trivial (oddPrimorial 23) 6)

theorem upper_25_564 : Upper (oddPrimorial 25) 564 205 :=
  upper_step 24 97 564 205 0
    (by decide) prime_24 upper_24_564 (lower_trivial (oddPrimorial 24) 5)

theorem upper_26_564 : Upper (oddPrimorial 26) 564 205 :=
  upper_step 25 101 564 205 0
    (by decide) prime_25 upper_25_564 (lower_trivial (oddPrimorial 25) 5)

theorem upper_27_564 : Upper (oddPrimorial 27) 564 205 :=
  upper_step 26 103 564 205 0
    (by decide) prime_26 upper_26_564 (lower_trivial (oddPrimorial 26) 5)

theorem upper_28_564 : Upper (oddPrimorial 28) 564 205 :=
  upper_step 27 107 564 205 0
    (by decide) prime_27 upper_27_564 (lower_trivial (oddPrimorial 27) 5)

theorem upper_29_564 : Upper (oddPrimorial 29) 564 205 :=
  upper_step 28 109 564 205 0
    (by decide) prime_28 upper_28_564 (lower_trivial (oddPrimorial 28) 5)

theorem upper_30_564 : Upper (oddPrimorial 30) 564 205 :=
  upper_step 29 113 564 205 0
    (by decide) prime_29 upper_29_564 (lower_trivial (oddPrimorial 29) 4)

theorem upper_31_564 : Upper (oddPrimorial 31) 564 205 :=
  upper_step 30 127 564 205 0
    (by decide) prime_30 upper_30_564 (lower_trivial (oddPrimorial 30) 4)

theorem upper_32_564 : Upper (oddPrimorial 32) 564 205 :=
  upper_step 31 131 564 205 0
    (by decide) prime_31 upper_31_564 (lower_trivial (oddPrimorial 31) 4)

theorem upper_33_564 : Upper (oddPrimorial 33) 564 205 :=
  upper_step 32 137 564 205 0
    (by decide) prime_32 upper_32_564 (lower_trivial (oddPrimorial 32) 4)

theorem upper_34_564 : Upper (oddPrimorial 34) 564 205 :=
  upper_step 33 139 564 205 0
    (by decide) prime_33 upper_33_564 (lower_trivial (oddPrimorial 33) 4)

theorem upper_35_564 : Upper (oddPrimorial 35) 564 205 :=
  upper_step 34 149 564 205 0
    (by decide) prime_34 upper_34_564 (lower_trivial (oddPrimorial 34) 3)

theorem upper_36_564 : Upper (oddPrimorial 36) 564 205 :=
  upper_step 35 151 564 205 0
    (by decide) prime_35 upper_35_564 (lower_trivial (oddPrimorial 35) 3)

theorem upper_37_564 : Upper (oddPrimorial 37) 564 205 :=
  upper_step 36 157 564 205 0
    (by decide) prime_36 upper_36_564 (lower_trivial (oddPrimorial 36) 3)

theorem upper_38_564 : Upper (oddPrimorial 38) 564 205 :=
  upper_step 37 163 564 205 0
    (by decide) prime_37 upper_37_564 (lower_trivial (oddPrimorial 37) 3)

theorem upper_39_564 : Upper (oddPrimorial 39) 564 205 :=
  upper_step 38 167 564 205 0
    (by decide) prime_38 upper_38_564 (lower_trivial (oddPrimorial 38) 3)

theorem upper_40_564 : Upper (oddPrimorial 40) 564 205 :=
  upper_step 39 173 564 205 0
    (by decide) prime_39 upper_39_564 (lower_trivial (oddPrimorial 39) 3)

theorem upper_41_564 : Upper (oddPrimorial 41) 564 205 :=
  upper_step 40 179 564 205 0
    (by decide) prime_40 upper_40_564 (lower_trivial (oddPrimorial 40) 3)

theorem upper_42_564 : Upper (oddPrimorial 42) 564 205 :=
  upper_step 41 181 564 205 0
    (by decide) prime_41 upper_41_564 (lower_trivial (oddPrimorial 41) 3)

theorem upper_43_564 : Upper (oddPrimorial 43) 564 205 :=
  upper_step 42 191 564 205 0
    (by decide) prime_42 upper_42_564 (lower_trivial (oddPrimorial 42) 2)

theorem upper_44_564 : Upper (oddPrimorial 44) 564 205 :=
  upper_step 43 193 564 205 0
    (by decide) prime_43 upper_43_564 (lower_trivial (oddPrimorial 43) 2)

theorem upper_45_564 : Upper (oddPrimorial 45) 564 205 :=
  upper_step 44 197 564 205 0
    (by decide) prime_44 upper_44_564 (lower_trivial (oddPrimorial 44) 2)

theorem upper_46_564 : Upper (oddPrimorial 46) 564 205 :=
  upper_step 45 199 564 205 0
    (by decide) prime_45 upper_45_564 (lower_trivial (oddPrimorial 45) 2)

theorem upper_47_564 : Upper (oddPrimorial 47) 564 205 :=
  upper_step 46 211 564 205 0
    (by decide) prime_46 upper_46_564 (lower_trivial (oddPrimorial 46) 2)

theorem upper_48_564 : Upper (oddPrimorial 48) 564 205 :=
  upper_step 47 223 564 205 0
    (by decide) prime_47 upper_47_564 (lower_trivial (oddPrimorial 47) 2)

theorem upper_49_564 : Upper (oddPrimorial 49) 564 205 :=
  upper_step 48 227 564 205 0
    (by decide) prime_48 upper_48_564 (lower_trivial (oddPrimorial 48) 2)

theorem upper_50_564 : Upper (oddPrimorial 50) 564 205 :=
  upper_step 49 229 564 205 0
    (by decide) prime_49 upper_49_564 (lower_trivial (oddPrimorial 49) 2)

theorem upper_51_564 : Upper (oddPrimorial 51) 564 205 :=
  upper_step 50 233 564 205 0
    (by decide) prime_50 upper_50_564 (lower_trivial (oddPrimorial 50) 2)

theorem upper_52_564 : Upper (oddPrimorial 52) 564 205 :=
  upper_step 51 239 564 205 0
    (by decide) prime_51 upper_51_564 (lower_trivial (oddPrimorial 51) 2)

theorem upper_53_564 : Upper (oddPrimorial 53) 564 205 :=
  upper_step 52 241 564 205 0
    (by decide) prime_52 upper_52_564 (lower_trivial (oddPrimorial 52) 2)

theorem upper_54_564 : Upper (oddPrimorial 54) 564 205 :=
  upper_step 53 251 564 205 0
    (by decide) prime_53 upper_53_564 (lower_trivial (oddPrimorial 53) 2)

theorem upper_55_564 : Upper (oddPrimorial 55) 564 205 :=
  upper_step 54 257 564 205 0
    (by decide) prime_54 upper_54_564 (lower_trivial (oddPrimorial 54) 2)

theorem upper_56_564 : Upper (oddPrimorial 56) 564 205 :=
  upper_step 55 263 564 205 0
    (by decide) prime_55 upper_55_564 (lower_trivial (oddPrimorial 55) 2)

theorem upper_57_564 : Upper (oddPrimorial 57) 564 205 :=
  upper_step 56 269 564 205 0
    (by decide) prime_56 upper_56_564 (lower_trivial (oddPrimorial 56) 2)

theorem upper_58_564 : Upper (oddPrimorial 58) 564 205 :=
  upper_step 57 271 564 205 0
    (by decide) prime_57 upper_57_564 (lower_trivial (oddPrimorial 57) 2)

theorem upper_59_564 : Upper (oddPrimorial 59) 564 205 :=
  upper_step 58 277 564 205 0
    (by decide) prime_58 upper_58_564 (lower_trivial (oddPrimorial 58) 2)

theorem upper_60_564 : Upper (oddPrimorial 60) 564 205 :=
  upper_step 59 281 564 205 0
    (by decide) prime_59 upper_59_564 (lower_trivial (oddPrimorial 59) 2)

theorem upper_61_564 : Upper (oddPrimorial 61) 564 205 :=
  upper_step 60 283 564 205 0
    (by decide) prime_60 upper_60_564 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_564 : Upper (oddPrimorial 62) 564 205 :=
  upper_step 61 293 564 205 0
    (by decide) prime_61 upper_61_564 (lower_trivial (oddPrimorial 61) 1)

theorem upper_63_564 : Upper (oddPrimorial 63) 564 205 :=
  upper_step 62 307 564 205 0
    (by decide) prime_62 upper_62_564 (lower_trivial (oddPrimorial 62) 1)

theorem upper_64_564 : Upper (oddPrimorial 64) 564 205 :=
  upper_step 63 311 564 205 0
    (by decide) prime_63 upper_63_564 (lower_trivial (oddPrimorial 63) 1)

theorem upper_65_564 : Upper (oddPrimorial 65) 564 205 :=
  upper_step 64 313 564 205 0
    (by decide) prime_64 upper_64_564 (lower_trivial (oddPrimorial 64) 1)

theorem upper_66_564 : Upper (oddPrimorial 66) 564 205 :=
  upper_step 65 317 564 205 0
    (by decide) prime_65 upper_65_564 (lower_trivial (oddPrimorial 65) 1)

theorem upper_67_564 : Upper (oddPrimorial 67) 564 205 :=
  upper_step 66 331 564 205 0
    (by decide) prime_66 upper_66_564 (lower_trivial (oddPrimorial 66) 1)

theorem upper_68_564 : Upper (oddPrimorial 68) 564 205 :=
  upper_step 67 337 564 205 0
    (by decide) prime_67 upper_67_564 (lower_trivial (oddPrimorial 67) 1)

theorem upper_69_564 : Upper (oddPrimorial 69) 564 205 :=
  upper_step 68 347 564 205 0
    (by decide) prime_68 upper_68_564 (lower_trivial (oddPrimorial 68) 1)

theorem upper_70_564 : Upper (oddPrimorial 70) 564 205 :=
  upper_step 69 349 564 205 0
    (by decide) prime_69 upper_69_564 (lower_trivial (oddPrimorial 69) 1)

theorem upper_71_564 : Upper (oddPrimorial 71) 564 205 :=
  upper_step 70 353 564 205 0
    (by decide) prime_70 upper_70_564 (lower_trivial (oddPrimorial 70) 1)

theorem upper_72_564 : Upper (oddPrimorial 72) 564 205 :=
  upper_step 71 359 564 205 0
    (by decide) prime_71 upper_71_564 (lower_trivial (oddPrimorial 71) 1)

theorem upper_73_564 : Upper (oddPrimorial 73) 564 205 :=
  upper_step 72 367 564 205 0
    (by decide) prime_72 upper_72_564 (lower_trivial (oddPrimorial 72) 1)

theorem upper_74_564 : Upper (oddPrimorial 74) 564 205 :=
  upper_step 73 373 564 205 0
    (by decide) prime_73 upper_73_564 (lower_trivial (oddPrimorial 73) 1)

theorem upper_75_564 : Upper (oddPrimorial 75) 564 205 :=
  upper_step 74 379 564 205 0
    (by decide) prime_74 upper_74_564 (lower_trivial (oddPrimorial 74) 1)

theorem upper_76_564 : Upper (oddPrimorial 76) 564 205 :=
  upper_step 75 383 564 205 0
    (by decide) prime_75 upper_75_564 (lower_trivial (oddPrimorial 75) 1)

theorem upper_77_564 : Upper (oddPrimorial 77) 564 205 :=
  upper_step 76 389 564 205 0
    (by decide) prime_76 upper_76_564 (lower_trivial (oddPrimorial 76) 1)

theorem upper_4_575 : Upper (oddPrimorial 4) 575 265 :=
  upper_base 575 25 wheel_upper_50

theorem upper_5_575 : Upper (oddPrimorial 5) 575 243 :=
  upper_step 4 11 575 265 22
    (by decide) prime_4 upper_4_575 lower_4_52

theorem upper_6_575 : Upper (oddPrimorial 6) 575 228 :=
  upper_step 5 13 575 243 15
    (by decide) prime_5 upper_5_575 lower_5_44

theorem upper_7_575 : Upper (oddPrimorial 7) 575 218 :=
  upper_step 6 17 575 228 10
    (by decide) prime_6 upper_6_575 lower_6_33

theorem upper_8_575 : Upper (oddPrimorial 8) 575 212 :=
  upper_step 7 19 575 218 6
    (by decide) prime_7 upper_7_575 lower_7_30

theorem upper_9_575 : Upper (oddPrimorial 9) 575 210 :=
  upper_step 8 23 575 212 2
    (by decide) prime_8 upper_8_575 lower_8_25

theorem upper_10_575 : Upper (oddPrimorial 10) 575 210 :=
  upper_step 9 29 575 210 0
    (by decide) prime_9 upper_9_575 (lower_trivial (oddPrimorial 9) 19)

theorem upper_11_575 : Upper (oddPrimorial 11) 575 210 :=
  upper_step 10 31 575 210 0
    (by decide) prime_10 upper_10_575 (lower_trivial (oddPrimorial 10) 18)

theorem upper_12_575 : Upper (oddPrimorial 12) 575 210 :=
  upper_step 11 37 575 210 0
    (by decide) prime_11 upper_11_575 (lower_trivial (oddPrimorial 11) 15)

theorem upper_13_575 : Upper (oddPrimorial 13) 575 210 :=
  upper_step 12 41 575 210 0
    (by decide) prime_12 upper_12_575 (lower_trivial (oddPrimorial 12) 14)

theorem upper_14_575 : Upper (oddPrimorial 14) 575 210 :=
  upper_step 13 43 575 210 0
    (by decide) prime_13 upper_13_575 (lower_trivial (oddPrimorial 13) 13)

theorem upper_15_575 : Upper (oddPrimorial 15) 575 210 :=
  upper_step 14 47 575 210 0
    (by decide) prime_14 upper_14_575 (lower_trivial (oddPrimorial 14) 12)

theorem upper_16_575 : Upper (oddPrimorial 16) 575 210 :=
  upper_step 15 53 575 210 0
    (by decide) prime_15 upper_15_575 (lower_trivial (oddPrimorial 15) 10)

theorem upper_17_575 : Upper (oddPrimorial 17) 575 210 :=
  upper_step 16 59 575 210 0
    (by decide) prime_16 upper_16_575 (lower_trivial (oddPrimorial 16) 9)

theorem upper_18_575 : Upper (oddPrimorial 18) 575 210 :=
  upper_step 17 61 575 210 0
    (by decide) prime_17 upper_17_575 (lower_trivial (oddPrimorial 17) 9)

theorem upper_19_575 : Upper (oddPrimorial 19) 575 210 :=
  upper_step 18 67 575 210 0
    (by decide) prime_18 upper_18_575 (lower_trivial (oddPrimorial 18) 8)

theorem upper_20_575 : Upper (oddPrimorial 20) 575 210 :=
  upper_step 19 71 575 210 0
    (by decide) prime_19 upper_19_575 (lower_trivial (oddPrimorial 19) 8)

theorem upper_21_575 : Upper (oddPrimorial 21) 575 210 :=
  upper_step 20 73 575 210 0
    (by decide) prime_20 upper_20_575 (lower_trivial (oddPrimorial 20) 7)

theorem upper_22_575 : Upper (oddPrimorial 22) 575 210 :=
  upper_step 21 79 575 210 0
    (by decide) prime_21 upper_21_575 (lower_trivial (oddPrimorial 21) 7)

theorem upper_23_575 : Upper (oddPrimorial 23) 575 210 :=
  upper_step 22 83 575 210 0
    (by decide) prime_22 upper_22_575 (lower_trivial (oddPrimorial 22) 6)

theorem upper_24_575 : Upper (oddPrimorial 24) 575 210 :=
  upper_step 23 89 575 210 0
    (by decide) prime_23 upper_23_575 (lower_trivial (oddPrimorial 23) 6)

theorem upper_25_575 : Upper (oddPrimorial 25) 575 210 :=
  upper_step 24 97 575 210 0
    (by decide) prime_24 upper_24_575 (lower_trivial (oddPrimorial 24) 5)

theorem upper_26_575 : Upper (oddPrimorial 26) 575 210 :=
  upper_step 25 101 575 210 0
    (by decide) prime_25 upper_25_575 (lower_trivial (oddPrimorial 25) 5)

theorem upper_27_575 : Upper (oddPrimorial 27) 575 210 :=
  upper_step 26 103 575 210 0
    (by decide) prime_26 upper_26_575 (lower_trivial (oddPrimorial 26) 5)

theorem upper_28_575 : Upper (oddPrimorial 28) 575 210 :=
  upper_step 27 107 575 210 0
    (by decide) prime_27 upper_27_575 (lower_trivial (oddPrimorial 27) 5)

theorem upper_29_575 : Upper (oddPrimorial 29) 575 210 :=
  upper_step 28 109 575 210 0
    (by decide) prime_28 upper_28_575 (lower_trivial (oddPrimorial 28) 5)

theorem upper_30_575 : Upper (oddPrimorial 30) 575 210 :=
  upper_step 29 113 575 210 0
    (by decide) prime_29 upper_29_575 (lower_trivial (oddPrimorial 29) 5)

theorem upper_31_575 : Upper (oddPrimorial 31) 575 210 :=
  upper_step 30 127 575 210 0
    (by decide) prime_30 upper_30_575 (lower_trivial (oddPrimorial 30) 4)

theorem upper_32_575 : Upper (oddPrimorial 32) 575 210 :=
  upper_step 31 131 575 210 0
    (by decide) prime_31 upper_31_575 (lower_trivial (oddPrimorial 31) 4)

theorem upper_33_575 : Upper (oddPrimorial 33) 575 210 :=
  upper_step 32 137 575 210 0
    (by decide) prime_32 upper_32_575 (lower_trivial (oddPrimorial 32) 4)

theorem upper_34_575 : Upper (oddPrimorial 34) 575 210 :=
  upper_step 33 139 575 210 0
    (by decide) prime_33 upper_33_575 (lower_trivial (oddPrimorial 33) 4)

theorem upper_35_575 : Upper (oddPrimorial 35) 575 210 :=
  upper_step 34 149 575 210 0
    (by decide) prime_34 upper_34_575 (lower_trivial (oddPrimorial 34) 3)

theorem upper_36_575 : Upper (oddPrimorial 36) 575 210 :=
  upper_step 35 151 575 210 0
    (by decide) prime_35 upper_35_575 (lower_trivial (oddPrimorial 35) 3)

theorem upper_37_575 : Upper (oddPrimorial 37) 575 210 :=
  upper_step 36 157 575 210 0
    (by decide) prime_36 upper_36_575 (lower_trivial (oddPrimorial 36) 3)

theorem upper_38_575 : Upper (oddPrimorial 38) 575 210 :=
  upper_step 37 163 575 210 0
    (by decide) prime_37 upper_37_575 (lower_trivial (oddPrimorial 37) 3)

theorem upper_39_575 : Upper (oddPrimorial 39) 575 210 :=
  upper_step 38 167 575 210 0
    (by decide) prime_38 upper_38_575 (lower_trivial (oddPrimorial 38) 3)

theorem upper_40_575 : Upper (oddPrimorial 40) 575 210 :=
  upper_step 39 173 575 210 0
    (by decide) prime_39 upper_39_575 (lower_trivial (oddPrimorial 39) 3)

theorem upper_41_575 : Upper (oddPrimorial 41) 575 210 :=
  upper_step 40 179 575 210 0
    (by decide) prime_40 upper_40_575 (lower_trivial (oddPrimorial 40) 3)

theorem upper_42_575 : Upper (oddPrimorial 42) 575 210 :=
  upper_step 41 181 575 210 0
    (by decide) prime_41 upper_41_575 (lower_trivial (oddPrimorial 41) 3)

theorem upper_43_575 : Upper (oddPrimorial 43) 575 210 :=
  upper_step 42 191 575 210 0
    (by decide) prime_42 upper_42_575 (lower_trivial (oddPrimorial 42) 3)

theorem upper_44_575 : Upper (oddPrimorial 44) 575 210 :=
  upper_step 43 193 575 210 0
    (by decide) prime_43 upper_43_575 (lower_trivial (oddPrimorial 43) 2)

theorem upper_45_575 : Upper (oddPrimorial 45) 575 210 :=
  upper_step 44 197 575 210 0
    (by decide) prime_44 upper_44_575 (lower_trivial (oddPrimorial 44) 2)

theorem upper_46_575 : Upper (oddPrimorial 46) 575 210 :=
  upper_step 45 199 575 210 0
    (by decide) prime_45 upper_45_575 (lower_trivial (oddPrimorial 45) 2)

theorem upper_47_575 : Upper (oddPrimorial 47) 575 210 :=
  upper_step 46 211 575 210 0
    (by decide) prime_46 upper_46_575 (lower_trivial (oddPrimorial 46) 2)

theorem upper_48_575 : Upper (oddPrimorial 48) 575 210 :=
  upper_step 47 223 575 210 0
    (by decide) prime_47 upper_47_575 (lower_trivial (oddPrimorial 47) 2)

theorem upper_49_575 : Upper (oddPrimorial 49) 575 210 :=
  upper_step 48 227 575 210 0
    (by decide) prime_48 upper_48_575 (lower_trivial (oddPrimorial 48) 2)

theorem upper_50_575 : Upper (oddPrimorial 50) 575 210 :=
  upper_step 49 229 575 210 0
    (by decide) prime_49 upper_49_575 (lower_trivial (oddPrimorial 49) 2)

theorem upper_51_575 : Upper (oddPrimorial 51) 575 210 :=
  upper_step 50 233 575 210 0
    (by decide) prime_50 upper_50_575 (lower_trivial (oddPrimorial 50) 2)

theorem upper_52_575 : Upper (oddPrimorial 52) 575 210 :=
  upper_step 51 239 575 210 0
    (by decide) prime_51 upper_51_575 (lower_trivial (oddPrimorial 51) 2)

theorem upper_53_575 : Upper (oddPrimorial 53) 575 210 :=
  upper_step 52 241 575 210 0
    (by decide) prime_52 upper_52_575 (lower_trivial (oddPrimorial 52) 2)

theorem upper_54_575 : Upper (oddPrimorial 54) 575 210 :=
  upper_step 53 251 575 210 0
    (by decide) prime_53 upper_53_575 (lower_trivial (oddPrimorial 53) 2)

theorem upper_55_575 : Upper (oddPrimorial 55) 575 210 :=
  upper_step 54 257 575 210 0
    (by decide) prime_54 upper_54_575 (lower_trivial (oddPrimorial 54) 2)

theorem upper_56_575 : Upper (oddPrimorial 56) 575 210 :=
  upper_step 55 263 575 210 0
    (by decide) prime_55 upper_55_575 (lower_trivial (oddPrimorial 55) 2)

theorem upper_57_575 : Upper (oddPrimorial 57) 575 210 :=
  upper_step 56 269 575 210 0
    (by decide) prime_56 upper_56_575 (lower_trivial (oddPrimorial 56) 2)

theorem upper_58_575 : Upper (oddPrimorial 58) 575 210 :=
  upper_step 57 271 575 210 0
    (by decide) prime_57 upper_57_575 (lower_trivial (oddPrimorial 57) 2)

theorem upper_59_575 : Upper (oddPrimorial 59) 575 210 :=
  upper_step 58 277 575 210 0
    (by decide) prime_58 upper_58_575 (lower_trivial (oddPrimorial 58) 2)

theorem upper_60_575 : Upper (oddPrimorial 60) 575 210 :=
  upper_step 59 281 575 210 0
    (by decide) prime_59 upper_59_575 (lower_trivial (oddPrimorial 59) 2)

theorem upper_61_575 : Upper (oddPrimorial 61) 575 210 :=
  upper_step 60 283 575 210 0
    (by decide) prime_60 upper_60_575 (lower_trivial (oddPrimorial 60) 2)

theorem upper_62_575 : Upper (oddPrimorial 62) 575 210 :=
  upper_step 61 293 575 210 0
    (by decide) prime_61 upper_61_575 (lower_trivial (oddPrimorial 61) 1)

theorem upper_63_575 : Upper (oddPrimorial 63) 575 210 :=
  upper_step 62 307 575 210 0
    (by decide) prime_62 upper_62_575 (lower_trivial (oddPrimorial 62) 1)

theorem upper_64_575 : Upper (oddPrimorial 64) 575 210 :=
  upper_step 63 311 575 210 0
    (by decide) prime_63 upper_63_575 (lower_trivial (oddPrimorial 63) 1)

theorem upper_65_575 : Upper (oddPrimorial 65) 575 210 :=
  upper_step 64 313 575 210 0
    (by decide) prime_64 upper_64_575 (lower_trivial (oddPrimorial 64) 1)

theorem upper_66_575 : Upper (oddPrimorial 66) 575 210 :=
  upper_step 65 317 575 210 0
    (by decide) prime_65 upper_65_575 (lower_trivial (oddPrimorial 65) 1)

theorem upper_67_575 : Upper (oddPrimorial 67) 575 210 :=
  upper_step 66 331 575 210 0
    (by decide) prime_66 upper_66_575 (lower_trivial (oddPrimorial 66) 1)

theorem upper_68_575 : Upper (oddPrimorial 68) 575 210 :=
  upper_step 67 337 575 210 0
    (by decide) prime_67 upper_67_575 (lower_trivial (oddPrimorial 67) 1)

theorem upper_69_575 : Upper (oddPrimorial 69) 575 210 :=
  upper_step 68 347 575 210 0
    (by decide) prime_68 upper_68_575 (lower_trivial (oddPrimorial 68) 1)

theorem upper_70_575 : Upper (oddPrimorial 70) 575 210 :=
  upper_step 69 349 575 210 0
    (by decide) prime_69 upper_69_575 (lower_trivial (oddPrimorial 69) 1)

theorem upper_71_575 : Upper (oddPrimorial 71) 575 210 :=
  upper_step 70 353 575 210 0
    (by decide) prime_70 upper_70_575 (lower_trivial (oddPrimorial 70) 1)

theorem upper_72_575 : Upper (oddPrimorial 72) 575 210 :=
  upper_step 71 359 575 210 0
    (by decide) prime_71 upper_71_575 (lower_trivial (oddPrimorial 71) 1)

theorem upper_73_575 : Upper (oddPrimorial 73) 575 210 :=
  upper_step 72 367 575 210 0
    (by decide) prime_72 upper_72_575 (lower_trivial (oddPrimorial 72) 1)

theorem upper_74_575 : Upper (oddPrimorial 74) 575 210 :=
  upper_step 73 373 575 210 0
    (by decide) prime_73 upper_73_575 (lower_trivial (oddPrimorial 73) 1)

theorem upper_75_575 : Upper (oddPrimorial 75) 575 210 :=
  upper_step 74 379 575 210 0
    (by decide) prime_74 upper_74_575 (lower_trivial (oddPrimorial 74) 1)

theorem upper_76_575 : Upper (oddPrimorial 76) 575 210 :=
  upper_step 75 383 575 210 0
    (by decide) prime_75 upper_75_575 (lower_trivial (oddPrimorial 75) 1)

theorem upper_4_378 : Upper (oddPrimorial 4) 378 174 :=
  upper_base 378 30 wheel_upper_63

theorem upper_5_378 : Upper (oddPrimorial 5) 378 160 :=
  upper_step 4 11 378 174 14
    (by decide) prime_4 upper_4_378 lower_4_34

theorem upper_6_378 : Upper (oddPrimorial 6) 378 150 :=
  upper_step 5 13 378 160 10
    (by decide) prime_5 upper_5_378 lower_5_29

theorem upper_7_378 : Upper (oddPrimorial 7) 378 145 :=
  upper_step 6 17 378 150 5
    (by decide) prime_6 upper_6_378 lower_6_22

theorem upper_8_378 : Upper (oddPrimorial 8) 378 144 :=
  upper_step 7 19 378 145 1
    (by decide) prime_7 upper_7_378 lower_7_19

theorem upper_9_378 : Upper (oddPrimorial 9) 378 144 :=
  upper_step 8 23 378 144 0
    (by decide) prime_8 upper_8_378 (lower_trivial (oddPrimorial 8) 16)

theorem upper_10_378 : Upper (oddPrimorial 10) 378 144 :=
  upper_step 9 29 378 144 0
    (by decide) prime_9 upper_9_378 (lower_trivial (oddPrimorial 9) 13)

theorem upper_11_378 : Upper (oddPrimorial 11) 378 144 :=
  upper_step 10 31 378 144 0
    (by decide) prime_10 upper_10_378 (lower_trivial (oddPrimorial 10) 12)

theorem upper_12_378 : Upper (oddPrimorial 12) 378 144 :=
  upper_step 11 37 378 144 0
    (by decide) prime_11 upper_11_378 (lower_trivial (oddPrimorial 11) 10)

theorem upper_13_378 : Upper (oddPrimorial 13) 378 144 :=
  upper_step 12 41 378 144 0
    (by decide) prime_12 upper_12_378 (lower_trivial (oddPrimorial 12) 9)

theorem upper_14_378 : Upper (oddPrimorial 14) 378 144 :=
  upper_step 13 43 378 144 0
    (by decide) prime_13 upper_13_378 (lower_trivial (oddPrimorial 13) 8)

theorem upper_15_378 : Upper (oddPrimorial 15) 378 144 :=
  upper_step 14 47 378 144 0
    (by decide) prime_14 upper_14_378 (lower_trivial (oddPrimorial 14) 8)

theorem upper_16_378 : Upper (oddPrimorial 16) 378 144 :=
  upper_step 15 53 378 144 0
    (by decide) prime_15 upper_15_378 (lower_trivial (oddPrimorial 15) 7)

theorem upper_17_378 : Upper (oddPrimorial 17) 378 144 :=
  upper_step 16 59 378 144 0
    (by decide) prime_16 upper_16_378 (lower_trivial (oddPrimorial 16) 6)

theorem upper_18_378 : Upper (oddPrimorial 18) 378 144 :=
  upper_step 17 61 378 144 0
    (by decide) prime_17 upper_17_378 (lower_trivial (oddPrimorial 17) 6)

theorem upper_19_378 : Upper (oddPrimorial 19) 378 144 :=
  upper_step 18 67 378 144 0
    (by decide) prime_18 upper_18_378 (lower_trivial (oddPrimorial 18) 5)

theorem upper_20_378 : Upper (oddPrimorial 20) 378 144 :=
  upper_step 19 71 378 144 0
    (by decide) prime_19 upper_19_378 (lower_trivial (oddPrimorial 19) 5)

theorem upper_21_378 : Upper (oddPrimorial 21) 378 144 :=
  upper_step 20 73 378 144 0
    (by decide) prime_20 upper_20_378 (lower_trivial (oddPrimorial 20) 5)

theorem upper_22_378 : Upper (oddPrimorial 22) 378 144 :=
  upper_step 21 79 378 144 0
    (by decide) prime_21 upper_21_378 (lower_trivial (oddPrimorial 21) 4)

theorem upper_23_378 : Upper (oddPrimorial 23) 378 144 :=
  upper_step 22 83 378 144 0
    (by decide) prime_22 upper_22_378 (lower_trivial (oddPrimorial 22) 4)

theorem upper_24_378 : Upper (oddPrimorial 24) 378 144 :=
  upper_step 23 89 378 144 0
    (by decide) prime_23 upper_23_378 (lower_trivial (oddPrimorial 23) 4)

theorem upper_25_378 : Upper (oddPrimorial 25) 378 144 :=
  upper_step 24 97 378 144 0
    (by decide) prime_24 upper_24_378 (lower_trivial (oddPrimorial 24) 3)

theorem upper_26_378 : Upper (oddPrimorial 26) 378 144 :=
  upper_step 25 101 378 144 0
    (by decide) prime_25 upper_25_378 (lower_trivial (oddPrimorial 25) 3)

theorem upper_27_378 : Upper (oddPrimorial 27) 378 144 :=
  upper_step 26 103 378 144 0
    (by decide) prime_26 upper_26_378 (lower_trivial (oddPrimorial 26) 3)

theorem upper_28_378 : Upper (oddPrimorial 28) 378 144 :=
  upper_step 27 107 378 144 0
    (by decide) prime_27 upper_27_378 (lower_trivial (oddPrimorial 27) 3)

theorem upper_29_378 : Upper (oddPrimorial 29) 378 144 :=
  upper_step 28 109 378 144 0
    (by decide) prime_28 upper_28_378 (lower_trivial (oddPrimorial 28) 3)

theorem upper_30_378 : Upper (oddPrimorial 30) 378 144 :=
  upper_step 29 113 378 144 0
    (by decide) prime_29 upper_29_378 (lower_trivial (oddPrimorial 29) 3)

theorem upper_31_378 : Upper (oddPrimorial 31) 378 144 :=
  upper_step 30 127 378 144 0
    (by decide) prime_30 upper_30_378 (lower_trivial (oddPrimorial 30) 2)

theorem upper_32_378 : Upper (oddPrimorial 32) 378 144 :=
  upper_step 31 131 378 144 0
    (by decide) prime_31 upper_31_378 (lower_trivial (oddPrimorial 31) 2)

theorem upper_33_378 : Upper (oddPrimorial 33) 378 144 :=
  upper_step 32 137 378 144 0
    (by decide) prime_32 upper_32_378 (lower_trivial (oddPrimorial 32) 2)

theorem upper_34_378 : Upper (oddPrimorial 34) 378 144 :=
  upper_step 33 139 378 144 0
    (by decide) prime_33 upper_33_378 (lower_trivial (oddPrimorial 33) 2)

theorem upper_35_378 : Upper (oddPrimorial 35) 378 144 :=
  upper_step 34 149 378 144 0
    (by decide) prime_34 upper_34_378 (lower_trivial (oddPrimorial 34) 2)

theorem upper_36_378 : Upper (oddPrimorial 36) 378 144 :=
  upper_step 35 151 378 144 0
    (by decide) prime_35 upper_35_378 (lower_trivial (oddPrimorial 35) 2)

theorem upper_37_378 : Upper (oddPrimorial 37) 378 144 :=
  upper_step 36 157 378 144 0
    (by decide) prime_36 upper_36_378 (lower_trivial (oddPrimorial 36) 2)

theorem upper_38_378 : Upper (oddPrimorial 38) 378 144 :=
  upper_step 37 163 378 144 0
    (by decide) prime_37 upper_37_378 (lower_trivial (oddPrimorial 37) 2)

theorem upper_39_378 : Upper (oddPrimorial 39) 378 144 :=
  upper_step 38 167 378 144 0
    (by decide) prime_38 upper_38_378 (lower_trivial (oddPrimorial 38) 2)

theorem upper_40_378 : Upper (oddPrimorial 40) 378 144 :=
  upper_step 39 173 378 144 0
    (by decide) prime_39 upper_39_378 (lower_trivial (oddPrimorial 39) 2)

theorem upper_41_378 : Upper (oddPrimorial 41) 378 144 :=
  upper_step 40 179 378 144 0
    (by decide) prime_40 upper_40_378 (lower_trivial (oddPrimorial 40) 2)

theorem upper_42_378 : Upper (oddPrimorial 42) 378 144 :=
  upper_step 41 181 378 144 0
    (by decide) prime_41 upper_41_378 (lower_trivial (oddPrimorial 41) 2)

theorem upper_43_378 : Upper (oddPrimorial 43) 378 144 :=
  upper_step 42 191 378 144 0
    (by decide) prime_42 upper_42_378 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_378 : Upper (oddPrimorial 44) 378 144 :=
  upper_step 43 193 378 144 0
    (by decide) prime_43 upper_43_378 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_378 : Upper (oddPrimorial 45) 378 144 :=
  upper_step 44 197 378 144 0
    (by decide) prime_44 upper_44_378 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_378 : Upper (oddPrimorial 46) 378 144 :=
  upper_step 45 199 378 144 0
    (by decide) prime_45 upper_45_378 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_378 : Upper (oddPrimorial 47) 378 144 :=
  upper_step 46 211 378 144 0
    (by decide) prime_46 upper_46_378 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_378 : Upper (oddPrimorial 48) 378 144 :=
  upper_step 47 223 378 144 0
    (by decide) prime_47 upper_47_378 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_378 : Upper (oddPrimorial 49) 378 144 :=
  upper_step 48 227 378 144 0
    (by decide) prime_48 upper_48_378 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_378 : Upper (oddPrimorial 50) 378 144 :=
  upper_step 49 229 378 144 0
    (by decide) prime_49 upper_49_378 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_378 : Upper (oddPrimorial 51) 378 144 :=
  upper_step 50 233 378 144 0
    (by decide) prime_50 upper_50_378 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_378 : Upper (oddPrimorial 52) 378 144 :=
  upper_step 51 239 378 144 0
    (by decide) prime_51 upper_51_378 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_378 : Upper (oddPrimorial 53) 378 144 :=
  upper_step 52 241 378 144 0
    (by decide) prime_52 upper_52_378 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_378 : Upper (oddPrimorial 54) 378 144 :=
  upper_step 53 251 378 144 0
    (by decide) prime_53 upper_53_378 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_378 : Upper (oddPrimorial 55) 378 144 :=
  upper_step 54 257 378 144 0
    (by decide) prime_54 upper_54_378 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_378 : Upper (oddPrimorial 56) 378 144 :=
  upper_step 55 263 378 144 0
    (by decide) prime_55 upper_55_378 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_378 : Upper (oddPrimorial 57) 378 144 :=
  upper_step 56 269 378 144 0
    (by decide) prime_56 upper_56_378 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_378 : Upper (oddPrimorial 58) 378 144 :=
  upper_step 57 271 378 144 0
    (by decide) prime_57 upper_57_378 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_378 : Upper (oddPrimorial 59) 378 144 :=
  upper_step 58 277 378 144 0
    (by decide) prime_58 upper_58_378 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_378 : Upper (oddPrimorial 60) 378 144 :=
  upper_step 59 281 378 144 0
    (by decide) prime_59 upper_59_378 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_378 : Upper (oddPrimorial 61) 378 144 :=
  upper_step 60 283 378 144 0
    (by decide) prime_60 upper_60_378 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_378 : Upper (oddPrimorial 62) 378 144 :=
  upper_step 61 293 378 144 0
    (by decide) prime_61 upper_61_378 (lower_trivial (oddPrimorial 61) 1)

theorem upper_63_378 : Upper (oddPrimorial 63) 378 144 :=
  upper_step 62 307 378 144 0
    (by decide) prime_62 upper_62_378 (lower_trivial (oddPrimorial 62) 1)

theorem upper_64_378 : Upper (oddPrimorial 64) 378 144 :=
  upper_step 63 311 378 144 0
    (by decide) prime_63 upper_63_378 (lower_trivial (oddPrimorial 63) 1)

theorem upper_65_378 : Upper (oddPrimorial 65) 378 144 :=
  upper_step 64 313 378 144 0
    (by decide) prime_64 upper_64_378 (lower_trivial (oddPrimorial 64) 1)

theorem upper_66_378 : Upper (oddPrimorial 66) 378 144 :=
  upper_step 65 317 378 144 0
    (by decide) prime_65 upper_65_378 (lower_trivial (oddPrimorial 65) 1)

theorem upper_67_378 : Upper (oddPrimorial 67) 378 144 :=
  upper_step 66 331 378 144 0
    (by decide) prime_66 upper_66_378 (lower_trivial (oddPrimorial 66) 1)

theorem upper_68_378 : Upper (oddPrimorial 68) 378 144 :=
  upper_step 67 337 378 144 0
    (by decide) prime_67 upper_67_378 (lower_trivial (oddPrimorial 67) 1)

theorem upper_69_378 : Upper (oddPrimorial 69) 378 144 :=
  upper_step 68 347 378 144 0
    (by decide) prime_68 upper_68_378 (lower_trivial (oddPrimorial 68) 1)

theorem upper_70_378 : Upper (oddPrimorial 70) 378 144 :=
  upper_step 69 349 378 144 0
    (by decide) prime_69 upper_69_378 (lower_trivial (oddPrimorial 69) 1)

theorem upper_71_378 : Upper (oddPrimorial 71) 378 144 :=
  upper_step 70 353 378 144 0
    (by decide) prime_70 upper_70_378 (lower_trivial (oddPrimorial 70) 1)

theorem upper_72_378 : Upper (oddPrimorial 72) 378 144 :=
  upper_step 71 359 378 144 0
    (by decide) prime_71 upper_71_378 (lower_trivial (oddPrimorial 71) 1)

theorem upper_73_378 : Upper (oddPrimorial 73) 378 144 :=
  upper_step 72 367 378 144 0
    (by decide) prime_72 upper_72_378 (lower_trivial (oddPrimorial 72) 1)

theorem upper_74_378 : Upper (oddPrimorial 74) 378 144 :=
  upper_step 73 373 378 144 0
    (by decide) prime_73 upper_73_378 (lower_trivial (oddPrimorial 73) 1)

theorem upper_4_369 : Upper (oddPrimorial 4) 369 170 :=
  upper_base 369 26 wheel_upper_54

theorem upper_5_369 : Upper (oddPrimorial 5) 369 156 :=
  upper_step 4 11 369 170 14
    (by decide) prime_4 upper_4_369 lower_4_33

theorem upper_6_369 : Upper (oddPrimorial 6) 369 147 :=
  upper_step 5 13 369 156 9
    (by decide) prime_5 upper_5_369 lower_5_28

theorem upper_7_369 : Upper (oddPrimorial 7) 369 143 :=
  upper_step 6 17 369 147 4
    (by decide) prime_6 upper_6_369 lower_6_21

theorem upper_8_369 : Upper (oddPrimorial 8) 369 142 :=
  upper_step 7 19 369 143 1
    (by decide) prime_7 upper_7_369 lower_7_19

theorem upper_9_369 : Upper (oddPrimorial 9) 369 142 :=
  upper_step 8 23 369 142 0
    (by decide) prime_8 upper_8_369 (lower_trivial (oddPrimorial 8) 16)

theorem upper_10_369 : Upper (oddPrimorial 10) 369 142 :=
  upper_step 9 29 369 142 0
    (by decide) prime_9 upper_9_369 (lower_trivial (oddPrimorial 9) 12)

theorem upper_11_369 : Upper (oddPrimorial 11) 369 142 :=
  upper_step 10 31 369 142 0
    (by decide) prime_10 upper_10_369 (lower_trivial (oddPrimorial 10) 11)

theorem upper_12_369 : Upper (oddPrimorial 12) 369 142 :=
  upper_step 11 37 369 142 0
    (by decide) prime_11 upper_11_369 (lower_trivial (oddPrimorial 11) 9)

theorem upper_13_369 : Upper (oddPrimorial 13) 369 142 :=
  upper_step 12 41 369 142 0
    (by decide) prime_12 upper_12_369 (lower_trivial (oddPrimorial 12) 9)

theorem upper_14_369 : Upper (oddPrimorial 14) 369 142 :=
  upper_step 13 43 369 142 0
    (by decide) prime_13 upper_13_369 (lower_trivial (oddPrimorial 13) 8)

theorem upper_15_369 : Upper (oddPrimorial 15) 369 142 :=
  upper_step 14 47 369 142 0
    (by decide) prime_14 upper_14_369 (lower_trivial (oddPrimorial 14) 7)

theorem upper_16_369 : Upper (oddPrimorial 16) 369 142 :=
  upper_step 15 53 369 142 0
    (by decide) prime_15 upper_15_369 (lower_trivial (oddPrimorial 15) 6)

theorem upper_17_369 : Upper (oddPrimorial 17) 369 142 :=
  upper_step 16 59 369 142 0
    (by decide) prime_16 upper_16_369 (lower_trivial (oddPrimorial 16) 6)

theorem upper_18_369 : Upper (oddPrimorial 18) 369 142 :=
  upper_step 17 61 369 142 0
    (by decide) prime_17 upper_17_369 (lower_trivial (oddPrimorial 17) 6)

theorem upper_19_369 : Upper (oddPrimorial 19) 369 142 :=
  upper_step 18 67 369 142 0
    (by decide) prime_18 upper_18_369 (lower_trivial (oddPrimorial 18) 5)

theorem upper_20_369 : Upper (oddPrimorial 20) 369 142 :=
  upper_step 19 71 369 142 0
    (by decide) prime_19 upper_19_369 (lower_trivial (oddPrimorial 19) 5)

theorem upper_21_369 : Upper (oddPrimorial 21) 369 142 :=
  upper_step 20 73 369 142 0
    (by decide) prime_20 upper_20_369 (lower_trivial (oddPrimorial 20) 5)

theorem upper_22_369 : Upper (oddPrimorial 22) 369 142 :=
  upper_step 21 79 369 142 0
    (by decide) prime_21 upper_21_369 (lower_trivial (oddPrimorial 21) 4)

theorem upper_23_369 : Upper (oddPrimorial 23) 369 142 :=
  upper_step 22 83 369 142 0
    (by decide) prime_22 upper_22_369 (lower_trivial (oddPrimorial 22) 4)

theorem upper_24_369 : Upper (oddPrimorial 24) 369 142 :=
  upper_step 23 89 369 142 0
    (by decide) prime_23 upper_23_369 (lower_trivial (oddPrimorial 23) 4)

theorem upper_25_369 : Upper (oddPrimorial 25) 369 142 :=
  upper_step 24 97 369 142 0
    (by decide) prime_24 upper_24_369 (lower_trivial (oddPrimorial 24) 3)

theorem upper_26_369 : Upper (oddPrimorial 26) 369 142 :=
  upper_step 25 101 369 142 0
    (by decide) prime_25 upper_25_369 (lower_trivial (oddPrimorial 25) 3)

theorem upper_27_369 : Upper (oddPrimorial 27) 369 142 :=
  upper_step 26 103 369 142 0
    (by decide) prime_26 upper_26_369 (lower_trivial (oddPrimorial 26) 3)

theorem upper_28_369 : Upper (oddPrimorial 28) 369 142 :=
  upper_step 27 107 369 142 0
    (by decide) prime_27 upper_27_369 (lower_trivial (oddPrimorial 27) 3)

theorem upper_29_369 : Upper (oddPrimorial 29) 369 142 :=
  upper_step 28 109 369 142 0
    (by decide) prime_28 upper_28_369 (lower_trivial (oddPrimorial 28) 3)

theorem upper_30_369 : Upper (oddPrimorial 30) 369 142 :=
  upper_step 29 113 369 142 0
    (by decide) prime_29 upper_29_369 (lower_trivial (oddPrimorial 29) 3)

theorem upper_31_369 : Upper (oddPrimorial 31) 369 142 :=
  upper_step 30 127 369 142 0
    (by decide) prime_30 upper_30_369 (lower_trivial (oddPrimorial 30) 2)

theorem upper_32_369 : Upper (oddPrimorial 32) 369 142 :=
  upper_step 31 131 369 142 0
    (by decide) prime_31 upper_31_369 (lower_trivial (oddPrimorial 31) 2)

theorem upper_33_369 : Upper (oddPrimorial 33) 369 142 :=
  upper_step 32 137 369 142 0
    (by decide) prime_32 upper_32_369 (lower_trivial (oddPrimorial 32) 2)

theorem upper_34_369 : Upper (oddPrimorial 34) 369 142 :=
  upper_step 33 139 369 142 0
    (by decide) prime_33 upper_33_369 (lower_trivial (oddPrimorial 33) 2)

theorem upper_35_369 : Upper (oddPrimorial 35) 369 142 :=
  upper_step 34 149 369 142 0
    (by decide) prime_34 upper_34_369 (lower_trivial (oddPrimorial 34) 2)

theorem upper_36_369 : Upper (oddPrimorial 36) 369 142 :=
  upper_step 35 151 369 142 0
    (by decide) prime_35 upper_35_369 (lower_trivial (oddPrimorial 35) 2)

theorem upper_37_369 : Upper (oddPrimorial 37) 369 142 :=
  upper_step 36 157 369 142 0
    (by decide) prime_36 upper_36_369 (lower_trivial (oddPrimorial 36) 2)

theorem upper_38_369 : Upper (oddPrimorial 38) 369 142 :=
  upper_step 37 163 369 142 0
    (by decide) prime_37 upper_37_369 (lower_trivial (oddPrimorial 37) 2)

theorem upper_39_369 : Upper (oddPrimorial 39) 369 142 :=
  upper_step 38 167 369 142 0
    (by decide) prime_38 upper_38_369 (lower_trivial (oddPrimorial 38) 2)

theorem upper_40_369 : Upper (oddPrimorial 40) 369 142 :=
  upper_step 39 173 369 142 0
    (by decide) prime_39 upper_39_369 (lower_trivial (oddPrimorial 39) 2)

theorem upper_41_369 : Upper (oddPrimorial 41) 369 142 :=
  upper_step 40 179 369 142 0
    (by decide) prime_40 upper_40_369 (lower_trivial (oddPrimorial 40) 2)

theorem upper_42_369 : Upper (oddPrimorial 42) 369 142 :=
  upper_step 41 181 369 142 0
    (by decide) prime_41 upper_41_369 (lower_trivial (oddPrimorial 41) 2)

theorem upper_43_369 : Upper (oddPrimorial 43) 369 142 :=
  upper_step 42 191 369 142 0
    (by decide) prime_42 upper_42_369 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_369 : Upper (oddPrimorial 44) 369 142 :=
  upper_step 43 193 369 142 0
    (by decide) prime_43 upper_43_369 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_369 : Upper (oddPrimorial 45) 369 142 :=
  upper_step 44 197 369 142 0
    (by decide) prime_44 upper_44_369 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_369 : Upper (oddPrimorial 46) 369 142 :=
  upper_step 45 199 369 142 0
    (by decide) prime_45 upper_45_369 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_369 : Upper (oddPrimorial 47) 369 142 :=
  upper_step 46 211 369 142 0
    (by decide) prime_46 upper_46_369 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_369 : Upper (oddPrimorial 48) 369 142 :=
  upper_step 47 223 369 142 0
    (by decide) prime_47 upper_47_369 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_369 : Upper (oddPrimorial 49) 369 142 :=
  upper_step 48 227 369 142 0
    (by decide) prime_48 upper_48_369 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_369 : Upper (oddPrimorial 50) 369 142 :=
  upper_step 49 229 369 142 0
    (by decide) prime_49 upper_49_369 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_369 : Upper (oddPrimorial 51) 369 142 :=
  upper_step 50 233 369 142 0
    (by decide) prime_50 upper_50_369 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_369 : Upper (oddPrimorial 52) 369 142 :=
  upper_step 51 239 369 142 0
    (by decide) prime_51 upper_51_369 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_369 : Upper (oddPrimorial 53) 369 142 :=
  upper_step 52 241 369 142 0
    (by decide) prime_52 upper_52_369 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_369 : Upper (oddPrimorial 54) 369 142 :=
  upper_step 53 251 369 142 0
    (by decide) prime_53 upper_53_369 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_369 : Upper (oddPrimorial 55) 369 142 :=
  upper_step 54 257 369 142 0
    (by decide) prime_54 upper_54_369 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_369 : Upper (oddPrimorial 56) 369 142 :=
  upper_step 55 263 369 142 0
    (by decide) prime_55 upper_55_369 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_369 : Upper (oddPrimorial 57) 369 142 :=
  upper_step 56 269 369 142 0
    (by decide) prime_56 upper_56_369 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_369 : Upper (oddPrimorial 58) 369 142 :=
  upper_step 57 271 369 142 0
    (by decide) prime_57 upper_57_369 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_369 : Upper (oddPrimorial 59) 369 142 :=
  upper_step 58 277 369 142 0
    (by decide) prime_58 upper_58_369 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_369 : Upper (oddPrimorial 60) 369 142 :=
  upper_step 59 281 369 142 0
    (by decide) prime_59 upper_59_369 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_369 : Upper (oddPrimorial 61) 369 142 :=
  upper_step 60 283 369 142 0
    (by decide) prime_60 upper_60_369 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_369 : Upper (oddPrimorial 62) 369 142 :=
  upper_step 61 293 369 142 0
    (by decide) prime_61 upper_61_369 (lower_trivial (oddPrimorial 61) 1)

theorem upper_63_369 : Upper (oddPrimorial 63) 369 142 :=
  upper_step 62 307 369 142 0
    (by decide) prime_62 upper_62_369 (lower_trivial (oddPrimorial 62) 1)

theorem upper_64_369 : Upper (oddPrimorial 64) 369 142 :=
  upper_step 63 311 369 142 0
    (by decide) prime_63 upper_63_369 (lower_trivial (oddPrimorial 63) 1)

theorem upper_65_369 : Upper (oddPrimorial 65) 369 142 :=
  upper_step 64 313 369 142 0
    (by decide) prime_64 upper_64_369 (lower_trivial (oddPrimorial 64) 1)

theorem upper_66_369 : Upper (oddPrimorial 66) 369 142 :=
  upper_step 65 317 369 142 0
    (by decide) prime_65 upper_65_369 (lower_trivial (oddPrimorial 65) 1)

theorem upper_67_369 : Upper (oddPrimorial 67) 369 142 :=
  upper_step 66 331 369 142 0
    (by decide) prime_66 upper_66_369 (lower_trivial (oddPrimorial 66) 1)

theorem upper_68_369 : Upper (oddPrimorial 68) 369 142 :=
  upper_step 67 337 369 142 0
    (by decide) prime_67 upper_67_369 (lower_trivial (oddPrimorial 67) 1)

theorem upper_69_369 : Upper (oddPrimorial 69) 369 142 :=
  upper_step 68 347 369 142 0
    (by decide) prime_68 upper_68_369 (lower_trivial (oddPrimorial 68) 1)

theorem upper_70_369 : Upper (oddPrimorial 70) 369 142 :=
  upper_step 69 349 369 142 0
    (by decide) prime_69 upper_69_369 (lower_trivial (oddPrimorial 69) 1)

theorem upper_71_369 : Upper (oddPrimorial 71) 369 142 :=
  upper_step 70 353 369 142 0
    (by decide) prime_70 upper_70_369 (lower_trivial (oddPrimorial 70) 1)

theorem upper_72_369 : Upper (oddPrimorial 72) 369 142 :=
  upper_step 71 359 369 142 0
    (by decide) prime_71 upper_71_369 (lower_trivial (oddPrimorial 71) 1)

theorem upper_73_369 : Upper (oddPrimorial 73) 369 142 :=
  upper_step 72 367 369 142 0
    (by decide) prime_72 upper_72_369 (lower_trivial (oddPrimorial 72) 1)

theorem upper_4_362 : Upper (oddPrimorial 4) 362 167 :=
  upper_base 362 23 wheel_upper_47

theorem upper_5_362 : Upper (oddPrimorial 5) 362 154 :=
  upper_step 4 11 362 167 13
    (by decide) prime_4 upper_4_362 lower_4_32

theorem upper_6_362 : Upper (oddPrimorial 6) 362 145 :=
  upper_step 5 13 362 154 9
    (by decide) prime_5 upper_5_362 lower_5_27

theorem upper_7_362 : Upper (oddPrimorial 7) 362 141 :=
  upper_step 6 17 362 145 4
    (by decide) prime_6 upper_6_362 lower_6_21

theorem upper_8_362 : Upper (oddPrimorial 8) 362 140 :=
  upper_step 7 19 362 141 1
    (by decide) prime_7 upper_7_362 lower_7_19

theorem upper_9_362 : Upper (oddPrimorial 9) 362 140 :=
  upper_step 8 23 362 140 0
    (by decide) prime_8 upper_8_362 (lower_trivial (oddPrimorial 8) 15)

theorem upper_10_362 : Upper (oddPrimorial 10) 362 140 :=
  upper_step 9 29 362 140 0
    (by decide) prime_9 upper_9_362 (lower_trivial (oddPrimorial 9) 12)

theorem upper_11_362 : Upper (oddPrimorial 11) 362 140 :=
  upper_step 10 31 362 140 0
    (by decide) prime_10 upper_10_362 (lower_trivial (oddPrimorial 10) 11)

theorem upper_12_362 : Upper (oddPrimorial 12) 362 140 :=
  upper_step 11 37 362 140 0
    (by decide) prime_11 upper_11_362 (lower_trivial (oddPrimorial 11) 9)

theorem upper_13_362 : Upper (oddPrimorial 13) 362 140 :=
  upper_step 12 41 362 140 0
    (by decide) prime_12 upper_12_362 (lower_trivial (oddPrimorial 12) 8)

theorem upper_14_362 : Upper (oddPrimorial 14) 362 140 :=
  upper_step 13 43 362 140 0
    (by decide) prime_13 upper_13_362 (lower_trivial (oddPrimorial 13) 8)

theorem upper_15_362 : Upper (oddPrimorial 15) 362 140 :=
  upper_step 14 47 362 140 0
    (by decide) prime_14 upper_14_362 (lower_trivial (oddPrimorial 14) 7)

theorem upper_16_362 : Upper (oddPrimorial 16) 362 140 :=
  upper_step 15 53 362 140 0
    (by decide) prime_15 upper_15_362 (lower_trivial (oddPrimorial 15) 6)

theorem upper_17_362 : Upper (oddPrimorial 17) 362 140 :=
  upper_step 16 59 362 140 0
    (by decide) prime_16 upper_16_362 (lower_trivial (oddPrimorial 16) 6)

theorem upper_18_362 : Upper (oddPrimorial 18) 362 140 :=
  upper_step 17 61 362 140 0
    (by decide) prime_17 upper_17_362 (lower_trivial (oddPrimorial 17) 5)

theorem upper_19_362 : Upper (oddPrimorial 19) 362 140 :=
  upper_step 18 67 362 140 0
    (by decide) prime_18 upper_18_362 (lower_trivial (oddPrimorial 18) 5)

theorem upper_20_362 : Upper (oddPrimorial 20) 362 140 :=
  upper_step 19 71 362 140 0
    (by decide) prime_19 upper_19_362 (lower_trivial (oddPrimorial 19) 5)

theorem upper_21_362 : Upper (oddPrimorial 21) 362 140 :=
  upper_step 20 73 362 140 0
    (by decide) prime_20 upper_20_362 (lower_trivial (oddPrimorial 20) 4)

theorem upper_22_362 : Upper (oddPrimorial 22) 362 140 :=
  upper_step 21 79 362 140 0
    (by decide) prime_21 upper_21_362 (lower_trivial (oddPrimorial 21) 4)

theorem upper_23_362 : Upper (oddPrimorial 23) 362 140 :=
  upper_step 22 83 362 140 0
    (by decide) prime_22 upper_22_362 (lower_trivial (oddPrimorial 22) 4)

theorem upper_24_362 : Upper (oddPrimorial 24) 362 140 :=
  upper_step 23 89 362 140 0
    (by decide) prime_23 upper_23_362 (lower_trivial (oddPrimorial 23) 4)

theorem upper_25_362 : Upper (oddPrimorial 25) 362 140 :=
  upper_step 24 97 362 140 0
    (by decide) prime_24 upper_24_362 (lower_trivial (oddPrimorial 24) 3)

theorem upper_26_362 : Upper (oddPrimorial 26) 362 140 :=
  upper_step 25 101 362 140 0
    (by decide) prime_25 upper_25_362 (lower_trivial (oddPrimorial 25) 3)

theorem upper_27_362 : Upper (oddPrimorial 27) 362 140 :=
  upper_step 26 103 362 140 0
    (by decide) prime_26 upper_26_362 (lower_trivial (oddPrimorial 26) 3)

theorem upper_28_362 : Upper (oddPrimorial 28) 362 140 :=
  upper_step 27 107 362 140 0
    (by decide) prime_27 upper_27_362 (lower_trivial (oddPrimorial 27) 3)

theorem upper_29_362 : Upper (oddPrimorial 29) 362 140 :=
  upper_step 28 109 362 140 0
    (by decide) prime_28 upper_28_362 (lower_trivial (oddPrimorial 28) 3)

theorem upper_30_362 : Upper (oddPrimorial 30) 362 140 :=
  upper_step 29 113 362 140 0
    (by decide) prime_29 upper_29_362 (lower_trivial (oddPrimorial 29) 3)

theorem upper_31_362 : Upper (oddPrimorial 31) 362 140 :=
  upper_step 30 127 362 140 0
    (by decide) prime_30 upper_30_362 (lower_trivial (oddPrimorial 30) 2)

theorem upper_32_362 : Upper (oddPrimorial 32) 362 140 :=
  upper_step 31 131 362 140 0
    (by decide) prime_31 upper_31_362 (lower_trivial (oddPrimorial 31) 2)

theorem upper_33_362 : Upper (oddPrimorial 33) 362 140 :=
  upper_step 32 137 362 140 0
    (by decide) prime_32 upper_32_362 (lower_trivial (oddPrimorial 32) 2)

theorem upper_34_362 : Upper (oddPrimorial 34) 362 140 :=
  upper_step 33 139 362 140 0
    (by decide) prime_33 upper_33_362 (lower_trivial (oddPrimorial 33) 2)

theorem upper_35_362 : Upper (oddPrimorial 35) 362 140 :=
  upper_step 34 149 362 140 0
    (by decide) prime_34 upper_34_362 (lower_trivial (oddPrimorial 34) 2)

theorem upper_36_362 : Upper (oddPrimorial 36) 362 140 :=
  upper_step 35 151 362 140 0
    (by decide) prime_35 upper_35_362 (lower_trivial (oddPrimorial 35) 2)

theorem upper_37_362 : Upper (oddPrimorial 37) 362 140 :=
  upper_step 36 157 362 140 0
    (by decide) prime_36 upper_36_362 (lower_trivial (oddPrimorial 36) 2)

theorem upper_38_362 : Upper (oddPrimorial 38) 362 140 :=
  upper_step 37 163 362 140 0
    (by decide) prime_37 upper_37_362 (lower_trivial (oddPrimorial 37) 2)

theorem upper_39_362 : Upper (oddPrimorial 39) 362 140 :=
  upper_step 38 167 362 140 0
    (by decide) prime_38 upper_38_362 (lower_trivial (oddPrimorial 38) 2)

theorem upper_40_362 : Upper (oddPrimorial 40) 362 140 :=
  upper_step 39 173 362 140 0
    (by decide) prime_39 upper_39_362 (lower_trivial (oddPrimorial 39) 2)

theorem upper_41_362 : Upper (oddPrimorial 41) 362 140 :=
  upper_step 40 179 362 140 0
    (by decide) prime_40 upper_40_362 (lower_trivial (oddPrimorial 40) 2)

theorem upper_42_362 : Upper (oddPrimorial 42) 362 140 :=
  upper_step 41 181 362 140 0
    (by decide) prime_41 upper_41_362 (lower_trivial (oddPrimorial 41) 2)

theorem upper_43_362 : Upper (oddPrimorial 43) 362 140 :=
  upper_step 42 191 362 140 0
    (by decide) prime_42 upper_42_362 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_362 : Upper (oddPrimorial 44) 362 140 :=
  upper_step 43 193 362 140 0
    (by decide) prime_43 upper_43_362 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_362 : Upper (oddPrimorial 45) 362 140 :=
  upper_step 44 197 362 140 0
    (by decide) prime_44 upper_44_362 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_362 : Upper (oddPrimorial 46) 362 140 :=
  upper_step 45 199 362 140 0
    (by decide) prime_45 upper_45_362 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_362 : Upper (oddPrimorial 47) 362 140 :=
  upper_step 46 211 362 140 0
    (by decide) prime_46 upper_46_362 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_362 : Upper (oddPrimorial 48) 362 140 :=
  upper_step 47 223 362 140 0
    (by decide) prime_47 upper_47_362 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_362 : Upper (oddPrimorial 49) 362 140 :=
  upper_step 48 227 362 140 0
    (by decide) prime_48 upper_48_362 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_362 : Upper (oddPrimorial 50) 362 140 :=
  upper_step 49 229 362 140 0
    (by decide) prime_49 upper_49_362 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_362 : Upper (oddPrimorial 51) 362 140 :=
  upper_step 50 233 362 140 0
    (by decide) prime_50 upper_50_362 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_362 : Upper (oddPrimorial 52) 362 140 :=
  upper_step 51 239 362 140 0
    (by decide) prime_51 upper_51_362 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_362 : Upper (oddPrimorial 53) 362 140 :=
  upper_step 52 241 362 140 0
    (by decide) prime_52 upper_52_362 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_362 : Upper (oddPrimorial 54) 362 140 :=
  upper_step 53 251 362 140 0
    (by decide) prime_53 upper_53_362 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_362 : Upper (oddPrimorial 55) 362 140 :=
  upper_step 54 257 362 140 0
    (by decide) prime_54 upper_54_362 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_362 : Upper (oddPrimorial 56) 362 140 :=
  upper_step 55 263 362 140 0
    (by decide) prime_55 upper_55_362 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_362 : Upper (oddPrimorial 57) 362 140 :=
  upper_step 56 269 362 140 0
    (by decide) prime_56 upper_56_362 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_362 : Upper (oddPrimorial 58) 362 140 :=
  upper_step 57 271 362 140 0
    (by decide) prime_57 upper_57_362 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_362 : Upper (oddPrimorial 59) 362 140 :=
  upper_step 58 277 362 140 0
    (by decide) prime_58 upper_58_362 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_362 : Upper (oddPrimorial 60) 362 140 :=
  upper_step 59 281 362 140 0
    (by decide) prime_59 upper_59_362 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_362 : Upper (oddPrimorial 61) 362 140 :=
  upper_step 60 283 362 140 0
    (by decide) prime_60 upper_60_362 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_362 : Upper (oddPrimorial 62) 362 140 :=
  upper_step 61 293 362 140 0
    (by decide) prime_61 upper_61_362 (lower_trivial (oddPrimorial 61) 1)

theorem upper_63_362 : Upper (oddPrimorial 63) 362 140 :=
  upper_step 62 307 362 140 0
    (by decide) prime_62 upper_62_362 (lower_trivial (oddPrimorial 62) 1)

theorem upper_64_362 : Upper (oddPrimorial 64) 362 140 :=
  upper_step 63 311 362 140 0
    (by decide) prime_63 upper_63_362 (lower_trivial (oddPrimorial 63) 1)

theorem upper_65_362 : Upper (oddPrimorial 65) 362 140 :=
  upper_step 64 313 362 140 0
    (by decide) prime_64 upper_64_362 (lower_trivial (oddPrimorial 64) 1)

theorem upper_66_362 : Upper (oddPrimorial 66) 362 140 :=
  upper_step 65 317 362 140 0
    (by decide) prime_65 upper_65_362 (lower_trivial (oddPrimorial 65) 1)

theorem upper_67_362 : Upper (oddPrimorial 67) 362 140 :=
  upper_step 66 331 362 140 0
    (by decide) prime_66 upper_66_362 (lower_trivial (oddPrimorial 66) 1)

theorem upper_68_362 : Upper (oddPrimorial 68) 362 140 :=
  upper_step 67 337 362 140 0
    (by decide) prime_67 upper_67_362 (lower_trivial (oddPrimorial 67) 1)

theorem upper_69_362 : Upper (oddPrimorial 69) 362 140 :=
  upper_step 68 347 362 140 0
    (by decide) prime_68 upper_68_362 (lower_trivial (oddPrimorial 68) 1)

theorem upper_70_362 : Upper (oddPrimorial 70) 362 140 :=
  upper_step 69 349 362 140 0
    (by decide) prime_69 upper_69_362 (lower_trivial (oddPrimorial 69) 1)

theorem upper_71_362 : Upper (oddPrimorial 71) 362 140 :=
  upper_step 70 353 362 140 0
    (by decide) prime_70 upper_70_362 (lower_trivial (oddPrimorial 70) 1)

theorem upper_72_362 : Upper (oddPrimorial 72) 362 140 :=
  upper_step 71 359 362 140 0
    (by decide) prime_71 upper_71_362 (lower_trivial (oddPrimorial 71) 1)

theorem upper_4_348 : Upper (oddPrimorial 4) 348 161 :=
  upper_base 348 17 wheel_upper_33

theorem upper_5_348 : Upper (oddPrimorial 5) 348 149 :=
  upper_step 4 11 348 161 12
    (by decide) prime_4 upper_4_348 lower_4_31

theorem upper_6_348 : Upper (oddPrimorial 6) 348 141 :=
  upper_step 5 13 348 149 8
    (by decide) prime_5 upper_5_348 lower_5_26

theorem upper_7_348 : Upper (oddPrimorial 7) 348 137 :=
  upper_step 6 17 348 141 4
    (by decide) prime_6 upper_6_348 lower_6_20

theorem upper_8_348 : Upper (oddPrimorial 8) 348 136 :=
  upper_step 7 19 348 137 1
    (by decide) prime_7 upper_7_348 lower_7_18

theorem upper_9_348 : Upper (oddPrimorial 9) 348 136 :=
  upper_step 8 23 348 136 0
    (by decide) prime_8 upper_8_348 (lower_trivial (oddPrimorial 8) 15)

theorem upper_10_348 : Upper (oddPrimorial 10) 348 136 :=
  upper_step 9 29 348 136 0
    (by decide) prime_9 upper_9_348 (lower_trivial (oddPrimorial 9) 12)

theorem upper_11_348 : Upper (oddPrimorial 11) 348 136 :=
  upper_step 10 31 348 136 0
    (by decide) prime_10 upper_10_348 (lower_trivial (oddPrimorial 10) 11)

theorem upper_12_348 : Upper (oddPrimorial 12) 348 136 :=
  upper_step 11 37 348 136 0
    (by decide) prime_11 upper_11_348 (lower_trivial (oddPrimorial 11) 9)

theorem upper_13_348 : Upper (oddPrimorial 13) 348 136 :=
  upper_step 12 41 348 136 0
    (by decide) prime_12 upper_12_348 (lower_trivial (oddPrimorial 12) 8)

theorem upper_14_348 : Upper (oddPrimorial 14) 348 136 :=
  upper_step 13 43 348 136 0
    (by decide) prime_13 upper_13_348 (lower_trivial (oddPrimorial 13) 8)

theorem upper_15_348 : Upper (oddPrimorial 15) 348 136 :=
  upper_step 14 47 348 136 0
    (by decide) prime_14 upper_14_348 (lower_trivial (oddPrimorial 14) 7)

theorem upper_16_348 : Upper (oddPrimorial 16) 348 136 :=
  upper_step 15 53 348 136 0
    (by decide) prime_15 upper_15_348 (lower_trivial (oddPrimorial 15) 6)

theorem upper_17_348 : Upper (oddPrimorial 17) 348 136 :=
  upper_step 16 59 348 136 0
    (by decide) prime_16 upper_16_348 (lower_trivial (oddPrimorial 16) 5)

theorem upper_18_348 : Upper (oddPrimorial 18) 348 136 :=
  upper_step 17 61 348 136 0
    (by decide) prime_17 upper_17_348 (lower_trivial (oddPrimorial 17) 5)

theorem upper_19_348 : Upper (oddPrimorial 19) 348 136 :=
  upper_step 18 67 348 136 0
    (by decide) prime_18 upper_18_348 (lower_trivial (oddPrimorial 18) 5)

theorem upper_20_348 : Upper (oddPrimorial 20) 348 136 :=
  upper_step 19 71 348 136 0
    (by decide) prime_19 upper_19_348 (lower_trivial (oddPrimorial 19) 4)

theorem upper_21_348 : Upper (oddPrimorial 21) 348 136 :=
  upper_step 20 73 348 136 0
    (by decide) prime_20 upper_20_348 (lower_trivial (oddPrimorial 20) 4)

theorem upper_22_348 : Upper (oddPrimorial 22) 348 136 :=
  upper_step 21 79 348 136 0
    (by decide) prime_21 upper_21_348 (lower_trivial (oddPrimorial 21) 4)

theorem upper_23_348 : Upper (oddPrimorial 23) 348 136 :=
  upper_step 22 83 348 136 0
    (by decide) prime_22 upper_22_348 (lower_trivial (oddPrimorial 22) 4)

theorem upper_24_348 : Upper (oddPrimorial 24) 348 136 :=
  upper_step 23 89 348 136 0
    (by decide) prime_23 upper_23_348 (lower_trivial (oddPrimorial 23) 3)

theorem upper_25_348 : Upper (oddPrimorial 25) 348 136 :=
  upper_step 24 97 348 136 0
    (by decide) prime_24 upper_24_348 (lower_trivial (oddPrimorial 24) 3)

theorem upper_26_348 : Upper (oddPrimorial 26) 348 136 :=
  upper_step 25 101 348 136 0
    (by decide) prime_25 upper_25_348 (lower_trivial (oddPrimorial 25) 3)

theorem upper_27_348 : Upper (oddPrimorial 27) 348 136 :=
  upper_step 26 103 348 136 0
    (by decide) prime_26 upper_26_348 (lower_trivial (oddPrimorial 26) 3)

theorem upper_28_348 : Upper (oddPrimorial 28) 348 136 :=
  upper_step 27 107 348 136 0
    (by decide) prime_27 upper_27_348 (lower_trivial (oddPrimorial 27) 3)

theorem upper_29_348 : Upper (oddPrimorial 29) 348 136 :=
  upper_step 28 109 348 136 0
    (by decide) prime_28 upper_28_348 (lower_trivial (oddPrimorial 28) 3)

theorem upper_30_348 : Upper (oddPrimorial 30) 348 136 :=
  upper_step 29 113 348 136 0
    (by decide) prime_29 upper_29_348 (lower_trivial (oddPrimorial 29) 3)

theorem upper_31_348 : Upper (oddPrimorial 31) 348 136 :=
  upper_step 30 127 348 136 0
    (by decide) prime_30 upper_30_348 (lower_trivial (oddPrimorial 30) 2)

theorem upper_32_348 : Upper (oddPrimorial 32) 348 136 :=
  upper_step 31 131 348 136 0
    (by decide) prime_31 upper_31_348 (lower_trivial (oddPrimorial 31) 2)

theorem upper_33_348 : Upper (oddPrimorial 33) 348 136 :=
  upper_step 32 137 348 136 0
    (by decide) prime_32 upper_32_348 (lower_trivial (oddPrimorial 32) 2)

theorem upper_34_348 : Upper (oddPrimorial 34) 348 136 :=
  upper_step 33 139 348 136 0
    (by decide) prime_33 upper_33_348 (lower_trivial (oddPrimorial 33) 2)

theorem upper_35_348 : Upper (oddPrimorial 35) 348 136 :=
  upper_step 34 149 348 136 0
    (by decide) prime_34 upper_34_348 (lower_trivial (oddPrimorial 34) 2)

theorem upper_36_348 : Upper (oddPrimorial 36) 348 136 :=
  upper_step 35 151 348 136 0
    (by decide) prime_35 upper_35_348 (lower_trivial (oddPrimorial 35) 2)

theorem upper_37_348 : Upper (oddPrimorial 37) 348 136 :=
  upper_step 36 157 348 136 0
    (by decide) prime_36 upper_36_348 (lower_trivial (oddPrimorial 36) 2)

theorem upper_38_348 : Upper (oddPrimorial 38) 348 136 :=
  upper_step 37 163 348 136 0
    (by decide) prime_37 upper_37_348 (lower_trivial (oddPrimorial 37) 2)

theorem upper_39_348 : Upper (oddPrimorial 39) 348 136 :=
  upper_step 38 167 348 136 0
    (by decide) prime_38 upper_38_348 (lower_trivial (oddPrimorial 38) 2)

theorem upper_40_348 : Upper (oddPrimorial 40) 348 136 :=
  upper_step 39 173 348 136 0
    (by decide) prime_39 upper_39_348 (lower_trivial (oddPrimorial 39) 2)

theorem upper_41_348 : Upper (oddPrimorial 41) 348 136 :=
  upper_step 40 179 348 136 0
    (by decide) prime_40 upper_40_348 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_348 : Upper (oddPrimorial 42) 348 136 :=
  upper_step 41 181 348 136 0
    (by decide) prime_41 upper_41_348 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_348 : Upper (oddPrimorial 43) 348 136 :=
  upper_step 42 191 348 136 0
    (by decide) prime_42 upper_42_348 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_348 : Upper (oddPrimorial 44) 348 136 :=
  upper_step 43 193 348 136 0
    (by decide) prime_43 upper_43_348 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_348 : Upper (oddPrimorial 45) 348 136 :=
  upper_step 44 197 348 136 0
    (by decide) prime_44 upper_44_348 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_348 : Upper (oddPrimorial 46) 348 136 :=
  upper_step 45 199 348 136 0
    (by decide) prime_45 upper_45_348 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_348 : Upper (oddPrimorial 47) 348 136 :=
  upper_step 46 211 348 136 0
    (by decide) prime_46 upper_46_348 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_348 : Upper (oddPrimorial 48) 348 136 :=
  upper_step 47 223 348 136 0
    (by decide) prime_47 upper_47_348 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_348 : Upper (oddPrimorial 49) 348 136 :=
  upper_step 48 227 348 136 0
    (by decide) prime_48 upper_48_348 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_348 : Upper (oddPrimorial 50) 348 136 :=
  upper_step 49 229 348 136 0
    (by decide) prime_49 upper_49_348 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_348 : Upper (oddPrimorial 51) 348 136 :=
  upper_step 50 233 348 136 0
    (by decide) prime_50 upper_50_348 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_348 : Upper (oddPrimorial 52) 348 136 :=
  upper_step 51 239 348 136 0
    (by decide) prime_51 upper_51_348 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_348 : Upper (oddPrimorial 53) 348 136 :=
  upper_step 52 241 348 136 0
    (by decide) prime_52 upper_52_348 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_348 : Upper (oddPrimorial 54) 348 136 :=
  upper_step 53 251 348 136 0
    (by decide) prime_53 upper_53_348 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_348 : Upper (oddPrimorial 55) 348 136 :=
  upper_step 54 257 348 136 0
    (by decide) prime_54 upper_54_348 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_348 : Upper (oddPrimorial 56) 348 136 :=
  upper_step 55 263 348 136 0
    (by decide) prime_55 upper_55_348 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_348 : Upper (oddPrimorial 57) 348 136 :=
  upper_step 56 269 348 136 0
    (by decide) prime_56 upper_56_348 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_348 : Upper (oddPrimorial 58) 348 136 :=
  upper_step 57 271 348 136 0
    (by decide) prime_57 upper_57_348 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_348 : Upper (oddPrimorial 59) 348 136 :=
  upper_step 58 277 348 136 0
    (by decide) prime_58 upper_58_348 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_348 : Upper (oddPrimorial 60) 348 136 :=
  upper_step 59 281 348 136 0
    (by decide) prime_59 upper_59_348 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_348 : Upper (oddPrimorial 61) 348 136 :=
  upper_step 60 283 348 136 0
    (by decide) prime_60 upper_60_348 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_348 : Upper (oddPrimorial 62) 348 136 :=
  upper_step 61 293 348 136 0
    (by decide) prime_61 upper_61_348 (lower_trivial (oddPrimorial 61) 1)

theorem upper_63_348 : Upper (oddPrimorial 63) 348 136 :=
  upper_step 62 307 348 136 0
    (by decide) prime_62 upper_62_348 (lower_trivial (oddPrimorial 62) 1)

theorem upper_64_348 : Upper (oddPrimorial 64) 348 136 :=
  upper_step 63 311 348 136 0
    (by decide) prime_63 upper_63_348 (lower_trivial (oddPrimorial 63) 1)

theorem upper_65_348 : Upper (oddPrimorial 65) 348 136 :=
  upper_step 64 313 348 136 0
    (by decide) prime_64 upper_64_348 (lower_trivial (oddPrimorial 64) 1)

theorem upper_66_348 : Upper (oddPrimorial 66) 348 136 :=
  upper_step 65 317 348 136 0
    (by decide) prime_65 upper_65_348 (lower_trivial (oddPrimorial 65) 1)

theorem upper_67_348 : Upper (oddPrimorial 67) 348 136 :=
  upper_step 66 331 348 136 0
    (by decide) prime_66 upper_66_348 (lower_trivial (oddPrimorial 66) 1)

theorem upper_68_348 : Upper (oddPrimorial 68) 348 136 :=
  upper_step 67 337 348 136 0
    (by decide) prime_67 upper_67_348 (lower_trivial (oddPrimorial 67) 1)

theorem upper_69_348 : Upper (oddPrimorial 69) 348 136 :=
  upper_step 68 347 348 136 0
    (by decide) prime_68 upper_68_348 (lower_trivial (oddPrimorial 68) 1)

theorem lower_4_333 : Lower (oddPrimorial 4) 333 151 :=
  lower_base 333 7 wheel_lower_18

theorem upper_4_333 : Upper (oddPrimorial 4) 333 154 :=
  upper_base 333 10 wheel_upper_18

theorem upper_5_333 : Upper (oddPrimorial 5) 333 142 :=
  upper_step 4 11 333 154 12
    (by decide) prime_4 upper_4_333 lower_4_30

theorem upper_6_333 : Upper (oddPrimorial 6) 333 134 :=
  upper_step 5 13 333 142 8
    (by decide) prime_5 upper_5_333 lower_5_25

theorem upper_7_333 : Upper (oddPrimorial 7) 333 131 :=
  upper_step 6 17 333 134 3
    (by decide) prime_6 upper_6_333 lower_6_19

theorem upper_8_333 : Upper (oddPrimorial 8) 333 130 :=
  upper_step 7 19 333 131 1
    (by decide) prime_7 upper_7_333 lower_7_17

theorem upper_9_333 : Upper (oddPrimorial 9) 333 130 :=
  upper_step 8 23 333 130 0
    (by decide) prime_8 upper_8_333 (lower_trivial (oddPrimorial 8) 14)

theorem upper_10_333 : Upper (oddPrimorial 10) 333 130 :=
  upper_step 9 29 333 130 0
    (by decide) prime_9 upper_9_333 (lower_trivial (oddPrimorial 9) 11)

theorem upper_11_333 : Upper (oddPrimorial 11) 333 130 :=
  upper_step 10 31 333 130 0
    (by decide) prime_10 upper_10_333 (lower_trivial (oddPrimorial 10) 10)

theorem upper_12_333 : Upper (oddPrimorial 12) 333 130 :=
  upper_step 11 37 333 130 0
    (by decide) prime_11 upper_11_333 (lower_trivial (oddPrimorial 11) 9)

theorem upper_13_333 : Upper (oddPrimorial 13) 333 130 :=
  upper_step 12 41 333 130 0
    (by decide) prime_12 upper_12_333 (lower_trivial (oddPrimorial 12) 8)

theorem upper_14_333 : Upper (oddPrimorial 14) 333 130 :=
  upper_step 13 43 333 130 0
    (by decide) prime_13 upper_13_333 (lower_trivial (oddPrimorial 13) 7)

theorem upper_15_333 : Upper (oddPrimorial 15) 333 130 :=
  upper_step 14 47 333 130 0
    (by decide) prime_14 upper_14_333 (lower_trivial (oddPrimorial 14) 7)

theorem upper_16_333 : Upper (oddPrimorial 16) 333 130 :=
  upper_step 15 53 333 130 0
    (by decide) prime_15 upper_15_333 (lower_trivial (oddPrimorial 15) 6)

theorem upper_17_333 : Upper (oddPrimorial 17) 333 130 :=
  upper_step 16 59 333 130 0
    (by decide) prime_16 upper_16_333 (lower_trivial (oddPrimorial 16) 5)

theorem upper_18_333 : Upper (oddPrimorial 18) 333 130 :=
  upper_step 17 61 333 130 0
    (by decide) prime_17 upper_17_333 (lower_trivial (oddPrimorial 17) 5)

theorem upper_19_333 : Upper (oddPrimorial 19) 333 130 :=
  upper_step 18 67 333 130 0
    (by decide) prime_18 upper_18_333 (lower_trivial (oddPrimorial 18) 4)

theorem upper_20_333 : Upper (oddPrimorial 20) 333 130 :=
  upper_step 19 71 333 130 0
    (by decide) prime_19 upper_19_333 (lower_trivial (oddPrimorial 19) 4)

theorem upper_21_333 : Upper (oddPrimorial 21) 333 130 :=
  upper_step 20 73 333 130 0
    (by decide) prime_20 upper_20_333 (lower_trivial (oddPrimorial 20) 4)

theorem upper_22_333 : Upper (oddPrimorial 22) 333 130 :=
  upper_step 21 79 333 130 0
    (by decide) prime_21 upper_21_333 (lower_trivial (oddPrimorial 21) 4)

theorem upper_23_333 : Upper (oddPrimorial 23) 333 130 :=
  upper_step 22 83 333 130 0
    (by decide) prime_22 upper_22_333 (lower_trivial (oddPrimorial 22) 4)

theorem upper_24_333 : Upper (oddPrimorial 24) 333 130 :=
  upper_step 23 89 333 130 0
    (by decide) prime_23 upper_23_333 (lower_trivial (oddPrimorial 23) 3)

theorem upper_25_333 : Upper (oddPrimorial 25) 333 130 :=
  upper_step 24 97 333 130 0
    (by decide) prime_24 upper_24_333 (lower_trivial (oddPrimorial 24) 3)

theorem upper_26_333 : Upper (oddPrimorial 26) 333 130 :=
  upper_step 25 101 333 130 0
    (by decide) prime_25 upper_25_333 (lower_trivial (oddPrimorial 25) 3)

theorem upper_27_333 : Upper (oddPrimorial 27) 333 130 :=
  upper_step 26 103 333 130 0
    (by decide) prime_26 upper_26_333 (lower_trivial (oddPrimorial 26) 3)

theorem upper_28_333 : Upper (oddPrimorial 28) 333 130 :=
  upper_step 27 107 333 130 0
    (by decide) prime_27 upper_27_333 (lower_trivial (oddPrimorial 27) 3)

theorem upper_29_333 : Upper (oddPrimorial 29) 333 130 :=
  upper_step 28 109 333 130 0
    (by decide) prime_28 upper_28_333 (lower_trivial (oddPrimorial 28) 3)

theorem upper_30_333 : Upper (oddPrimorial 30) 333 130 :=
  upper_step 29 113 333 130 0
    (by decide) prime_29 upper_29_333 (lower_trivial (oddPrimorial 29) 2)

theorem upper_31_333 : Upper (oddPrimorial 31) 333 130 :=
  upper_step 30 127 333 130 0
    (by decide) prime_30 upper_30_333 (lower_trivial (oddPrimorial 30) 2)

theorem upper_32_333 : Upper (oddPrimorial 32) 333 130 :=
  upper_step 31 131 333 130 0
    (by decide) prime_31 upper_31_333 (lower_trivial (oddPrimorial 31) 2)

theorem upper_33_333 : Upper (oddPrimorial 33) 333 130 :=
  upper_step 32 137 333 130 0
    (by decide) prime_32 upper_32_333 (lower_trivial (oddPrimorial 32) 2)

theorem upper_34_333 : Upper (oddPrimorial 34) 333 130 :=
  upper_step 33 139 333 130 0
    (by decide) prime_33 upper_33_333 (lower_trivial (oddPrimorial 33) 2)

theorem upper_35_333 : Upper (oddPrimorial 35) 333 130 :=
  upper_step 34 149 333 130 0
    (by decide) prime_34 upper_34_333 (lower_trivial (oddPrimorial 34) 2)

theorem upper_36_333 : Upper (oddPrimorial 36) 333 130 :=
  upper_step 35 151 333 130 0
    (by decide) prime_35 upper_35_333 (lower_trivial (oddPrimorial 35) 2)

theorem upper_37_333 : Upper (oddPrimorial 37) 333 130 :=
  upper_step 36 157 333 130 0
    (by decide) prime_36 upper_36_333 (lower_trivial (oddPrimorial 36) 2)

theorem upper_38_333 : Upper (oddPrimorial 38) 333 130 :=
  upper_step 37 163 333 130 0
    (by decide) prime_37 upper_37_333 (lower_trivial (oddPrimorial 37) 2)

theorem upper_39_333 : Upper (oddPrimorial 39) 333 130 :=
  upper_step 38 167 333 130 0
    (by decide) prime_38 upper_38_333 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_333 : Upper (oddPrimorial 40) 333 130 :=
  upper_step 39 173 333 130 0
    (by decide) prime_39 upper_39_333 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_333 : Upper (oddPrimorial 41) 333 130 :=
  upper_step 40 179 333 130 0
    (by decide) prime_40 upper_40_333 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_333 : Upper (oddPrimorial 42) 333 130 :=
  upper_step 41 181 333 130 0
    (by decide) prime_41 upper_41_333 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_333 : Upper (oddPrimorial 43) 333 130 :=
  upper_step 42 191 333 130 0
    (by decide) prime_42 upper_42_333 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_333 : Upper (oddPrimorial 44) 333 130 :=
  upper_step 43 193 333 130 0
    (by decide) prime_43 upper_43_333 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_333 : Upper (oddPrimorial 45) 333 130 :=
  upper_step 44 197 333 130 0
    (by decide) prime_44 upper_44_333 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_333 : Upper (oddPrimorial 46) 333 130 :=
  upper_step 45 199 333 130 0
    (by decide) prime_45 upper_45_333 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_333 : Upper (oddPrimorial 47) 333 130 :=
  upper_step 46 211 333 130 0
    (by decide) prime_46 upper_46_333 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_333 : Upper (oddPrimorial 48) 333 130 :=
  upper_step 47 223 333 130 0
    (by decide) prime_47 upper_47_333 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_333 : Upper (oddPrimorial 49) 333 130 :=
  upper_step 48 227 333 130 0
    (by decide) prime_48 upper_48_333 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_333 : Upper (oddPrimorial 50) 333 130 :=
  upper_step 49 229 333 130 0
    (by decide) prime_49 upper_49_333 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_333 : Upper (oddPrimorial 51) 333 130 :=
  upper_step 50 233 333 130 0
    (by decide) prime_50 upper_50_333 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_333 : Upper (oddPrimorial 52) 333 130 :=
  upper_step 51 239 333 130 0
    (by decide) prime_51 upper_51_333 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_333 : Upper (oddPrimorial 53) 333 130 :=
  upper_step 52 241 333 130 0
    (by decide) prime_52 upper_52_333 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_333 : Upper (oddPrimorial 54) 333 130 :=
  upper_step 53 251 333 130 0
    (by decide) prime_53 upper_53_333 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_333 : Upper (oddPrimorial 55) 333 130 :=
  upper_step 54 257 333 130 0
    (by decide) prime_54 upper_54_333 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_333 : Upper (oddPrimorial 56) 333 130 :=
  upper_step 55 263 333 130 0
    (by decide) prime_55 upper_55_333 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_333 : Upper (oddPrimorial 57) 333 130 :=
  upper_step 56 269 333 130 0
    (by decide) prime_56 upper_56_333 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_333 : Upper (oddPrimorial 58) 333 130 :=
  upper_step 57 271 333 130 0
    (by decide) prime_57 upper_57_333 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_333 : Upper (oddPrimorial 59) 333 130 :=
  upper_step 58 277 333 130 0
    (by decide) prime_58 upper_58_333 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_333 : Upper (oddPrimorial 60) 333 130 :=
  upper_step 59 281 333 130 0
    (by decide) prime_59 upper_59_333 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_333 : Upper (oddPrimorial 61) 333 130 :=
  upper_step 60 283 333 130 0
    (by decide) prime_60 upper_60_333 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_333 : Upper (oddPrimorial 62) 333 130 :=
  upper_step 61 293 333 130 0
    (by decide) prime_61 upper_61_333 (lower_trivial (oddPrimorial 61) 1)

theorem upper_63_333 : Upper (oddPrimorial 63) 333 130 :=
  upper_step 62 307 333 130 0
    (by decide) prime_62 upper_62_333 (lower_trivial (oddPrimorial 62) 1)

theorem upper_64_333 : Upper (oddPrimorial 64) 333 130 :=
  upper_step 63 311 333 130 0
    (by decide) prime_63 upper_63_333 (lower_trivial (oddPrimorial 63) 1)

theorem upper_65_333 : Upper (oddPrimorial 65) 333 130 :=
  upper_step 64 313 333 130 0
    (by decide) prime_64 upper_64_333 (lower_trivial (oddPrimorial 64) 1)

theorem upper_66_333 : Upper (oddPrimorial 66) 333 130 :=
  upper_step 65 317 333 130 0
    (by decide) prime_65 upper_65_333 (lower_trivial (oddPrimorial 65) 1)

theorem upper_67_333 : Upper (oddPrimorial 67) 333 130 :=
  upper_step 66 331 333 130 0
    (by decide) prime_66 upper_66_333 (lower_trivial (oddPrimorial 66) 1)

theorem upper_4_340 : Upper (oddPrimorial 4) 340 157 :=
  upper_base 340 13 wheel_upper_25

theorem upper_5_340 : Upper (oddPrimorial 5) 340 145 :=
  upper_step 4 11 340 157 12
    (by decide) prime_4 upper_4_340 lower_4_30

theorem upper_6_340 : Upper (oddPrimorial 6) 340 137 :=
  upper_step 5 13 340 145 8
    (by decide) prime_5 upper_5_340 lower_5_26

theorem upper_7_340 : Upper (oddPrimorial 7) 340 133 :=
  upper_step 6 17 340 137 4
    (by decide) prime_6 upper_6_340 lower_6_20

theorem upper_8_340 : Upper (oddPrimorial 8) 340 132 :=
  upper_step 7 19 340 133 1
    (by decide) prime_7 upper_7_340 lower_7_17

theorem upper_9_340 : Upper (oddPrimorial 9) 340 132 :=
  upper_step 8 23 340 132 0
    (by decide) prime_8 upper_8_340 (lower_trivial (oddPrimorial 8) 14)

theorem upper_10_340 : Upper (oddPrimorial 10) 340 132 :=
  upper_step 9 29 340 132 0
    (by decide) prime_9 upper_9_340 (lower_trivial (oddPrimorial 9) 11)

theorem upper_11_340 : Upper (oddPrimorial 11) 340 132 :=
  upper_step 10 31 340 132 0
    (by decide) prime_10 upper_10_340 (lower_trivial (oddPrimorial 10) 10)

theorem upper_12_340 : Upper (oddPrimorial 12) 340 132 :=
  upper_step 11 37 340 132 0
    (by decide) prime_11 upper_11_340 (lower_trivial (oddPrimorial 11) 9)

theorem upper_13_340 : Upper (oddPrimorial 13) 340 132 :=
  upper_step 12 41 340 132 0
    (by decide) prime_12 upper_12_340 (lower_trivial (oddPrimorial 12) 8)

theorem upper_14_340 : Upper (oddPrimorial 14) 340 132 :=
  upper_step 13 43 340 132 0
    (by decide) prime_13 upper_13_340 (lower_trivial (oddPrimorial 13) 7)

theorem upper_15_340 : Upper (oddPrimorial 15) 340 132 :=
  upper_step 14 47 340 132 0
    (by decide) prime_14 upper_14_340 (lower_trivial (oddPrimorial 14) 7)

theorem upper_16_340 : Upper (oddPrimorial 16) 340 132 :=
  upper_step 15 53 340 132 0
    (by decide) prime_15 upper_15_340 (lower_trivial (oddPrimorial 15) 6)

theorem upper_17_340 : Upper (oddPrimorial 17) 340 132 :=
  upper_step 16 59 340 132 0
    (by decide) prime_16 upper_16_340 (lower_trivial (oddPrimorial 16) 5)

theorem upper_18_340 : Upper (oddPrimorial 18) 340 132 :=
  upper_step 17 61 340 132 0
    (by decide) prime_17 upper_17_340 (lower_trivial (oddPrimorial 17) 5)

theorem upper_19_340 : Upper (oddPrimorial 19) 340 132 :=
  upper_step 18 67 340 132 0
    (by decide) prime_18 upper_18_340 (lower_trivial (oddPrimorial 18) 5)

theorem upper_20_340 : Upper (oddPrimorial 20) 340 132 :=
  upper_step 19 71 340 132 0
    (by decide) prime_19 upper_19_340 (lower_trivial (oddPrimorial 19) 4)

theorem upper_21_340 : Upper (oddPrimorial 21) 340 132 :=
  upper_step 20 73 340 132 0
    (by decide) prime_20 upper_20_340 (lower_trivial (oddPrimorial 20) 4)

theorem upper_22_340 : Upper (oddPrimorial 22) 340 132 :=
  upper_step 21 79 340 132 0
    (by decide) prime_21 upper_21_340 (lower_trivial (oddPrimorial 21) 4)

theorem upper_23_340 : Upper (oddPrimorial 23) 340 132 :=
  upper_step 22 83 340 132 0
    (by decide) prime_22 upper_22_340 (lower_trivial (oddPrimorial 22) 4)

theorem upper_24_340 : Upper (oddPrimorial 24) 340 132 :=
  upper_step 23 89 340 132 0
    (by decide) prime_23 upper_23_340 (lower_trivial (oddPrimorial 23) 3)

theorem upper_25_340 : Upper (oddPrimorial 25) 340 132 :=
  upper_step 24 97 340 132 0
    (by decide) prime_24 upper_24_340 (lower_trivial (oddPrimorial 24) 3)

theorem upper_26_340 : Upper (oddPrimorial 26) 340 132 :=
  upper_step 25 101 340 132 0
    (by decide) prime_25 upper_25_340 (lower_trivial (oddPrimorial 25) 3)

theorem upper_27_340 : Upper (oddPrimorial 27) 340 132 :=
  upper_step 26 103 340 132 0
    (by decide) prime_26 upper_26_340 (lower_trivial (oddPrimorial 26) 3)

theorem upper_28_340 : Upper (oddPrimorial 28) 340 132 :=
  upper_step 27 107 340 132 0
    (by decide) prime_27 upper_27_340 (lower_trivial (oddPrimorial 27) 3)

theorem upper_29_340 : Upper (oddPrimorial 29) 340 132 :=
  upper_step 28 109 340 132 0
    (by decide) prime_28 upper_28_340 (lower_trivial (oddPrimorial 28) 3)

theorem upper_30_340 : Upper (oddPrimorial 30) 340 132 :=
  upper_step 29 113 340 132 0
    (by decide) prime_29 upper_29_340 (lower_trivial (oddPrimorial 29) 3)

theorem upper_31_340 : Upper (oddPrimorial 31) 340 132 :=
  upper_step 30 127 340 132 0
    (by decide) prime_30 upper_30_340 (lower_trivial (oddPrimorial 30) 2)

theorem upper_32_340 : Upper (oddPrimorial 32) 340 132 :=
  upper_step 31 131 340 132 0
    (by decide) prime_31 upper_31_340 (lower_trivial (oddPrimorial 31) 2)

theorem upper_33_340 : Upper (oddPrimorial 33) 340 132 :=
  upper_step 32 137 340 132 0
    (by decide) prime_32 upper_32_340 (lower_trivial (oddPrimorial 32) 2)

theorem upper_34_340 : Upper (oddPrimorial 34) 340 132 :=
  upper_step 33 139 340 132 0
    (by decide) prime_33 upper_33_340 (lower_trivial (oddPrimorial 33) 2)

theorem upper_35_340 : Upper (oddPrimorial 35) 340 132 :=
  upper_step 34 149 340 132 0
    (by decide) prime_34 upper_34_340 (lower_trivial (oddPrimorial 34) 2)

theorem upper_36_340 : Upper (oddPrimorial 36) 340 132 :=
  upper_step 35 151 340 132 0
    (by decide) prime_35 upper_35_340 (lower_trivial (oddPrimorial 35) 2)

theorem upper_37_340 : Upper (oddPrimorial 37) 340 132 :=
  upper_step 36 157 340 132 0
    (by decide) prime_36 upper_36_340 (lower_trivial (oddPrimorial 36) 2)

theorem upper_38_340 : Upper (oddPrimorial 38) 340 132 :=
  upper_step 37 163 340 132 0
    (by decide) prime_37 upper_37_340 (lower_trivial (oddPrimorial 37) 2)

theorem upper_39_340 : Upper (oddPrimorial 39) 340 132 :=
  upper_step 38 167 340 132 0
    (by decide) prime_38 upper_38_340 (lower_trivial (oddPrimorial 38) 2)

theorem upper_40_340 : Upper (oddPrimorial 40) 340 132 :=
  upper_step 39 173 340 132 0
    (by decide) prime_39 upper_39_340 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_340 : Upper (oddPrimorial 41) 340 132 :=
  upper_step 40 179 340 132 0
    (by decide) prime_40 upper_40_340 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_340 : Upper (oddPrimorial 42) 340 132 :=
  upper_step 41 181 340 132 0
    (by decide) prime_41 upper_41_340 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_340 : Upper (oddPrimorial 43) 340 132 :=
  upper_step 42 191 340 132 0
    (by decide) prime_42 upper_42_340 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_340 : Upper (oddPrimorial 44) 340 132 :=
  upper_step 43 193 340 132 0
    (by decide) prime_43 upper_43_340 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_340 : Upper (oddPrimorial 45) 340 132 :=
  upper_step 44 197 340 132 0
    (by decide) prime_44 upper_44_340 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_340 : Upper (oddPrimorial 46) 340 132 :=
  upper_step 45 199 340 132 0
    (by decide) prime_45 upper_45_340 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_340 : Upper (oddPrimorial 47) 340 132 :=
  upper_step 46 211 340 132 0
    (by decide) prime_46 upper_46_340 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_340 : Upper (oddPrimorial 48) 340 132 :=
  upper_step 47 223 340 132 0
    (by decide) prime_47 upper_47_340 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_340 : Upper (oddPrimorial 49) 340 132 :=
  upper_step 48 227 340 132 0
    (by decide) prime_48 upper_48_340 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_340 : Upper (oddPrimorial 50) 340 132 :=
  upper_step 49 229 340 132 0
    (by decide) prime_49 upper_49_340 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_340 : Upper (oddPrimorial 51) 340 132 :=
  upper_step 50 233 340 132 0
    (by decide) prime_50 upper_50_340 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_340 : Upper (oddPrimorial 52) 340 132 :=
  upper_step 51 239 340 132 0
    (by decide) prime_51 upper_51_340 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_340 : Upper (oddPrimorial 53) 340 132 :=
  upper_step 52 241 340 132 0
    (by decide) prime_52 upper_52_340 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_340 : Upper (oddPrimorial 54) 340 132 :=
  upper_step 53 251 340 132 0
    (by decide) prime_53 upper_53_340 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_340 : Upper (oddPrimorial 55) 340 132 :=
  upper_step 54 257 340 132 0
    (by decide) prime_54 upper_54_340 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_340 : Upper (oddPrimorial 56) 340 132 :=
  upper_step 55 263 340 132 0
    (by decide) prime_55 upper_55_340 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_340 : Upper (oddPrimorial 57) 340 132 :=
  upper_step 56 269 340 132 0
    (by decide) prime_56 upper_56_340 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_340 : Upper (oddPrimorial 58) 340 132 :=
  upper_step 57 271 340 132 0
    (by decide) prime_57 upper_57_340 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_340 : Upper (oddPrimorial 59) 340 132 :=
  upper_step 58 277 340 132 0
    (by decide) prime_58 upper_58_340 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_340 : Upper (oddPrimorial 60) 340 132 :=
  upper_step 59 281 340 132 0
    (by decide) prime_59 upper_59_340 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_340 : Upper (oddPrimorial 61) 340 132 :=
  upper_step 60 283 340 132 0
    (by decide) prime_60 upper_60_340 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_340 : Upper (oddPrimorial 62) 340 132 :=
  upper_step 61 293 340 132 0
    (by decide) prime_61 upper_61_340 (lower_trivial (oddPrimorial 61) 1)

theorem upper_63_340 : Upper (oddPrimorial 63) 340 132 :=
  upper_step 62 307 340 132 0
    (by decide) prime_62 upper_62_340 (lower_trivial (oddPrimorial 62) 1)

theorem upper_64_340 : Upper (oddPrimorial 64) 340 132 :=
  upper_step 63 311 340 132 0
    (by decide) prime_63 upper_63_340 (lower_trivial (oddPrimorial 63) 1)

theorem upper_65_340 : Upper (oddPrimorial 65) 340 132 :=
  upper_step 64 313 340 132 0
    (by decide) prime_64 upper_64_340 (lower_trivial (oddPrimorial 64) 1)

theorem upper_66_340 : Upper (oddPrimorial 66) 340 132 :=
  upper_step 65 317 340 132 0
    (by decide) prime_65 upper_65_340 (lower_trivial (oddPrimorial 65) 1)

theorem upper_67_340 : Upper (oddPrimorial 67) 340 132 :=
  upper_step 66 331 340 132 0
    (by decide) prime_66 upper_66_340 (lower_trivial (oddPrimorial 66) 1)

theorem upper_68_340 : Upper (oddPrimorial 68) 340 132 :=
  upper_step 67 337 340 132 0
    (by decide) prime_67 upper_67_340 (lower_trivial (oddPrimorial 67) 1)

theorem upper_4_328 : Upper (oddPrimorial 4) 328 151 :=
  upper_base 328 7 wheel_upper_13

theorem upper_5_328 : Upper (oddPrimorial 5) 328 139 :=
  upper_step 4 11 328 151 12
    (by decide) prime_4 upper_4_328 lower_4_29

theorem upper_6_328 : Upper (oddPrimorial 6) 328 131 :=
  upper_step 5 13 328 139 8
    (by decide) prime_5 upper_5_328 lower_5_25

theorem upper_7_328 : Upper (oddPrimorial 7) 328 128 :=
  upper_step 6 17 328 131 3
    (by decide) prime_6 upper_6_328 lower_6_19

theorem upper_8_328 : Upper (oddPrimorial 8) 328 127 :=
  upper_step 7 19 328 128 1
    (by decide) prime_7 upper_7_328 lower_7_17

theorem upper_9_328 : Upper (oddPrimorial 9) 328 127 :=
  upper_step 8 23 328 127 0
    (by decide) prime_8 upper_8_328 (lower_trivial (oddPrimorial 8) 14)

theorem upper_10_328 : Upper (oddPrimorial 10) 328 127 :=
  upper_step 9 29 328 127 0
    (by decide) prime_9 upper_9_328 (lower_trivial (oddPrimorial 9) 11)

theorem upper_11_328 : Upper (oddPrimorial 11) 328 127 :=
  upper_step 10 31 328 127 0
    (by decide) prime_10 upper_10_328 (lower_trivial (oddPrimorial 10) 10)

theorem upper_12_328 : Upper (oddPrimorial 12) 328 127 :=
  upper_step 11 37 328 127 0
    (by decide) prime_11 upper_11_328 (lower_trivial (oddPrimorial 11) 8)

theorem upper_13_328 : Upper (oddPrimorial 13) 328 127 :=
  upper_step 12 41 328 127 0
    (by decide) prime_12 upper_12_328 (lower_trivial (oddPrimorial 12) 8)

theorem upper_14_328 : Upper (oddPrimorial 14) 328 127 :=
  upper_step 13 43 328 127 0
    (by decide) prime_13 upper_13_328 (lower_trivial (oddPrimorial 13) 7)

theorem upper_15_328 : Upper (oddPrimorial 15) 328 127 :=
  upper_step 14 47 328 127 0
    (by decide) prime_14 upper_14_328 (lower_trivial (oddPrimorial 14) 6)

theorem upper_16_328 : Upper (oddPrimorial 16) 328 127 :=
  upper_step 15 53 328 127 0
    (by decide) prime_15 upper_15_328 (lower_trivial (oddPrimorial 15) 6)

theorem upper_17_328 : Upper (oddPrimorial 17) 328 127 :=
  upper_step 16 59 328 127 0
    (by decide) prime_16 upper_16_328 (lower_trivial (oddPrimorial 16) 5)

theorem upper_18_328 : Upper (oddPrimorial 18) 328 127 :=
  upper_step 17 61 328 127 0
    (by decide) prime_17 upper_17_328 (lower_trivial (oddPrimorial 17) 5)

theorem upper_19_328 : Upper (oddPrimorial 19) 328 127 :=
  upper_step 18 67 328 127 0
    (by decide) prime_18 upper_18_328 (lower_trivial (oddPrimorial 18) 4)

theorem upper_20_328 : Upper (oddPrimorial 20) 328 127 :=
  upper_step 19 71 328 127 0
    (by decide) prime_19 upper_19_328 (lower_trivial (oddPrimorial 19) 4)

theorem upper_21_328 : Upper (oddPrimorial 21) 328 127 :=
  upper_step 20 73 328 127 0
    (by decide) prime_20 upper_20_328 (lower_trivial (oddPrimorial 20) 4)

theorem upper_22_328 : Upper (oddPrimorial 22) 328 127 :=
  upper_step 21 79 328 127 0
    (by decide) prime_21 upper_21_328 (lower_trivial (oddPrimorial 21) 4)

theorem upper_23_328 : Upper (oddPrimorial 23) 328 127 :=
  upper_step 22 83 328 127 0
    (by decide) prime_22 upper_22_328 (lower_trivial (oddPrimorial 22) 3)

theorem upper_24_328 : Upper (oddPrimorial 24) 328 127 :=
  upper_step 23 89 328 127 0
    (by decide) prime_23 upper_23_328 (lower_trivial (oddPrimorial 23) 3)

theorem upper_25_328 : Upper (oddPrimorial 25) 328 127 :=
  upper_step 24 97 328 127 0
    (by decide) prime_24 upper_24_328 (lower_trivial (oddPrimorial 24) 3)

theorem upper_26_328 : Upper (oddPrimorial 26) 328 127 :=
  upper_step 25 101 328 127 0
    (by decide) prime_25 upper_25_328 (lower_trivial (oddPrimorial 25) 3)

theorem upper_27_328 : Upper (oddPrimorial 27) 328 127 :=
  upper_step 26 103 328 127 0
    (by decide) prime_26 upper_26_328 (lower_trivial (oddPrimorial 26) 3)

theorem upper_28_328 : Upper (oddPrimorial 28) 328 127 :=
  upper_step 27 107 328 127 0
    (by decide) prime_27 upper_27_328 (lower_trivial (oddPrimorial 27) 3)

theorem upper_29_328 : Upper (oddPrimorial 29) 328 127 :=
  upper_step 28 109 328 127 0
    (by decide) prime_28 upper_28_328 (lower_trivial (oddPrimorial 28) 3)

theorem upper_30_328 : Upper (oddPrimorial 30) 328 127 :=
  upper_step 29 113 328 127 0
    (by decide) prime_29 upper_29_328 (lower_trivial (oddPrimorial 29) 2)

theorem upper_31_328 : Upper (oddPrimorial 31) 328 127 :=
  upper_step 30 127 328 127 0
    (by decide) prime_30 upper_30_328 (lower_trivial (oddPrimorial 30) 2)

theorem upper_32_328 : Upper (oddPrimorial 32) 328 127 :=
  upper_step 31 131 328 127 0
    (by decide) prime_31 upper_31_328 (lower_trivial (oddPrimorial 31) 2)

theorem upper_33_328 : Upper (oddPrimorial 33) 328 127 :=
  upper_step 32 137 328 127 0
    (by decide) prime_32 upper_32_328 (lower_trivial (oddPrimorial 32) 2)

theorem upper_34_328 : Upper (oddPrimorial 34) 328 127 :=
  upper_step 33 139 328 127 0
    (by decide) prime_33 upper_33_328 (lower_trivial (oddPrimorial 33) 2)

theorem upper_35_328 : Upper (oddPrimorial 35) 328 127 :=
  upper_step 34 149 328 127 0
    (by decide) prime_34 upper_34_328 (lower_trivial (oddPrimorial 34) 2)

theorem upper_36_328 : Upper (oddPrimorial 36) 328 127 :=
  upper_step 35 151 328 127 0
    (by decide) prime_35 upper_35_328 (lower_trivial (oddPrimorial 35) 2)

theorem upper_37_328 : Upper (oddPrimorial 37) 328 127 :=
  upper_step 36 157 328 127 0
    (by decide) prime_36 upper_36_328 (lower_trivial (oddPrimorial 36) 2)

theorem upper_38_328 : Upper (oddPrimorial 38) 328 127 :=
  upper_step 37 163 328 127 0
    (by decide) prime_37 upper_37_328 (lower_trivial (oddPrimorial 37) 2)

theorem upper_39_328 : Upper (oddPrimorial 39) 328 127 :=
  upper_step 38 167 328 127 0
    (by decide) prime_38 upper_38_328 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_328 : Upper (oddPrimorial 40) 328 127 :=
  upper_step 39 173 328 127 0
    (by decide) prime_39 upper_39_328 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_328 : Upper (oddPrimorial 41) 328 127 :=
  upper_step 40 179 328 127 0
    (by decide) prime_40 upper_40_328 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_328 : Upper (oddPrimorial 42) 328 127 :=
  upper_step 41 181 328 127 0
    (by decide) prime_41 upper_41_328 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_328 : Upper (oddPrimorial 43) 328 127 :=
  upper_step 42 191 328 127 0
    (by decide) prime_42 upper_42_328 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_328 : Upper (oddPrimorial 44) 328 127 :=
  upper_step 43 193 328 127 0
    (by decide) prime_43 upper_43_328 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_328 : Upper (oddPrimorial 45) 328 127 :=
  upper_step 44 197 328 127 0
    (by decide) prime_44 upper_44_328 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_328 : Upper (oddPrimorial 46) 328 127 :=
  upper_step 45 199 328 127 0
    (by decide) prime_45 upper_45_328 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_328 : Upper (oddPrimorial 47) 328 127 :=
  upper_step 46 211 328 127 0
    (by decide) prime_46 upper_46_328 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_328 : Upper (oddPrimorial 48) 328 127 :=
  upper_step 47 223 328 127 0
    (by decide) prime_47 upper_47_328 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_328 : Upper (oddPrimorial 49) 328 127 :=
  upper_step 48 227 328 127 0
    (by decide) prime_48 upper_48_328 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_328 : Upper (oddPrimorial 50) 328 127 :=
  upper_step 49 229 328 127 0
    (by decide) prime_49 upper_49_328 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_328 : Upper (oddPrimorial 51) 328 127 :=
  upper_step 50 233 328 127 0
    (by decide) prime_50 upper_50_328 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_328 : Upper (oddPrimorial 52) 328 127 :=
  upper_step 51 239 328 127 0
    (by decide) prime_51 upper_51_328 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_328 : Upper (oddPrimorial 53) 328 127 :=
  upper_step 52 241 328 127 0
    (by decide) prime_52 upper_52_328 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_328 : Upper (oddPrimorial 54) 328 127 :=
  upper_step 53 251 328 127 0
    (by decide) prime_53 upper_53_328 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_328 : Upper (oddPrimorial 55) 328 127 :=
  upper_step 54 257 328 127 0
    (by decide) prime_54 upper_54_328 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_328 : Upper (oddPrimorial 56) 328 127 :=
  upper_step 55 263 328 127 0
    (by decide) prime_55 upper_55_328 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_328 : Upper (oddPrimorial 57) 328 127 :=
  upper_step 56 269 328 127 0
    (by decide) prime_56 upper_56_328 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_328 : Upper (oddPrimorial 58) 328 127 :=
  upper_step 57 271 328 127 0
    (by decide) prime_57 upper_57_328 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_328 : Upper (oddPrimorial 59) 328 127 :=
  upper_step 58 277 328 127 0
    (by decide) prime_58 upper_58_328 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_328 : Upper (oddPrimorial 60) 328 127 :=
  upper_step 59 281 328 127 0
    (by decide) prime_59 upper_59_328 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_328 : Upper (oddPrimorial 61) 328 127 :=
  upper_step 60 283 328 127 0
    (by decide) prime_60 upper_60_328 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_328 : Upper (oddPrimorial 62) 328 127 :=
  upper_step 61 293 328 127 0
    (by decide) prime_61 upper_61_328 (lower_trivial (oddPrimorial 61) 1)

theorem upper_63_328 : Upper (oddPrimorial 63) 328 127 :=
  upper_step 62 307 328 127 0
    (by decide) prime_62 upper_62_328 (lower_trivial (oddPrimorial 62) 1)

theorem upper_64_328 : Upper (oddPrimorial 64) 328 127 :=
  upper_step 63 311 328 127 0
    (by decide) prime_63 upper_63_328 (lower_trivial (oddPrimorial 63) 1)

theorem upper_65_328 : Upper (oddPrimorial 65) 328 127 :=
  upper_step 64 313 328 127 0
    (by decide) prime_64 upper_64_328 (lower_trivial (oddPrimorial 64) 1)

theorem upper_66_328 : Upper (oddPrimorial 66) 328 127 :=
  upper_step 65 317 328 127 0
    (by decide) prime_65 upper_65_328 (lower_trivial (oddPrimorial 65) 1)

theorem upper_4_316 : Upper (oddPrimorial 4) 316 145 :=
  upper_base 316 1 wheel_upper_1

theorem upper_5_316 : Upper (oddPrimorial 5) 316 134 :=
  upper_step 4 11 316 145 11
    (by decide) prime_4 upper_4_316 lower_4_28

theorem upper_6_316 : Upper (oddPrimorial 6) 316 127 :=
  upper_step 5 13 316 134 7
    (by decide) prime_5 upper_5_316 lower_5_24

theorem upper_7_316 : Upper (oddPrimorial 7) 316 124 :=
  upper_step 6 17 316 127 3
    (by decide) prime_6 upper_6_316 lower_6_18

theorem upper_8_316 : Upper (oddPrimorial 8) 316 123 :=
  upper_step 7 19 316 124 1
    (by decide) prime_7 upper_7_316 lower_7_16

theorem upper_9_316 : Upper (oddPrimorial 9) 316 123 :=
  upper_step 8 23 316 123 0
    (by decide) prime_8 upper_8_316 (lower_trivial (oddPrimorial 8) 13)

theorem upper_10_316 : Upper (oddPrimorial 10) 316 123 :=
  upper_step 9 29 316 123 0
    (by decide) prime_9 upper_9_316 (lower_trivial (oddPrimorial 9) 10)

theorem upper_11_316 : Upper (oddPrimorial 11) 316 123 :=
  upper_step 10 31 316 123 0
    (by decide) prime_10 upper_10_316 (lower_trivial (oddPrimorial 10) 10)

theorem upper_12_316 : Upper (oddPrimorial 12) 316 123 :=
  upper_step 11 37 316 123 0
    (by decide) prime_11 upper_11_316 (lower_trivial (oddPrimorial 11) 8)

theorem upper_13_316 : Upper (oddPrimorial 13) 316 123 :=
  upper_step 12 41 316 123 0
    (by decide) prime_12 upper_12_316 (lower_trivial (oddPrimorial 12) 7)

theorem upper_14_316 : Upper (oddPrimorial 14) 316 123 :=
  upper_step 13 43 316 123 0
    (by decide) prime_13 upper_13_316 (lower_trivial (oddPrimorial 13) 7)

theorem upper_15_316 : Upper (oddPrimorial 15) 316 123 :=
  upper_step 14 47 316 123 0
    (by decide) prime_14 upper_14_316 (lower_trivial (oddPrimorial 14) 6)

theorem upper_16_316 : Upper (oddPrimorial 16) 316 123 :=
  upper_step 15 53 316 123 0
    (by decide) prime_15 upper_15_316 (lower_trivial (oddPrimorial 15) 5)

theorem upper_17_316 : Upper (oddPrimorial 17) 316 123 :=
  upper_step 16 59 316 123 0
    (by decide) prime_16 upper_16_316 (lower_trivial (oddPrimorial 16) 5)

theorem upper_18_316 : Upper (oddPrimorial 18) 316 123 :=
  upper_step 17 61 316 123 0
    (by decide) prime_17 upper_17_316 (lower_trivial (oddPrimorial 17) 5)

theorem upper_19_316 : Upper (oddPrimorial 19) 316 123 :=
  upper_step 18 67 316 123 0
    (by decide) prime_18 upper_18_316 (lower_trivial (oddPrimorial 18) 4)

theorem upper_20_316 : Upper (oddPrimorial 20) 316 123 :=
  upper_step 19 71 316 123 0
    (by decide) prime_19 upper_19_316 (lower_trivial (oddPrimorial 19) 4)

theorem upper_21_316 : Upper (oddPrimorial 21) 316 123 :=
  upper_step 20 73 316 123 0
    (by decide) prime_20 upper_20_316 (lower_trivial (oddPrimorial 20) 4)

theorem upper_22_316 : Upper (oddPrimorial 22) 316 123 :=
  upper_step 21 79 316 123 0
    (by decide) prime_21 upper_21_316 (lower_trivial (oddPrimorial 21) 4)

theorem upper_23_316 : Upper (oddPrimorial 23) 316 123 :=
  upper_step 22 83 316 123 0
    (by decide) prime_22 upper_22_316 (lower_trivial (oddPrimorial 22) 3)

theorem upper_24_316 : Upper (oddPrimorial 24) 316 123 :=
  upper_step 23 89 316 123 0
    (by decide) prime_23 upper_23_316 (lower_trivial (oddPrimorial 23) 3)

theorem upper_25_316 : Upper (oddPrimorial 25) 316 123 :=
  upper_step 24 97 316 123 0
    (by decide) prime_24 upper_24_316 (lower_trivial (oddPrimorial 24) 3)

theorem upper_26_316 : Upper (oddPrimorial 26) 316 123 :=
  upper_step 25 101 316 123 0
    (by decide) prime_25 upper_25_316 (lower_trivial (oddPrimorial 25) 3)

theorem upper_27_316 : Upper (oddPrimorial 27) 316 123 :=
  upper_step 26 103 316 123 0
    (by decide) prime_26 upper_26_316 (lower_trivial (oddPrimorial 26) 3)

theorem upper_28_316 : Upper (oddPrimorial 28) 316 123 :=
  upper_step 27 107 316 123 0
    (by decide) prime_27 upper_27_316 (lower_trivial (oddPrimorial 27) 2)

theorem upper_29_316 : Upper (oddPrimorial 29) 316 123 :=
  upper_step 28 109 316 123 0
    (by decide) prime_28 upper_28_316 (lower_trivial (oddPrimorial 28) 2)

theorem upper_30_316 : Upper (oddPrimorial 30) 316 123 :=
  upper_step 29 113 316 123 0
    (by decide) prime_29 upper_29_316 (lower_trivial (oddPrimorial 29) 2)

theorem upper_31_316 : Upper (oddPrimorial 31) 316 123 :=
  upper_step 30 127 316 123 0
    (by decide) prime_30 upper_30_316 (lower_trivial (oddPrimorial 30) 2)

theorem upper_32_316 : Upper (oddPrimorial 32) 316 123 :=
  upper_step 31 131 316 123 0
    (by decide) prime_31 upper_31_316 (lower_trivial (oddPrimorial 31) 2)

theorem upper_33_316 : Upper (oddPrimorial 33) 316 123 :=
  upper_step 32 137 316 123 0
    (by decide) prime_32 upper_32_316 (lower_trivial (oddPrimorial 32) 2)

theorem upper_34_316 : Upper (oddPrimorial 34) 316 123 :=
  upper_step 33 139 316 123 0
    (by decide) prime_33 upper_33_316 (lower_trivial (oddPrimorial 33) 2)

theorem upper_35_316 : Upper (oddPrimorial 35) 316 123 :=
  upper_step 34 149 316 123 0
    (by decide) prime_34 upper_34_316 (lower_trivial (oddPrimorial 34) 2)

theorem upper_36_316 : Upper (oddPrimorial 36) 316 123 :=
  upper_step 35 151 316 123 0
    (by decide) prime_35 upper_35_316 (lower_trivial (oddPrimorial 35) 2)

theorem upper_37_316 : Upper (oddPrimorial 37) 316 123 :=
  upper_step 36 157 316 123 0
    (by decide) prime_36 upper_36_316 (lower_trivial (oddPrimorial 36) 2)

theorem upper_38_316 : Upper (oddPrimorial 38) 316 123 :=
  upper_step 37 163 316 123 0
    (by decide) prime_37 upper_37_316 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_316 : Upper (oddPrimorial 39) 316 123 :=
  upper_step 38 167 316 123 0
    (by decide) prime_38 upper_38_316 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_316 : Upper (oddPrimorial 40) 316 123 :=
  upper_step 39 173 316 123 0
    (by decide) prime_39 upper_39_316 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_316 : Upper (oddPrimorial 41) 316 123 :=
  upper_step 40 179 316 123 0
    (by decide) prime_40 upper_40_316 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_316 : Upper (oddPrimorial 42) 316 123 :=
  upper_step 41 181 316 123 0
    (by decide) prime_41 upper_41_316 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_316 : Upper (oddPrimorial 43) 316 123 :=
  upper_step 42 191 316 123 0
    (by decide) prime_42 upper_42_316 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_316 : Upper (oddPrimorial 44) 316 123 :=
  upper_step 43 193 316 123 0
    (by decide) prime_43 upper_43_316 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_316 : Upper (oddPrimorial 45) 316 123 :=
  upper_step 44 197 316 123 0
    (by decide) prime_44 upper_44_316 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_316 : Upper (oddPrimorial 46) 316 123 :=
  upper_step 45 199 316 123 0
    (by decide) prime_45 upper_45_316 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_316 : Upper (oddPrimorial 47) 316 123 :=
  upper_step 46 211 316 123 0
    (by decide) prime_46 upper_46_316 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_316 : Upper (oddPrimorial 48) 316 123 :=
  upper_step 47 223 316 123 0
    (by decide) prime_47 upper_47_316 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_316 : Upper (oddPrimorial 49) 316 123 :=
  upper_step 48 227 316 123 0
    (by decide) prime_48 upper_48_316 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_316 : Upper (oddPrimorial 50) 316 123 :=
  upper_step 49 229 316 123 0
    (by decide) prime_49 upper_49_316 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_316 : Upper (oddPrimorial 51) 316 123 :=
  upper_step 50 233 316 123 0
    (by decide) prime_50 upper_50_316 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_316 : Upper (oddPrimorial 52) 316 123 :=
  upper_step 51 239 316 123 0
    (by decide) prime_51 upper_51_316 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_316 : Upper (oddPrimorial 53) 316 123 :=
  upper_step 52 241 316 123 0
    (by decide) prime_52 upper_52_316 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_316 : Upper (oddPrimorial 54) 316 123 :=
  upper_step 53 251 316 123 0
    (by decide) prime_53 upper_53_316 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_316 : Upper (oddPrimorial 55) 316 123 :=
  upper_step 54 257 316 123 0
    (by decide) prime_54 upper_54_316 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_316 : Upper (oddPrimorial 56) 316 123 :=
  upper_step 55 263 316 123 0
    (by decide) prime_55 upper_55_316 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_316 : Upper (oddPrimorial 57) 316 123 :=
  upper_step 56 269 316 123 0
    (by decide) prime_56 upper_56_316 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_316 : Upper (oddPrimorial 58) 316 123 :=
  upper_step 57 271 316 123 0
    (by decide) prime_57 upper_57_316 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_316 : Upper (oddPrimorial 59) 316 123 :=
  upper_step 58 277 316 123 0
    (by decide) prime_58 upper_58_316 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_316 : Upper (oddPrimorial 60) 316 123 :=
  upper_step 59 281 316 123 0
    (by decide) prime_59 upper_59_316 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_316 : Upper (oddPrimorial 61) 316 123 :=
  upper_step 60 283 316 123 0
    (by decide) prime_60 upper_60_316 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_316 : Upper (oddPrimorial 62) 316 123 :=
  upper_step 61 293 316 123 0
    (by decide) prime_61 upper_61_316 (lower_trivial (oddPrimorial 61) 1)

theorem upper_63_316 : Upper (oddPrimorial 63) 316 123 :=
  upper_step 62 307 316 123 0
    (by decide) prime_62 upper_62_316 (lower_trivial (oddPrimorial 62) 1)

theorem upper_64_316 : Upper (oddPrimorial 64) 316 123 :=
  upper_step 63 311 316 123 0
    (by decide) prime_63 upper_63_316 (lower_trivial (oddPrimorial 63) 1)

theorem upper_65_316 : Upper (oddPrimorial 65) 316 123 :=
  upper_step 64 313 316 123 0
    (by decide) prime_64 upper_64_316 (lower_trivial (oddPrimorial 64) 1)

theorem upper_4_308 : Upper (oddPrimorial 4) 308 142 :=
  upper_base 308 46 wheel_upper_98

theorem upper_5_308 : Upper (oddPrimorial 5) 308 131 :=
  upper_step 4 11 308 142 11
    (by decide) prime_4 upper_4_308 lower_4_28

theorem upper_6_308 : Upper (oddPrimorial 6) 308 124 :=
  upper_step 5 13 308 131 7
    (by decide) prime_5 upper_5_308 lower_5_23

theorem upper_7_308 : Upper (oddPrimorial 7) 308 121 :=
  upper_step 6 17 308 124 3
    (by decide) prime_6 upper_6_308 lower_6_18

theorem upper_8_308 : Upper (oddPrimorial 8) 308 120 :=
  upper_step 7 19 308 121 1
    (by decide) prime_7 upper_7_308 lower_7_16

theorem upper_9_308 : Upper (oddPrimorial 9) 308 120 :=
  upper_step 8 23 308 120 0
    (by decide) prime_8 upper_8_308 (lower_trivial (oddPrimorial 8) 13)

theorem upper_10_308 : Upper (oddPrimorial 10) 308 120 :=
  upper_step 9 29 308 120 0
    (by decide) prime_9 upper_9_308 (lower_trivial (oddPrimorial 9) 10)

theorem upper_11_308 : Upper (oddPrimorial 11) 308 120 :=
  upper_step 10 31 308 120 0
    (by decide) prime_10 upper_10_308 (lower_trivial (oddPrimorial 10) 9)

theorem upper_12_308 : Upper (oddPrimorial 12) 308 120 :=
  upper_step 11 37 308 120 0
    (by decide) prime_11 upper_11_308 (lower_trivial (oddPrimorial 11) 8)

theorem upper_13_308 : Upper (oddPrimorial 13) 308 120 :=
  upper_step 12 41 308 120 0
    (by decide) prime_12 upper_12_308 (lower_trivial (oddPrimorial 12) 7)

theorem upper_14_308 : Upper (oddPrimorial 14) 308 120 :=
  upper_step 13 43 308 120 0
    (by decide) prime_13 upper_13_308 (lower_trivial (oddPrimorial 13) 7)

theorem upper_15_308 : Upper (oddPrimorial 15) 308 120 :=
  upper_step 14 47 308 120 0
    (by decide) prime_14 upper_14_308 (lower_trivial (oddPrimorial 14) 6)

theorem upper_16_308 : Upper (oddPrimorial 16) 308 120 :=
  upper_step 15 53 308 120 0
    (by decide) prime_15 upper_15_308 (lower_trivial (oddPrimorial 15) 5)

theorem upper_17_308 : Upper (oddPrimorial 17) 308 120 :=
  upper_step 16 59 308 120 0
    (by decide) prime_16 upper_16_308 (lower_trivial (oddPrimorial 16) 5)

theorem upper_18_308 : Upper (oddPrimorial 18) 308 120 :=
  upper_step 17 61 308 120 0
    (by decide) prime_17 upper_17_308 (lower_trivial (oddPrimorial 17) 5)

theorem upper_19_308 : Upper (oddPrimorial 19) 308 120 :=
  upper_step 18 67 308 120 0
    (by decide) prime_18 upper_18_308 (lower_trivial (oddPrimorial 18) 4)

theorem upper_20_308 : Upper (oddPrimorial 20) 308 120 :=
  upper_step 19 71 308 120 0
    (by decide) prime_19 upper_19_308 (lower_trivial (oddPrimorial 19) 4)

theorem upper_21_308 : Upper (oddPrimorial 21) 308 120 :=
  upper_step 20 73 308 120 0
    (by decide) prime_20 upper_20_308 (lower_trivial (oddPrimorial 20) 4)

theorem upper_22_308 : Upper (oddPrimorial 22) 308 120 :=
  upper_step 21 79 308 120 0
    (by decide) prime_21 upper_21_308 (lower_trivial (oddPrimorial 21) 3)

theorem upper_23_308 : Upper (oddPrimorial 23) 308 120 :=
  upper_step 22 83 308 120 0
    (by decide) prime_22 upper_22_308 (lower_trivial (oddPrimorial 22) 3)

theorem upper_24_308 : Upper (oddPrimorial 24) 308 120 :=
  upper_step 23 89 308 120 0
    (by decide) prime_23 upper_23_308 (lower_trivial (oddPrimorial 23) 3)

theorem upper_25_308 : Upper (oddPrimorial 25) 308 120 :=
  upper_step 24 97 308 120 0
    (by decide) prime_24 upper_24_308 (lower_trivial (oddPrimorial 24) 3)

theorem upper_26_308 : Upper (oddPrimorial 26) 308 120 :=
  upper_step 25 101 308 120 0
    (by decide) prime_25 upper_25_308 (lower_trivial (oddPrimorial 25) 3)

theorem upper_27_308 : Upper (oddPrimorial 27) 308 120 :=
  upper_step 26 103 308 120 0
    (by decide) prime_26 upper_26_308 (lower_trivial (oddPrimorial 26) 2)

theorem upper_28_308 : Upper (oddPrimorial 28) 308 120 :=
  upper_step 27 107 308 120 0
    (by decide) prime_27 upper_27_308 (lower_trivial (oddPrimorial 27) 2)

theorem upper_29_308 : Upper (oddPrimorial 29) 308 120 :=
  upper_step 28 109 308 120 0
    (by decide) prime_28 upper_28_308 (lower_trivial (oddPrimorial 28) 2)

theorem upper_30_308 : Upper (oddPrimorial 30) 308 120 :=
  upper_step 29 113 308 120 0
    (by decide) prime_29 upper_29_308 (lower_trivial (oddPrimorial 29) 2)

theorem upper_31_308 : Upper (oddPrimorial 31) 308 120 :=
  upper_step 30 127 308 120 0
    (by decide) prime_30 upper_30_308 (lower_trivial (oddPrimorial 30) 2)

theorem upper_32_308 : Upper (oddPrimorial 32) 308 120 :=
  upper_step 31 131 308 120 0
    (by decide) prime_31 upper_31_308 (lower_trivial (oddPrimorial 31) 2)

theorem upper_33_308 : Upper (oddPrimorial 33) 308 120 :=
  upper_step 32 137 308 120 0
    (by decide) prime_32 upper_32_308 (lower_trivial (oddPrimorial 32) 2)

theorem upper_34_308 : Upper (oddPrimorial 34) 308 120 :=
  upper_step 33 139 308 120 0
    (by decide) prime_33 upper_33_308 (lower_trivial (oddPrimorial 33) 2)

theorem upper_35_308 : Upper (oddPrimorial 35) 308 120 :=
  upper_step 34 149 308 120 0
    (by decide) prime_34 upper_34_308 (lower_trivial (oddPrimorial 34) 2)

theorem upper_36_308 : Upper (oddPrimorial 36) 308 120 :=
  upper_step 35 151 308 120 0
    (by decide) prime_35 upper_35_308 (lower_trivial (oddPrimorial 35) 2)

theorem upper_37_308 : Upper (oddPrimorial 37) 308 120 :=
  upper_step 36 157 308 120 0
    (by decide) prime_36 upper_36_308 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_308 : Upper (oddPrimorial 38) 308 120 :=
  upper_step 37 163 308 120 0
    (by decide) prime_37 upper_37_308 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_308 : Upper (oddPrimorial 39) 308 120 :=
  upper_step 38 167 308 120 0
    (by decide) prime_38 upper_38_308 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_308 : Upper (oddPrimorial 40) 308 120 :=
  upper_step 39 173 308 120 0
    (by decide) prime_39 upper_39_308 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_308 : Upper (oddPrimorial 41) 308 120 :=
  upper_step 40 179 308 120 0
    (by decide) prime_40 upper_40_308 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_308 : Upper (oddPrimorial 42) 308 120 :=
  upper_step 41 181 308 120 0
    (by decide) prime_41 upper_41_308 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_308 : Upper (oddPrimorial 43) 308 120 :=
  upper_step 42 191 308 120 0
    (by decide) prime_42 upper_42_308 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_308 : Upper (oddPrimorial 44) 308 120 :=
  upper_step 43 193 308 120 0
    (by decide) prime_43 upper_43_308 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_308 : Upper (oddPrimorial 45) 308 120 :=
  upper_step 44 197 308 120 0
    (by decide) prime_44 upper_44_308 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_308 : Upper (oddPrimorial 46) 308 120 :=
  upper_step 45 199 308 120 0
    (by decide) prime_45 upper_45_308 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_308 : Upper (oddPrimorial 47) 308 120 :=
  upper_step 46 211 308 120 0
    (by decide) prime_46 upper_46_308 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_308 : Upper (oddPrimorial 48) 308 120 :=
  upper_step 47 223 308 120 0
    (by decide) prime_47 upper_47_308 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_308 : Upper (oddPrimorial 49) 308 120 :=
  upper_step 48 227 308 120 0
    (by decide) prime_48 upper_48_308 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_308 : Upper (oddPrimorial 50) 308 120 :=
  upper_step 49 229 308 120 0
    (by decide) prime_49 upper_49_308 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_308 : Upper (oddPrimorial 51) 308 120 :=
  upper_step 50 233 308 120 0
    (by decide) prime_50 upper_50_308 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_308 : Upper (oddPrimorial 52) 308 120 :=
  upper_step 51 239 308 120 0
    (by decide) prime_51 upper_51_308 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_308 : Upper (oddPrimorial 53) 308 120 :=
  upper_step 52 241 308 120 0
    (by decide) prime_52 upper_52_308 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_308 : Upper (oddPrimorial 54) 308 120 :=
  upper_step 53 251 308 120 0
    (by decide) prime_53 upper_53_308 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_308 : Upper (oddPrimorial 55) 308 120 :=
  upper_step 54 257 308 120 0
    (by decide) prime_54 upper_54_308 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_308 : Upper (oddPrimorial 56) 308 120 :=
  upper_step 55 263 308 120 0
    (by decide) prime_55 upper_55_308 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_308 : Upper (oddPrimorial 57) 308 120 :=
  upper_step 56 269 308 120 0
    (by decide) prime_56 upper_56_308 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_308 : Upper (oddPrimorial 58) 308 120 :=
  upper_step 57 271 308 120 0
    (by decide) prime_57 upper_57_308 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_308 : Upper (oddPrimorial 59) 308 120 :=
  upper_step 58 277 308 120 0
    (by decide) prime_58 upper_58_308 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_308 : Upper (oddPrimorial 60) 308 120 :=
  upper_step 59 281 308 120 0
    (by decide) prime_59 upper_59_308 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_308 : Upper (oddPrimorial 61) 308 120 :=
  upper_step 60 283 308 120 0
    (by decide) prime_60 upper_60_308 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_308 : Upper (oddPrimorial 62) 308 120 :=
  upper_step 61 293 308 120 0
    (by decide) prime_61 upper_61_308 (lower_trivial (oddPrimorial 61) 1)

theorem upper_63_308 : Upper (oddPrimorial 63) 308 120 :=
  upper_step 62 307 308 120 0
    (by decide) prime_62 upper_62_308 (lower_trivial (oddPrimorial 62) 1)

theorem upper_4_301 : Upper (oddPrimorial 4) 301 139 :=
  upper_base 301 43 wheel_upper_91

theorem upper_5_301 : Upper (oddPrimorial 5) 301 128 :=
  upper_step 4 11 301 139 11
    (by decide) prime_4 upper_4_301 lower_4_27

theorem upper_6_301 : Upper (oddPrimorial 6) 301 121 :=
  upper_step 5 13 301 128 7
    (by decide) prime_5 upper_5_301 lower_5_23

theorem upper_7_301 : Upper (oddPrimorial 7) 301 119 :=
  upper_step 6 17 301 121 2
    (by decide) prime_6 upper_6_301 lower_6_17

theorem upper_8_301 : Upper (oddPrimorial 8) 301 118 :=
  upper_step 7 19 301 119 1
    (by decide) prime_7 upper_7_301 lower_7_15

theorem upper_9_301 : Upper (oddPrimorial 9) 301 118 :=
  upper_step 8 23 301 118 0
    (by decide) prime_8 upper_8_301 (lower_trivial (oddPrimorial 8) 13)

theorem upper_10_301 : Upper (oddPrimorial 10) 301 118 :=
  upper_step 9 29 301 118 0
    (by decide) prime_9 upper_9_301 (lower_trivial (oddPrimorial 9) 10)

theorem upper_11_301 : Upper (oddPrimorial 11) 301 118 :=
  upper_step 10 31 301 118 0
    (by decide) prime_10 upper_10_301 (lower_trivial (oddPrimorial 10) 9)

theorem upper_12_301 : Upper (oddPrimorial 12) 301 118 :=
  upper_step 11 37 301 118 0
    (by decide) prime_11 upper_11_301 (lower_trivial (oddPrimorial 11) 8)

theorem upper_13_301 : Upper (oddPrimorial 13) 301 118 :=
  upper_step 12 41 301 118 0
    (by decide) prime_12 upper_12_301 (lower_trivial (oddPrimorial 12) 7)

theorem upper_14_301 : Upper (oddPrimorial 14) 301 118 :=
  upper_step 13 43 301 118 0
    (by decide) prime_13 upper_13_301 (lower_trivial (oddPrimorial 13) 7)

theorem upper_15_301 : Upper (oddPrimorial 15) 301 118 :=
  upper_step 14 47 301 118 0
    (by decide) prime_14 upper_14_301 (lower_trivial (oddPrimorial 14) 6)

theorem upper_16_301 : Upper (oddPrimorial 16) 301 118 :=
  upper_step 15 53 301 118 0
    (by decide) prime_15 upper_15_301 (lower_trivial (oddPrimorial 15) 5)

theorem upper_17_301 : Upper (oddPrimorial 17) 301 118 :=
  upper_step 16 59 301 118 0
    (by decide) prime_16 upper_16_301 (lower_trivial (oddPrimorial 16) 5)

theorem upper_18_301 : Upper (oddPrimorial 18) 301 118 :=
  upper_step 17 61 301 118 0
    (by decide) prime_17 upper_17_301 (lower_trivial (oddPrimorial 17) 4)

theorem upper_19_301 : Upper (oddPrimorial 19) 301 118 :=
  upper_step 18 67 301 118 0
    (by decide) prime_18 upper_18_301 (lower_trivial (oddPrimorial 18) 4)

theorem upper_20_301 : Upper (oddPrimorial 20) 301 118 :=
  upper_step 19 71 301 118 0
    (by decide) prime_19 upper_19_301 (lower_trivial (oddPrimorial 19) 4)

theorem upper_21_301 : Upper (oddPrimorial 21) 301 118 :=
  upper_step 20 73 301 118 0
    (by decide) prime_20 upper_20_301 (lower_trivial (oddPrimorial 20) 4)

theorem upper_22_301 : Upper (oddPrimorial 22) 301 118 :=
  upper_step 21 79 301 118 0
    (by decide) prime_21 upper_21_301 (lower_trivial (oddPrimorial 21) 3)

theorem upper_23_301 : Upper (oddPrimorial 23) 301 118 :=
  upper_step 22 83 301 118 0
    (by decide) prime_22 upper_22_301 (lower_trivial (oddPrimorial 22) 3)

theorem upper_24_301 : Upper (oddPrimorial 24) 301 118 :=
  upper_step 23 89 301 118 0
    (by decide) prime_23 upper_23_301 (lower_trivial (oddPrimorial 23) 3)

theorem upper_25_301 : Upper (oddPrimorial 25) 301 118 :=
  upper_step 24 97 301 118 0
    (by decide) prime_24 upper_24_301 (lower_trivial (oddPrimorial 24) 3)

theorem upper_26_301 : Upper (oddPrimorial 26) 301 118 :=
  upper_step 25 101 301 118 0
    (by decide) prime_25 upper_25_301 (lower_trivial (oddPrimorial 25) 2)

theorem upper_27_301 : Upper (oddPrimorial 27) 301 118 :=
  upper_step 26 103 301 118 0
    (by decide) prime_26 upper_26_301 (lower_trivial (oddPrimorial 26) 2)

theorem upper_28_301 : Upper (oddPrimorial 28) 301 118 :=
  upper_step 27 107 301 118 0
    (by decide) prime_27 upper_27_301 (lower_trivial (oddPrimorial 27) 2)

theorem upper_29_301 : Upper (oddPrimorial 29) 301 118 :=
  upper_step 28 109 301 118 0
    (by decide) prime_28 upper_28_301 (lower_trivial (oddPrimorial 28) 2)

theorem upper_30_301 : Upper (oddPrimorial 30) 301 118 :=
  upper_step 29 113 301 118 0
    (by decide) prime_29 upper_29_301 (lower_trivial (oddPrimorial 29) 2)

theorem upper_31_301 : Upper (oddPrimorial 31) 301 118 :=
  upper_step 30 127 301 118 0
    (by decide) prime_30 upper_30_301 (lower_trivial (oddPrimorial 30) 2)

theorem upper_32_301 : Upper (oddPrimorial 32) 301 118 :=
  upper_step 31 131 301 118 0
    (by decide) prime_31 upper_31_301 (lower_trivial (oddPrimorial 31) 2)

theorem upper_33_301 : Upper (oddPrimorial 33) 301 118 :=
  upper_step 32 137 301 118 0
    (by decide) prime_32 upper_32_301 (lower_trivial (oddPrimorial 32) 2)

theorem upper_34_301 : Upper (oddPrimorial 34) 301 118 :=
  upper_step 33 139 301 118 0
    (by decide) prime_33 upper_33_301 (lower_trivial (oddPrimorial 33) 2)

theorem upper_35_301 : Upper (oddPrimorial 35) 301 118 :=
  upper_step 34 149 301 118 0
    (by decide) prime_34 upper_34_301 (lower_trivial (oddPrimorial 34) 2)

theorem upper_36_301 : Upper (oddPrimorial 36) 301 118 :=
  upper_step 35 151 301 118 0
    (by decide) prime_35 upper_35_301 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_301 : Upper (oddPrimorial 37) 301 118 :=
  upper_step 36 157 301 118 0
    (by decide) prime_36 upper_36_301 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_301 : Upper (oddPrimorial 38) 301 118 :=
  upper_step 37 163 301 118 0
    (by decide) prime_37 upper_37_301 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_301 : Upper (oddPrimorial 39) 301 118 :=
  upper_step 38 167 301 118 0
    (by decide) prime_38 upper_38_301 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_301 : Upper (oddPrimorial 40) 301 118 :=
  upper_step 39 173 301 118 0
    (by decide) prime_39 upper_39_301 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_301 : Upper (oddPrimorial 41) 301 118 :=
  upper_step 40 179 301 118 0
    (by decide) prime_40 upper_40_301 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_301 : Upper (oddPrimorial 42) 301 118 :=
  upper_step 41 181 301 118 0
    (by decide) prime_41 upper_41_301 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_301 : Upper (oddPrimorial 43) 301 118 :=
  upper_step 42 191 301 118 0
    (by decide) prime_42 upper_42_301 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_301 : Upper (oddPrimorial 44) 301 118 :=
  upper_step 43 193 301 118 0
    (by decide) prime_43 upper_43_301 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_301 : Upper (oddPrimorial 45) 301 118 :=
  upper_step 44 197 301 118 0
    (by decide) prime_44 upper_44_301 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_301 : Upper (oddPrimorial 46) 301 118 :=
  upper_step 45 199 301 118 0
    (by decide) prime_45 upper_45_301 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_301 : Upper (oddPrimorial 47) 301 118 :=
  upper_step 46 211 301 118 0
    (by decide) prime_46 upper_46_301 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_301 : Upper (oddPrimorial 48) 301 118 :=
  upper_step 47 223 301 118 0
    (by decide) prime_47 upper_47_301 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_301 : Upper (oddPrimorial 49) 301 118 :=
  upper_step 48 227 301 118 0
    (by decide) prime_48 upper_48_301 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_301 : Upper (oddPrimorial 50) 301 118 :=
  upper_step 49 229 301 118 0
    (by decide) prime_49 upper_49_301 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_301 : Upper (oddPrimorial 51) 301 118 :=
  upper_step 50 233 301 118 0
    (by decide) prime_50 upper_50_301 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_301 : Upper (oddPrimorial 52) 301 118 :=
  upper_step 51 239 301 118 0
    (by decide) prime_51 upper_51_301 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_301 : Upper (oddPrimorial 53) 301 118 :=
  upper_step 52 241 301 118 0
    (by decide) prime_52 upper_52_301 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_301 : Upper (oddPrimorial 54) 301 118 :=
  upper_step 53 251 301 118 0
    (by decide) prime_53 upper_53_301 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_301 : Upper (oddPrimorial 55) 301 118 :=
  upper_step 54 257 301 118 0
    (by decide) prime_54 upper_54_301 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_301 : Upper (oddPrimorial 56) 301 118 :=
  upper_step 55 263 301 118 0
    (by decide) prime_55 upper_55_301 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_301 : Upper (oddPrimorial 57) 301 118 :=
  upper_step 56 269 301 118 0
    (by decide) prime_56 upper_56_301 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_301 : Upper (oddPrimorial 58) 301 118 :=
  upper_step 57 271 301 118 0
    (by decide) prime_57 upper_57_301 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_301 : Upper (oddPrimorial 59) 301 118 :=
  upper_step 58 277 301 118 0
    (by decide) prime_58 upper_58_301 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_301 : Upper (oddPrimorial 60) 301 118 :=
  upper_step 59 281 301 118 0
    (by decide) prime_59 upper_59_301 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_301 : Upper (oddPrimorial 61) 301 118 :=
  upper_step 60 283 301 118 0
    (by decide) prime_60 upper_60_301 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_301 : Upper (oddPrimorial 62) 301 118 :=
  upper_step 61 293 301 118 0
    (by decide) prime_61 upper_61_301 (lower_trivial (oddPrimorial 61) 1)

theorem upper_4_764 : Upper (oddPrimorial 4) 764 351 :=
  upper_base 764 15 wheel_upper_29

theorem upper_5_764 : Upper (oddPrimorial 5) 764 321 :=
  upper_step 4 11 764 351 30
    (by decide) prime_4 upper_4_764 lower_4_69

theorem upper_6_764 : Upper (oddPrimorial 6) 764 300 :=
  upper_step 5 13 764 321 21
    (by decide) prime_5 upper_5_764 lower_5_58

theorem upper_7_764 : Upper (oddPrimorial 7) 764 288 :=
  upper_step 6 17 764 300 12
    (by decide) prime_6 upper_6_764 lower_6_44

theorem upper_8_764 : Upper (oddPrimorial 8) 764 279 :=
  upper_step 7 19 764 288 9
    (by decide) prime_7 upper_7_764 lower_7_40

theorem upper_9_764 : Upper (oddPrimorial 9) 764 273 :=
  upper_step 8 23 764 279 6
    (by decide) prime_8 upper_8_764 lower_8_33

theorem upper_10_764 : Upper (oddPrimorial 10) 764 273 :=
  upper_step 9 29 764 273 0
    (by decide) prime_9 upper_9_764 (lower_trivial (oddPrimorial 9) 26)

theorem upper_11_764 : Upper (oddPrimorial 11) 764 273 :=
  upper_step 10 31 764 273 0
    (by decide) prime_10 upper_10_764 (lower_trivial (oddPrimorial 10) 24)

theorem upper_12_764 : Upper (oddPrimorial 12) 764 273 :=
  upper_step 11 37 764 273 0
    (by decide) prime_11 upper_11_764 (lower_trivial (oddPrimorial 11) 20)

theorem upper_13_764 : Upper (oddPrimorial 13) 764 273 :=
  upper_step 12 41 764 273 0
    (by decide) prime_12 upper_12_764 (lower_trivial (oddPrimorial 12) 18)

theorem upper_14_764 : Upper (oddPrimorial 14) 764 273 :=
  upper_step 13 43 764 273 0
    (by decide) prime_13 upper_13_764 (lower_trivial (oddPrimorial 13) 17)

theorem upper_15_764 : Upper (oddPrimorial 15) 764 273 :=
  upper_step 14 47 764 273 0
    (by decide) prime_14 upper_14_764 (lower_trivial (oddPrimorial 14) 16)

theorem upper_16_764 : Upper (oddPrimorial 16) 764 273 :=
  upper_step 15 53 764 273 0
    (by decide) prime_15 upper_15_764 (lower_trivial (oddPrimorial 15) 14)

theorem upper_17_764 : Upper (oddPrimorial 17) 764 273 :=
  upper_step 16 59 764 273 0
    (by decide) prime_16 upper_16_764 (lower_trivial (oddPrimorial 16) 12)

theorem upper_18_764 : Upper (oddPrimorial 18) 764 273 :=
  upper_step 17 61 764 273 0
    (by decide) prime_17 upper_17_764 (lower_trivial (oddPrimorial 17) 12)

theorem upper_19_764 : Upper (oddPrimorial 19) 764 273 :=
  upper_step 18 67 764 273 0
    (by decide) prime_18 upper_18_764 (lower_trivial (oddPrimorial 18) 11)

theorem upper_20_764 : Upper (oddPrimorial 20) 764 273 :=
  upper_step 19 71 764 273 0
    (by decide) prime_19 upper_19_764 (lower_trivial (oddPrimorial 19) 10)

theorem upper_21_764 : Upper (oddPrimorial 21) 764 273 :=
  upper_step 20 73 764 273 0
    (by decide) prime_20 upper_20_764 (lower_trivial (oddPrimorial 20) 10)

theorem upper_22_764 : Upper (oddPrimorial 22) 764 273 :=
  upper_step 21 79 764 273 0
    (by decide) prime_21 upper_21_764 (lower_trivial (oddPrimorial 21) 9)

theorem upper_23_764 : Upper (oddPrimorial 23) 764 273 :=
  upper_step 22 83 764 273 0
    (by decide) prime_22 upper_22_764 (lower_trivial (oddPrimorial 22) 9)

theorem upper_24_764 : Upper (oddPrimorial 24) 764 273 :=
  upper_step 23 89 764 273 0
    (by decide) prime_23 upper_23_764 (lower_trivial (oddPrimorial 23) 8)

theorem upper_25_764 : Upper (oddPrimorial 25) 764 273 :=
  upper_step 24 97 764 273 0
    (by decide) prime_24 upper_24_764 (lower_trivial (oddPrimorial 24) 7)

theorem upper_26_764 : Upper (oddPrimorial 26) 764 273 :=
  upper_step 25 101 764 273 0
    (by decide) prime_25 upper_25_764 (lower_trivial (oddPrimorial 25) 7)

theorem upper_27_764 : Upper (oddPrimorial 27) 764 273 :=
  upper_step 26 103 764 273 0
    (by decide) prime_26 upper_26_764 (lower_trivial (oddPrimorial 26) 7)

theorem upper_28_764 : Upper (oddPrimorial 28) 764 273 :=
  upper_step 27 107 764 273 0
    (by decide) prime_27 upper_27_764 (lower_trivial (oddPrimorial 27) 7)

theorem upper_29_764 : Upper (oddPrimorial 29) 764 273 :=
  upper_step 28 109 764 273 0
    (by decide) prime_28 upper_28_764 (lower_trivial (oddPrimorial 28) 7)

theorem upper_30_764 : Upper (oddPrimorial 30) 764 273 :=
  upper_step 29 113 764 273 0
    (by decide) prime_29 upper_29_764 (lower_trivial (oddPrimorial 29) 6)

theorem upper_31_764 : Upper (oddPrimorial 31) 764 273 :=
  upper_step 30 127 764 273 0
    (by decide) prime_30 upper_30_764 (lower_trivial (oddPrimorial 30) 6)

theorem upper_32_764 : Upper (oddPrimorial 32) 764 273 :=
  upper_step 31 131 764 273 0
    (by decide) prime_31 upper_31_764 (lower_trivial (oddPrimorial 31) 5)

theorem upper_33_764 : Upper (oddPrimorial 33) 764 273 :=
  upper_step 32 137 764 273 0
    (by decide) prime_32 upper_32_764 (lower_trivial (oddPrimorial 32) 5)

theorem upper_34_764 : Upper (oddPrimorial 34) 764 273 :=
  upper_step 33 139 764 273 0
    (by decide) prime_33 upper_33_764 (lower_trivial (oddPrimorial 33) 5)

theorem upper_35_764 : Upper (oddPrimorial 35) 764 273 :=
  upper_step 34 149 764 273 0
    (by decide) prime_34 upper_34_764 (lower_trivial (oddPrimorial 34) 5)

theorem upper_36_764 : Upper (oddPrimorial 36) 764 273 :=
  upper_step 35 151 764 273 0
    (by decide) prime_35 upper_35_764 (lower_trivial (oddPrimorial 35) 5)

theorem upper_37_764 : Upper (oddPrimorial 37) 764 273 :=
  upper_step 36 157 764 273 0
    (by decide) prime_36 upper_36_764 (lower_trivial (oddPrimorial 36) 4)

theorem upper_38_764 : Upper (oddPrimorial 38) 764 273 :=
  upper_step 37 163 764 273 0
    (by decide) prime_37 upper_37_764 (lower_trivial (oddPrimorial 37) 4)

theorem upper_39_764 : Upper (oddPrimorial 39) 764 273 :=
  upper_step 38 167 764 273 0
    (by decide) prime_38 upper_38_764 (lower_trivial (oddPrimorial 38) 4)

theorem upper_40_764 : Upper (oddPrimorial 40) 764 273 :=
  upper_step 39 173 764 273 0
    (by decide) prime_39 upper_39_764 (lower_trivial (oddPrimorial 39) 4)

theorem upper_41_764 : Upper (oddPrimorial 41) 764 273 :=
  upper_step 40 179 764 273 0
    (by decide) prime_40 upper_40_764 (lower_trivial (oddPrimorial 40) 4)

theorem upper_42_764 : Upper (oddPrimorial 42) 764 273 :=
  upper_step 41 181 764 273 0
    (by decide) prime_41 upper_41_764 (lower_trivial (oddPrimorial 41) 4)

theorem upper_43_764 : Upper (oddPrimorial 43) 764 273 :=
  upper_step 42 191 764 273 0
    (by decide) prime_42 upper_42_764 (lower_trivial (oddPrimorial 42) 4)

theorem upper_44_764 : Upper (oddPrimorial 44) 764 273 :=
  upper_step 43 193 764 273 0
    (by decide) prime_43 upper_43_764 (lower_trivial (oddPrimorial 43) 3)

theorem upper_45_764 : Upper (oddPrimorial 45) 764 273 :=
  upper_step 44 197 764 273 0
    (by decide) prime_44 upper_44_764 (lower_trivial (oddPrimorial 44) 3)

theorem upper_46_764 : Upper (oddPrimorial 46) 764 273 :=
  upper_step 45 199 764 273 0
    (by decide) prime_45 upper_45_764 (lower_trivial (oddPrimorial 45) 3)

theorem upper_47_764 : Upper (oddPrimorial 47) 764 273 :=
  upper_step 46 211 764 273 0
    (by decide) prime_46 upper_46_764 (lower_trivial (oddPrimorial 46) 3)

theorem upper_48_764 : Upper (oddPrimorial 48) 764 273 :=
  upper_step 47 223 764 273 0
    (by decide) prime_47 upper_47_764 (lower_trivial (oddPrimorial 47) 3)

theorem upper_49_764 : Upper (oddPrimorial 49) 764 273 :=
  upper_step 48 227 764 273 0
    (by decide) prime_48 upper_48_764 (lower_trivial (oddPrimorial 48) 3)

theorem upper_50_764 : Upper (oddPrimorial 50) 764 273 :=
  upper_step 49 229 764 273 0
    (by decide) prime_49 upper_49_764 (lower_trivial (oddPrimorial 49) 3)

theorem upper_51_764 : Upper (oddPrimorial 51) 764 273 :=
  upper_step 50 233 764 273 0
    (by decide) prime_50 upper_50_764 (lower_trivial (oddPrimorial 50) 3)

theorem upper_52_764 : Upper (oddPrimorial 52) 764 273 :=
  upper_step 51 239 764 273 0
    (by decide) prime_51 upper_51_764 (lower_trivial (oddPrimorial 51) 3)

theorem upper_53_764 : Upper (oddPrimorial 53) 764 273 :=
  upper_step 52 241 764 273 0
    (by decide) prime_52 upper_52_764 (lower_trivial (oddPrimorial 52) 3)

theorem upper_54_764 : Upper (oddPrimorial 54) 764 273 :=
  upper_step 53 251 764 273 0
    (by decide) prime_53 upper_53_764 (lower_trivial (oddPrimorial 53) 3)

theorem upper_55_764 : Upper (oddPrimorial 55) 764 273 :=
  upper_step 54 257 764 273 0
    (by decide) prime_54 upper_54_764 (lower_trivial (oddPrimorial 54) 2)

theorem upper_56_764 : Upper (oddPrimorial 56) 764 273 :=
  upper_step 55 263 764 273 0
    (by decide) prime_55 upper_55_764 (lower_trivial (oddPrimorial 55) 2)

theorem upper_57_764 : Upper (oddPrimorial 57) 764 273 :=
  upper_step 56 269 764 273 0
    (by decide) prime_56 upper_56_764 (lower_trivial (oddPrimorial 56) 2)

theorem upper_58_764 : Upper (oddPrimorial 58) 764 273 :=
  upper_step 57 271 764 273 0
    (by decide) prime_57 upper_57_764 (lower_trivial (oddPrimorial 57) 2)

theorem upper_59_764 : Upper (oddPrimorial 59) 764 273 :=
  upper_step 58 277 764 273 0
    (by decide) prime_58 upper_58_764 (lower_trivial (oddPrimorial 58) 2)

theorem upper_60_764 : Upper (oddPrimorial 60) 764 273 :=
  upper_step 59 281 764 273 0
    (by decide) prime_59 upper_59_764 (lower_trivial (oddPrimorial 59) 2)

theorem upper_61_764 : Upper (oddPrimorial 61) 764 273 :=
  upper_step 60 283 764 273 0
    (by decide) prime_60 upper_60_764 (lower_trivial (oddPrimorial 60) 2)

theorem upper_4_290 : Upper (oddPrimorial 4) 290 134 :=
  upper_base 290 38 wheel_upper_80

theorem upper_5_290 : Upper (oddPrimorial 5) 290 124 :=
  upper_step 4 11 290 134 10
    (by decide) prime_4 upper_4_290 lower_4_26

theorem upper_6_290 : Upper (oddPrimorial 6) 290 117 :=
  upper_step 5 13 290 124 7
    (by decide) prime_5 upper_5_290 lower_5_22

theorem upper_7_290 : Upper (oddPrimorial 7) 290 115 :=
  upper_step 6 17 290 117 2
    (by decide) prime_6 upper_6_290 lower_6_17

theorem upper_8_290 : Upper (oddPrimorial 8) 290 114 :=
  upper_step 7 19 290 115 1
    (by decide) prime_7 upper_7_290 lower_7_15

theorem upper_9_290 : Upper (oddPrimorial 9) 290 114 :=
  upper_step 8 23 290 114 0
    (by decide) prime_8 upper_8_290 (lower_trivial (oddPrimorial 8) 12)

theorem upper_10_290 : Upper (oddPrimorial 10) 290 114 :=
  upper_step 9 29 290 114 0
    (by decide) prime_9 upper_9_290 (lower_trivial (oddPrimorial 9) 10)

theorem upper_11_290 : Upper (oddPrimorial 11) 290 114 :=
  upper_step 10 31 290 114 0
    (by decide) prime_10 upper_10_290 (lower_trivial (oddPrimorial 10) 9)

theorem upper_12_290 : Upper (oddPrimorial 12) 290 114 :=
  upper_step 11 37 290 114 0
    (by decide) prime_11 upper_11_290 (lower_trivial (oddPrimorial 11) 7)

theorem upper_13_290 : Upper (oddPrimorial 13) 290 114 :=
  upper_step 12 41 290 114 0
    (by decide) prime_12 upper_12_290 (lower_trivial (oddPrimorial 12) 7)

theorem upper_14_290 : Upper (oddPrimorial 14) 290 114 :=
  upper_step 13 43 290 114 0
    (by decide) prime_13 upper_13_290 (lower_trivial (oddPrimorial 13) 6)

theorem upper_15_290 : Upper (oddPrimorial 15) 290 114 :=
  upper_step 14 47 290 114 0
    (by decide) prime_14 upper_14_290 (lower_trivial (oddPrimorial 14) 6)

theorem upper_16_290 : Upper (oddPrimorial 16) 290 114 :=
  upper_step 15 53 290 114 0
    (by decide) prime_15 upper_15_290 (lower_trivial (oddPrimorial 15) 5)

theorem upper_17_290 : Upper (oddPrimorial 17) 290 114 :=
  upper_step 16 59 290 114 0
    (by decide) prime_16 upper_16_290 (lower_trivial (oddPrimorial 16) 4)

theorem upper_18_290 : Upper (oddPrimorial 18) 290 114 :=
  upper_step 17 61 290 114 0
    (by decide) prime_17 upper_17_290 (lower_trivial (oddPrimorial 17) 4)

theorem upper_19_290 : Upper (oddPrimorial 19) 290 114 :=
  upper_step 18 67 290 114 0
    (by decide) prime_18 upper_18_290 (lower_trivial (oddPrimorial 18) 4)

theorem upper_20_290 : Upper (oddPrimorial 20) 290 114 :=
  upper_step 19 71 290 114 0
    (by decide) prime_19 upper_19_290 (lower_trivial (oddPrimorial 19) 4)

theorem upper_21_290 : Upper (oddPrimorial 21) 290 114 :=
  upper_step 20 73 290 114 0
    (by decide) prime_20 upper_20_290 (lower_trivial (oddPrimorial 20) 3)

theorem upper_22_290 : Upper (oddPrimorial 22) 290 114 :=
  upper_step 21 79 290 114 0
    (by decide) prime_21 upper_21_290 (lower_trivial (oddPrimorial 21) 3)

theorem upper_23_290 : Upper (oddPrimorial 23) 290 114 :=
  upper_step 22 83 290 114 0
    (by decide) prime_22 upper_22_290 (lower_trivial (oddPrimorial 22) 3)

theorem upper_24_290 : Upper (oddPrimorial 24) 290 114 :=
  upper_step 23 89 290 114 0
    (by decide) prime_23 upper_23_290 (lower_trivial (oddPrimorial 23) 3)

theorem upper_25_290 : Upper (oddPrimorial 25) 290 114 :=
  upper_step 24 97 290 114 0
    (by decide) prime_24 upper_24_290 (lower_trivial (oddPrimorial 24) 2)

theorem upper_26_290 : Upper (oddPrimorial 26) 290 114 :=
  upper_step 25 101 290 114 0
    (by decide) prime_25 upper_25_290 (lower_trivial (oddPrimorial 25) 2)

theorem upper_27_290 : Upper (oddPrimorial 27) 290 114 :=
  upper_step 26 103 290 114 0
    (by decide) prime_26 upper_26_290 (lower_trivial (oddPrimorial 26) 2)

theorem upper_28_290 : Upper (oddPrimorial 28) 290 114 :=
  upper_step 27 107 290 114 0
    (by decide) prime_27 upper_27_290 (lower_trivial (oddPrimorial 27) 2)

theorem upper_29_290 : Upper (oddPrimorial 29) 290 114 :=
  upper_step 28 109 290 114 0
    (by decide) prime_28 upper_28_290 (lower_trivial (oddPrimorial 28) 2)

theorem upper_30_290 : Upper (oddPrimorial 30) 290 114 :=
  upper_step 29 113 290 114 0
    (by decide) prime_29 upper_29_290 (lower_trivial (oddPrimorial 29) 2)

theorem upper_31_290 : Upper (oddPrimorial 31) 290 114 :=
  upper_step 30 127 290 114 0
    (by decide) prime_30 upper_30_290 (lower_trivial (oddPrimorial 30) 2)

theorem upper_32_290 : Upper (oddPrimorial 32) 290 114 :=
  upper_step 31 131 290 114 0
    (by decide) prime_31 upper_31_290 (lower_trivial (oddPrimorial 31) 2)

theorem upper_33_290 : Upper (oddPrimorial 33) 290 114 :=
  upper_step 32 137 290 114 0
    (by decide) prime_32 upper_32_290 (lower_trivial (oddPrimorial 32) 2)

theorem upper_34_290 : Upper (oddPrimorial 34) 290 114 :=
  upper_step 33 139 290 114 0
    (by decide) prime_33 upper_33_290 (lower_trivial (oddPrimorial 33) 2)

theorem upper_35_290 : Upper (oddPrimorial 35) 290 114 :=
  upper_step 34 149 290 114 0
    (by decide) prime_34 upper_34_290 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_290 : Upper (oddPrimorial 36) 290 114 :=
  upper_step 35 151 290 114 0
    (by decide) prime_35 upper_35_290 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_290 : Upper (oddPrimorial 37) 290 114 :=
  upper_step 36 157 290 114 0
    (by decide) prime_36 upper_36_290 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_290 : Upper (oddPrimorial 38) 290 114 :=
  upper_step 37 163 290 114 0
    (by decide) prime_37 upper_37_290 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_290 : Upper (oddPrimorial 39) 290 114 :=
  upper_step 38 167 290 114 0
    (by decide) prime_38 upper_38_290 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_290 : Upper (oddPrimorial 40) 290 114 :=
  upper_step 39 173 290 114 0
    (by decide) prime_39 upper_39_290 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_290 : Upper (oddPrimorial 41) 290 114 :=
  upper_step 40 179 290 114 0
    (by decide) prime_40 upper_40_290 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_290 : Upper (oddPrimorial 42) 290 114 :=
  upper_step 41 181 290 114 0
    (by decide) prime_41 upper_41_290 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_290 : Upper (oddPrimorial 43) 290 114 :=
  upper_step 42 191 290 114 0
    (by decide) prime_42 upper_42_290 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_290 : Upper (oddPrimorial 44) 290 114 :=
  upper_step 43 193 290 114 0
    (by decide) prime_43 upper_43_290 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_290 : Upper (oddPrimorial 45) 290 114 :=
  upper_step 44 197 290 114 0
    (by decide) prime_44 upper_44_290 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_290 : Upper (oddPrimorial 46) 290 114 :=
  upper_step 45 199 290 114 0
    (by decide) prime_45 upper_45_290 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_290 : Upper (oddPrimorial 47) 290 114 :=
  upper_step 46 211 290 114 0
    (by decide) prime_46 upper_46_290 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_290 : Upper (oddPrimorial 48) 290 114 :=
  upper_step 47 223 290 114 0
    (by decide) prime_47 upper_47_290 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_290 : Upper (oddPrimorial 49) 290 114 :=
  upper_step 48 227 290 114 0
    (by decide) prime_48 upper_48_290 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_290 : Upper (oddPrimorial 50) 290 114 :=
  upper_step 49 229 290 114 0
    (by decide) prime_49 upper_49_290 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_290 : Upper (oddPrimorial 51) 290 114 :=
  upper_step 50 233 290 114 0
    (by decide) prime_50 upper_50_290 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_290 : Upper (oddPrimorial 52) 290 114 :=
  upper_step 51 239 290 114 0
    (by decide) prime_51 upper_51_290 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_290 : Upper (oddPrimorial 53) 290 114 :=
  upper_step 52 241 290 114 0
    (by decide) prime_52 upper_52_290 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_290 : Upper (oddPrimorial 54) 290 114 :=
  upper_step 53 251 290 114 0
    (by decide) prime_53 upper_53_290 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_290 : Upper (oddPrimorial 55) 290 114 :=
  upper_step 54 257 290 114 0
    (by decide) prime_54 upper_54_290 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_290 : Upper (oddPrimorial 56) 290 114 :=
  upper_step 55 263 290 114 0
    (by decide) prime_55 upper_55_290 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_290 : Upper (oddPrimorial 57) 290 114 :=
  upper_step 56 269 290 114 0
    (by decide) prime_56 upper_56_290 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_290 : Upper (oddPrimorial 58) 290 114 :=
  upper_step 57 271 290 114 0
    (by decide) prime_57 upper_57_290 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_290 : Upper (oddPrimorial 59) 290 114 :=
  upper_step 58 277 290 114 0
    (by decide) prime_58 upper_58_290 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_290 : Upper (oddPrimorial 60) 290 114 :=
  upper_step 59 281 290 114 0
    (by decide) prime_59 upper_59_290 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_290 : Upper (oddPrimorial 61) 290 114 :=
  upper_step 60 283 290 114 0
    (by decide) prime_60 upper_60_290 (lower_trivial (oddPrimorial 60) 1)

theorem upper_4_808 : Upper (oddPrimorial 4) 808 371 :=
  upper_base 808 35 wheel_upper_73

theorem upper_5_808 : Upper (oddPrimorial 5) 808 340 :=
  upper_step 4 11 808 371 31
    (by decide) prime_4 upper_4_808 lower_4_73

theorem upper_6_808 : Upper (oddPrimorial 6) 808 317 :=
  upper_step 5 13 808 340 23
    (by decide) prime_5 upper_5_808 lower_5_62

theorem upper_7_808 : Upper (oddPrimorial 7) 808 304 :=
  upper_step 6 17 808 317 13
    (by decide) prime_6 upper_6_808 lower_6_47

theorem upper_8_808 : Upper (oddPrimorial 8) 808 294 :=
  upper_step 7 19 808 304 10
    (by decide) prime_7 upper_7_808 lower_7_42

theorem upper_9_808 : Upper (oddPrimorial 9) 808 288 :=
  upper_step 8 23 808 294 6
    (by decide) prime_8 upper_8_808 lower_8_35

theorem upper_10_808 : Upper (oddPrimorial 10) 808 287 :=
  upper_step 9 29 808 288 1
    (by decide) prime_9 upper_9_808 lower_9_27

theorem upper_11_808 : Upper (oddPrimorial 11) 808 287 :=
  upper_step 10 31 808 287 0
    (by decide) prime_10 upper_10_808 (lower_trivial (oddPrimorial 10) 26)

theorem upper_12_808 : Upper (oddPrimorial 12) 808 287 :=
  upper_step 11 37 808 287 0
    (by decide) prime_11 upper_11_808 (lower_trivial (oddPrimorial 11) 21)

theorem upper_13_808 : Upper (oddPrimorial 13) 808 287 :=
  upper_step 12 41 808 287 0
    (by decide) prime_12 upper_12_808 (lower_trivial (oddPrimorial 12) 19)

theorem upper_14_808 : Upper (oddPrimorial 14) 808 287 :=
  upper_step 13 43 808 287 0
    (by decide) prime_13 upper_13_808 (lower_trivial (oddPrimorial 13) 18)

theorem upper_15_808 : Upper (oddPrimorial 15) 808 287 :=
  upper_step 14 47 808 287 0
    (by decide) prime_14 upper_14_808 (lower_trivial (oddPrimorial 14) 17)

theorem upper_16_808 : Upper (oddPrimorial 16) 808 287 :=
  upper_step 15 53 808 287 0
    (by decide) prime_15 upper_15_808 (lower_trivial (oddPrimorial 15) 15)

theorem upper_17_808 : Upper (oddPrimorial 17) 808 287 :=
  upper_step 16 59 808 287 0
    (by decide) prime_16 upper_16_808 (lower_trivial (oddPrimorial 16) 13)

theorem upper_18_808 : Upper (oddPrimorial 18) 808 287 :=
  upper_step 17 61 808 287 0
    (by decide) prime_17 upper_17_808 (lower_trivial (oddPrimorial 17) 13)

theorem upper_19_808 : Upper (oddPrimorial 19) 808 287 :=
  upper_step 18 67 808 287 0
    (by decide) prime_18 upper_18_808 (lower_trivial (oddPrimorial 18) 12)

theorem upper_20_808 : Upper (oddPrimorial 20) 808 287 :=
  upper_step 19 71 808 287 0
    (by decide) prime_19 upper_19_808 (lower_trivial (oddPrimorial 19) 11)

theorem upper_21_808 : Upper (oddPrimorial 21) 808 287 :=
  upper_step 20 73 808 287 0
    (by decide) prime_20 upper_20_808 (lower_trivial (oddPrimorial 20) 11)

theorem upper_22_808 : Upper (oddPrimorial 22) 808 287 :=
  upper_step 21 79 808 287 0
    (by decide) prime_21 upper_21_808 (lower_trivial (oddPrimorial 21) 10)

theorem upper_23_808 : Upper (oddPrimorial 23) 808 287 :=
  upper_step 22 83 808 287 0
    (by decide) prime_22 upper_22_808 (lower_trivial (oddPrimorial 22) 9)

theorem upper_24_808 : Upper (oddPrimorial 24) 808 287 :=
  upper_step 23 89 808 287 0
    (by decide) prime_23 upper_23_808 (lower_trivial (oddPrimorial 23) 9)

theorem upper_25_808 : Upper (oddPrimorial 25) 808 287 :=
  upper_step 24 97 808 287 0
    (by decide) prime_24 upper_24_808 (lower_trivial (oddPrimorial 24) 8)

theorem upper_26_808 : Upper (oddPrimorial 26) 808 287 :=
  upper_step 25 101 808 287 0
    (by decide) prime_25 upper_25_808 (lower_trivial (oddPrimorial 25) 8)

theorem upper_27_808 : Upper (oddPrimorial 27) 808 287 :=
  upper_step 26 103 808 287 0
    (by decide) prime_26 upper_26_808 (lower_trivial (oddPrimorial 26) 7)

theorem upper_28_808 : Upper (oddPrimorial 28) 808 287 :=
  upper_step 27 107 808 287 0
    (by decide) prime_27 upper_27_808 (lower_trivial (oddPrimorial 27) 7)

theorem upper_29_808 : Upper (oddPrimorial 29) 808 287 :=
  upper_step 28 109 808 287 0
    (by decide) prime_28 upper_28_808 (lower_trivial (oddPrimorial 28) 7)

theorem upper_30_808 : Upper (oddPrimorial 30) 808 287 :=
  upper_step 29 113 808 287 0
    (by decide) prime_29 upper_29_808 (lower_trivial (oddPrimorial 29) 7)

theorem upper_31_808 : Upper (oddPrimorial 31) 808 287 :=
  upper_step 30 127 808 287 0
    (by decide) prime_30 upper_30_808 (lower_trivial (oddPrimorial 30) 6)

theorem upper_32_808 : Upper (oddPrimorial 32) 808 287 :=
  upper_step 31 131 808 287 0
    (by decide) prime_31 upper_31_808 (lower_trivial (oddPrimorial 31) 6)

theorem upper_33_808 : Upper (oddPrimorial 33) 808 287 :=
  upper_step 32 137 808 287 0
    (by decide) prime_32 upper_32_808 (lower_trivial (oddPrimorial 32) 5)

theorem upper_34_808 : Upper (oddPrimorial 34) 808 287 :=
  upper_step 33 139 808 287 0
    (by decide) prime_33 upper_33_808 (lower_trivial (oddPrimorial 33) 5)

theorem upper_35_808 : Upper (oddPrimorial 35) 808 287 :=
  upper_step 34 149 808 287 0
    (by decide) prime_34 upper_34_808 (lower_trivial (oddPrimorial 34) 5)

theorem upper_36_808 : Upper (oddPrimorial 36) 808 287 :=
  upper_step 35 151 808 287 0
    (by decide) prime_35 upper_35_808 (lower_trivial (oddPrimorial 35) 5)

theorem upper_37_808 : Upper (oddPrimorial 37) 808 287 :=
  upper_step 36 157 808 287 0
    (by decide) prime_36 upper_36_808 (lower_trivial (oddPrimorial 36) 5)

theorem upper_38_808 : Upper (oddPrimorial 38) 808 287 :=
  upper_step 37 163 808 287 0
    (by decide) prime_37 upper_37_808 (lower_trivial (oddPrimorial 37) 4)

theorem upper_39_808 : Upper (oddPrimorial 39) 808 287 :=
  upper_step 38 167 808 287 0
    (by decide) prime_38 upper_38_808 (lower_trivial (oddPrimorial 38) 4)

theorem upper_40_808 : Upper (oddPrimorial 40) 808 287 :=
  upper_step 39 173 808 287 0
    (by decide) prime_39 upper_39_808 (lower_trivial (oddPrimorial 39) 4)

theorem upper_41_808 : Upper (oddPrimorial 41) 808 287 :=
  upper_step 40 179 808 287 0
    (by decide) prime_40 upper_40_808 (lower_trivial (oddPrimorial 40) 4)

theorem upper_42_808 : Upper (oddPrimorial 42) 808 287 :=
  upper_step 41 181 808 287 0
    (by decide) prime_41 upper_41_808 (lower_trivial (oddPrimorial 41) 4)

theorem upper_43_808 : Upper (oddPrimorial 43) 808 287 :=
  upper_step 42 191 808 287 0
    (by decide) prime_42 upper_42_808 (lower_trivial (oddPrimorial 42) 4)

theorem upper_44_808 : Upper (oddPrimorial 44) 808 287 :=
  upper_step 43 193 808 287 0
    (by decide) prime_43 upper_43_808 (lower_trivial (oddPrimorial 43) 4)

theorem upper_45_808 : Upper (oddPrimorial 45) 808 287 :=
  upper_step 44 197 808 287 0
    (by decide) prime_44 upper_44_808 (lower_trivial (oddPrimorial 44) 4)

theorem upper_46_808 : Upper (oddPrimorial 46) 808 287 :=
  upper_step 45 199 808 287 0
    (by decide) prime_45 upper_45_808 (lower_trivial (oddPrimorial 45) 4)

theorem upper_47_808 : Upper (oddPrimorial 47) 808 287 :=
  upper_step 46 211 808 287 0
    (by decide) prime_46 upper_46_808 (lower_trivial (oddPrimorial 46) 3)

theorem upper_48_808 : Upper (oddPrimorial 48) 808 287 :=
  upper_step 47 223 808 287 0
    (by decide) prime_47 upper_47_808 (lower_trivial (oddPrimorial 47) 3)

theorem upper_49_808 : Upper (oddPrimorial 49) 808 287 :=
  upper_step 48 227 808 287 0
    (by decide) prime_48 upper_48_808 (lower_trivial (oddPrimorial 48) 3)

theorem upper_50_808 : Upper (oddPrimorial 50) 808 287 :=
  upper_step 49 229 808 287 0
    (by decide) prime_49 upper_49_808 (lower_trivial (oddPrimorial 49) 3)

theorem upper_51_808 : Upper (oddPrimorial 51) 808 287 :=
  upper_step 50 233 808 287 0
    (by decide) prime_50 upper_50_808 (lower_trivial (oddPrimorial 50) 3)

theorem upper_52_808 : Upper (oddPrimorial 52) 808 287 :=
  upper_step 51 239 808 287 0
    (by decide) prime_51 upper_51_808 (lower_trivial (oddPrimorial 51) 3)

theorem upper_53_808 : Upper (oddPrimorial 53) 808 287 :=
  upper_step 52 241 808 287 0
    (by decide) prime_52 upper_52_808 (lower_trivial (oddPrimorial 52) 3)

theorem upper_54_808 : Upper (oddPrimorial 54) 808 287 :=
  upper_step 53 251 808 287 0
    (by decide) prime_53 upper_53_808 (lower_trivial (oddPrimorial 53) 3)

theorem upper_55_808 : Upper (oddPrimorial 55) 808 287 :=
  upper_step 54 257 808 287 0
    (by decide) prime_54 upper_54_808 (lower_trivial (oddPrimorial 54) 3)

theorem upper_56_808 : Upper (oddPrimorial 56) 808 287 :=
  upper_step 55 263 808 287 0
    (by decide) prime_55 upper_55_808 (lower_trivial (oddPrimorial 55) 3)

theorem upper_57_808 : Upper (oddPrimorial 57) 808 287 :=
  upper_step 56 269 808 287 0
    (by decide) prime_56 upper_56_808 (lower_trivial (oddPrimorial 56) 3)

theorem upper_58_808 : Upper (oddPrimorial 58) 808 287 :=
  upper_step 57 271 808 287 0
    (by decide) prime_57 upper_57_808 (lower_trivial (oddPrimorial 57) 2)

theorem upper_4_272 : Upper (oddPrimorial 4) 272 126 :=
  upper_base 272 30 wheel_upper_62

theorem upper_5_272 : Upper (oddPrimorial 5) 272 117 :=
  upper_step 4 11 272 126 9
    (by decide) prime_4 upper_4_272 lower_4_24

theorem upper_6_272 : Upper (oddPrimorial 6) 272 111 :=
  upper_step 5 13 272 117 6
    (by decide) prime_5 upper_5_272 lower_5_20

theorem upper_7_272 : Upper (oddPrimorial 7) 272 109 :=
  upper_step 6 17 272 111 2
    (by decide) prime_6 upper_6_272 lower_6_16

theorem upper_8_272 : Upper (oddPrimorial 8) 272 109 :=
  upper_step 7 19 272 109 0
    (by decide) prime_7 upper_7_272 (lower_trivial (oddPrimorial 7) 14)

theorem upper_9_272 : Upper (oddPrimorial 9) 272 109 :=
  upper_step 8 23 272 109 0
    (by decide) prime_8 upper_8_272 (lower_trivial (oddPrimorial 8) 11)

theorem upper_10_272 : Upper (oddPrimorial 10) 272 109 :=
  upper_step 9 29 272 109 0
    (by decide) prime_9 upper_9_272 (lower_trivial (oddPrimorial 9) 9)

theorem upper_11_272 : Upper (oddPrimorial 11) 272 109 :=
  upper_step 10 31 272 109 0
    (by decide) prime_10 upper_10_272 (lower_trivial (oddPrimorial 10) 8)

theorem upper_12_272 : Upper (oddPrimorial 12) 272 109 :=
  upper_step 11 37 272 109 0
    (by decide) prime_11 upper_11_272 (lower_trivial (oddPrimorial 11) 7)

theorem upper_13_272 : Upper (oddPrimorial 13) 272 109 :=
  upper_step 12 41 272 109 0
    (by decide) prime_12 upper_12_272 (lower_trivial (oddPrimorial 12) 6)

theorem upper_14_272 : Upper (oddPrimorial 14) 272 109 :=
  upper_step 13 43 272 109 0
    (by decide) prime_13 upper_13_272 (lower_trivial (oddPrimorial 13) 6)

theorem upper_15_272 : Upper (oddPrimorial 15) 272 109 :=
  upper_step 14 47 272 109 0
    (by decide) prime_14 upper_14_272 (lower_trivial (oddPrimorial 14) 5)

theorem upper_16_272 : Upper (oddPrimorial 16) 272 109 :=
  upper_step 15 53 272 109 0
    (by decide) prime_15 upper_15_272 (lower_trivial (oddPrimorial 15) 5)

theorem upper_17_272 : Upper (oddPrimorial 17) 272 109 :=
  upper_step 16 59 272 109 0
    (by decide) prime_16 upper_16_272 (lower_trivial (oddPrimorial 16) 4)

theorem upper_18_272 : Upper (oddPrimorial 18) 272 109 :=
  upper_step 17 61 272 109 0
    (by decide) prime_17 upper_17_272 (lower_trivial (oddPrimorial 17) 4)

theorem upper_19_272 : Upper (oddPrimorial 19) 272 109 :=
  upper_step 18 67 272 109 0
    (by decide) prime_18 upper_18_272 (lower_trivial (oddPrimorial 18) 4)

theorem upper_20_272 : Upper (oddPrimorial 20) 272 109 :=
  upper_step 19 71 272 109 0
    (by decide) prime_19 upper_19_272 (lower_trivial (oddPrimorial 19) 3)

theorem upper_21_272 : Upper (oddPrimorial 21) 272 109 :=
  upper_step 20 73 272 109 0
    (by decide) prime_20 upper_20_272 (lower_trivial (oddPrimorial 20) 3)

theorem upper_22_272 : Upper (oddPrimorial 22) 272 109 :=
  upper_step 21 79 272 109 0
    (by decide) prime_21 upper_21_272 (lower_trivial (oddPrimorial 21) 3)

theorem upper_23_272 : Upper (oddPrimorial 23) 272 109 :=
  upper_step 22 83 272 109 0
    (by decide) prime_22 upper_22_272 (lower_trivial (oddPrimorial 22) 3)

theorem upper_24_272 : Upper (oddPrimorial 24) 272 109 :=
  upper_step 23 89 272 109 0
    (by decide) prime_23 upper_23_272 (lower_trivial (oddPrimorial 23) 3)

theorem upper_25_272 : Upper (oddPrimorial 25) 272 109 :=
  upper_step 24 97 272 109 0
    (by decide) prime_24 upper_24_272 (lower_trivial (oddPrimorial 24) 2)

theorem upper_26_272 : Upper (oddPrimorial 26) 272 109 :=
  upper_step 25 101 272 109 0
    (by decide) prime_25 upper_25_272 (lower_trivial (oddPrimorial 25) 2)

theorem upper_27_272 : Upper (oddPrimorial 27) 272 109 :=
  upper_step 26 103 272 109 0
    (by decide) prime_26 upper_26_272 (lower_trivial (oddPrimorial 26) 2)

theorem upper_28_272 : Upper (oddPrimorial 28) 272 109 :=
  upper_step 27 107 272 109 0
    (by decide) prime_27 upper_27_272 (lower_trivial (oddPrimorial 27) 2)

theorem upper_29_272 : Upper (oddPrimorial 29) 272 109 :=
  upper_step 28 109 272 109 0
    (by decide) prime_28 upper_28_272 (lower_trivial (oddPrimorial 28) 2)

theorem upper_30_272 : Upper (oddPrimorial 30) 272 109 :=
  upper_step 29 113 272 109 0
    (by decide) prime_29 upper_29_272 (lower_trivial (oddPrimorial 29) 2)

theorem upper_31_272 : Upper (oddPrimorial 31) 272 109 :=
  upper_step 30 127 272 109 0
    (by decide) prime_30 upper_30_272 (lower_trivial (oddPrimorial 30) 2)

theorem upper_32_272 : Upper (oddPrimorial 32) 272 109 :=
  upper_step 31 131 272 109 0
    (by decide) prime_31 upper_31_272 (lower_trivial (oddPrimorial 31) 2)

theorem upper_33_272 : Upper (oddPrimorial 33) 272 109 :=
  upper_step 32 137 272 109 0
    (by decide) prime_32 upper_32_272 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_272 : Upper (oddPrimorial 34) 272 109 :=
  upper_step 33 139 272 109 0
    (by decide) prime_33 upper_33_272 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_272 : Upper (oddPrimorial 35) 272 109 :=
  upper_step 34 149 272 109 0
    (by decide) prime_34 upper_34_272 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_272 : Upper (oddPrimorial 36) 272 109 :=
  upper_step 35 151 272 109 0
    (by decide) prime_35 upper_35_272 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_272 : Upper (oddPrimorial 37) 272 109 :=
  upper_step 36 157 272 109 0
    (by decide) prime_36 upper_36_272 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_272 : Upper (oddPrimorial 38) 272 109 :=
  upper_step 37 163 272 109 0
    (by decide) prime_37 upper_37_272 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_272 : Upper (oddPrimorial 39) 272 109 :=
  upper_step 38 167 272 109 0
    (by decide) prime_38 upper_38_272 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_272 : Upper (oddPrimorial 40) 272 109 :=
  upper_step 39 173 272 109 0
    (by decide) prime_39 upper_39_272 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_272 : Upper (oddPrimorial 41) 272 109 :=
  upper_step 40 179 272 109 0
    (by decide) prime_40 upper_40_272 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_272 : Upper (oddPrimorial 42) 272 109 :=
  upper_step 41 181 272 109 0
    (by decide) prime_41 upper_41_272 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_272 : Upper (oddPrimorial 43) 272 109 :=
  upper_step 42 191 272 109 0
    (by decide) prime_42 upper_42_272 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_272 : Upper (oddPrimorial 44) 272 109 :=
  upper_step 43 193 272 109 0
    (by decide) prime_43 upper_43_272 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_272 : Upper (oddPrimorial 45) 272 109 :=
  upper_step 44 197 272 109 0
    (by decide) prime_44 upper_44_272 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_272 : Upper (oddPrimorial 46) 272 109 :=
  upper_step 45 199 272 109 0
    (by decide) prime_45 upper_45_272 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_272 : Upper (oddPrimorial 47) 272 109 :=
  upper_step 46 211 272 109 0
    (by decide) prime_46 upper_46_272 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_272 : Upper (oddPrimorial 48) 272 109 :=
  upper_step 47 223 272 109 0
    (by decide) prime_47 upper_47_272 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_272 : Upper (oddPrimorial 49) 272 109 :=
  upper_step 48 227 272 109 0
    (by decide) prime_48 upper_48_272 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_272 : Upper (oddPrimorial 50) 272 109 :=
  upper_step 49 229 272 109 0
    (by decide) prime_49 upper_49_272 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_272 : Upper (oddPrimorial 51) 272 109 :=
  upper_step 50 233 272 109 0
    (by decide) prime_50 upper_50_272 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_272 : Upper (oddPrimorial 52) 272 109 :=
  upper_step 51 239 272 109 0
    (by decide) prime_51 upper_51_272 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_272 : Upper (oddPrimorial 53) 272 109 :=
  upper_step 52 241 272 109 0
    (by decide) prime_52 upper_52_272 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_272 : Upper (oddPrimorial 54) 272 109 :=
  upper_step 53 251 272 109 0
    (by decide) prime_53 upper_53_272 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_272 : Upper (oddPrimorial 55) 272 109 :=
  upper_step 54 257 272 109 0
    (by decide) prime_54 upper_54_272 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_272 : Upper (oddPrimorial 56) 272 109 :=
  upper_step 55 263 272 109 0
    (by decide) prime_55 upper_55_272 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_272 : Upper (oddPrimorial 57) 272 109 :=
  upper_step 56 269 272 109 0
    (by decide) prime_56 upper_56_272 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_272 : Upper (oddPrimorial 58) 272 109 :=
  upper_step 57 271 272 109 0
    (by decide) prime_57 upper_57_272 (lower_trivial (oddPrimorial 57) 1)

theorem upper_4_267 : Upper (oddPrimorial 4) 267 123 :=
  upper_base 267 27 wheel_upper_57

theorem upper_5_267 : Upper (oddPrimorial 5) 267 114 :=
  upper_step 4 11 267 123 9
    (by decide) prime_4 upper_4_267 lower_4_24

theorem upper_6_267 : Upper (oddPrimorial 6) 267 108 :=
  upper_step 5 13 267 114 6
    (by decide) prime_5 upper_5_267 lower_5_20

theorem upper_7_267 : Upper (oddPrimorial 7) 267 106 :=
  upper_step 6 17 267 108 2
    (by decide) prime_6 upper_6_267 lower_6_15

theorem upper_8_267 : Upper (oddPrimorial 8) 267 106 :=
  upper_step 7 19 267 106 0
    (by decide) prime_7 upper_7_267 (lower_trivial (oddPrimorial 7) 14)

theorem upper_9_267 : Upper (oddPrimorial 9) 267 106 :=
  upper_step 8 23 267 106 0
    (by decide) prime_8 upper_8_267 (lower_trivial (oddPrimorial 8) 11)

theorem upper_10_267 : Upper (oddPrimorial 10) 267 106 :=
  upper_step 9 29 267 106 0
    (by decide) prime_9 upper_9_267 (lower_trivial (oddPrimorial 9) 9)

theorem upper_11_267 : Upper (oddPrimorial 11) 267 106 :=
  upper_step 10 31 267 106 0
    (by decide) prime_10 upper_10_267 (lower_trivial (oddPrimorial 10) 8)

theorem upper_12_267 : Upper (oddPrimorial 12) 267 106 :=
  upper_step 11 37 267 106 0
    (by decide) prime_11 upper_11_267 (lower_trivial (oddPrimorial 11) 7)

theorem upper_13_267 : Upper (oddPrimorial 13) 267 106 :=
  upper_step 12 41 267 106 0
    (by decide) prime_12 upper_12_267 (lower_trivial (oddPrimorial 12) 6)

theorem upper_14_267 : Upper (oddPrimorial 14) 267 106 :=
  upper_step 13 43 267 106 0
    (by decide) prime_13 upper_13_267 (lower_trivial (oddPrimorial 13) 6)

theorem upper_15_267 : Upper (oddPrimorial 15) 267 106 :=
  upper_step 14 47 267 106 0
    (by decide) prime_14 upper_14_267 (lower_trivial (oddPrimorial 14) 5)

theorem upper_16_267 : Upper (oddPrimorial 16) 267 106 :=
  upper_step 15 53 267 106 0
    (by decide) prime_15 upper_15_267 (lower_trivial (oddPrimorial 15) 5)

theorem upper_17_267 : Upper (oddPrimorial 17) 267 106 :=
  upper_step 16 59 267 106 0
    (by decide) prime_16 upper_16_267 (lower_trivial (oddPrimorial 16) 4)

theorem upper_18_267 : Upper (oddPrimorial 18) 267 106 :=
  upper_step 17 61 267 106 0
    (by decide) prime_17 upper_17_267 (lower_trivial (oddPrimorial 17) 4)

theorem upper_19_267 : Upper (oddPrimorial 19) 267 106 :=
  upper_step 18 67 267 106 0
    (by decide) prime_18 upper_18_267 (lower_trivial (oddPrimorial 18) 3)

theorem upper_20_267 : Upper (oddPrimorial 20) 267 106 :=
  upper_step 19 71 267 106 0
    (by decide) prime_19 upper_19_267 (lower_trivial (oddPrimorial 19) 3)

theorem upper_21_267 : Upper (oddPrimorial 21) 267 106 :=
  upper_step 20 73 267 106 0
    (by decide) prime_20 upper_20_267 (lower_trivial (oddPrimorial 20) 3)

theorem upper_22_267 : Upper (oddPrimorial 22) 267 106 :=
  upper_step 21 79 267 106 0
    (by decide) prime_21 upper_21_267 (lower_trivial (oddPrimorial 21) 3)

theorem upper_23_267 : Upper (oddPrimorial 23) 267 106 :=
  upper_step 22 83 267 106 0
    (by decide) prime_22 upper_22_267 (lower_trivial (oddPrimorial 22) 3)

theorem upper_24_267 : Upper (oddPrimorial 24) 267 106 :=
  upper_step 23 89 267 106 0
    (by decide) prime_23 upper_23_267 (lower_trivial (oddPrimorial 23) 3)

theorem upper_25_267 : Upper (oddPrimorial 25) 267 106 :=
  upper_step 24 97 267 106 0
    (by decide) prime_24 upper_24_267 (lower_trivial (oddPrimorial 24) 2)

theorem upper_26_267 : Upper (oddPrimorial 26) 267 106 :=
  upper_step 25 101 267 106 0
    (by decide) prime_25 upper_25_267 (lower_trivial (oddPrimorial 25) 2)

theorem upper_27_267 : Upper (oddPrimorial 27) 267 106 :=
  upper_step 26 103 267 106 0
    (by decide) prime_26 upper_26_267 (lower_trivial (oddPrimorial 26) 2)

theorem upper_28_267 : Upper (oddPrimorial 28) 267 106 :=
  upper_step 27 107 267 106 0
    (by decide) prime_27 upper_27_267 (lower_trivial (oddPrimorial 27) 2)

theorem upper_29_267 : Upper (oddPrimorial 29) 267 106 :=
  upper_step 28 109 267 106 0
    (by decide) prime_28 upper_28_267 (lower_trivial (oddPrimorial 28) 2)

theorem upper_30_267 : Upper (oddPrimorial 30) 267 106 :=
  upper_step 29 113 267 106 0
    (by decide) prime_29 upper_29_267 (lower_trivial (oddPrimorial 29) 2)

theorem upper_31_267 : Upper (oddPrimorial 31) 267 106 :=
  upper_step 30 127 267 106 0
    (by decide) prime_30 upper_30_267 (lower_trivial (oddPrimorial 30) 2)

theorem upper_32_267 : Upper (oddPrimorial 32) 267 106 :=
  upper_step 31 131 267 106 0
    (by decide) prime_31 upper_31_267 (lower_trivial (oddPrimorial 31) 2)

theorem upper_33_267 : Upper (oddPrimorial 33) 267 106 :=
  upper_step 32 137 267 106 0
    (by decide) prime_32 upper_32_267 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_267 : Upper (oddPrimorial 34) 267 106 :=
  upper_step 33 139 267 106 0
    (by decide) prime_33 upper_33_267 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_267 : Upper (oddPrimorial 35) 267 106 :=
  upper_step 34 149 267 106 0
    (by decide) prime_34 upper_34_267 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_267 : Upper (oddPrimorial 36) 267 106 :=
  upper_step 35 151 267 106 0
    (by decide) prime_35 upper_35_267 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_267 : Upper (oddPrimorial 37) 267 106 :=
  upper_step 36 157 267 106 0
    (by decide) prime_36 upper_36_267 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_267 : Upper (oddPrimorial 38) 267 106 :=
  upper_step 37 163 267 106 0
    (by decide) prime_37 upper_37_267 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_267 : Upper (oddPrimorial 39) 267 106 :=
  upper_step 38 167 267 106 0
    (by decide) prime_38 upper_38_267 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_267 : Upper (oddPrimorial 40) 267 106 :=
  upper_step 39 173 267 106 0
    (by decide) prime_39 upper_39_267 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_267 : Upper (oddPrimorial 41) 267 106 :=
  upper_step 40 179 267 106 0
    (by decide) prime_40 upper_40_267 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_267 : Upper (oddPrimorial 42) 267 106 :=
  upper_step 41 181 267 106 0
    (by decide) prime_41 upper_41_267 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_267 : Upper (oddPrimorial 43) 267 106 :=
  upper_step 42 191 267 106 0
    (by decide) prime_42 upper_42_267 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_267 : Upper (oddPrimorial 44) 267 106 :=
  upper_step 43 193 267 106 0
    (by decide) prime_43 upper_43_267 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_267 : Upper (oddPrimorial 45) 267 106 :=
  upper_step 44 197 267 106 0
    (by decide) prime_44 upper_44_267 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_267 : Upper (oddPrimorial 46) 267 106 :=
  upper_step 45 199 267 106 0
    (by decide) prime_45 upper_45_267 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_267 : Upper (oddPrimorial 47) 267 106 :=
  upper_step 46 211 267 106 0
    (by decide) prime_46 upper_46_267 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_267 : Upper (oddPrimorial 48) 267 106 :=
  upper_step 47 223 267 106 0
    (by decide) prime_47 upper_47_267 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_267 : Upper (oddPrimorial 49) 267 106 :=
  upper_step 48 227 267 106 0
    (by decide) prime_48 upper_48_267 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_267 : Upper (oddPrimorial 50) 267 106 :=
  upper_step 49 229 267 106 0
    (by decide) prime_49 upper_49_267 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_267 : Upper (oddPrimorial 51) 267 106 :=
  upper_step 50 233 267 106 0
    (by decide) prime_50 upper_50_267 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_267 : Upper (oddPrimorial 52) 267 106 :=
  upper_step 51 239 267 106 0
    (by decide) prime_51 upper_51_267 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_267 : Upper (oddPrimorial 53) 267 106 :=
  upper_step 52 241 267 106 0
    (by decide) prime_52 upper_52_267 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_267 : Upper (oddPrimorial 54) 267 106 :=
  upper_step 53 251 267 106 0
    (by decide) prime_53 upper_53_267 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_267 : Upper (oddPrimorial 55) 267 106 :=
  upper_step 54 257 267 106 0
    (by decide) prime_54 upper_54_267 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_267 : Upper (oddPrimorial 56) 267 106 :=
  upper_step 55 263 267 106 0
    (by decide) prime_55 upper_55_267 (lower_trivial (oddPrimorial 55) 1)

theorem upper_4_260 : Upper (oddPrimorial 4) 260 121 :=
  upper_base 260 25 wheel_upper_50

theorem upper_5_260 : Upper (oddPrimorial 5) 260 112 :=
  upper_step 4 11 260 121 9
    (by decide) prime_4 upper_4_260 lower_4_23

theorem upper_6_260 : Upper (oddPrimorial 6) 260 106 :=
  upper_step 5 13 260 112 6
    (by decide) prime_5 upper_5_260 lower_5_20

theorem upper_7_260 : Upper (oddPrimorial 7) 260 104 :=
  upper_step 6 17 260 106 2
    (by decide) prime_6 upper_6_260 lower_6_15

theorem upper_8_260 : Upper (oddPrimorial 8) 260 104 :=
  upper_step 7 19 260 104 0
    (by decide) prime_7 upper_7_260 (lower_trivial (oddPrimorial 7) 13)

theorem upper_9_260 : Upper (oddPrimorial 9) 260 104 :=
  upper_step 8 23 260 104 0
    (by decide) prime_8 upper_8_260 (lower_trivial (oddPrimorial 8) 11)

theorem upper_10_260 : Upper (oddPrimorial 10) 260 104 :=
  upper_step 9 29 260 104 0
    (by decide) prime_9 upper_9_260 (lower_trivial (oddPrimorial 9) 8)

theorem upper_11_260 : Upper (oddPrimorial 11) 260 104 :=
  upper_step 10 31 260 104 0
    (by decide) prime_10 upper_10_260 (lower_trivial (oddPrimorial 10) 8)

theorem upper_12_260 : Upper (oddPrimorial 12) 260 104 :=
  upper_step 11 37 260 104 0
    (by decide) prime_11 upper_11_260 (lower_trivial (oddPrimorial 11) 7)

theorem upper_13_260 : Upper (oddPrimorial 13) 260 104 :=
  upper_step 12 41 260 104 0
    (by decide) prime_12 upper_12_260 (lower_trivial (oddPrimorial 12) 6)

theorem upper_14_260 : Upper (oddPrimorial 14) 260 104 :=
  upper_step 13 43 260 104 0
    (by decide) prime_13 upper_13_260 (lower_trivial (oddPrimorial 13) 6)

theorem upper_15_260 : Upper (oddPrimorial 15) 260 104 :=
  upper_step 14 47 260 104 0
    (by decide) prime_14 upper_14_260 (lower_trivial (oddPrimorial 14) 5)

theorem upper_16_260 : Upper (oddPrimorial 16) 260 104 :=
  upper_step 15 53 260 104 0
    (by decide) prime_15 upper_15_260 (lower_trivial (oddPrimorial 15) 4)

theorem upper_17_260 : Upper (oddPrimorial 17) 260 104 :=
  upper_step 16 59 260 104 0
    (by decide) prime_16 upper_16_260 (lower_trivial (oddPrimorial 16) 4)

theorem upper_18_260 : Upper (oddPrimorial 18) 260 104 :=
  upper_step 17 61 260 104 0
    (by decide) prime_17 upper_17_260 (lower_trivial (oddPrimorial 17) 4)

theorem upper_19_260 : Upper (oddPrimorial 19) 260 104 :=
  upper_step 18 67 260 104 0
    (by decide) prime_18 upper_18_260 (lower_trivial (oddPrimorial 18) 3)

theorem upper_20_260 : Upper (oddPrimorial 20) 260 104 :=
  upper_step 19 71 260 104 0
    (by decide) prime_19 upper_19_260 (lower_trivial (oddPrimorial 19) 3)

theorem upper_21_260 : Upper (oddPrimorial 21) 260 104 :=
  upper_step 20 73 260 104 0
    (by decide) prime_20 upper_20_260 (lower_trivial (oddPrimorial 20) 3)

theorem upper_22_260 : Upper (oddPrimorial 22) 260 104 :=
  upper_step 21 79 260 104 0
    (by decide) prime_21 upper_21_260 (lower_trivial (oddPrimorial 21) 3)

theorem upper_23_260 : Upper (oddPrimorial 23) 260 104 :=
  upper_step 22 83 260 104 0
    (by decide) prime_22 upper_22_260 (lower_trivial (oddPrimorial 22) 3)

theorem upper_24_260 : Upper (oddPrimorial 24) 260 104 :=
  upper_step 23 89 260 104 0
    (by decide) prime_23 upper_23_260 (lower_trivial (oddPrimorial 23) 2)

theorem upper_25_260 : Upper (oddPrimorial 25) 260 104 :=
  upper_step 24 97 260 104 0
    (by decide) prime_24 upper_24_260 (lower_trivial (oddPrimorial 24) 2)

theorem upper_26_260 : Upper (oddPrimorial 26) 260 104 :=
  upper_step 25 101 260 104 0
    (by decide) prime_25 upper_25_260 (lower_trivial (oddPrimorial 25) 2)

theorem upper_27_260 : Upper (oddPrimorial 27) 260 104 :=
  upper_step 26 103 260 104 0
    (by decide) prime_26 upper_26_260 (lower_trivial (oddPrimorial 26) 2)

theorem upper_28_260 : Upper (oddPrimorial 28) 260 104 :=
  upper_step 27 107 260 104 0
    (by decide) prime_27 upper_27_260 (lower_trivial (oddPrimorial 27) 2)

theorem upper_29_260 : Upper (oddPrimorial 29) 260 104 :=
  upper_step 28 109 260 104 0
    (by decide) prime_28 upper_28_260 (lower_trivial (oddPrimorial 28) 2)

theorem upper_30_260 : Upper (oddPrimorial 30) 260 104 :=
  upper_step 29 113 260 104 0
    (by decide) prime_29 upper_29_260 (lower_trivial (oddPrimorial 29) 2)

theorem upper_31_260 : Upper (oddPrimorial 31) 260 104 :=
  upper_step 30 127 260 104 0
    (by decide) prime_30 upper_30_260 (lower_trivial (oddPrimorial 30) 2)

theorem upper_32_260 : Upper (oddPrimorial 32) 260 104 :=
  upper_step 31 131 260 104 0
    (by decide) prime_31 upper_31_260 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_260 : Upper (oddPrimorial 33) 260 104 :=
  upper_step 32 137 260 104 0
    (by decide) prime_32 upper_32_260 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_260 : Upper (oddPrimorial 34) 260 104 :=
  upper_step 33 139 260 104 0
    (by decide) prime_33 upper_33_260 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_260 : Upper (oddPrimorial 35) 260 104 :=
  upper_step 34 149 260 104 0
    (by decide) prime_34 upper_34_260 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_260 : Upper (oddPrimorial 36) 260 104 :=
  upper_step 35 151 260 104 0
    (by decide) prime_35 upper_35_260 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_260 : Upper (oddPrimorial 37) 260 104 :=
  upper_step 36 157 260 104 0
    (by decide) prime_36 upper_36_260 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_260 : Upper (oddPrimorial 38) 260 104 :=
  upper_step 37 163 260 104 0
    (by decide) prime_37 upper_37_260 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_260 : Upper (oddPrimorial 39) 260 104 :=
  upper_step 38 167 260 104 0
    (by decide) prime_38 upper_38_260 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_260 : Upper (oddPrimorial 40) 260 104 :=
  upper_step 39 173 260 104 0
    (by decide) prime_39 upper_39_260 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_260 : Upper (oddPrimorial 41) 260 104 :=
  upper_step 40 179 260 104 0
    (by decide) prime_40 upper_40_260 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_260 : Upper (oddPrimorial 42) 260 104 :=
  upper_step 41 181 260 104 0
    (by decide) prime_41 upper_41_260 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_260 : Upper (oddPrimorial 43) 260 104 :=
  upper_step 42 191 260 104 0
    (by decide) prime_42 upper_42_260 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_260 : Upper (oddPrimorial 44) 260 104 :=
  upper_step 43 193 260 104 0
    (by decide) prime_43 upper_43_260 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_260 : Upper (oddPrimorial 45) 260 104 :=
  upper_step 44 197 260 104 0
    (by decide) prime_44 upper_44_260 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_260 : Upper (oddPrimorial 46) 260 104 :=
  upper_step 45 199 260 104 0
    (by decide) prime_45 upper_45_260 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_260 : Upper (oddPrimorial 47) 260 104 :=
  upper_step 46 211 260 104 0
    (by decide) prime_46 upper_46_260 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_260 : Upper (oddPrimorial 48) 260 104 :=
  upper_step 47 223 260 104 0
    (by decide) prime_47 upper_47_260 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_260 : Upper (oddPrimorial 49) 260 104 :=
  upper_step 48 227 260 104 0
    (by decide) prime_48 upper_48_260 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_260 : Upper (oddPrimorial 50) 260 104 :=
  upper_step 49 229 260 104 0
    (by decide) prime_49 upper_49_260 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_260 : Upper (oddPrimorial 51) 260 104 :=
  upper_step 50 233 260 104 0
    (by decide) prime_50 upper_50_260 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_260 : Upper (oddPrimorial 52) 260 104 :=
  upper_step 51 239 260 104 0
    (by decide) prime_51 upper_51_260 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_260 : Upper (oddPrimorial 53) 260 104 :=
  upper_step 52 241 260 104 0
    (by decide) prime_52 upper_52_260 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_260 : Upper (oddPrimorial 54) 260 104 :=
  upper_step 53 251 260 104 0
    (by decide) prime_53 upper_53_260 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_260 : Upper (oddPrimorial 55) 260 104 :=
  upper_step 54 257 260 104 0
    (by decide) prime_54 upper_54_260 (lower_trivial (oddPrimorial 54) 1)

theorem upper_4_253 : Upper (oddPrimorial 4) 253 117 :=
  upper_base 253 21 wheel_upper_43

theorem upper_5_253 : Upper (oddPrimorial 5) 253 108 :=
  upper_step 4 11 253 117 9
    (by decide) prime_4 upper_4_253 lower_4_23

theorem upper_6_253 : Upper (oddPrimorial 6) 253 103 :=
  upper_step 5 13 253 108 5
    (by decide) prime_5 upper_5_253 lower_5_19

theorem upper_7_253 : Upper (oddPrimorial 7) 253 102 :=
  upper_step 6 17 253 103 1
    (by decide) prime_6 upper_6_253 lower_6_14

theorem upper_8_253 : Upper (oddPrimorial 8) 253 102 :=
  upper_step 7 19 253 102 0
    (by decide) prime_7 upper_7_253 (lower_trivial (oddPrimorial 7) 13)

theorem upper_9_253 : Upper (oddPrimorial 9) 253 102 :=
  upper_step 8 23 253 102 0
    (by decide) prime_8 upper_8_253 (lower_trivial (oddPrimorial 8) 11)

theorem upper_10_253 : Upper (oddPrimorial 10) 253 102 :=
  upper_step 9 29 253 102 0
    (by decide) prime_9 upper_9_253 (lower_trivial (oddPrimorial 9) 8)

theorem upper_11_253 : Upper (oddPrimorial 11) 253 102 :=
  upper_step 10 31 253 102 0
    (by decide) prime_10 upper_10_253 (lower_trivial (oddPrimorial 10) 8)

theorem upper_12_253 : Upper (oddPrimorial 12) 253 102 :=
  upper_step 11 37 253 102 0
    (by decide) prime_11 upper_11_253 (lower_trivial (oddPrimorial 11) 6)

theorem upper_13_253 : Upper (oddPrimorial 13) 253 102 :=
  upper_step 12 41 253 102 0
    (by decide) prime_12 upper_12_253 (lower_trivial (oddPrimorial 12) 6)

theorem upper_14_253 : Upper (oddPrimorial 14) 253 102 :=
  upper_step 13 43 253 102 0
    (by decide) prime_13 upper_13_253 (lower_trivial (oddPrimorial 13) 5)

theorem upper_15_253 : Upper (oddPrimorial 15) 253 102 :=
  upper_step 14 47 253 102 0
    (by decide) prime_14 upper_14_253 (lower_trivial (oddPrimorial 14) 5)

theorem upper_16_253 : Upper (oddPrimorial 16) 253 102 :=
  upper_step 15 53 253 102 0
    (by decide) prime_15 upper_15_253 (lower_trivial (oddPrimorial 15) 4)

theorem upper_17_253 : Upper (oddPrimorial 17) 253 102 :=
  upper_step 16 59 253 102 0
    (by decide) prime_16 upper_16_253 (lower_trivial (oddPrimorial 16) 4)

theorem upper_18_253 : Upper (oddPrimorial 18) 253 102 :=
  upper_step 17 61 253 102 0
    (by decide) prime_17 upper_17_253 (lower_trivial (oddPrimorial 17) 4)

theorem upper_19_253 : Upper (oddPrimorial 19) 253 102 :=
  upper_step 18 67 253 102 0
    (by decide) prime_18 upper_18_253 (lower_trivial (oddPrimorial 18) 3)

theorem upper_20_253 : Upper (oddPrimorial 20) 253 102 :=
  upper_step 19 71 253 102 0
    (by decide) prime_19 upper_19_253 (lower_trivial (oddPrimorial 19) 3)

theorem upper_21_253 : Upper (oddPrimorial 21) 253 102 :=
  upper_step 20 73 253 102 0
    (by decide) prime_20 upper_20_253 (lower_trivial (oddPrimorial 20) 3)

theorem upper_22_253 : Upper (oddPrimorial 22) 253 102 :=
  upper_step 21 79 253 102 0
    (by decide) prime_21 upper_21_253 (lower_trivial (oddPrimorial 21) 3)

theorem upper_23_253 : Upper (oddPrimorial 23) 253 102 :=
  upper_step 22 83 253 102 0
    (by decide) prime_22 upper_22_253 (lower_trivial (oddPrimorial 22) 3)

theorem upper_24_253 : Upper (oddPrimorial 24) 253 102 :=
  upper_step 23 89 253 102 0
    (by decide) prime_23 upper_23_253 (lower_trivial (oddPrimorial 23) 2)

theorem upper_25_253 : Upper (oddPrimorial 25) 253 102 :=
  upper_step 24 97 253 102 0
    (by decide) prime_24 upper_24_253 (lower_trivial (oddPrimorial 24) 2)

theorem upper_26_253 : Upper (oddPrimorial 26) 253 102 :=
  upper_step 25 101 253 102 0
    (by decide) prime_25 upper_25_253 (lower_trivial (oddPrimorial 25) 2)

theorem upper_27_253 : Upper (oddPrimorial 27) 253 102 :=
  upper_step 26 103 253 102 0
    (by decide) prime_26 upper_26_253 (lower_trivial (oddPrimorial 26) 2)

theorem upper_28_253 : Upper (oddPrimorial 28) 253 102 :=
  upper_step 27 107 253 102 0
    (by decide) prime_27 upper_27_253 (lower_trivial (oddPrimorial 27) 2)

theorem upper_29_253 : Upper (oddPrimorial 29) 253 102 :=
  upper_step 28 109 253 102 0
    (by decide) prime_28 upper_28_253 (lower_trivial (oddPrimorial 28) 2)

theorem upper_30_253 : Upper (oddPrimorial 30) 253 102 :=
  upper_step 29 113 253 102 0
    (by decide) prime_29 upper_29_253 (lower_trivial (oddPrimorial 29) 2)

theorem upper_31_253 : Upper (oddPrimorial 31) 253 102 :=
  upper_step 30 127 253 102 0
    (by decide) prime_30 upper_30_253 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_253 : Upper (oddPrimorial 32) 253 102 :=
  upper_step 31 131 253 102 0
    (by decide) prime_31 upper_31_253 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_253 : Upper (oddPrimorial 33) 253 102 :=
  upper_step 32 137 253 102 0
    (by decide) prime_32 upper_32_253 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_253 : Upper (oddPrimorial 34) 253 102 :=
  upper_step 33 139 253 102 0
    (by decide) prime_33 upper_33_253 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_253 : Upper (oddPrimorial 35) 253 102 :=
  upper_step 34 149 253 102 0
    (by decide) prime_34 upper_34_253 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_253 : Upper (oddPrimorial 36) 253 102 :=
  upper_step 35 151 253 102 0
    (by decide) prime_35 upper_35_253 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_253 : Upper (oddPrimorial 37) 253 102 :=
  upper_step 36 157 253 102 0
    (by decide) prime_36 upper_36_253 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_253 : Upper (oddPrimorial 38) 253 102 :=
  upper_step 37 163 253 102 0
    (by decide) prime_37 upper_37_253 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_253 : Upper (oddPrimorial 39) 253 102 :=
  upper_step 38 167 253 102 0
    (by decide) prime_38 upper_38_253 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_253 : Upper (oddPrimorial 40) 253 102 :=
  upper_step 39 173 253 102 0
    (by decide) prime_39 upper_39_253 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_253 : Upper (oddPrimorial 41) 253 102 :=
  upper_step 40 179 253 102 0
    (by decide) prime_40 upper_40_253 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_253 : Upper (oddPrimorial 42) 253 102 :=
  upper_step 41 181 253 102 0
    (by decide) prime_41 upper_41_253 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_253 : Upper (oddPrimorial 43) 253 102 :=
  upper_step 42 191 253 102 0
    (by decide) prime_42 upper_42_253 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_253 : Upper (oddPrimorial 44) 253 102 :=
  upper_step 43 193 253 102 0
    (by decide) prime_43 upper_43_253 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_253 : Upper (oddPrimorial 45) 253 102 :=
  upper_step 44 197 253 102 0
    (by decide) prime_44 upper_44_253 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_253 : Upper (oddPrimorial 46) 253 102 :=
  upper_step 45 199 253 102 0
    (by decide) prime_45 upper_45_253 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_253 : Upper (oddPrimorial 47) 253 102 :=
  upper_step 46 211 253 102 0
    (by decide) prime_46 upper_46_253 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_253 : Upper (oddPrimorial 48) 253 102 :=
  upper_step 47 223 253 102 0
    (by decide) prime_47 upper_47_253 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_253 : Upper (oddPrimorial 49) 253 102 :=
  upper_step 48 227 253 102 0
    (by decide) prime_48 upper_48_253 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_253 : Upper (oddPrimorial 50) 253 102 :=
  upper_step 49 229 253 102 0
    (by decide) prime_49 upper_49_253 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_253 : Upper (oddPrimorial 51) 253 102 :=
  upper_step 50 233 253 102 0
    (by decide) prime_50 upper_50_253 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_253 : Upper (oddPrimorial 52) 253 102 :=
  upper_step 51 239 253 102 0
    (by decide) prime_51 upper_51_253 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_253 : Upper (oddPrimorial 53) 253 102 :=
  upper_step 52 241 253 102 0
    (by decide) prime_52 upper_52_253 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_253 : Upper (oddPrimorial 54) 253 102 :=
  upper_step 53 251 253 102 0
    (by decide) prime_53 upper_53_253 (lower_trivial (oddPrimorial 53) 1)

theorem upper_4_247 : Upper (oddPrimorial 4) 247 115 :=
  upper_base 247 19 wheel_upper_37

theorem upper_5_247 : Upper (oddPrimorial 5) 247 106 :=
  upper_step 4 11 247 115 9
    (by decide) prime_4 upper_4_247 lower_4_22

theorem upper_6_247 : Upper (oddPrimorial 6) 247 101 :=
  upper_step 5 13 247 106 5
    (by decide) prime_5 upper_5_247 lower_5_19

theorem upper_7_247 : Upper (oddPrimorial 7) 247 100 :=
  upper_step 6 17 247 101 1
    (by decide) prime_6 upper_6_247 lower_6_14

theorem upper_8_247 : Upper (oddPrimorial 8) 247 100 :=
  upper_step 7 19 247 100 0
    (by decide) prime_7 upper_7_247 (lower_trivial (oddPrimorial 7) 13)

theorem upper_9_247 : Upper (oddPrimorial 9) 247 100 :=
  upper_step 8 23 247 100 0
    (by decide) prime_8 upper_8_247 (lower_trivial (oddPrimorial 8) 10)

theorem upper_10_247 : Upper (oddPrimorial 10) 247 100 :=
  upper_step 9 29 247 100 0
    (by decide) prime_9 upper_9_247 (lower_trivial (oddPrimorial 9) 8)

theorem upper_11_247 : Upper (oddPrimorial 11) 247 100 :=
  upper_step 10 31 247 100 0
    (by decide) prime_10 upper_10_247 (lower_trivial (oddPrimorial 10) 7)

theorem upper_12_247 : Upper (oddPrimorial 12) 247 100 :=
  upper_step 11 37 247 100 0
    (by decide) prime_11 upper_11_247 (lower_trivial (oddPrimorial 11) 6)

theorem upper_13_247 : Upper (oddPrimorial 13) 247 100 :=
  upper_step 12 41 247 100 0
    (by decide) prime_12 upper_12_247 (lower_trivial (oddPrimorial 12) 6)

theorem upper_14_247 : Upper (oddPrimorial 14) 247 100 :=
  upper_step 13 43 247 100 0
    (by decide) prime_13 upper_13_247 (lower_trivial (oddPrimorial 13) 5)

theorem upper_15_247 : Upper (oddPrimorial 15) 247 100 :=
  upper_step 14 47 247 100 0
    (by decide) prime_14 upper_14_247 (lower_trivial (oddPrimorial 14) 5)

theorem upper_16_247 : Upper (oddPrimorial 16) 247 100 :=
  upper_step 15 53 247 100 0
    (by decide) prime_15 upper_15_247 (lower_trivial (oddPrimorial 15) 4)

theorem upper_17_247 : Upper (oddPrimorial 17) 247 100 :=
  upper_step 16 59 247 100 0
    (by decide) prime_16 upper_16_247 (lower_trivial (oddPrimorial 16) 4)

theorem upper_18_247 : Upper (oddPrimorial 18) 247 100 :=
  upper_step 17 61 247 100 0
    (by decide) prime_17 upper_17_247 (lower_trivial (oddPrimorial 17) 4)

theorem upper_19_247 : Upper (oddPrimorial 19) 247 100 :=
  upper_step 18 67 247 100 0
    (by decide) prime_18 upper_18_247 (lower_trivial (oddPrimorial 18) 3)

theorem upper_20_247 : Upper (oddPrimorial 20) 247 100 :=
  upper_step 19 71 247 100 0
    (by decide) prime_19 upper_19_247 (lower_trivial (oddPrimorial 19) 3)

theorem upper_21_247 : Upper (oddPrimorial 21) 247 100 :=
  upper_step 20 73 247 100 0
    (by decide) prime_20 upper_20_247 (lower_trivial (oddPrimorial 20) 3)

theorem upper_22_247 : Upper (oddPrimorial 22) 247 100 :=
  upper_step 21 79 247 100 0
    (by decide) prime_21 upper_21_247 (lower_trivial (oddPrimorial 21) 3)

theorem upper_23_247 : Upper (oddPrimorial 23) 247 100 :=
  upper_step 22 83 247 100 0
    (by decide) prime_22 upper_22_247 (lower_trivial (oddPrimorial 22) 2)

theorem upper_24_247 : Upper (oddPrimorial 24) 247 100 :=
  upper_step 23 89 247 100 0
    (by decide) prime_23 upper_23_247 (lower_trivial (oddPrimorial 23) 2)

theorem upper_25_247 : Upper (oddPrimorial 25) 247 100 :=
  upper_step 24 97 247 100 0
    (by decide) prime_24 upper_24_247 (lower_trivial (oddPrimorial 24) 2)

theorem upper_26_247 : Upper (oddPrimorial 26) 247 100 :=
  upper_step 25 101 247 100 0
    (by decide) prime_25 upper_25_247 (lower_trivial (oddPrimorial 25) 2)

theorem upper_27_247 : Upper (oddPrimorial 27) 247 100 :=
  upper_step 26 103 247 100 0
    (by decide) prime_26 upper_26_247 (lower_trivial (oddPrimorial 26) 2)

theorem upper_28_247 : Upper (oddPrimorial 28) 247 100 :=
  upper_step 27 107 247 100 0
    (by decide) prime_27 upper_27_247 (lower_trivial (oddPrimorial 27) 2)

theorem upper_29_247 : Upper (oddPrimorial 29) 247 100 :=
  upper_step 28 109 247 100 0
    (by decide) prime_28 upper_28_247 (lower_trivial (oddPrimorial 28) 2)

theorem upper_30_247 : Upper (oddPrimorial 30) 247 100 :=
  upper_step 29 113 247 100 0
    (by decide) prime_29 upper_29_247 (lower_trivial (oddPrimorial 29) 2)

theorem upper_31_247 : Upper (oddPrimorial 31) 247 100 :=
  upper_step 30 127 247 100 0
    (by decide) prime_30 upper_30_247 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_247 : Upper (oddPrimorial 32) 247 100 :=
  upper_step 31 131 247 100 0
    (by decide) prime_31 upper_31_247 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_247 : Upper (oddPrimorial 33) 247 100 :=
  upper_step 32 137 247 100 0
    (by decide) prime_32 upper_32_247 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_247 : Upper (oddPrimorial 34) 247 100 :=
  upper_step 33 139 247 100 0
    (by decide) prime_33 upper_33_247 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_247 : Upper (oddPrimorial 35) 247 100 :=
  upper_step 34 149 247 100 0
    (by decide) prime_34 upper_34_247 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_247 : Upper (oddPrimorial 36) 247 100 :=
  upper_step 35 151 247 100 0
    (by decide) prime_35 upper_35_247 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_247 : Upper (oddPrimorial 37) 247 100 :=
  upper_step 36 157 247 100 0
    (by decide) prime_36 upper_36_247 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_247 : Upper (oddPrimorial 38) 247 100 :=
  upper_step 37 163 247 100 0
    (by decide) prime_37 upper_37_247 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_247 : Upper (oddPrimorial 39) 247 100 :=
  upper_step 38 167 247 100 0
    (by decide) prime_38 upper_38_247 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_247 : Upper (oddPrimorial 40) 247 100 :=
  upper_step 39 173 247 100 0
    (by decide) prime_39 upper_39_247 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_247 : Upper (oddPrimorial 41) 247 100 :=
  upper_step 40 179 247 100 0
    (by decide) prime_40 upper_40_247 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_247 : Upper (oddPrimorial 42) 247 100 :=
  upper_step 41 181 247 100 0
    (by decide) prime_41 upper_41_247 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_247 : Upper (oddPrimorial 43) 247 100 :=
  upper_step 42 191 247 100 0
    (by decide) prime_42 upper_42_247 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_247 : Upper (oddPrimorial 44) 247 100 :=
  upper_step 43 193 247 100 0
    (by decide) prime_43 upper_43_247 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_247 : Upper (oddPrimorial 45) 247 100 :=
  upper_step 44 197 247 100 0
    (by decide) prime_44 upper_44_247 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_247 : Upper (oddPrimorial 46) 247 100 :=
  upper_step 45 199 247 100 0
    (by decide) prime_45 upper_45_247 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_247 : Upper (oddPrimorial 47) 247 100 :=
  upper_step 46 211 247 100 0
    (by decide) prime_46 upper_46_247 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_247 : Upper (oddPrimorial 48) 247 100 :=
  upper_step 47 223 247 100 0
    (by decide) prime_47 upper_47_247 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_247 : Upper (oddPrimorial 49) 247 100 :=
  upper_step 48 227 247 100 0
    (by decide) prime_48 upper_48_247 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_247 : Upper (oddPrimorial 50) 247 100 :=
  upper_step 49 229 247 100 0
    (by decide) prime_49 upper_49_247 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_247 : Upper (oddPrimorial 51) 247 100 :=
  upper_step 50 233 247 100 0
    (by decide) prime_50 upper_50_247 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_247 : Upper (oddPrimorial 52) 247 100 :=
  upper_step 51 239 247 100 0
    (by decide) prime_51 upper_51_247 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_247 : Upper (oddPrimorial 53) 247 100 :=
  upper_step 52 241 247 100 0
    (by decide) prime_52 upper_52_247 (lower_trivial (oddPrimorial 52) 1)

theorem upper_4_239 : Upper (oddPrimorial 4) 239 111 :=
  upper_base 239 15 wheel_upper_29

theorem upper_5_239 : Upper (oddPrimorial 5) 239 103 :=
  upper_step 4 11 239 111 8
    (by decide) prime_4 upper_4_239 lower_4_21

theorem upper_6_239 : Upper (oddPrimorial 6) 239 98 :=
  upper_step 5 13 239 103 5
    (by decide) prime_5 upper_5_239 lower_5_18

theorem upper_7_239 : Upper (oddPrimorial 7) 239 97 :=
  upper_step 6 17 239 98 1
    (by decide) prime_6 upper_6_239 lower_6_14

theorem upper_8_239 : Upper (oddPrimorial 8) 239 97 :=
  upper_step 7 19 239 97 0
    (by decide) prime_7 upper_7_239 (lower_trivial (oddPrimorial 7) 12)

theorem upper_9_239 : Upper (oddPrimorial 9) 239 97 :=
  upper_step 8 23 239 97 0
    (by decide) prime_8 upper_8_239 (lower_trivial (oddPrimorial 8) 10)

theorem upper_10_239 : Upper (oddPrimorial 10) 239 97 :=
  upper_step 9 29 239 97 0
    (by decide) prime_9 upper_9_239 (lower_trivial (oddPrimorial 9) 8)

theorem upper_11_239 : Upper (oddPrimorial 11) 239 97 :=
  upper_step 10 31 239 97 0
    (by decide) prime_10 upper_10_239 (lower_trivial (oddPrimorial 10) 7)

theorem upper_12_239 : Upper (oddPrimorial 12) 239 97 :=
  upper_step 11 37 239 97 0
    (by decide) prime_11 upper_11_239 (lower_trivial (oddPrimorial 11) 6)

theorem upper_13_239 : Upper (oddPrimorial 13) 239 97 :=
  upper_step 12 41 239 97 0
    (by decide) prime_12 upper_12_239 (lower_trivial (oddPrimorial 12) 5)

theorem upper_14_239 : Upper (oddPrimorial 14) 239 97 :=
  upper_step 13 43 239 97 0
    (by decide) prime_13 upper_13_239 (lower_trivial (oddPrimorial 13) 5)

theorem upper_15_239 : Upper (oddPrimorial 15) 239 97 :=
  upper_step 14 47 239 97 0
    (by decide) prime_14 upper_14_239 (lower_trivial (oddPrimorial 14) 5)

theorem upper_16_239 : Upper (oddPrimorial 16) 239 97 :=
  upper_step 15 53 239 97 0
    (by decide) prime_15 upper_15_239 (lower_trivial (oddPrimorial 15) 4)

theorem upper_17_239 : Upper (oddPrimorial 17) 239 97 :=
  upper_step 16 59 239 97 0
    (by decide) prime_16 upper_16_239 (lower_trivial (oddPrimorial 16) 4)

theorem upper_18_239 : Upper (oddPrimorial 18) 239 97 :=
  upper_step 17 61 239 97 0
    (by decide) prime_17 upper_17_239 (lower_trivial (oddPrimorial 17) 3)

theorem upper_19_239 : Upper (oddPrimorial 19) 239 97 :=
  upper_step 18 67 239 97 0
    (by decide) prime_18 upper_18_239 (lower_trivial (oddPrimorial 18) 3)

theorem upper_20_239 : Upper (oddPrimorial 20) 239 97 :=
  upper_step 19 71 239 97 0
    (by decide) prime_19 upper_19_239 (lower_trivial (oddPrimorial 19) 3)

theorem upper_21_239 : Upper (oddPrimorial 21) 239 97 :=
  upper_step 20 73 239 97 0
    (by decide) prime_20 upper_20_239 (lower_trivial (oddPrimorial 20) 3)

theorem upper_22_239 : Upper (oddPrimorial 22) 239 97 :=
  upper_step 21 79 239 97 0
    (by decide) prime_21 upper_21_239 (lower_trivial (oddPrimorial 21) 3)

theorem upper_23_239 : Upper (oddPrimorial 23) 239 97 :=
  upper_step 22 83 239 97 0
    (by decide) prime_22 upper_22_239 (lower_trivial (oddPrimorial 22) 2)

theorem upper_24_239 : Upper (oddPrimorial 24) 239 97 :=
  upper_step 23 89 239 97 0
    (by decide) prime_23 upper_23_239 (lower_trivial (oddPrimorial 23) 2)

theorem upper_25_239 : Upper (oddPrimorial 25) 239 97 :=
  upper_step 24 97 239 97 0
    (by decide) prime_24 upper_24_239 (lower_trivial (oddPrimorial 24) 2)

theorem upper_26_239 : Upper (oddPrimorial 26) 239 97 :=
  upper_step 25 101 239 97 0
    (by decide) prime_25 upper_25_239 (lower_trivial (oddPrimorial 25) 2)

theorem upper_27_239 : Upper (oddPrimorial 27) 239 97 :=
  upper_step 26 103 239 97 0
    (by decide) prime_26 upper_26_239 (lower_trivial (oddPrimorial 26) 2)

theorem upper_28_239 : Upper (oddPrimorial 28) 239 97 :=
  upper_step 27 107 239 97 0
    (by decide) prime_27 upper_27_239 (lower_trivial (oddPrimorial 27) 2)

theorem upper_29_239 : Upper (oddPrimorial 29) 239 97 :=
  upper_step 28 109 239 97 0
    (by decide) prime_28 upper_28_239 (lower_trivial (oddPrimorial 28) 2)

theorem upper_30_239 : Upper (oddPrimorial 30) 239 97 :=
  upper_step 29 113 239 97 0
    (by decide) prime_29 upper_29_239 (lower_trivial (oddPrimorial 29) 2)

theorem upper_31_239 : Upper (oddPrimorial 31) 239 97 :=
  upper_step 30 127 239 97 0
    (by decide) prime_30 upper_30_239 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_239 : Upper (oddPrimorial 32) 239 97 :=
  upper_step 31 131 239 97 0
    (by decide) prime_31 upper_31_239 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_239 : Upper (oddPrimorial 33) 239 97 :=
  upper_step 32 137 239 97 0
    (by decide) prime_32 upper_32_239 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_239 : Upper (oddPrimorial 34) 239 97 :=
  upper_step 33 139 239 97 0
    (by decide) prime_33 upper_33_239 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_239 : Upper (oddPrimorial 35) 239 97 :=
  upper_step 34 149 239 97 0
    (by decide) prime_34 upper_34_239 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_239 : Upper (oddPrimorial 36) 239 97 :=
  upper_step 35 151 239 97 0
    (by decide) prime_35 upper_35_239 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_239 : Upper (oddPrimorial 37) 239 97 :=
  upper_step 36 157 239 97 0
    (by decide) prime_36 upper_36_239 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_239 : Upper (oddPrimorial 38) 239 97 :=
  upper_step 37 163 239 97 0
    (by decide) prime_37 upper_37_239 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_239 : Upper (oddPrimorial 39) 239 97 :=
  upper_step 38 167 239 97 0
    (by decide) prime_38 upper_38_239 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_239 : Upper (oddPrimorial 40) 239 97 :=
  upper_step 39 173 239 97 0
    (by decide) prime_39 upper_39_239 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_239 : Upper (oddPrimorial 41) 239 97 :=
  upper_step 40 179 239 97 0
    (by decide) prime_40 upper_40_239 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_239 : Upper (oddPrimorial 42) 239 97 :=
  upper_step 41 181 239 97 0
    (by decide) prime_41 upper_41_239 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_239 : Upper (oddPrimorial 43) 239 97 :=
  upper_step 42 191 239 97 0
    (by decide) prime_42 upper_42_239 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_239 : Upper (oddPrimorial 44) 239 97 :=
  upper_step 43 193 239 97 0
    (by decide) prime_43 upper_43_239 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_239 : Upper (oddPrimorial 45) 239 97 :=
  upper_step 44 197 239 97 0
    (by decide) prime_44 upper_44_239 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_239 : Upper (oddPrimorial 46) 239 97 :=
  upper_step 45 199 239 97 0
    (by decide) prime_45 upper_45_239 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_239 : Upper (oddPrimorial 47) 239 97 :=
  upper_step 46 211 239 97 0
    (by decide) prime_46 upper_46_239 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_239 : Upper (oddPrimorial 48) 239 97 :=
  upper_step 47 223 239 97 0
    (by decide) prime_47 upper_47_239 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_239 : Upper (oddPrimorial 49) 239 97 :=
  upper_step 48 227 239 97 0
    (by decide) prime_48 upper_48_239 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_239 : Upper (oddPrimorial 50) 239 97 :=
  upper_step 49 229 239 97 0
    (by decide) prime_49 upper_49_239 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_239 : Upper (oddPrimorial 51) 239 97 :=
  upper_step 50 233 239 97 0
    (by decide) prime_50 upper_50_239 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_239 : Upper (oddPrimorial 52) 239 97 :=
  upper_step 51 239 239 97 0
    (by decide) prime_51 upper_51_239 (lower_trivial (oddPrimorial 51) 1)

theorem lower_4_206 : Lower (oddPrimorial 4) 206 93 :=
  lower_base 206 45 wheel_lower_101

theorem lower_5_206 : Lower (oddPrimorial 5) 206 82 :=
  lower_step 4 11 206 93 11
    (by decide) prime_4 lower_4_206 upper_4_19

theorem lower_6_206 : Lower (oddPrimorial 6) 206 73 :=
  lower_step 5 13 206 82 9
    (by decide) prime_5 lower_5_206 upper_5_16

theorem lower_7_206 : Lower (oddPrimorial 7) 206 66 :=
  lower_step 6 17 206 73 7
    (by decide) prime_6 lower_6_206 upper_6_13

theorem lower_8_206 : Lower (oddPrimorial 8) 206 59 :=
  lower_step 7 19 206 66 7
    (by decide) prime_7 lower_7_206 (upper_divisor_mono (oddPrimorial_dvd (show 5 ≤ 7 by decide)) upper_5_11)

theorem upper_4_206 : Upper (oddPrimorial 4) 206 96 :=
  upper_base 206 48 wheel_upper_101

theorem upper_5_206 : Upper (oddPrimorial 5) 206 89 :=
  upper_step 4 11 206 96 7
    (by decide) prime_4 upper_4_206 lower_4_18

theorem upper_6_206 : Upper (oddPrimorial 6) 206 85 :=
  upper_step 5 13 206 89 4
    (by decide) prime_5 upper_5_206 lower_5_15

theorem upper_7_206 : Upper (oddPrimorial 7) 206 84 :=
  upper_step 6 17 206 85 1
    (by decide) prime_6 upper_6_206 lower_6_12

theorem upper_8_206 : Upper (oddPrimorial 8) 206 84 :=
  upper_step 7 19 206 84 0
    (by decide) prime_7 upper_7_206 (lower_trivial (oddPrimorial 7) 10)

theorem upper_9_206 : Upper (oddPrimorial 9) 206 84 :=
  upper_step 8 23 206 84 0
    (by decide) prime_8 upper_8_206 (lower_trivial (oddPrimorial 8) 8)

theorem upper_10_206 : Upper (oddPrimorial 10) 206 84 :=
  upper_step 9 29 206 84 0
    (by decide) prime_9 upper_9_206 (lower_trivial (oddPrimorial 9) 7)

theorem upper_11_206 : Upper (oddPrimorial 11) 206 84 :=
  upper_step 10 31 206 84 0
    (by decide) prime_10 upper_10_206 (lower_trivial (oddPrimorial 10) 6)

theorem upper_12_206 : Upper (oddPrimorial 12) 206 84 :=
  upper_step 11 37 206 84 0
    (by decide) prime_11 upper_11_206 (lower_trivial (oddPrimorial 11) 5)

theorem upper_13_206 : Upper (oddPrimorial 13) 206 84 :=
  upper_step 12 41 206 84 0
    (by decide) prime_12 upper_12_206 (lower_trivial (oddPrimorial 12) 5)

theorem upper_14_206 : Upper (oddPrimorial 14) 206 84 :=
  upper_step 13 43 206 84 0
    (by decide) prime_13 upper_13_206 (lower_trivial (oddPrimorial 13) 4)

theorem upper_15_206 : Upper (oddPrimorial 15) 206 84 :=
  upper_step 14 47 206 84 0
    (by decide) prime_14 upper_14_206 (lower_trivial (oddPrimorial 14) 4)

theorem upper_16_206 : Upper (oddPrimorial 16) 206 84 :=
  upper_step 15 53 206 84 0
    (by decide) prime_15 upper_15_206 (lower_trivial (oddPrimorial 15) 3)

theorem upper_17_206 : Upper (oddPrimorial 17) 206 84 :=
  upper_step 16 59 206 84 0
    (by decide) prime_16 upper_16_206 (lower_trivial (oddPrimorial 16) 3)

theorem upper_18_206 : Upper (oddPrimorial 18) 206 84 :=
  upper_step 17 61 206 84 0
    (by decide) prime_17 upper_17_206 (lower_trivial (oddPrimorial 17) 3)

theorem upper_19_206 : Upper (oddPrimorial 19) 206 84 :=
  upper_step 18 67 206 84 0
    (by decide) prime_18 upper_18_206 (lower_trivial (oddPrimorial 18) 3)

theorem upper_20_206 : Upper (oddPrimorial 20) 206 84 :=
  upper_step 19 71 206 84 0
    (by decide) prime_19 upper_19_206 (lower_trivial (oddPrimorial 19) 2)

theorem upper_21_206 : Upper (oddPrimorial 21) 206 84 :=
  upper_step 20 73 206 84 0
    (by decide) prime_20 upper_20_206 (lower_trivial (oddPrimorial 20) 2)

theorem upper_22_206 : Upper (oddPrimorial 22) 206 84 :=
  upper_step 21 79 206 84 0
    (by decide) prime_21 upper_21_206 (lower_trivial (oddPrimorial 21) 2)

theorem upper_23_206 : Upper (oddPrimorial 23) 206 84 :=
  upper_step 22 83 206 84 0
    (by decide) prime_22 upper_22_206 (lower_trivial (oddPrimorial 22) 2)

theorem upper_24_206 : Upper (oddPrimorial 24) 206 84 :=
  upper_step 23 89 206 84 0
    (by decide) prime_23 upper_23_206 (lower_trivial (oddPrimorial 23) 2)

theorem upper_25_206 : Upper (oddPrimorial 25) 206 84 :=
  upper_step 24 97 206 84 0
    (by decide) prime_24 upper_24_206 (lower_trivial (oddPrimorial 24) 2)

theorem upper_26_206 : Upper (oddPrimorial 26) 206 84 :=
  upper_step 25 101 206 84 0
    (by decide) prime_25 upper_25_206 (lower_trivial (oddPrimorial 25) 2)

theorem upper_27_206 : Upper (oddPrimorial 27) 206 84 :=
  upper_step 26 103 206 84 0
    (by decide) prime_26 upper_26_206 (lower_trivial (oddPrimorial 26) 2)

theorem upper_28_206 : Upper (oddPrimorial 28) 206 84 :=
  upper_step 27 107 206 84 0
    (by decide) prime_27 upper_27_206 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_206 : Upper (oddPrimorial 29) 206 84 :=
  upper_step 28 109 206 84 0
    (by decide) prime_28 upper_28_206 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_206 : Upper (oddPrimorial 30) 206 84 :=
  upper_step 29 113 206 84 0
    (by decide) prime_29 upper_29_206 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_206 : Upper (oddPrimorial 31) 206 84 :=
  upper_step 30 127 206 84 0
    (by decide) prime_30 upper_30_206 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_206 : Upper (oddPrimorial 32) 206 84 :=
  upper_step 31 131 206 84 0
    (by decide) prime_31 upper_31_206 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_206 : Upper (oddPrimorial 33) 206 84 :=
  upper_step 32 137 206 84 0
    (by decide) prime_32 upper_32_206 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_206 : Upper (oddPrimorial 34) 206 84 :=
  upper_step 33 139 206 84 0
    (by decide) prime_33 upper_33_206 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_206 : Upper (oddPrimorial 35) 206 84 :=
  upper_step 34 149 206 84 0
    (by decide) prime_34 upper_34_206 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_206 : Upper (oddPrimorial 36) 206 84 :=
  upper_step 35 151 206 84 0
    (by decide) prime_35 upper_35_206 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_206 : Upper (oddPrimorial 37) 206 84 :=
  upper_step 36 157 206 84 0
    (by decide) prime_36 upper_36_206 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_206 : Upper (oddPrimorial 38) 206 84 :=
  upper_step 37 163 206 84 0
    (by decide) prime_37 upper_37_206 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_206 : Upper (oddPrimorial 39) 206 84 :=
  upper_step 38 167 206 84 0
    (by decide) prime_38 upper_38_206 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_206 : Upper (oddPrimorial 40) 206 84 :=
  upper_step 39 173 206 84 0
    (by decide) prime_39 upper_39_206 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_206 : Upper (oddPrimorial 41) 206 84 :=
  upper_step 40 179 206 84 0
    (by decide) prime_40 upper_40_206 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_206 : Upper (oddPrimorial 42) 206 84 :=
  upper_step 41 181 206 84 0
    (by decide) prime_41 upper_41_206 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_206 : Upper (oddPrimorial 43) 206 84 :=
  upper_step 42 191 206 84 0
    (by decide) prime_42 upper_42_206 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_206 : Upper (oddPrimorial 44) 206 84 :=
  upper_step 43 193 206 84 0
    (by decide) prime_43 upper_43_206 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_206 : Upper (oddPrimorial 45) 206 84 :=
  upper_step 44 197 206 84 0
    (by decide) prime_44 upper_44_206 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_206 : Upper (oddPrimorial 46) 206 84 :=
  upper_step 45 199 206 84 0
    (by decide) prime_45 upper_45_206 (lower_trivial (oddPrimorial 45) 1)

theorem lower_4_199 : Lower (oddPrimorial 4) 199 89 :=
  lower_base 199 41 wheel_lower_94

theorem lower_5_199 : Lower (oddPrimorial 5) 199 78 :=
  lower_step 4 11 199 89 11
    (by decide) prime_4 lower_4_199 upper_4_19

theorem lower_6_199 : Lower (oddPrimorial 6) 199 69 :=
  lower_step 5 13 199 78 9
    (by decide) prime_5 lower_5_199 upper_5_16

theorem lower_7_199 : Lower (oddPrimorial 7) 199 62 :=
  lower_step 6 17 199 69 7
    (by decide) prime_6 lower_6_199 (upper_divisor_mono (oddPrimorial_dvd (show 5 ≤ 6 by decide)) upper_5_12)

theorem upper_4_199 : Upper (oddPrimorial 4) 199 93 :=
  upper_base 199 45 wheel_upper_94

theorem upper_5_199 : Upper (oddPrimorial 5) 199 86 :=
  upper_step 4 11 199 93 7
    (by decide) prime_4 upper_4_199 lower_4_18

theorem upper_6_199 : Upper (oddPrimorial 6) 199 82 :=
  upper_step 5 13 199 86 4
    (by decide) prime_5 upper_5_199 lower_5_15

theorem upper_7_199 : Upper (oddPrimorial 7) 199 81 :=
  upper_step 6 17 199 82 1
    (by decide) prime_6 upper_6_199 lower_6_11

theorem upper_8_199 : Upper (oddPrimorial 8) 199 81 :=
  upper_step 7 19 199 81 0
    (by decide) prime_7 upper_7_199 (lower_trivial (oddPrimorial 7) 10)

theorem upper_9_199 : Upper (oddPrimorial 9) 199 81 :=
  upper_step 8 23 199 81 0
    (by decide) prime_8 upper_8_199 (lower_trivial (oddPrimorial 8) 8)

theorem upper_10_199 : Upper (oddPrimorial 10) 199 81 :=
  upper_step 9 29 199 81 0
    (by decide) prime_9 upper_9_199 (lower_trivial (oddPrimorial 9) 6)

theorem upper_11_199 : Upper (oddPrimorial 11) 199 81 :=
  upper_step 10 31 199 81 0
    (by decide) prime_10 upper_10_199 (lower_trivial (oddPrimorial 10) 6)

theorem upper_12_199 : Upper (oddPrimorial 12) 199 81 :=
  upper_step 11 37 199 81 0
    (by decide) prime_11 upper_11_199 (lower_trivial (oddPrimorial 11) 5)

theorem upper_13_199 : Upper (oddPrimorial 13) 199 81 :=
  upper_step 12 41 199 81 0
    (by decide) prime_12 upper_12_199 (lower_trivial (oddPrimorial 12) 4)

theorem upper_14_199 : Upper (oddPrimorial 14) 199 81 :=
  upper_step 13 43 199 81 0
    (by decide) prime_13 upper_13_199 (lower_trivial (oddPrimorial 13) 4)

theorem upper_15_199 : Upper (oddPrimorial 15) 199 81 :=
  upper_step 14 47 199 81 0
    (by decide) prime_14 upper_14_199 (lower_trivial (oddPrimorial 14) 4)

theorem upper_16_199 : Upper (oddPrimorial 16) 199 81 :=
  upper_step 15 53 199 81 0
    (by decide) prime_15 upper_15_199 (lower_trivial (oddPrimorial 15) 3)

theorem upper_17_199 : Upper (oddPrimorial 17) 199 81 :=
  upper_step 16 59 199 81 0
    (by decide) prime_16 upper_16_199 (lower_trivial (oddPrimorial 16) 3)

theorem upper_18_199 : Upper (oddPrimorial 18) 199 81 :=
  upper_step 17 61 199 81 0
    (by decide) prime_17 upper_17_199 (lower_trivial (oddPrimorial 17) 3)

theorem upper_19_199 : Upper (oddPrimorial 19) 199 81 :=
  upper_step 18 67 199 81 0
    (by decide) prime_18 upper_18_199 (lower_trivial (oddPrimorial 18) 2)

theorem upper_20_199 : Upper (oddPrimorial 20) 199 81 :=
  upper_step 19 71 199 81 0
    (by decide) prime_19 upper_19_199 (lower_trivial (oddPrimorial 19) 2)

theorem upper_21_199 : Upper (oddPrimorial 21) 199 81 :=
  upper_step 20 73 199 81 0
    (by decide) prime_20 upper_20_199 (lower_trivial (oddPrimorial 20) 2)

theorem upper_22_199 : Upper (oddPrimorial 22) 199 81 :=
  upper_step 21 79 199 81 0
    (by decide) prime_21 upper_21_199 (lower_trivial (oddPrimorial 21) 2)

theorem upper_23_199 : Upper (oddPrimorial 23) 199 81 :=
  upper_step 22 83 199 81 0
    (by decide) prime_22 upper_22_199 (lower_trivial (oddPrimorial 22) 2)

theorem upper_24_199 : Upper (oddPrimorial 24) 199 81 :=
  upper_step 23 89 199 81 0
    (by decide) prime_23 upper_23_199 (lower_trivial (oddPrimorial 23) 2)

theorem upper_25_199 : Upper (oddPrimorial 25) 199 81 :=
  upper_step 24 97 199 81 0
    (by decide) prime_24 upper_24_199 (lower_trivial (oddPrimorial 24) 2)

theorem upper_26_199 : Upper (oddPrimorial 26) 199 81 :=
  upper_step 25 101 199 81 0
    (by decide) prime_25 upper_25_199 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_199 : Upper (oddPrimorial 27) 199 81 :=
  upper_step 26 103 199 81 0
    (by decide) prime_26 upper_26_199 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_199 : Upper (oddPrimorial 28) 199 81 :=
  upper_step 27 107 199 81 0
    (by decide) prime_27 upper_27_199 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_199 : Upper (oddPrimorial 29) 199 81 :=
  upper_step 28 109 199 81 0
    (by decide) prime_28 upper_28_199 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_199 : Upper (oddPrimorial 30) 199 81 :=
  upper_step 29 113 199 81 0
    (by decide) prime_29 upper_29_199 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_199 : Upper (oddPrimorial 31) 199 81 :=
  upper_step 30 127 199 81 0
    (by decide) prime_30 upper_30_199 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_199 : Upper (oddPrimorial 32) 199 81 :=
  upper_step 31 131 199 81 0
    (by decide) prime_31 upper_31_199 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_199 : Upper (oddPrimorial 33) 199 81 :=
  upper_step 32 137 199 81 0
    (by decide) prime_32 upper_32_199 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_199 : Upper (oddPrimorial 34) 199 81 :=
  upper_step 33 139 199 81 0
    (by decide) prime_33 upper_33_199 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_199 : Upper (oddPrimorial 35) 199 81 :=
  upper_step 34 149 199 81 0
    (by decide) prime_34 upper_34_199 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_199 : Upper (oddPrimorial 36) 199 81 :=
  upper_step 35 151 199 81 0
    (by decide) prime_35 upper_35_199 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_199 : Upper (oddPrimorial 37) 199 81 :=
  upper_step 36 157 199 81 0
    (by decide) prime_36 upper_36_199 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_199 : Upper (oddPrimorial 38) 199 81 :=
  upper_step 37 163 199 81 0
    (by decide) prime_37 upper_37_199 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_199 : Upper (oddPrimorial 39) 199 81 :=
  upper_step 38 167 199 81 0
    (by decide) prime_38 upper_38_199 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_199 : Upper (oddPrimorial 40) 199 81 :=
  upper_step 39 173 199 81 0
    (by decide) prime_39 upper_39_199 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_199 : Upper (oddPrimorial 41) 199 81 :=
  upper_step 40 179 199 81 0
    (by decide) prime_40 upper_40_199 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_199 : Upper (oddPrimorial 42) 199 81 :=
  upper_step 41 181 199 81 0
    (by decide) prime_41 upper_41_199 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_199 : Upper (oddPrimorial 43) 199 81 :=
  upper_step 42 191 199 81 0
    (by decide) prime_42 upper_42_199 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_199 : Upper (oddPrimorial 44) 199 81 :=
  upper_step 43 193 199 81 0
    (by decide) prime_43 upper_43_199 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_199 : Upper (oddPrimorial 45) 199 81 :=
  upper_step 44 197 199 81 0
    (by decide) prime_44 upper_44_199 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_199 : Upper (oddPrimorial 46) 199 81 :=
  upper_step 45 199 199 81 0
    (by decide) prime_45 upper_45_199 (lower_trivial (oddPrimorial 45) 1)

theorem upper_4_232 : Upper (oddPrimorial 4) 232 108 :=
  upper_base 232 12 wheel_upper_22

theorem upper_5_232 : Upper (oddPrimorial 5) 232 100 :=
  upper_step 4 11 232 108 8
    (by decide) prime_4 upper_4_232 lower_4_21

theorem upper_6_232 : Upper (oddPrimorial 6) 232 96 :=
  upper_step 5 13 232 100 4
    (by decide) prime_5 upper_5_232 lower_5_17

theorem upper_7_232 : Upper (oddPrimorial 7) 232 95 :=
  upper_step 6 17 232 96 1
    (by decide) prime_6 upper_6_232 lower_6_13

theorem upper_8_232 : Upper (oddPrimorial 8) 232 95 :=
  upper_step 7 19 232 95 0
    (by decide) prime_7 upper_7_232 (lower_trivial (oddPrimorial 7) 12)

theorem upper_9_232 : Upper (oddPrimorial 9) 232 95 :=
  upper_step 8 23 232 95 0
    (by decide) prime_8 upper_8_232 (lower_trivial (oddPrimorial 8) 10)

theorem upper_10_232 : Upper (oddPrimorial 10) 232 95 :=
  upper_step 9 29 232 95 0
    (by decide) prime_9 upper_9_232 (lower_trivial (oddPrimorial 9) 8)

theorem upper_11_232 : Upper (oddPrimorial 11) 232 95 :=
  upper_step 10 31 232 95 0
    (by decide) prime_10 upper_10_232 (lower_trivial (oddPrimorial 10) 7)

theorem upper_12_232 : Upper (oddPrimorial 12) 232 95 :=
  upper_step 11 37 232 95 0
    (by decide) prime_11 upper_11_232 (lower_trivial (oddPrimorial 11) 6)

theorem upper_13_232 : Upper (oddPrimorial 13) 232 95 :=
  upper_step 12 41 232 95 0
    (by decide) prime_12 upper_12_232 (lower_trivial (oddPrimorial 12) 5)

theorem upper_14_232 : Upper (oddPrimorial 14) 232 95 :=
  upper_step 13 43 232 95 0
    (by decide) prime_13 upper_13_232 (lower_trivial (oddPrimorial 13) 5)

theorem upper_15_232 : Upper (oddPrimorial 15) 232 95 :=
  upper_step 14 47 232 95 0
    (by decide) prime_14 upper_14_232 (lower_trivial (oddPrimorial 14) 4)

theorem upper_16_232 : Upper (oddPrimorial 16) 232 95 :=
  upper_step 15 53 232 95 0
    (by decide) prime_15 upper_15_232 (lower_trivial (oddPrimorial 15) 4)

theorem upper_17_232 : Upper (oddPrimorial 17) 232 95 :=
  upper_step 16 59 232 95 0
    (by decide) prime_16 upper_16_232 (lower_trivial (oddPrimorial 16) 3)

theorem upper_18_232 : Upper (oddPrimorial 18) 232 95 :=
  upper_step 17 61 232 95 0
    (by decide) prime_17 upper_17_232 (lower_trivial (oddPrimorial 17) 3)

theorem upper_19_232 : Upper (oddPrimorial 19) 232 95 :=
  upper_step 18 67 232 95 0
    (by decide) prime_18 upper_18_232 (lower_trivial (oddPrimorial 18) 3)

theorem upper_20_232 : Upper (oddPrimorial 20) 232 95 :=
  upper_step 19 71 232 95 0
    (by decide) prime_19 upper_19_232 (lower_trivial (oddPrimorial 19) 3)

theorem upper_21_232 : Upper (oddPrimorial 21) 232 95 :=
  upper_step 20 73 232 95 0
    (by decide) prime_20 upper_20_232 (lower_trivial (oddPrimorial 20) 3)

theorem upper_22_232 : Upper (oddPrimorial 22) 232 95 :=
  upper_step 21 79 232 95 0
    (by decide) prime_21 upper_21_232 (lower_trivial (oddPrimorial 21) 2)

theorem upper_23_232 : Upper (oddPrimorial 23) 232 95 :=
  upper_step 22 83 232 95 0
    (by decide) prime_22 upper_22_232 (lower_trivial (oddPrimorial 22) 2)

theorem upper_24_232 : Upper (oddPrimorial 24) 232 95 :=
  upper_step 23 89 232 95 0
    (by decide) prime_23 upper_23_232 (lower_trivial (oddPrimorial 23) 2)

theorem upper_25_232 : Upper (oddPrimorial 25) 232 95 :=
  upper_step 24 97 232 95 0
    (by decide) prime_24 upper_24_232 (lower_trivial (oddPrimorial 24) 2)

theorem upper_26_232 : Upper (oddPrimorial 26) 232 95 :=
  upper_step 25 101 232 95 0
    (by decide) prime_25 upper_25_232 (lower_trivial (oddPrimorial 25) 2)

theorem upper_27_232 : Upper (oddPrimorial 27) 232 95 :=
  upper_step 26 103 232 95 0
    (by decide) prime_26 upper_26_232 (lower_trivial (oddPrimorial 26) 2)

theorem upper_28_232 : Upper (oddPrimorial 28) 232 95 :=
  upper_step 27 107 232 95 0
    (by decide) prime_27 upper_27_232 (lower_trivial (oddPrimorial 27) 2)

theorem upper_29_232 : Upper (oddPrimorial 29) 232 95 :=
  upper_step 28 109 232 95 0
    (by decide) prime_28 upper_28_232 (lower_trivial (oddPrimorial 28) 2)

theorem upper_30_232 : Upper (oddPrimorial 30) 232 95 :=
  upper_step 29 113 232 95 0
    (by decide) prime_29 upper_29_232 (lower_trivial (oddPrimorial 29) 2)

theorem upper_31_232 : Upper (oddPrimorial 31) 232 95 :=
  upper_step 30 127 232 95 0
    (by decide) prime_30 upper_30_232 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_232 : Upper (oddPrimorial 32) 232 95 :=
  upper_step 31 131 232 95 0
    (by decide) prime_31 upper_31_232 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_232 : Upper (oddPrimorial 33) 232 95 :=
  upper_step 32 137 232 95 0
    (by decide) prime_32 upper_32_232 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_232 : Upper (oddPrimorial 34) 232 95 :=
  upper_step 33 139 232 95 0
    (by decide) prime_33 upper_33_232 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_232 : Upper (oddPrimorial 35) 232 95 :=
  upper_step 34 149 232 95 0
    (by decide) prime_34 upper_34_232 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_232 : Upper (oddPrimorial 36) 232 95 :=
  upper_step 35 151 232 95 0
    (by decide) prime_35 upper_35_232 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_232 : Upper (oddPrimorial 37) 232 95 :=
  upper_step 36 157 232 95 0
    (by decide) prime_36 upper_36_232 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_232 : Upper (oddPrimorial 38) 232 95 :=
  upper_step 37 163 232 95 0
    (by decide) prime_37 upper_37_232 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_232 : Upper (oddPrimorial 39) 232 95 :=
  upper_step 38 167 232 95 0
    (by decide) prime_38 upper_38_232 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_232 : Upper (oddPrimorial 40) 232 95 :=
  upper_step 39 173 232 95 0
    (by decide) prime_39 upper_39_232 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_232 : Upper (oddPrimorial 41) 232 95 :=
  upper_step 40 179 232 95 0
    (by decide) prime_40 upper_40_232 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_232 : Upper (oddPrimorial 42) 232 95 :=
  upper_step 41 181 232 95 0
    (by decide) prime_41 upper_41_232 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_232 : Upper (oddPrimorial 43) 232 95 :=
  upper_step 42 191 232 95 0
    (by decide) prime_42 upper_42_232 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_232 : Upper (oddPrimorial 44) 232 95 :=
  upper_step 43 193 232 95 0
    (by decide) prime_43 upper_43_232 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_232 : Upper (oddPrimorial 45) 232 95 :=
  upper_step 44 197 232 95 0
    (by decide) prime_44 upper_44_232 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_232 : Upper (oddPrimorial 46) 232 95 :=
  upper_step 45 199 232 95 0
    (by decide) prime_45 upper_45_232 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_232 : Upper (oddPrimorial 47) 232 95 :=
  upper_step 46 211 232 95 0
    (by decide) prime_46 upper_46_232 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_232 : Upper (oddPrimorial 48) 232 95 :=
  upper_step 47 223 232 95 0
    (by decide) prime_47 upper_47_232 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_232 : Upper (oddPrimorial 49) 232 95 :=
  upper_step 48 227 232 95 0
    (by decide) prime_48 upper_48_232 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_232 : Upper (oddPrimorial 50) 232 95 :=
  upper_step 49 229 232 95 0
    (by decide) prime_49 upper_49_232 (lower_trivial (oddPrimorial 49) 1)

theorem lower_4_188 : Lower (oddPrimorial 4) 188 84 :=
  lower_base 188 36 wheel_lower_83

theorem lower_5_188 : Lower (oddPrimorial 5) 188 74 :=
  lower_step 4 11 188 84 10
    (by decide) prime_4 lower_4_188 upper_4_18

theorem lower_6_188 : Lower (oddPrimorial 6) 188 66 :=
  lower_step 5 13 188 74 8
    (by decide) prime_5 lower_5_188 upper_5_15

theorem lower_7_188 : Lower (oddPrimorial 7) 188 59 :=
  lower_step 6 17 188 66 7
    (by decide) prime_6 lower_6_188 (upper_divisor_mono (oddPrimorial_dvd (show 5 ≤ 6 by decide)) upper_5_12)

theorem lower_8_188 : Lower (oddPrimorial 8) 188 53 :=
  lower_step 7 19 188 59 6
    (by decide) prime_7 lower_7_188 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_10)

theorem lower_9_188 : Lower (oddPrimorial 9) 188 47 :=
  lower_step 8 23 188 53 6
    (by decide) prime_8 lower_8_188 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_9)

theorem upper_4_188 : Upper (oddPrimorial 4) 188 87 :=
  upper_base 188 39 wheel_upper_83

theorem upper_5_188 : Upper (oddPrimorial 5) 188 81 :=
  upper_step 4 11 188 87 6
    (by decide) prime_4 upper_4_188 lower_4_17

theorem upper_6_188 : Upper (oddPrimorial 6) 188 78 :=
  upper_step 5 13 188 81 3
    (by decide) prime_5 upper_5_188 lower_5_14

theorem upper_7_188 : Upper (oddPrimorial 7) 188 77 :=
  upper_step 6 17 188 78 1
    (by decide) prime_6 upper_6_188 lower_6_11

theorem upper_8_188 : Upper (oddPrimorial 8) 188 77 :=
  upper_step 7 19 188 77 0
    (by decide) prime_7 upper_7_188 (lower_trivial (oddPrimorial 7) 9)

theorem upper_9_188 : Upper (oddPrimorial 9) 188 77 :=
  upper_step 8 23 188 77 0
    (by decide) prime_8 upper_8_188 (lower_trivial (oddPrimorial 8) 8)

theorem upper_10_188 : Upper (oddPrimorial 10) 188 77 :=
  upper_step 9 29 188 77 0
    (by decide) prime_9 upper_9_188 (lower_trivial (oddPrimorial 9) 6)

theorem upper_11_188 : Upper (oddPrimorial 11) 188 77 :=
  upper_step 10 31 188 77 0
    (by decide) prime_10 upper_10_188 (lower_trivial (oddPrimorial 10) 6)

theorem upper_12_188 : Upper (oddPrimorial 12) 188 77 :=
  upper_step 11 37 188 77 0
    (by decide) prime_11 upper_11_188 (lower_trivial (oddPrimorial 11) 5)

theorem upper_13_188 : Upper (oddPrimorial 13) 188 77 :=
  upper_step 12 41 188 77 0
    (by decide) prime_12 upper_12_188 (lower_trivial (oddPrimorial 12) 4)

theorem upper_14_188 : Upper (oddPrimorial 14) 188 77 :=
  upper_step 13 43 188 77 0
    (by decide) prime_13 upper_13_188 (lower_trivial (oddPrimorial 13) 4)

theorem upper_15_188 : Upper (oddPrimorial 15) 188 77 :=
  upper_step 14 47 188 77 0
    (by decide) prime_14 upper_14_188 (lower_trivial (oddPrimorial 14) 4)

theorem upper_16_188 : Upper (oddPrimorial 16) 188 77 :=
  upper_step 15 53 188 77 0
    (by decide) prime_15 upper_15_188 (lower_trivial (oddPrimorial 15) 3)

theorem upper_17_188 : Upper (oddPrimorial 17) 188 77 :=
  upper_step 16 59 188 77 0
    (by decide) prime_16 upper_16_188 (lower_trivial (oddPrimorial 16) 3)

theorem upper_18_188 : Upper (oddPrimorial 18) 188 77 :=
  upper_step 17 61 188 77 0
    (by decide) prime_17 upper_17_188 (lower_trivial (oddPrimorial 17) 3)

theorem upper_19_188 : Upper (oddPrimorial 19) 188 77 :=
  upper_step 18 67 188 77 0
    (by decide) prime_18 upper_18_188 (lower_trivial (oddPrimorial 18) 2)

theorem upper_20_188 : Upper (oddPrimorial 20) 188 77 :=
  upper_step 19 71 188 77 0
    (by decide) prime_19 upper_19_188 (lower_trivial (oddPrimorial 19) 2)

theorem upper_21_188 : Upper (oddPrimorial 21) 188 77 :=
  upper_step 20 73 188 77 0
    (by decide) prime_20 upper_20_188 (lower_trivial (oddPrimorial 20) 2)

theorem upper_22_188 : Upper (oddPrimorial 22) 188 77 :=
  upper_step 21 79 188 77 0
    (by decide) prime_21 upper_21_188 (lower_trivial (oddPrimorial 21) 2)

theorem upper_23_188 : Upper (oddPrimorial 23) 188 77 :=
  upper_step 22 83 188 77 0
    (by decide) prime_22 upper_22_188 (lower_trivial (oddPrimorial 22) 2)

theorem upper_24_188 : Upper (oddPrimorial 24) 188 77 :=
  upper_step 23 89 188 77 0
    (by decide) prime_23 upper_23_188 (lower_trivial (oddPrimorial 23) 2)

theorem upper_25_188 : Upper (oddPrimorial 25) 188 77 :=
  upper_step 24 97 188 77 0
    (by decide) prime_24 upper_24_188 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_188 : Upper (oddPrimorial 26) 188 77 :=
  upper_step 25 101 188 77 0
    (by decide) prime_25 upper_25_188 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_188 : Upper (oddPrimorial 27) 188 77 :=
  upper_step 26 103 188 77 0
    (by decide) prime_26 upper_26_188 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_188 : Upper (oddPrimorial 28) 188 77 :=
  upper_step 27 107 188 77 0
    (by decide) prime_27 upper_27_188 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_188 : Upper (oddPrimorial 29) 188 77 :=
  upper_step 28 109 188 77 0
    (by decide) prime_28 upper_28_188 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_188 : Upper (oddPrimorial 30) 188 77 :=
  upper_step 29 113 188 77 0
    (by decide) prime_29 upper_29_188 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_188 : Upper (oddPrimorial 31) 188 77 :=
  upper_step 30 127 188 77 0
    (by decide) prime_30 upper_30_188 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_188 : Upper (oddPrimorial 32) 188 77 :=
  upper_step 31 131 188 77 0
    (by decide) prime_31 upper_31_188 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_188 : Upper (oddPrimorial 33) 188 77 :=
  upper_step 32 137 188 77 0
    (by decide) prime_32 upper_32_188 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_188 : Upper (oddPrimorial 34) 188 77 :=
  upper_step 33 139 188 77 0
    (by decide) prime_33 upper_33_188 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_188 : Upper (oddPrimorial 35) 188 77 :=
  upper_step 34 149 188 77 0
    (by decide) prime_34 upper_34_188 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_188 : Upper (oddPrimorial 36) 188 77 :=
  upper_step 35 151 188 77 0
    (by decide) prime_35 upper_35_188 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_188 : Upper (oddPrimorial 37) 188 77 :=
  upper_step 36 157 188 77 0
    (by decide) prime_36 upper_36_188 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_188 : Upper (oddPrimorial 38) 188 77 :=
  upper_step 37 163 188 77 0
    (by decide) prime_37 upper_37_188 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_188 : Upper (oddPrimorial 39) 188 77 :=
  upper_step 38 167 188 77 0
    (by decide) prime_38 upper_38_188 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_188 : Upper (oddPrimorial 40) 188 77 :=
  upper_step 39 173 188 77 0
    (by decide) prime_39 upper_39_188 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_188 : Upper (oddPrimorial 41) 188 77 :=
  upper_step 40 179 188 77 0
    (by decide) prime_40 upper_40_188 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_188 : Upper (oddPrimorial 42) 188 77 :=
  upper_step 41 181 188 77 0
    (by decide) prime_41 upper_41_188 (lower_trivial (oddPrimorial 41) 1)

theorem lower_4_175 : Lower (oddPrimorial 4) 175 78 :=
  lower_base 175 30 wheel_lower_70

theorem lower_5_175 : Lower (oddPrimorial 5) 175 69 :=
  lower_step 4 11 175 78 9
    (by decide) prime_4 lower_4_175 upper_4_16

theorem lower_6_175 : Lower (oddPrimorial 6) 175 61 :=
  lower_step 5 13 175 69 8
    (by decide) prime_5 lower_5_175 upper_5_14

theorem lower_7_175 : Lower (oddPrimorial 7) 175 54 :=
  lower_step 6 17 175 61 7
    (by decide) prime_6 lower_6_175 (upper_divisor_mono (oddPrimorial_dvd (show 5 ≤ 6 by decide)) upper_5_11)

theorem lower_8_175 : Lower (oddPrimorial 8) 175 48 :=
  lower_step 7 19 175 54 6
    (by decide) prime_7 lower_7_175 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_10)

theorem lower_9_175 : Lower (oddPrimorial 9) 175 43 :=
  lower_step 8 23 175 48 5
    (by decide) prime_8 lower_8_175 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_8)

theorem lower_10_175 : Lower (oddPrimorial 10) 175 38 :=
  lower_step 9 29 175 43 5
    (by decide) prime_9 lower_9_175 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_7)

theorem upper_4_175 : Upper (oddPrimorial 4) 175 81 :=
  upper_base 175 33 wheel_upper_70

theorem upper_5_175 : Upper (oddPrimorial 5) 175 75 :=
  upper_step 4 11 175 81 6
    (by decide) prime_4 upper_4_175 lower_4_15

theorem upper_6_175 : Upper (oddPrimorial 6) 175 73 :=
  upper_step 5 13 175 75 2
    (by decide) prime_5 upper_5_175 lower_5_13

theorem upper_7_175 : Upper (oddPrimorial 7) 175 73 :=
  upper_step 6 17 175 73 0
    (by decide) prime_6 upper_6_175 (lower_trivial (oddPrimorial 6) 10)

theorem upper_8_175 : Upper (oddPrimorial 8) 175 73 :=
  upper_step 7 19 175 73 0
    (by decide) prime_7 upper_7_175 (lower_trivial (oddPrimorial 7) 9)

theorem upper_9_175 : Upper (oddPrimorial 9) 175 73 :=
  upper_step 8 23 175 73 0
    (by decide) prime_8 upper_8_175 (lower_trivial (oddPrimorial 8) 7)

theorem upper_10_175 : Upper (oddPrimorial 10) 175 73 :=
  upper_step 9 29 175 73 0
    (by decide) prime_9 upper_9_175 (lower_trivial (oddPrimorial 9) 6)

theorem upper_11_175 : Upper (oddPrimorial 11) 175 73 :=
  upper_step 10 31 175 73 0
    (by decide) prime_10 upper_10_175 (lower_trivial (oddPrimorial 10) 5)

theorem upper_12_175 : Upper (oddPrimorial 12) 175 73 :=
  upper_step 11 37 175 73 0
    (by decide) prime_11 upper_11_175 (lower_trivial (oddPrimorial 11) 4)

theorem upper_13_175 : Upper (oddPrimorial 13) 175 73 :=
  upper_step 12 41 175 73 0
    (by decide) prime_12 upper_12_175 (lower_trivial (oddPrimorial 12) 4)

theorem upper_14_175 : Upper (oddPrimorial 14) 175 73 :=
  upper_step 13 43 175 73 0
    (by decide) prime_13 upper_13_175 (lower_trivial (oddPrimorial 13) 4)

theorem upper_15_175 : Upper (oddPrimorial 15) 175 73 :=
  upper_step 14 47 175 73 0
    (by decide) prime_14 upper_14_175 (lower_trivial (oddPrimorial 14) 3)

theorem upper_16_175 : Upper (oddPrimorial 16) 175 73 :=
  upper_step 15 53 175 73 0
    (by decide) prime_15 upper_15_175 (lower_trivial (oddPrimorial 15) 3)

theorem upper_17_175 : Upper (oddPrimorial 17) 175 73 :=
  upper_step 16 59 175 73 0
    (by decide) prime_16 upper_16_175 (lower_trivial (oddPrimorial 16) 2)

theorem upper_18_175 : Upper (oddPrimorial 18) 175 73 :=
  upper_step 17 61 175 73 0
    (by decide) prime_17 upper_17_175 (lower_trivial (oddPrimorial 17) 2)

theorem upper_19_175 : Upper (oddPrimorial 19) 175 73 :=
  upper_step 18 67 175 73 0
    (by decide) prime_18 upper_18_175 (lower_trivial (oddPrimorial 18) 2)

theorem upper_20_175 : Upper (oddPrimorial 20) 175 73 :=
  upper_step 19 71 175 73 0
    (by decide) prime_19 upper_19_175 (lower_trivial (oddPrimorial 19) 2)

theorem upper_21_175 : Upper (oddPrimorial 21) 175 73 :=
  upper_step 20 73 175 73 0
    (by decide) prime_20 upper_20_175 (lower_trivial (oddPrimorial 20) 2)

theorem upper_22_175 : Upper (oddPrimorial 22) 175 73 :=
  upper_step 21 79 175 73 0
    (by decide) prime_21 upper_21_175 (lower_trivial (oddPrimorial 21) 2)

theorem upper_23_175 : Upper (oddPrimorial 23) 175 73 :=
  upper_step 22 83 175 73 0
    (by decide) prime_22 upper_22_175 (lower_trivial (oddPrimorial 22) 2)

theorem upper_24_175 : Upper (oddPrimorial 24) 175 73 :=
  upper_step 23 89 175 73 0
    (by decide) prime_23 upper_23_175 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_175 : Upper (oddPrimorial 25) 175 73 :=
  upper_step 24 97 175 73 0
    (by decide) prime_24 upper_24_175 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_175 : Upper (oddPrimorial 26) 175 73 :=
  upper_step 25 101 175 73 0
    (by decide) prime_25 upper_25_175 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_175 : Upper (oddPrimorial 27) 175 73 :=
  upper_step 26 103 175 73 0
    (by decide) prime_26 upper_26_175 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_175 : Upper (oddPrimorial 28) 175 73 :=
  upper_step 27 107 175 73 0
    (by decide) prime_27 upper_27_175 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_175 : Upper (oddPrimorial 29) 175 73 :=
  upper_step 28 109 175 73 0
    (by decide) prime_28 upper_28_175 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_175 : Upper (oddPrimorial 30) 175 73 :=
  upper_step 29 113 175 73 0
    (by decide) prime_29 upper_29_175 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_175 : Upper (oddPrimorial 31) 175 73 :=
  upper_step 30 127 175 73 0
    (by decide) prime_30 upper_30_175 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_175 : Upper (oddPrimorial 32) 175 73 :=
  upper_step 31 131 175 73 0
    (by decide) prime_31 upper_31_175 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_175 : Upper (oddPrimorial 33) 175 73 :=
  upper_step 32 137 175 73 0
    (by decide) prime_32 upper_32_175 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_175 : Upper (oddPrimorial 34) 175 73 :=
  upper_step 33 139 175 73 0
    (by decide) prime_33 upper_33_175 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_175 : Upper (oddPrimorial 35) 175 73 :=
  upper_step 34 149 175 73 0
    (by decide) prime_34 upper_34_175 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_175 : Upper (oddPrimorial 36) 175 73 :=
  upper_step 35 151 175 73 0
    (by decide) prime_35 upper_35_175 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_175 : Upper (oddPrimorial 37) 175 73 :=
  upper_step 36 157 175 73 0
    (by decide) prime_36 upper_36_175 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_175 : Upper (oddPrimorial 38) 175 73 :=
  upper_step 37 163 175 73 0
    (by decide) prime_37 upper_37_175 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_175 : Upper (oddPrimorial 39) 175 73 :=
  upper_step 38 167 175 73 0
    (by decide) prime_38 upper_38_175 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_175 : Upper (oddPrimorial 40) 175 73 :=
  upper_step 39 173 175 73 0
    (by decide) prime_39 upper_39_175 (lower_trivial (oddPrimorial 39) 1)

theorem upper_4_221 : Upper (oddPrimorial 4) 221 103 :=
  upper_base 221 7 wheel_upper_11

theorem upper_5_221 : Upper (oddPrimorial 5) 221 95 :=
  upper_step 4 11 221 103 8
    (by decide) prime_4 upper_4_221 lower_4_20

theorem upper_6_221 : Upper (oddPrimorial 6) 221 91 :=
  upper_step 5 13 221 95 4
    (by decide) prime_5 upper_5_221 lower_5_17

theorem upper_7_221 : Upper (oddPrimorial 7) 221 90 :=
  upper_step 6 17 221 91 1
    (by decide) prime_6 upper_6_221 lower_6_13

theorem upper_8_221 : Upper (oddPrimorial 8) 221 90 :=
  upper_step 7 19 221 90 0
    (by decide) prime_7 upper_7_221 (lower_trivial (oddPrimorial 7) 11)

theorem upper_9_221 : Upper (oddPrimorial 9) 221 90 :=
  upper_step 8 23 221 90 0
    (by decide) prime_8 upper_8_221 (lower_trivial (oddPrimorial 8) 9)

theorem upper_10_221 : Upper (oddPrimorial 10) 221 90 :=
  upper_step 9 29 221 90 0
    (by decide) prime_9 upper_9_221 (lower_trivial (oddPrimorial 9) 7)

theorem upper_11_221 : Upper (oddPrimorial 11) 221 90 :=
  upper_step 10 31 221 90 0
    (by decide) prime_10 upper_10_221 (lower_trivial (oddPrimorial 10) 7)

theorem upper_12_221 : Upper (oddPrimorial 12) 221 90 :=
  upper_step 11 37 221 90 0
    (by decide) prime_11 upper_11_221 (lower_trivial (oddPrimorial 11) 5)

theorem upper_13_221 : Upper (oddPrimorial 13) 221 90 :=
  upper_step 12 41 221 90 0
    (by decide) prime_12 upper_12_221 (lower_trivial (oddPrimorial 12) 5)

theorem upper_14_221 : Upper (oddPrimorial 14) 221 90 :=
  upper_step 13 43 221 90 0
    (by decide) prime_13 upper_13_221 (lower_trivial (oddPrimorial 13) 5)

theorem upper_15_221 : Upper (oddPrimorial 15) 221 90 :=
  upper_step 14 47 221 90 0
    (by decide) prime_14 upper_14_221 (lower_trivial (oddPrimorial 14) 4)

theorem upper_16_221 : Upper (oddPrimorial 16) 221 90 :=
  upper_step 15 53 221 90 0
    (by decide) prime_15 upper_15_221 (lower_trivial (oddPrimorial 15) 4)

theorem upper_17_221 : Upper (oddPrimorial 17) 221 90 :=
  upper_step 16 59 221 90 0
    (by decide) prime_16 upper_16_221 (lower_trivial (oddPrimorial 16) 3)

theorem upper_18_221 : Upper (oddPrimorial 18) 221 90 :=
  upper_step 17 61 221 90 0
    (by decide) prime_17 upper_17_221 (lower_trivial (oddPrimorial 17) 3)

theorem upper_19_221 : Upper (oddPrimorial 19) 221 90 :=
  upper_step 18 67 221 90 0
    (by decide) prime_18 upper_18_221 (lower_trivial (oddPrimorial 18) 3)

theorem upper_20_221 : Upper (oddPrimorial 20) 221 90 :=
  upper_step 19 71 221 90 0
    (by decide) prime_19 upper_19_221 (lower_trivial (oddPrimorial 19) 3)

theorem upper_21_221 : Upper (oddPrimorial 21) 221 90 :=
  upper_step 20 73 221 90 0
    (by decide) prime_20 upper_20_221 (lower_trivial (oddPrimorial 20) 3)

theorem upper_22_221 : Upper (oddPrimorial 22) 221 90 :=
  upper_step 21 79 221 90 0
    (by decide) prime_21 upper_21_221 (lower_trivial (oddPrimorial 21) 2)

theorem upper_23_221 : Upper (oddPrimorial 23) 221 90 :=
  upper_step 22 83 221 90 0
    (by decide) prime_22 upper_22_221 (lower_trivial (oddPrimorial 22) 2)

theorem upper_24_221 : Upper (oddPrimorial 24) 221 90 :=
  upper_step 23 89 221 90 0
    (by decide) prime_23 upper_23_221 (lower_trivial (oddPrimorial 23) 2)

theorem upper_25_221 : Upper (oddPrimorial 25) 221 90 :=
  upper_step 24 97 221 90 0
    (by decide) prime_24 upper_24_221 (lower_trivial (oddPrimorial 24) 2)

theorem upper_26_221 : Upper (oddPrimorial 26) 221 90 :=
  upper_step 25 101 221 90 0
    (by decide) prime_25 upper_25_221 (lower_trivial (oddPrimorial 25) 2)

theorem upper_27_221 : Upper (oddPrimorial 27) 221 90 :=
  upper_step 26 103 221 90 0
    (by decide) prime_26 upper_26_221 (lower_trivial (oddPrimorial 26) 2)

theorem upper_28_221 : Upper (oddPrimorial 28) 221 90 :=
  upper_step 27 107 221 90 0
    (by decide) prime_27 upper_27_221 (lower_trivial (oddPrimorial 27) 2)

theorem upper_29_221 : Upper (oddPrimorial 29) 221 90 :=
  upper_step 28 109 221 90 0
    (by decide) prime_28 upper_28_221 (lower_trivial (oddPrimorial 28) 2)

theorem upper_30_221 : Upper (oddPrimorial 30) 221 90 :=
  upper_step 29 113 221 90 0
    (by decide) prime_29 upper_29_221 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_221 : Upper (oddPrimorial 31) 221 90 :=
  upper_step 30 127 221 90 0
    (by decide) prime_30 upper_30_221 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_221 : Upper (oddPrimorial 32) 221 90 :=
  upper_step 31 131 221 90 0
    (by decide) prime_31 upper_31_221 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_221 : Upper (oddPrimorial 33) 221 90 :=
  upper_step 32 137 221 90 0
    (by decide) prime_32 upper_32_221 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_221 : Upper (oddPrimorial 34) 221 90 :=
  upper_step 33 139 221 90 0
    (by decide) prime_33 upper_33_221 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_221 : Upper (oddPrimorial 35) 221 90 :=
  upper_step 34 149 221 90 0
    (by decide) prime_34 upper_34_221 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_221 : Upper (oddPrimorial 36) 221 90 :=
  upper_step 35 151 221 90 0
    (by decide) prime_35 upper_35_221 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_221 : Upper (oddPrimorial 37) 221 90 :=
  upper_step 36 157 221 90 0
    (by decide) prime_36 upper_36_221 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_221 : Upper (oddPrimorial 38) 221 90 :=
  upper_step 37 163 221 90 0
    (by decide) prime_37 upper_37_221 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_221 : Upper (oddPrimorial 39) 221 90 :=
  upper_step 38 167 221 90 0
    (by decide) prime_38 upper_38_221 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_221 : Upper (oddPrimorial 40) 221 90 :=
  upper_step 39 173 221 90 0
    (by decide) prime_39 upper_39_221 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_221 : Upper (oddPrimorial 41) 221 90 :=
  upper_step 40 179 221 90 0
    (by decide) prime_40 upper_40_221 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_221 : Upper (oddPrimorial 42) 221 90 :=
  upper_step 41 181 221 90 0
    (by decide) prime_41 upper_41_221 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_221 : Upper (oddPrimorial 43) 221 90 :=
  upper_step 42 191 221 90 0
    (by decide) prime_42 upper_42_221 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_221 : Upper (oddPrimorial 44) 221 90 :=
  upper_step 43 193 221 90 0
    (by decide) prime_43 upper_43_221 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_221 : Upper (oddPrimorial 45) 221 90 :=
  upper_step 44 197 221 90 0
    (by decide) prime_44 upper_44_221 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_221 : Upper (oddPrimorial 46) 221 90 :=
  upper_step 45 199 221 90 0
    (by decide) prime_45 upper_45_221 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_221 : Upper (oddPrimorial 47) 221 90 :=
  upper_step 46 211 221 90 0
    (by decide) prime_46 upper_46_221 (lower_trivial (oddPrimorial 46) 1)

theorem upper_4_214 : Upper (oddPrimorial 4) 214 99 :=
  upper_base 214 3 wheel_upper_4

theorem upper_5_214 : Upper (oddPrimorial 5) 214 92 :=
  upper_step 4 11 214 99 7
    (by decide) prime_4 upper_4_214 lower_4_19

theorem upper_6_214 : Upper (oddPrimorial 6) 214 88 :=
  upper_step 5 13 214 92 4
    (by decide) prime_5 upper_5_214 lower_5_16

theorem upper_7_214 : Upper (oddPrimorial 7) 214 87 :=
  upper_step 6 17 214 88 1
    (by decide) prime_6 upper_6_214 lower_6_12

theorem upper_8_214 : Upper (oddPrimorial 8) 214 87 :=
  upper_step 7 19 214 87 0
    (by decide) prime_7 upper_7_214 (lower_trivial (oddPrimorial 7) 11)

theorem upper_9_214 : Upper (oddPrimorial 9) 214 87 :=
  upper_step 8 23 214 87 0
    (by decide) prime_8 upper_8_214 (lower_trivial (oddPrimorial 8) 9)

theorem upper_10_214 : Upper (oddPrimorial 10) 214 87 :=
  upper_step 9 29 214 87 0
    (by decide) prime_9 upper_9_214 (lower_trivial (oddPrimorial 9) 7)

theorem upper_11_214 : Upper (oddPrimorial 11) 214 87 :=
  upper_step 10 31 214 87 0
    (by decide) prime_10 upper_10_214 (lower_trivial (oddPrimorial 10) 6)

theorem upper_12_214 : Upper (oddPrimorial 12) 214 87 :=
  upper_step 11 37 214 87 0
    (by decide) prime_11 upper_11_214 (lower_trivial (oddPrimorial 11) 5)

theorem upper_13_214 : Upper (oddPrimorial 13) 214 87 :=
  upper_step 12 41 214 87 0
    (by decide) prime_12 upper_12_214 (lower_trivial (oddPrimorial 12) 5)

theorem upper_14_214 : Upper (oddPrimorial 14) 214 87 :=
  upper_step 13 43 214 87 0
    (by decide) prime_13 upper_13_214 (lower_trivial (oddPrimorial 13) 4)

theorem upper_15_214 : Upper (oddPrimorial 15) 214 87 :=
  upper_step 14 47 214 87 0
    (by decide) prime_14 upper_14_214 (lower_trivial (oddPrimorial 14) 4)

theorem upper_16_214 : Upper (oddPrimorial 16) 214 87 :=
  upper_step 15 53 214 87 0
    (by decide) prime_15 upper_15_214 (lower_trivial (oddPrimorial 15) 4)

theorem upper_17_214 : Upper (oddPrimorial 17) 214 87 :=
  upper_step 16 59 214 87 0
    (by decide) prime_16 upper_16_214 (lower_trivial (oddPrimorial 16) 3)

theorem upper_18_214 : Upper (oddPrimorial 18) 214 87 :=
  upper_step 17 61 214 87 0
    (by decide) prime_17 upper_17_214 (lower_trivial (oddPrimorial 17) 3)

theorem upper_19_214 : Upper (oddPrimorial 19) 214 87 :=
  upper_step 18 67 214 87 0
    (by decide) prime_18 upper_18_214 (lower_trivial (oddPrimorial 18) 3)

theorem upper_20_214 : Upper (oddPrimorial 20) 214 87 :=
  upper_step 19 71 214 87 0
    (by decide) prime_19 upper_19_214 (lower_trivial (oddPrimorial 19) 3)

theorem upper_21_214 : Upper (oddPrimorial 21) 214 87 :=
  upper_step 20 73 214 87 0
    (by decide) prime_20 upper_20_214 (lower_trivial (oddPrimorial 20) 2)

theorem upper_22_214 : Upper (oddPrimorial 22) 214 87 :=
  upper_step 21 79 214 87 0
    (by decide) prime_21 upper_21_214 (lower_trivial (oddPrimorial 21) 2)

theorem upper_23_214 : Upper (oddPrimorial 23) 214 87 :=
  upper_step 22 83 214 87 0
    (by decide) prime_22 upper_22_214 (lower_trivial (oddPrimorial 22) 2)

theorem upper_24_214 : Upper (oddPrimorial 24) 214 87 :=
  upper_step 23 89 214 87 0
    (by decide) prime_23 upper_23_214 (lower_trivial (oddPrimorial 23) 2)

theorem upper_25_214 : Upper (oddPrimorial 25) 214 87 :=
  upper_step 24 97 214 87 0
    (by decide) prime_24 upper_24_214 (lower_trivial (oddPrimorial 24) 2)

theorem upper_26_214 : Upper (oddPrimorial 26) 214 87 :=
  upper_step 25 101 214 87 0
    (by decide) prime_25 upper_25_214 (lower_trivial (oddPrimorial 25) 2)

theorem upper_27_214 : Upper (oddPrimorial 27) 214 87 :=
  upper_step 26 103 214 87 0
    (by decide) prime_26 upper_26_214 (lower_trivial (oddPrimorial 26) 2)

theorem upper_28_214 : Upper (oddPrimorial 28) 214 87 :=
  upper_step 27 107 214 87 0
    (by decide) prime_27 upper_27_214 (lower_trivial (oddPrimorial 27) 2)

theorem upper_29_214 : Upper (oddPrimorial 29) 214 87 :=
  upper_step 28 109 214 87 0
    (by decide) prime_28 upper_28_214 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_214 : Upper (oddPrimorial 30) 214 87 :=
  upper_step 29 113 214 87 0
    (by decide) prime_29 upper_29_214 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_214 : Upper (oddPrimorial 31) 214 87 :=
  upper_step 30 127 214 87 0
    (by decide) prime_30 upper_30_214 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_214 : Upper (oddPrimorial 32) 214 87 :=
  upper_step 31 131 214 87 0
    (by decide) prime_31 upper_31_214 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_214 : Upper (oddPrimorial 33) 214 87 :=
  upper_step 32 137 214 87 0
    (by decide) prime_32 upper_32_214 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_214 : Upper (oddPrimorial 34) 214 87 :=
  upper_step 33 139 214 87 0
    (by decide) prime_33 upper_33_214 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_214 : Upper (oddPrimorial 35) 214 87 :=
  upper_step 34 149 214 87 0
    (by decide) prime_34 upper_34_214 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_214 : Upper (oddPrimorial 36) 214 87 :=
  upper_step 35 151 214 87 0
    (by decide) prime_35 upper_35_214 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_214 : Upper (oddPrimorial 37) 214 87 :=
  upper_step 36 157 214 87 0
    (by decide) prime_36 upper_36_214 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_214 : Upper (oddPrimorial 38) 214 87 :=
  upper_step 37 163 214 87 0
    (by decide) prime_37 upper_37_214 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_214 : Upper (oddPrimorial 39) 214 87 :=
  upper_step 38 167 214 87 0
    (by decide) prime_38 upper_38_214 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_214 : Upper (oddPrimorial 40) 214 87 :=
  upper_step 39 173 214 87 0
    (by decide) prime_39 upper_39_214 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_214 : Upper (oddPrimorial 41) 214 87 :=
  upper_step 40 179 214 87 0
    (by decide) prime_40 upper_40_214 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_214 : Upper (oddPrimorial 42) 214 87 :=
  upper_step 41 181 214 87 0
    (by decide) prime_41 upper_41_214 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_214 : Upper (oddPrimorial 43) 214 87 :=
  upper_step 42 191 214 87 0
    (by decide) prime_42 upper_42_214 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_214 : Upper (oddPrimorial 44) 214 87 :=
  upper_step 43 193 214 87 0
    (by decide) prime_43 upper_43_214 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_214 : Upper (oddPrimorial 45) 214 87 :=
  upper_step 44 197 214 87 0
    (by decide) prime_44 upper_44_214 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_214 : Upper (oddPrimorial 46) 214 87 :=
  upper_step 45 199 214 87 0
    (by decide) prime_45 upper_45_214 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_214 : Upper (oddPrimorial 47) 214 87 :=
  upper_step 46 211 214 87 0
    (by decide) prime_46 upper_46_214 (lower_trivial (oddPrimorial 46) 1)

theorem upper_4_210 : Upper (oddPrimorial 4) 210 96 :=
  upper_base 210 0 wheel_upper_0

theorem upper_5_210 : Upper (oddPrimorial 5) 210 89 :=
  upper_step 4 11 210 96 7
    (by decide) prime_4 upper_4_210 lower_4_19

theorem upper_6_210 : Upper (oddPrimorial 6) 210 85 :=
  upper_step 5 13 210 89 4
    (by decide) prime_5 upper_5_210 lower_5_16

theorem upper_7_210 : Upper (oddPrimorial 7) 210 84 :=
  upper_step 6 17 210 85 1
    (by decide) prime_6 upper_6_210 lower_6_12

theorem upper_8_210 : Upper (oddPrimorial 8) 210 84 :=
  upper_step 7 19 210 84 0
    (by decide) prime_7 upper_7_210 (lower_trivial (oddPrimorial 7) 11)

theorem upper_9_210 : Upper (oddPrimorial 9) 210 84 :=
  upper_step 8 23 210 84 0
    (by decide) prime_8 upper_8_210 (lower_trivial (oddPrimorial 8) 9)

theorem upper_10_210 : Upper (oddPrimorial 10) 210 84 :=
  upper_step 9 29 210 84 0
    (by decide) prime_9 upper_9_210 (lower_trivial (oddPrimorial 9) 7)

theorem upper_11_210 : Upper (oddPrimorial 11) 210 84 :=
  upper_step 10 31 210 84 0
    (by decide) prime_10 upper_10_210 (lower_trivial (oddPrimorial 10) 6)

theorem upper_12_210 : Upper (oddPrimorial 12) 210 84 :=
  upper_step 11 37 210 84 0
    (by decide) prime_11 upper_11_210 (lower_trivial (oddPrimorial 11) 5)

theorem upper_13_210 : Upper (oddPrimorial 13) 210 84 :=
  upper_step 12 41 210 84 0
    (by decide) prime_12 upper_12_210 (lower_trivial (oddPrimorial 12) 5)

theorem upper_14_210 : Upper (oddPrimorial 14) 210 84 :=
  upper_step 13 43 210 84 0
    (by decide) prime_13 upper_13_210 (lower_trivial (oddPrimorial 13) 4)

theorem upper_15_210 : Upper (oddPrimorial 15) 210 84 :=
  upper_step 14 47 210 84 0
    (by decide) prime_14 upper_14_210 (lower_trivial (oddPrimorial 14) 4)

theorem upper_16_210 : Upper (oddPrimorial 16) 210 84 :=
  upper_step 15 53 210 84 0
    (by decide) prime_15 upper_15_210 (lower_trivial (oddPrimorial 15) 3)

theorem upper_17_210 : Upper (oddPrimorial 17) 210 84 :=
  upper_step 16 59 210 84 0
    (by decide) prime_16 upper_16_210 (lower_trivial (oddPrimorial 16) 3)

theorem upper_18_210 : Upper (oddPrimorial 18) 210 84 :=
  upper_step 17 61 210 84 0
    (by decide) prime_17 upper_17_210 (lower_trivial (oddPrimorial 17) 3)

theorem upper_19_210 : Upper (oddPrimorial 19) 210 84 :=
  upper_step 18 67 210 84 0
    (by decide) prime_18 upper_18_210 (lower_trivial (oddPrimorial 18) 3)

theorem upper_20_210 : Upper (oddPrimorial 20) 210 84 :=
  upper_step 19 71 210 84 0
    (by decide) prime_19 upper_19_210 (lower_trivial (oddPrimorial 19) 2)

theorem upper_21_210 : Upper (oddPrimorial 21) 210 84 :=
  upper_step 20 73 210 84 0
    (by decide) prime_20 upper_20_210 (lower_trivial (oddPrimorial 20) 2)

theorem upper_22_210 : Upper (oddPrimorial 22) 210 84 :=
  upper_step 21 79 210 84 0
    (by decide) prime_21 upper_21_210 (lower_trivial (oddPrimorial 21) 2)

theorem upper_23_210 : Upper (oddPrimorial 23) 210 84 :=
  upper_step 22 83 210 84 0
    (by decide) prime_22 upper_22_210 (lower_trivial (oddPrimorial 22) 2)

theorem upper_24_210 : Upper (oddPrimorial 24) 210 84 :=
  upper_step 23 89 210 84 0
    (by decide) prime_23 upper_23_210 (lower_trivial (oddPrimorial 23) 2)

theorem upper_25_210 : Upper (oddPrimorial 25) 210 84 :=
  upper_step 24 97 210 84 0
    (by decide) prime_24 upper_24_210 (lower_trivial (oddPrimorial 24) 2)

theorem upper_26_210 : Upper (oddPrimorial 26) 210 84 :=
  upper_step 25 101 210 84 0
    (by decide) prime_25 upper_25_210 (lower_trivial (oddPrimorial 25) 2)

theorem upper_27_210 : Upper (oddPrimorial 27) 210 84 :=
  upper_step 26 103 210 84 0
    (by decide) prime_26 upper_26_210 (lower_trivial (oddPrimorial 26) 2)

theorem upper_28_210 : Upper (oddPrimorial 28) 210 84 :=
  upper_step 27 107 210 84 0
    (by decide) prime_27 upper_27_210 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_210 : Upper (oddPrimorial 29) 210 84 :=
  upper_step 28 109 210 84 0
    (by decide) prime_28 upper_28_210 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_210 : Upper (oddPrimorial 30) 210 84 :=
  upper_step 29 113 210 84 0
    (by decide) prime_29 upper_29_210 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_210 : Upper (oddPrimorial 31) 210 84 :=
  upper_step 30 127 210 84 0
    (by decide) prime_30 upper_30_210 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_210 : Upper (oddPrimorial 32) 210 84 :=
  upper_step 31 131 210 84 0
    (by decide) prime_31 upper_31_210 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_210 : Upper (oddPrimorial 33) 210 84 :=
  upper_step 32 137 210 84 0
    (by decide) prime_32 upper_32_210 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_210 : Upper (oddPrimorial 34) 210 84 :=
  upper_step 33 139 210 84 0
    (by decide) prime_33 upper_33_210 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_210 : Upper (oddPrimorial 35) 210 84 :=
  upper_step 34 149 210 84 0
    (by decide) prime_34 upper_34_210 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_210 : Upper (oddPrimorial 36) 210 84 :=
  upper_step 35 151 210 84 0
    (by decide) prime_35 upper_35_210 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_210 : Upper (oddPrimorial 37) 210 84 :=
  upper_step 36 157 210 84 0
    (by decide) prime_36 upper_36_210 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_210 : Upper (oddPrimorial 38) 210 84 :=
  upper_step 37 163 210 84 0
    (by decide) prime_37 upper_37_210 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_210 : Upper (oddPrimorial 39) 210 84 :=
  upper_step 38 167 210 84 0
    (by decide) prime_38 upper_38_210 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_210 : Upper (oddPrimorial 40) 210 84 :=
  upper_step 39 173 210 84 0
    (by decide) prime_39 upper_39_210 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_210 : Upper (oddPrimorial 41) 210 84 :=
  upper_step 40 179 210 84 0
    (by decide) prime_40 upper_40_210 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_210 : Upper (oddPrimorial 42) 210 84 :=
  upper_step 41 181 210 84 0
    (by decide) prime_41 upper_41_210 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_210 : Upper (oddPrimorial 43) 210 84 :=
  upper_step 42 191 210 84 0
    (by decide) prime_42 upper_42_210 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_210 : Upper (oddPrimorial 44) 210 84 :=
  upper_step 43 193 210 84 0
    (by decide) prime_43 upper_43_210 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_210 : Upper (oddPrimorial 45) 210 84 :=
  upper_step 44 197 210 84 0
    (by decide) prime_44 upper_44_210 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_210 : Upper (oddPrimorial 46) 210 84 :=
  upper_step 45 199 210 84 0
    (by decide) prime_45 upper_45_210 (lower_trivial (oddPrimorial 45) 1)

theorem upper_4_202 : Upper (oddPrimorial 4) 202 94 :=
  upper_base 202 46 wheel_upper_97

theorem upper_5_202 : Upper (oddPrimorial 5) 202 87 :=
  upper_step 4 11 202 94 7
    (by decide) prime_4 upper_4_202 lower_4_18

theorem upper_6_202 : Upper (oddPrimorial 6) 202 83 :=
  upper_step 5 13 202 87 4
    (by decide) prime_5 upper_5_202 lower_5_15

theorem upper_7_202 : Upper (oddPrimorial 7) 202 82 :=
  upper_step 6 17 202 83 1
    (by decide) prime_6 upper_6_202 lower_6_11

theorem upper_8_202 : Upper (oddPrimorial 8) 202 82 :=
  upper_step 7 19 202 82 0
    (by decide) prime_7 upper_7_202 (lower_trivial (oddPrimorial 7) 10)

theorem upper_9_202 : Upper (oddPrimorial 9) 202 82 :=
  upper_step 8 23 202 82 0
    (by decide) prime_8 upper_8_202 (lower_trivial (oddPrimorial 8) 8)

theorem upper_10_202 : Upper (oddPrimorial 10) 202 82 :=
  upper_step 9 29 202 82 0
    (by decide) prime_9 upper_9_202 (lower_trivial (oddPrimorial 9) 6)

theorem upper_11_202 : Upper (oddPrimorial 11) 202 82 :=
  upper_step 10 31 202 82 0
    (by decide) prime_10 upper_10_202 (lower_trivial (oddPrimorial 10) 6)

theorem upper_12_202 : Upper (oddPrimorial 12) 202 82 :=
  upper_step 11 37 202 82 0
    (by decide) prime_11 upper_11_202 (lower_trivial (oddPrimorial 11) 5)

theorem upper_13_202 : Upper (oddPrimorial 13) 202 82 :=
  upper_step 12 41 202 82 0
    (by decide) prime_12 upper_12_202 (lower_trivial (oddPrimorial 12) 4)

theorem upper_14_202 : Upper (oddPrimorial 14) 202 82 :=
  upper_step 13 43 202 82 0
    (by decide) prime_13 upper_13_202 (lower_trivial (oddPrimorial 13) 4)

theorem upper_15_202 : Upper (oddPrimorial 15) 202 82 :=
  upper_step 14 47 202 82 0
    (by decide) prime_14 upper_14_202 (lower_trivial (oddPrimorial 14) 4)

theorem upper_16_202 : Upper (oddPrimorial 16) 202 82 :=
  upper_step 15 53 202 82 0
    (by decide) prime_15 upper_15_202 (lower_trivial (oddPrimorial 15) 3)

theorem upper_17_202 : Upper (oddPrimorial 17) 202 82 :=
  upper_step 16 59 202 82 0
    (by decide) prime_16 upper_16_202 (lower_trivial (oddPrimorial 16) 3)

theorem upper_18_202 : Upper (oddPrimorial 18) 202 82 :=
  upper_step 17 61 202 82 0
    (by decide) prime_17 upper_17_202 (lower_trivial (oddPrimorial 17) 3)

theorem upper_19_202 : Upper (oddPrimorial 19) 202 82 :=
  upper_step 18 67 202 82 0
    (by decide) prime_18 upper_18_202 (lower_trivial (oddPrimorial 18) 3)

theorem upper_20_202 : Upper (oddPrimorial 20) 202 82 :=
  upper_step 19 71 202 82 0
    (by decide) prime_19 upper_19_202 (lower_trivial (oddPrimorial 19) 2)

theorem upper_21_202 : Upper (oddPrimorial 21) 202 82 :=
  upper_step 20 73 202 82 0
    (by decide) prime_20 upper_20_202 (lower_trivial (oddPrimorial 20) 2)

theorem upper_22_202 : Upper (oddPrimorial 22) 202 82 :=
  upper_step 21 79 202 82 0
    (by decide) prime_21 upper_21_202 (lower_trivial (oddPrimorial 21) 2)

theorem upper_23_202 : Upper (oddPrimorial 23) 202 82 :=
  upper_step 22 83 202 82 0
    (by decide) prime_22 upper_22_202 (lower_trivial (oddPrimorial 22) 2)

theorem upper_24_202 : Upper (oddPrimorial 24) 202 82 :=
  upper_step 23 89 202 82 0
    (by decide) prime_23 upper_23_202 (lower_trivial (oddPrimorial 23) 2)

theorem upper_25_202 : Upper (oddPrimorial 25) 202 82 :=
  upper_step 24 97 202 82 0
    (by decide) prime_24 upper_24_202 (lower_trivial (oddPrimorial 24) 2)

theorem upper_26_202 : Upper (oddPrimorial 26) 202 82 :=
  upper_step 25 101 202 82 0
    (by decide) prime_25 upper_25_202 (lower_trivial (oddPrimorial 25) 2)

theorem upper_27_202 : Upper (oddPrimorial 27) 202 82 :=
  upper_step 26 103 202 82 0
    (by decide) prime_26 upper_26_202 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_202 : Upper (oddPrimorial 28) 202 82 :=
  upper_step 27 107 202 82 0
    (by decide) prime_27 upper_27_202 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_202 : Upper (oddPrimorial 29) 202 82 :=
  upper_step 28 109 202 82 0
    (by decide) prime_28 upper_28_202 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_202 : Upper (oddPrimorial 30) 202 82 :=
  upper_step 29 113 202 82 0
    (by decide) prime_29 upper_29_202 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_202 : Upper (oddPrimorial 31) 202 82 :=
  upper_step 30 127 202 82 0
    (by decide) prime_30 upper_30_202 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_202 : Upper (oddPrimorial 32) 202 82 :=
  upper_step 31 131 202 82 0
    (by decide) prime_31 upper_31_202 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_202 : Upper (oddPrimorial 33) 202 82 :=
  upper_step 32 137 202 82 0
    (by decide) prime_32 upper_32_202 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_202 : Upper (oddPrimorial 34) 202 82 :=
  upper_step 33 139 202 82 0
    (by decide) prime_33 upper_33_202 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_202 : Upper (oddPrimorial 35) 202 82 :=
  upper_step 34 149 202 82 0
    (by decide) prime_34 upper_34_202 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_202 : Upper (oddPrimorial 36) 202 82 :=
  upper_step 35 151 202 82 0
    (by decide) prime_35 upper_35_202 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_202 : Upper (oddPrimorial 37) 202 82 :=
  upper_step 36 157 202 82 0
    (by decide) prime_36 upper_36_202 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_202 : Upper (oddPrimorial 38) 202 82 :=
  upper_step 37 163 202 82 0
    (by decide) prime_37 upper_37_202 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_202 : Upper (oddPrimorial 39) 202 82 :=
  upper_step 38 167 202 82 0
    (by decide) prime_38 upper_38_202 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_202 : Upper (oddPrimorial 40) 202 82 :=
  upper_step 39 173 202 82 0
    (by decide) prime_39 upper_39_202 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_202 : Upper (oddPrimorial 41) 202 82 :=
  upper_step 40 179 202 82 0
    (by decide) prime_40 upper_40_202 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_202 : Upper (oddPrimorial 42) 202 82 :=
  upper_step 41 181 202 82 0
    (by decide) prime_41 upper_41_202 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_202 : Upper (oddPrimorial 43) 202 82 :=
  upper_step 42 191 202 82 0
    (by decide) prime_42 upper_42_202 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_202 : Upper (oddPrimorial 44) 202 82 :=
  upper_step 43 193 202 82 0
    (by decide) prime_43 upper_43_202 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_202 : Upper (oddPrimorial 45) 202 82 :=
  upper_step 44 197 202 82 0
    (by decide) prime_44 upper_44_202 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_202 : Upper (oddPrimorial 46) 202 82 :=
  upper_step 45 199 202 82 0
    (by decide) prime_45 upper_45_202 (lower_trivial (oddPrimorial 45) 1)

theorem lower_4_180 : Lower (oddPrimorial 4) 180 81 :=
  lower_base 180 33 wheel_lower_75

theorem lower_5_180 : Lower (oddPrimorial 5) 180 71 :=
  lower_step 4 11 180 81 10
    (by decide) prime_4 lower_4_180 upper_4_17

theorem lower_6_180 : Lower (oddPrimorial 6) 180 63 :=
  lower_step 5 13 180 71 8
    (by decide) prime_5 lower_5_180 upper_5_14

theorem upper_4_180 : Upper (oddPrimorial 4) 180 84 :=
  upper_base 180 36 wheel_upper_75

theorem upper_5_180 : Upper (oddPrimorial 5) 180 78 :=
  upper_step 4 11 180 84 6
    (by decide) prime_4 upper_4_180 lower_4_16

theorem upper_6_180 : Upper (oddPrimorial 6) 180 76 :=
  upper_step 5 13 180 78 2
    (by decide) prime_5 upper_5_180 lower_5_13

theorem upper_7_180 : Upper (oddPrimorial 7) 180 76 :=
  upper_step 6 17 180 76 0
    (by decide) prime_6 upper_6_180 (lower_trivial (oddPrimorial 6) 10)

theorem upper_8_180 : Upper (oddPrimorial 8) 180 76 :=
  upper_step 7 19 180 76 0
    (by decide) prime_7 upper_7_180 (lower_trivial (oddPrimorial 7) 9)

theorem upper_9_180 : Upper (oddPrimorial 9) 180 76 :=
  upper_step 8 23 180 76 0
    (by decide) prime_8 upper_8_180 (lower_trivial (oddPrimorial 8) 7)

theorem upper_10_180 : Upper (oddPrimorial 10) 180 76 :=
  upper_step 9 29 180 76 0
    (by decide) prime_9 upper_9_180 (lower_trivial (oddPrimorial 9) 6)

theorem upper_11_180 : Upper (oddPrimorial 11) 180 76 :=
  upper_step 10 31 180 76 0
    (by decide) prime_10 upper_10_180 (lower_trivial (oddPrimorial 10) 5)

theorem upper_12_180 : Upper (oddPrimorial 12) 180 76 :=
  upper_step 11 37 180 76 0
    (by decide) prime_11 upper_11_180 (lower_trivial (oddPrimorial 11) 4)

theorem upper_13_180 : Upper (oddPrimorial 13) 180 76 :=
  upper_step 12 41 180 76 0
    (by decide) prime_12 upper_12_180 (lower_trivial (oddPrimorial 12) 4)

theorem upper_14_180 : Upper (oddPrimorial 14) 180 76 :=
  upper_step 13 43 180 76 0
    (by decide) prime_13 upper_13_180 (lower_trivial (oddPrimorial 13) 4)

theorem upper_15_180 : Upper (oddPrimorial 15) 180 76 :=
  upper_step 14 47 180 76 0
    (by decide) prime_14 upper_14_180 (lower_trivial (oddPrimorial 14) 3)

theorem upper_16_180 : Upper (oddPrimorial 16) 180 76 :=
  upper_step 15 53 180 76 0
    (by decide) prime_15 upper_15_180 (lower_trivial (oddPrimorial 15) 3)

theorem upper_17_180 : Upper (oddPrimorial 17) 180 76 :=
  upper_step 16 59 180 76 0
    (by decide) prime_16 upper_16_180 (lower_trivial (oddPrimorial 16) 3)

theorem upper_18_180 : Upper (oddPrimorial 18) 180 76 :=
  upper_step 17 61 180 76 0
    (by decide) prime_17 upper_17_180 (lower_trivial (oddPrimorial 17) 2)

theorem upper_19_180 : Upper (oddPrimorial 19) 180 76 :=
  upper_step 18 67 180 76 0
    (by decide) prime_18 upper_18_180 (lower_trivial (oddPrimorial 18) 2)

theorem upper_20_180 : Upper (oddPrimorial 20) 180 76 :=
  upper_step 19 71 180 76 0
    (by decide) prime_19 upper_19_180 (lower_trivial (oddPrimorial 19) 2)

theorem upper_21_180 : Upper (oddPrimorial 21) 180 76 :=
  upper_step 20 73 180 76 0
    (by decide) prime_20 upper_20_180 (lower_trivial (oddPrimorial 20) 2)

theorem upper_22_180 : Upper (oddPrimorial 22) 180 76 :=
  upper_step 21 79 180 76 0
    (by decide) prime_21 upper_21_180 (lower_trivial (oddPrimorial 21) 2)

theorem upper_23_180 : Upper (oddPrimorial 23) 180 76 :=
  upper_step 22 83 180 76 0
    (by decide) prime_22 upper_22_180 (lower_trivial (oddPrimorial 22) 2)

theorem upper_24_180 : Upper (oddPrimorial 24) 180 76 :=
  upper_step 23 89 180 76 0
    (by decide) prime_23 upper_23_180 (lower_trivial (oddPrimorial 23) 2)

theorem upper_25_180 : Upper (oddPrimorial 25) 180 76 :=
  upper_step 24 97 180 76 0
    (by decide) prime_24 upper_24_180 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_180 : Upper (oddPrimorial 26) 180 76 :=
  upper_step 25 101 180 76 0
    (by decide) prime_25 upper_25_180 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_180 : Upper (oddPrimorial 27) 180 76 :=
  upper_step 26 103 180 76 0
    (by decide) prime_26 upper_26_180 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_180 : Upper (oddPrimorial 28) 180 76 :=
  upper_step 27 107 180 76 0
    (by decide) prime_27 upper_27_180 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_180 : Upper (oddPrimorial 29) 180 76 :=
  upper_step 28 109 180 76 0
    (by decide) prime_28 upper_28_180 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_180 : Upper (oddPrimorial 30) 180 76 :=
  upper_step 29 113 180 76 0
    (by decide) prime_29 upper_29_180 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_180 : Upper (oddPrimorial 31) 180 76 :=
  upper_step 30 127 180 76 0
    (by decide) prime_30 upper_30_180 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_180 : Upper (oddPrimorial 32) 180 76 :=
  upper_step 31 131 180 76 0
    (by decide) prime_31 upper_31_180 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_180 : Upper (oddPrimorial 33) 180 76 :=
  upper_step 32 137 180 76 0
    (by decide) prime_32 upper_32_180 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_180 : Upper (oddPrimorial 34) 180 76 :=
  upper_step 33 139 180 76 0
    (by decide) prime_33 upper_33_180 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_180 : Upper (oddPrimorial 35) 180 76 :=
  upper_step 34 149 180 76 0
    (by decide) prime_34 upper_34_180 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_180 : Upper (oddPrimorial 36) 180 76 :=
  upper_step 35 151 180 76 0
    (by decide) prime_35 upper_35_180 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_180 : Upper (oddPrimorial 37) 180 76 :=
  upper_step 36 157 180 76 0
    (by decide) prime_36 upper_36_180 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_180 : Upper (oddPrimorial 38) 180 76 :=
  upper_step 37 163 180 76 0
    (by decide) prime_37 upper_37_180 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_180 : Upper (oddPrimorial 39) 180 76 :=
  upper_step 38 167 180 76 0
    (by decide) prime_38 upper_38_180 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_180 : Upper (oddPrimorial 40) 180 76 :=
  upper_step 39 173 180 76 0
    (by decide) prime_39 upper_39_180 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_180 : Upper (oddPrimorial 41) 180 76 :=
  upper_step 40 179 180 76 0
    (by decide) prime_40 upper_40_180 (lower_trivial (oddPrimorial 40) 1)

theorem lower_4_190 : Lower (oddPrimorial 4) 190 85 :=
  lower_base 190 37 wheel_lower_85

theorem upper_4_190 : Upper (oddPrimorial 4) 190 88 :=
  upper_base 190 40 wheel_upper_85

theorem upper_5_190 : Upper (oddPrimorial 5) 190 82 :=
  upper_step 4 11 190 88 6
    (by decide) prime_4 upper_4_190 lower_4_17

theorem upper_6_190 : Upper (oddPrimorial 6) 190 79 :=
  upper_step 5 13 190 82 3
    (by decide) prime_5 upper_5_190 lower_5_14

theorem upper_7_190 : Upper (oddPrimorial 7) 190 78 :=
  upper_step 6 17 190 79 1
    (by decide) prime_6 upper_6_190 lower_6_11

theorem upper_8_190 : Upper (oddPrimorial 8) 190 78 :=
  upper_step 7 19 190 78 0
    (by decide) prime_7 upper_7_190 (lower_trivial (oddPrimorial 7) 10)

theorem upper_9_190 : Upper (oddPrimorial 9) 190 78 :=
  upper_step 8 23 190 78 0
    (by decide) prime_8 upper_8_190 (lower_trivial (oddPrimorial 8) 8)

theorem upper_10_190 : Upper (oddPrimorial 10) 190 78 :=
  upper_step 9 29 190 78 0
    (by decide) prime_9 upper_9_190 (lower_trivial (oddPrimorial 9) 6)

theorem upper_11_190 : Upper (oddPrimorial 11) 190 78 :=
  upper_step 10 31 190 78 0
    (by decide) prime_10 upper_10_190 (lower_trivial (oddPrimorial 10) 6)

theorem upper_12_190 : Upper (oddPrimorial 12) 190 78 :=
  upper_step 11 37 190 78 0
    (by decide) prime_11 upper_11_190 (lower_trivial (oddPrimorial 11) 5)

theorem upper_13_190 : Upper (oddPrimorial 13) 190 78 :=
  upper_step 12 41 190 78 0
    (by decide) prime_12 upper_12_190 (lower_trivial (oddPrimorial 12) 4)

theorem upper_14_190 : Upper (oddPrimorial 14) 190 78 :=
  upper_step 13 43 190 78 0
    (by decide) prime_13 upper_13_190 (lower_trivial (oddPrimorial 13) 4)

theorem upper_15_190 : Upper (oddPrimorial 15) 190 78 :=
  upper_step 14 47 190 78 0
    (by decide) prime_14 upper_14_190 (lower_trivial (oddPrimorial 14) 4)

theorem upper_16_190 : Upper (oddPrimorial 16) 190 78 :=
  upper_step 15 53 190 78 0
    (by decide) prime_15 upper_15_190 (lower_trivial (oddPrimorial 15) 3)

theorem upper_17_190 : Upper (oddPrimorial 17) 190 78 :=
  upper_step 16 59 190 78 0
    (by decide) prime_16 upper_16_190 (lower_trivial (oddPrimorial 16) 3)

theorem upper_18_190 : Upper (oddPrimorial 18) 190 78 :=
  upper_step 17 61 190 78 0
    (by decide) prime_17 upper_17_190 (lower_trivial (oddPrimorial 17) 3)

theorem upper_19_190 : Upper (oddPrimorial 19) 190 78 :=
  upper_step 18 67 190 78 0
    (by decide) prime_18 upper_18_190 (lower_trivial (oddPrimorial 18) 2)

theorem upper_20_190 : Upper (oddPrimorial 20) 190 78 :=
  upper_step 19 71 190 78 0
    (by decide) prime_19 upper_19_190 (lower_trivial (oddPrimorial 19) 2)

theorem upper_21_190 : Upper (oddPrimorial 21) 190 78 :=
  upper_step 20 73 190 78 0
    (by decide) prime_20 upper_20_190 (lower_trivial (oddPrimorial 20) 2)

theorem upper_22_190 : Upper (oddPrimorial 22) 190 78 :=
  upper_step 21 79 190 78 0
    (by decide) prime_21 upper_21_190 (lower_trivial (oddPrimorial 21) 2)

theorem upper_23_190 : Upper (oddPrimorial 23) 190 78 :=
  upper_step 22 83 190 78 0
    (by decide) prime_22 upper_22_190 (lower_trivial (oddPrimorial 22) 2)

theorem upper_24_190 : Upper (oddPrimorial 24) 190 78 :=
  upper_step 23 89 190 78 0
    (by decide) prime_23 upper_23_190 (lower_trivial (oddPrimorial 23) 2)

theorem upper_25_190 : Upper (oddPrimorial 25) 190 78 :=
  upper_step 24 97 190 78 0
    (by decide) prime_24 upper_24_190 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_190 : Upper (oddPrimorial 26) 190 78 :=
  upper_step 25 101 190 78 0
    (by decide) prime_25 upper_25_190 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_190 : Upper (oddPrimorial 27) 190 78 :=
  upper_step 26 103 190 78 0
    (by decide) prime_26 upper_26_190 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_190 : Upper (oddPrimorial 28) 190 78 :=
  upper_step 27 107 190 78 0
    (by decide) prime_27 upper_27_190 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_190 : Upper (oddPrimorial 29) 190 78 :=
  upper_step 28 109 190 78 0
    (by decide) prime_28 upper_28_190 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_190 : Upper (oddPrimorial 30) 190 78 :=
  upper_step 29 113 190 78 0
    (by decide) prime_29 upper_29_190 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_190 : Upper (oddPrimorial 31) 190 78 :=
  upper_step 30 127 190 78 0
    (by decide) prime_30 upper_30_190 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_190 : Upper (oddPrimorial 32) 190 78 :=
  upper_step 31 131 190 78 0
    (by decide) prime_31 upper_31_190 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_190 : Upper (oddPrimorial 33) 190 78 :=
  upper_step 32 137 190 78 0
    (by decide) prime_32 upper_32_190 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_190 : Upper (oddPrimorial 34) 190 78 :=
  upper_step 33 139 190 78 0
    (by decide) prime_33 upper_33_190 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_190 : Upper (oddPrimorial 35) 190 78 :=
  upper_step 34 149 190 78 0
    (by decide) prime_34 upper_34_190 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_190 : Upper (oddPrimorial 36) 190 78 :=
  upper_step 35 151 190 78 0
    (by decide) prime_35 upper_35_190 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_190 : Upper (oddPrimorial 37) 190 78 :=
  upper_step 36 157 190 78 0
    (by decide) prime_36 upper_36_190 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_190 : Upper (oddPrimorial 38) 190 78 :=
  upper_step 37 163 190 78 0
    (by decide) prime_37 upper_37_190 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_190 : Upper (oddPrimorial 39) 190 78 :=
  upper_step 38 167 190 78 0
    (by decide) prime_38 upper_38_190 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_190 : Upper (oddPrimorial 40) 190 78 :=
  upper_step 39 173 190 78 0
    (by decide) prime_39 upper_39_190 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_190 : Upper (oddPrimorial 41) 190 78 :=
  upper_step 40 179 190 78 0
    (by decide) prime_40 upper_40_190 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_190 : Upper (oddPrimorial 42) 190 78 :=
  upper_step 41 181 190 78 0
    (by decide) prime_41 upper_41_190 (lower_trivial (oddPrimorial 41) 1)

theorem lower_4_147 : Lower (oddPrimorial 4) 147 66 :=
  lower_base 147 18 wheel_lower_42

theorem lower_5_147 : Lower (oddPrimorial 5) 147 58 :=
  lower_step 4 11 147 66 8
    (by decide) prime_4 lower_4_147 upper_4_14

theorem lower_6_147 : Lower (oddPrimorial 6) 147 51 :=
  lower_step 5 13 147 58 7
    (by decide) prime_5 lower_5_147 upper_5_12

theorem lower_7_147 : Lower (oddPrimorial 7) 147 45 :=
  lower_step 6 17 147 51 6
    (by decide) prime_6 lower_6_147 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_9)

theorem lower_8_147 : Lower (oddPrimorial 8) 147 40 :=
  lower_step 7 19 147 45 5
    (by decide) prime_7 lower_7_147 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_8)

theorem lower_9_147 : Lower (oddPrimorial 9) 147 35 :=
  lower_step 8 23 147 40 5
    (by decide) prime_8 lower_8_147 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_7)

theorem lower_10_147 : Lower (oddPrimorial 10) 147 31 :=
  lower_step 9 29 147 35 4
    (by decide) prime_9 lower_9_147 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_6)

theorem lower_11_147 : Lower (oddPrimorial 11) 147 27 :=
  lower_step 10 31 147 31 4
    (by decide) prime_10 lower_10_147 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 10 by decide)) upper_4_5)

theorem upper_4_147 : Upper (oddPrimorial 4) 147 68 :=
  upper_base 147 20 wheel_upper_42

theorem upper_5_147 : Upper (oddPrimorial 5) 147 64 :=
  upper_step 4 11 147 68 4
    (by decide) prime_4 upper_4_147 lower_4_13

theorem upper_6_147 : Upper (oddPrimorial 6) 147 62 :=
  upper_step 5 13 147 64 2
    (by decide) prime_5 upper_5_147 lower_5_11

theorem upper_7_147 : Upper (oddPrimorial 7) 147 62 :=
  upper_step 6 17 147 62 0
    (by decide) prime_6 upper_6_147 (lower_trivial (oddPrimorial 6) 8)

theorem upper_8_147 : Upper (oddPrimorial 8) 147 62 :=
  upper_step 7 19 147 62 0
    (by decide) prime_7 upper_7_147 (lower_trivial (oddPrimorial 7) 7)

theorem upper_9_147 : Upper (oddPrimorial 9) 147 62 :=
  upper_step 8 23 147 62 0
    (by decide) prime_8 upper_8_147 (lower_trivial (oddPrimorial 8) 6)

theorem upper_10_147 : Upper (oddPrimorial 10) 147 62 :=
  upper_step 9 29 147 62 0
    (by decide) prime_9 upper_9_147 (lower_trivial (oddPrimorial 9) 5)

theorem upper_11_147 : Upper (oddPrimorial 11) 147 62 :=
  upper_step 10 31 147 62 0
    (by decide) prime_10 upper_10_147 (lower_trivial (oddPrimorial 10) 4)

theorem upper_12_147 : Upper (oddPrimorial 12) 147 62 :=
  upper_step 11 37 147 62 0
    (by decide) prime_11 upper_11_147 (lower_trivial (oddPrimorial 11) 3)

theorem upper_13_147 : Upper (oddPrimorial 13) 147 62 :=
  upper_step 12 41 147 62 0
    (by decide) prime_12 upper_12_147 (lower_trivial (oddPrimorial 12) 3)

theorem upper_14_147 : Upper (oddPrimorial 14) 147 62 :=
  upper_step 13 43 147 62 0
    (by decide) prime_13 upper_13_147 (lower_trivial (oddPrimorial 13) 3)

theorem upper_15_147 : Upper (oddPrimorial 15) 147 62 :=
  upper_step 14 47 147 62 0
    (by decide) prime_14 upper_14_147 (lower_trivial (oddPrimorial 14) 3)

theorem upper_16_147 : Upper (oddPrimorial 16) 147 62 :=
  upper_step 15 53 147 62 0
    (by decide) prime_15 upper_15_147 (lower_trivial (oddPrimorial 15) 2)

theorem upper_17_147 : Upper (oddPrimorial 17) 147 62 :=
  upper_step 16 59 147 62 0
    (by decide) prime_16 upper_16_147 (lower_trivial (oddPrimorial 16) 2)

theorem upper_18_147 : Upper (oddPrimorial 18) 147 62 :=
  upper_step 17 61 147 62 0
    (by decide) prime_17 upper_17_147 (lower_trivial (oddPrimorial 17) 2)

theorem upper_19_147 : Upper (oddPrimorial 19) 147 62 :=
  upper_step 18 67 147 62 0
    (by decide) prime_18 upper_18_147 (lower_trivial (oddPrimorial 18) 2)

theorem upper_20_147 : Upper (oddPrimorial 20) 147 62 :=
  upper_step 19 71 147 62 0
    (by decide) prime_19 upper_19_147 (lower_trivial (oddPrimorial 19) 2)

theorem upper_21_147 : Upper (oddPrimorial 21) 147 62 :=
  upper_step 20 73 147 62 0
    (by decide) prime_20 upper_20_147 (lower_trivial (oddPrimorial 20) 2)

theorem upper_22_147 : Upper (oddPrimorial 22) 147 62 :=
  upper_step 21 79 147 62 0
    (by decide) prime_21 upper_21_147 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_147 : Upper (oddPrimorial 23) 147 62 :=
  upper_step 22 83 147 62 0
    (by decide) prime_22 upper_22_147 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_147 : Upper (oddPrimorial 24) 147 62 :=
  upper_step 23 89 147 62 0
    (by decide) prime_23 upper_23_147 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_147 : Upper (oddPrimorial 25) 147 62 :=
  upper_step 24 97 147 62 0
    (by decide) prime_24 upper_24_147 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_147 : Upper (oddPrimorial 26) 147 62 :=
  upper_step 25 101 147 62 0
    (by decide) prime_25 upper_25_147 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_147 : Upper (oddPrimorial 27) 147 62 :=
  upper_step 26 103 147 62 0
    (by decide) prime_26 upper_26_147 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_147 : Upper (oddPrimorial 28) 147 62 :=
  upper_step 27 107 147 62 0
    (by decide) prime_27 upper_27_147 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_147 : Upper (oddPrimorial 29) 147 62 :=
  upper_step 28 109 147 62 0
    (by decide) prime_28 upper_28_147 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_147 : Upper (oddPrimorial 30) 147 62 :=
  upper_step 29 113 147 62 0
    (by decide) prime_29 upper_29_147 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_147 : Upper (oddPrimorial 31) 147 62 :=
  upper_step 30 127 147 62 0
    (by decide) prime_30 upper_30_147 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_147 : Upper (oddPrimorial 32) 147 62 :=
  upper_step 31 131 147 62 0
    (by decide) prime_31 upper_31_147 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_147 : Upper (oddPrimorial 33) 147 62 :=
  upper_step 32 137 147 62 0
    (by decide) prime_32 upper_32_147 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_147 : Upper (oddPrimorial 34) 147 62 :=
  upper_step 33 139 147 62 0
    (by decide) prime_33 upper_33_147 (lower_trivial (oddPrimorial 33) 1)

theorem upper_4_1171 : Upper (oddPrimorial 4) 1171 537 :=
  upper_base 1171 9 wheel_upper_16

theorem upper_5_1171 : Upper (oddPrimorial 5) 1171 489 :=
  upper_step 4 11 1171 537 48
    (by decide) prime_4 upper_4_1171 lower_4_106

theorem upper_6_1171 : Upper (oddPrimorial 6) 1171 455 :=
  upper_step 5 13 1171 489 34
    (by decide) prime_5 upper_5_1171 lower_5_90

theorem upper_7_1171 : Upper (oddPrimorial 7) 1171 435 :=
  upper_step 6 17 1171 455 20
    (by decide) prime_6 upper_6_1171 lower_6_68

theorem upper_8_1171 : Upper (oddPrimorial 8) 1171 420 :=
  upper_step 7 19 1171 435 15
    (by decide) prime_7 upper_7_1171 lower_7_61

theorem upper_9_1171 : Upper (oddPrimorial 9) 1171 410 :=
  upper_step 8 23 1171 420 10
    (by decide) prime_8 upper_8_1171 lower_8_50

theorem upper_10_1171 : Upper (oddPrimorial 10) 1171 405 :=
  upper_step 9 29 1171 410 5
    (by decide) prime_9 upper_9_1171 lower_9_40

theorem upper_11_1171 : Upper (oddPrimorial 11) 1171 403 :=
  upper_step 10 31 1171 405 2
    (by decide) prime_10 upper_10_1171 lower_10_37

theorem upper_12_1171 : Upper (oddPrimorial 12) 1171 403 :=
  upper_step 11 37 1171 403 0
    (by decide) prime_11 upper_11_1171 (lower_trivial (oddPrimorial 11) 31)

theorem upper_13_1171 : Upper (oddPrimorial 13) 1171 403 :=
  upper_step 12 41 1171 403 0
    (by decide) prime_12 upper_12_1171 (lower_trivial (oddPrimorial 12) 28)

theorem upper_14_1171 : Upper (oddPrimorial 14) 1171 403 :=
  upper_step 13 43 1171 403 0
    (by decide) prime_13 upper_13_1171 (lower_trivial (oddPrimorial 13) 27)

theorem upper_15_1171 : Upper (oddPrimorial 15) 1171 403 :=
  upper_step 14 47 1171 403 0
    (by decide) prime_14 upper_14_1171 (lower_trivial (oddPrimorial 14) 24)

theorem upper_16_1171 : Upper (oddPrimorial 16) 1171 403 :=
  upper_step 15 53 1171 403 0
    (by decide) prime_15 upper_15_1171 (lower_trivial (oddPrimorial 15) 22)

theorem upper_17_1171 : Upper (oddPrimorial 17) 1171 403 :=
  upper_step 16 59 1171 403 0
    (by decide) prime_16 upper_16_1171 (lower_trivial (oddPrimorial 16) 19)

theorem upper_18_1171 : Upper (oddPrimorial 18) 1171 403 :=
  upper_step 17 61 1171 403 0
    (by decide) prime_17 upper_17_1171 (lower_trivial (oddPrimorial 17) 19)

theorem upper_19_1171 : Upper (oddPrimorial 19) 1171 403 :=
  upper_step 18 67 1171 403 0
    (by decide) prime_18 upper_18_1171 (lower_trivial (oddPrimorial 18) 17)

theorem upper_20_1171 : Upper (oddPrimorial 20) 1171 403 :=
  upper_step 19 71 1171 403 0
    (by decide) prime_19 upper_19_1171 (lower_trivial (oddPrimorial 19) 16)

theorem upper_21_1171 : Upper (oddPrimorial 21) 1171 403 :=
  upper_step 20 73 1171 403 0
    (by decide) prime_20 upper_20_1171 (lower_trivial (oddPrimorial 20) 16)

theorem upper_22_1171 : Upper (oddPrimorial 22) 1171 403 :=
  upper_step 21 79 1171 403 0
    (by decide) prime_21 upper_21_1171 (lower_trivial (oddPrimorial 21) 14)

theorem upper_23_1171 : Upper (oddPrimorial 23) 1171 403 :=
  upper_step 22 83 1171 403 0
    (by decide) prime_22 upper_22_1171 (lower_trivial (oddPrimorial 22) 14)

theorem upper_24_1171 : Upper (oddPrimorial 24) 1171 403 :=
  upper_step 23 89 1171 403 0
    (by decide) prime_23 upper_23_1171 (lower_trivial (oddPrimorial 23) 13)

theorem upper_25_1171 : Upper (oddPrimorial 25) 1171 403 :=
  upper_step 24 97 1171 403 0
    (by decide) prime_24 upper_24_1171 (lower_trivial (oddPrimorial 24) 12)

theorem upper_26_1171 : Upper (oddPrimorial 26) 1171 403 :=
  upper_step 25 101 1171 403 0
    (by decide) prime_25 upper_25_1171 (lower_trivial (oddPrimorial 25) 11)

theorem upper_27_1171 : Upper (oddPrimorial 27) 1171 403 :=
  upper_step 26 103 1171 403 0
    (by decide) prime_26 upper_26_1171 (lower_trivial (oddPrimorial 26) 11)

theorem upper_28_1171 : Upper (oddPrimorial 28) 1171 403 :=
  upper_step 27 107 1171 403 0
    (by decide) prime_27 upper_27_1171 (lower_trivial (oddPrimorial 27) 10)

theorem upper_29_1171 : Upper (oddPrimorial 29) 1171 403 :=
  upper_step 28 109 1171 403 0
    (by decide) prime_28 upper_28_1171 (lower_trivial (oddPrimorial 28) 10)

theorem upper_30_1171 : Upper (oddPrimorial 30) 1171 403 :=
  upper_step 29 113 1171 403 0
    (by decide) prime_29 upper_29_1171 (lower_trivial (oddPrimorial 29) 10)

theorem upper_31_1171 : Upper (oddPrimorial 31) 1171 403 :=
  upper_step 30 127 1171 403 0
    (by decide) prime_30 upper_30_1171 (lower_trivial (oddPrimorial 30) 9)

theorem upper_32_1171 : Upper (oddPrimorial 32) 1171 403 :=
  upper_step 31 131 1171 403 0
    (by decide) prime_31 upper_31_1171 (lower_trivial (oddPrimorial 31) 8)

theorem upper_33_1171 : Upper (oddPrimorial 33) 1171 403 :=
  upper_step 32 137 1171 403 0
    (by decide) prime_32 upper_32_1171 (lower_trivial (oddPrimorial 32) 8)

theorem upper_34_1171 : Upper (oddPrimorial 34) 1171 403 :=
  upper_step 33 139 1171 403 0
    (by decide) prime_33 upper_33_1171 (lower_trivial (oddPrimorial 33) 8)

theorem upper_35_1171 : Upper (oddPrimorial 35) 1171 403 :=
  upper_step 34 149 1171 403 0
    (by decide) prime_34 upper_34_1171 (lower_trivial (oddPrimorial 34) 7)

theorem upper_36_1171 : Upper (oddPrimorial 36) 1171 403 :=
  upper_step 35 151 1171 403 0
    (by decide) prime_35 upper_35_1171 (lower_trivial (oddPrimorial 35) 7)

theorem upper_37_1171 : Upper (oddPrimorial 37) 1171 403 :=
  upper_step 36 157 1171 403 0
    (by decide) prime_36 upper_36_1171 (lower_trivial (oddPrimorial 36) 7)

theorem upper_38_1171 : Upper (oddPrimorial 38) 1171 403 :=
  upper_step 37 163 1171 403 0
    (by decide) prime_37 upper_37_1171 (lower_trivial (oddPrimorial 37) 7)

theorem upper_39_1171 : Upper (oddPrimorial 39) 1171 403 :=
  upper_step 38 167 1171 403 0
    (by decide) prime_38 upper_38_1171 (lower_trivial (oddPrimorial 38) 7)

theorem upper_40_1171 : Upper (oddPrimorial 40) 1171 403 :=
  upper_step 39 173 1171 403 0
    (by decide) prime_39 upper_39_1171 (lower_trivial (oddPrimorial 39) 6)

theorem upper_41_1171 : Upper (oddPrimorial 41) 1171 403 :=
  upper_step 40 179 1171 403 0
    (by decide) prime_40 upper_40_1171 (lower_trivial (oddPrimorial 40) 6)

theorem upper_42_1171 : Upper (oddPrimorial 42) 1171 403 :=
  upper_step 41 181 1171 403 0
    (by decide) prime_41 upper_41_1171 (lower_trivial (oddPrimorial 41) 6)

theorem upper_4_182 : Upper (oddPrimorial 4) 182 85 :=
  upper_base 182 37 wheel_upper_77

theorem upper_5_182 : Upper (oddPrimorial 5) 182 79 :=
  upper_step 4 11 182 85 6
    (by decide) prime_4 upper_4_182 lower_4_16

theorem upper_6_182 : Upper (oddPrimorial 6) 182 76 :=
  upper_step 5 13 182 79 3
    (by decide) prime_5 upper_5_182 lower_5_14

theorem upper_7_182 : Upper (oddPrimorial 7) 182 76 :=
  upper_step 6 17 182 76 0
    (by decide) prime_6 upper_6_182 (lower_trivial (oddPrimorial 6) 10)

theorem upper_8_182 : Upper (oddPrimorial 8) 182 76 :=
  upper_step 7 19 182 76 0
    (by decide) prime_7 upper_7_182 (lower_trivial (oddPrimorial 7) 9)

theorem upper_9_182 : Upper (oddPrimorial 9) 182 76 :=
  upper_step 8 23 182 76 0
    (by decide) prime_8 upper_8_182 (lower_trivial (oddPrimorial 8) 7)

theorem upper_10_182 : Upper (oddPrimorial 10) 182 76 :=
  upper_step 9 29 182 76 0
    (by decide) prime_9 upper_9_182 (lower_trivial (oddPrimorial 9) 6)

theorem upper_11_182 : Upper (oddPrimorial 11) 182 76 :=
  upper_step 10 31 182 76 0
    (by decide) prime_10 upper_10_182 (lower_trivial (oddPrimorial 10) 5)

theorem upper_12_182 : Upper (oddPrimorial 12) 182 76 :=
  upper_step 11 37 182 76 0
    (by decide) prime_11 upper_11_182 (lower_trivial (oddPrimorial 11) 4)

theorem upper_13_182 : Upper (oddPrimorial 13) 182 76 :=
  upper_step 12 41 182 76 0
    (by decide) prime_12 upper_12_182 (lower_trivial (oddPrimorial 12) 4)

theorem upper_14_182 : Upper (oddPrimorial 14) 182 76 :=
  upper_step 13 43 182 76 0
    (by decide) prime_13 upper_13_182 (lower_trivial (oddPrimorial 13) 4)

theorem upper_15_182 : Upper (oddPrimorial 15) 182 76 :=
  upper_step 14 47 182 76 0
    (by decide) prime_14 upper_14_182 (lower_trivial (oddPrimorial 14) 3)

theorem upper_16_182 : Upper (oddPrimorial 16) 182 76 :=
  upper_step 15 53 182 76 0
    (by decide) prime_15 upper_15_182 (lower_trivial (oddPrimorial 15) 3)

theorem upper_17_182 : Upper (oddPrimorial 17) 182 76 :=
  upper_step 16 59 182 76 0
    (by decide) prime_16 upper_16_182 (lower_trivial (oddPrimorial 16) 3)

theorem upper_18_182 : Upper (oddPrimorial 18) 182 76 :=
  upper_step 17 61 182 76 0
    (by decide) prime_17 upper_17_182 (lower_trivial (oddPrimorial 17) 2)

theorem upper_19_182 : Upper (oddPrimorial 19) 182 76 :=
  upper_step 18 67 182 76 0
    (by decide) prime_18 upper_18_182 (lower_trivial (oddPrimorial 18) 2)

theorem upper_20_182 : Upper (oddPrimorial 20) 182 76 :=
  upper_step 19 71 182 76 0
    (by decide) prime_19 upper_19_182 (lower_trivial (oddPrimorial 19) 2)

theorem upper_21_182 : Upper (oddPrimorial 21) 182 76 :=
  upper_step 20 73 182 76 0
    (by decide) prime_20 upper_20_182 (lower_trivial (oddPrimorial 20) 2)

theorem upper_22_182 : Upper (oddPrimorial 22) 182 76 :=
  upper_step 21 79 182 76 0
    (by decide) prime_21 upper_21_182 (lower_trivial (oddPrimorial 21) 2)

theorem upper_23_182 : Upper (oddPrimorial 23) 182 76 :=
  upper_step 22 83 182 76 0
    (by decide) prime_22 upper_22_182 (lower_trivial (oddPrimorial 22) 2)

theorem upper_24_182 : Upper (oddPrimorial 24) 182 76 :=
  upper_step 23 89 182 76 0
    (by decide) prime_23 upper_23_182 (lower_trivial (oddPrimorial 23) 2)

theorem upper_25_182 : Upper (oddPrimorial 25) 182 76 :=
  upper_step 24 97 182 76 0
    (by decide) prime_24 upper_24_182 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_182 : Upper (oddPrimorial 26) 182 76 :=
  upper_step 25 101 182 76 0
    (by decide) prime_25 upper_25_182 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_182 : Upper (oddPrimorial 27) 182 76 :=
  upper_step 26 103 182 76 0
    (by decide) prime_26 upper_26_182 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_182 : Upper (oddPrimorial 28) 182 76 :=
  upper_step 27 107 182 76 0
    (by decide) prime_27 upper_27_182 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_182 : Upper (oddPrimorial 29) 182 76 :=
  upper_step 28 109 182 76 0
    (by decide) prime_28 upper_28_182 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_182 : Upper (oddPrimorial 30) 182 76 :=
  upper_step 29 113 182 76 0
    (by decide) prime_29 upper_29_182 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_182 : Upper (oddPrimorial 31) 182 76 :=
  upper_step 30 127 182 76 0
    (by decide) prime_30 upper_30_182 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_182 : Upper (oddPrimorial 32) 182 76 :=
  upper_step 31 131 182 76 0
    (by decide) prime_31 upper_31_182 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_182 : Upper (oddPrimorial 33) 182 76 :=
  upper_step 32 137 182 76 0
    (by decide) prime_32 upper_32_182 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_182 : Upper (oddPrimorial 34) 182 76 :=
  upper_step 33 139 182 76 0
    (by decide) prime_33 upper_33_182 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_182 : Upper (oddPrimorial 35) 182 76 :=
  upper_step 34 149 182 76 0
    (by decide) prime_34 upper_34_182 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_182 : Upper (oddPrimorial 36) 182 76 :=
  upper_step 35 151 182 76 0
    (by decide) prime_35 upper_35_182 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_182 : Upper (oddPrimorial 37) 182 76 :=
  upper_step 36 157 182 76 0
    (by decide) prime_36 upper_36_182 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_182 : Upper (oddPrimorial 38) 182 76 :=
  upper_step 37 163 182 76 0
    (by decide) prime_37 upper_37_182 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_182 : Upper (oddPrimorial 39) 182 76 :=
  upper_step 38 167 182 76 0
    (by decide) prime_38 upper_38_182 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_182 : Upper (oddPrimorial 40) 182 76 :=
  upper_step 39 173 182 76 0
    (by decide) prime_39 upper_39_182 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_182 : Upper (oddPrimorial 41) 182 76 :=
  upper_step 40 179 182 76 0
    (by decide) prime_40 upper_40_182 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_182 : Upper (oddPrimorial 42) 182 76 :=
  upper_step 41 181 182 76 0
    (by decide) prime_41 upper_41_182 (lower_trivial (oddPrimorial 41) 1)

theorem upper_4_1250 : Upper (oddPrimorial 4) 1250 574 :=
  upper_base 1250 46 wheel_upper_95

theorem upper_5_1250 : Upper (oddPrimorial 5) 1250 524 :=
  upper_step 4 11 1250 574 50
    (by decide) prime_4 upper_4_1250 lower_4_113

theorem upper_6_1250 : Upper (oddPrimorial 6) 1250 488 :=
  upper_step 5 13 1250 524 36
    (by decide) prime_5 upper_5_1250 lower_5_96

theorem upper_7_1250 : Upper (oddPrimorial 7) 1250 466 :=
  upper_step 6 17 1250 488 22
    (by decide) prime_6 upper_6_1250 lower_6_73

theorem upper_8_1250 : Upper (oddPrimorial 8) 1250 449 :=
  upper_step 7 19 1250 466 17
    (by decide) prime_7 upper_7_1250 lower_7_65

theorem upper_9_1250 : Upper (oddPrimorial 9) 1250 439 :=
  upper_step 8 23 1250 449 10
    (by decide) prime_8 upper_8_1250 lower_8_54

theorem upper_10_1250 : Upper (oddPrimorial 10) 1250 433 :=
  upper_step 9 29 1250 439 6
    (by decide) prime_9 upper_9_1250 lower_9_43

theorem upper_11_1250 : Upper (oddPrimorial 11) 1250 430 :=
  upper_step 10 31 1250 433 3
    (by decide) prime_10 upper_10_1250 lower_10_40

theorem upper_12_1250 : Upper (oddPrimorial 12) 1250 430 :=
  upper_step 11 37 1250 430 0
    (by decide) prime_11 upper_11_1250 (lower_trivial (oddPrimorial 11) 33)

theorem upper_13_1250 : Upper (oddPrimorial 13) 1250 430 :=
  upper_step 12 41 1250 430 0
    (by decide) prime_12 upper_12_1250 (lower_trivial (oddPrimorial 12) 30)

theorem upper_14_1250 : Upper (oddPrimorial 14) 1250 430 :=
  upper_step 13 43 1250 430 0
    (by decide) prime_13 upper_13_1250 (lower_trivial (oddPrimorial 13) 29)

theorem upper_15_1250 : Upper (oddPrimorial 15) 1250 430 :=
  upper_step 14 47 1250 430 0
    (by decide) prime_14 upper_14_1250 (lower_trivial (oddPrimorial 14) 26)

theorem upper_16_1250 : Upper (oddPrimorial 16) 1250 430 :=
  upper_step 15 53 1250 430 0
    (by decide) prime_15 upper_15_1250 (lower_trivial (oddPrimorial 15) 23)

theorem upper_17_1250 : Upper (oddPrimorial 17) 1250 430 :=
  upper_step 16 59 1250 430 0
    (by decide) prime_16 upper_16_1250 (lower_trivial (oddPrimorial 16) 21)

theorem upper_18_1250 : Upper (oddPrimorial 18) 1250 430 :=
  upper_step 17 61 1250 430 0
    (by decide) prime_17 upper_17_1250 (lower_trivial (oddPrimorial 17) 20)

theorem upper_19_1250 : Upper (oddPrimorial 19) 1250 430 :=
  upper_step 18 67 1250 430 0
    (by decide) prime_18 upper_18_1250 (lower_trivial (oddPrimorial 18) 18)

theorem upper_20_1250 : Upper (oddPrimorial 20) 1250 430 :=
  upper_step 19 71 1250 430 0
    (by decide) prime_19 upper_19_1250 (lower_trivial (oddPrimorial 19) 17)

theorem upper_21_1250 : Upper (oddPrimorial 21) 1250 430 :=
  upper_step 20 73 1250 430 0
    (by decide) prime_20 upper_20_1250 (lower_trivial (oddPrimorial 20) 17)

theorem upper_22_1250 : Upper (oddPrimorial 22) 1250 430 :=
  upper_step 21 79 1250 430 0
    (by decide) prime_21 upper_21_1250 (lower_trivial (oddPrimorial 21) 15)

theorem upper_23_1250 : Upper (oddPrimorial 23) 1250 430 :=
  upper_step 22 83 1250 430 0
    (by decide) prime_22 upper_22_1250 (lower_trivial (oddPrimorial 22) 15)

theorem upper_24_1250 : Upper (oddPrimorial 24) 1250 430 :=
  upper_step 23 89 1250 430 0
    (by decide) prime_23 upper_23_1250 (lower_trivial (oddPrimorial 23) 14)

theorem upper_25_1250 : Upper (oddPrimorial 25) 1250 430 :=
  upper_step 24 97 1250 430 0
    (by decide) prime_24 upper_24_1250 (lower_trivial (oddPrimorial 24) 12)

theorem upper_26_1250 : Upper (oddPrimorial 26) 1250 430 :=
  upper_step 25 101 1250 430 0
    (by decide) prime_25 upper_25_1250 (lower_trivial (oddPrimorial 25) 12)

theorem upper_27_1250 : Upper (oddPrimorial 27) 1250 430 :=
  upper_step 26 103 1250 430 0
    (by decide) prime_26 upper_26_1250 (lower_trivial (oddPrimorial 26) 12)

theorem upper_28_1250 : Upper (oddPrimorial 28) 1250 430 :=
  upper_step 27 107 1250 430 0
    (by decide) prime_27 upper_27_1250 (lower_trivial (oddPrimorial 27) 11)

theorem upper_29_1250 : Upper (oddPrimorial 29) 1250 430 :=
  upper_step 28 109 1250 430 0
    (by decide) prime_28 upper_28_1250 (lower_trivial (oddPrimorial 28) 11)

theorem upper_30_1250 : Upper (oddPrimorial 30) 1250 430 :=
  upper_step 29 113 1250 430 0
    (by decide) prime_29 upper_29_1250 (lower_trivial (oddPrimorial 29) 11)

theorem upper_31_1250 : Upper (oddPrimorial 31) 1250 430 :=
  upper_step 30 127 1250 430 0
    (by decide) prime_30 upper_30_1250 (lower_trivial (oddPrimorial 30) 9)

theorem upper_32_1250 : Upper (oddPrimorial 32) 1250 430 :=
  upper_step 31 131 1250 430 0
    (by decide) prime_31 upper_31_1250 (lower_trivial (oddPrimorial 31) 9)

theorem upper_33_1250 : Upper (oddPrimorial 33) 1250 430 :=
  upper_step 32 137 1250 430 0
    (by decide) prime_32 upper_32_1250 (lower_trivial (oddPrimorial 32) 9)

theorem upper_34_1250 : Upper (oddPrimorial 34) 1250 430 :=
  upper_step 33 139 1250 430 0
    (by decide) prime_33 upper_33_1250 (lower_trivial (oddPrimorial 33) 8)

theorem upper_35_1250 : Upper (oddPrimorial 35) 1250 430 :=
  upper_step 34 149 1250 430 0
    (by decide) prime_34 upper_34_1250 (lower_trivial (oddPrimorial 34) 8)

theorem upper_36_1250 : Upper (oddPrimorial 36) 1250 430 :=
  upper_step 35 151 1250 430 0
    (by decide) prime_35 upper_35_1250 (lower_trivial (oddPrimorial 35) 8)

theorem upper_37_1250 : Upper (oddPrimorial 37) 1250 430 :=
  upper_step 36 157 1250 430 0
    (by decide) prime_36 upper_36_1250 (lower_trivial (oddPrimorial 36) 7)

theorem upper_38_1250 : Upper (oddPrimorial 38) 1250 430 :=
  upper_step 37 163 1250 430 0
    (by decide) prime_37 upper_37_1250 (lower_trivial (oddPrimorial 37) 7)

theorem upper_39_1250 : Upper (oddPrimorial 39) 1250 430 :=
  upper_step 38 167 1250 430 0
    (by decide) prime_38 upper_38_1250 (lower_trivial (oddPrimorial 38) 7)

theorem upper_40_1250 : Upper (oddPrimorial 40) 1250 430 :=
  upper_step 39 173 1250 430 0
    (by decide) prime_39 upper_39_1250 (lower_trivial (oddPrimorial 39) 7)

theorem upper_4_173 : Upper (oddPrimorial 4) 173 81 :=
  upper_base 173 33 wheel_upper_68

theorem upper_5_173 : Upper (oddPrimorial 5) 173 75 :=
  upper_step 4 11 173 81 6
    (by decide) prime_4 upper_4_173 lower_4_15

theorem upper_6_173 : Upper (oddPrimorial 6) 173 73 :=
  upper_step 5 13 173 75 2
    (by decide) prime_5 upper_5_173 lower_5_13

theorem upper_7_173 : Upper (oddPrimorial 7) 173 73 :=
  upper_step 6 17 173 73 0
    (by decide) prime_6 upper_6_173 (lower_trivial (oddPrimorial 6) 10)

theorem upper_8_173 : Upper (oddPrimorial 8) 173 73 :=
  upper_step 7 19 173 73 0
    (by decide) prime_7 upper_7_173 (lower_trivial (oddPrimorial 7) 9)

theorem upper_9_173 : Upper (oddPrimorial 9) 173 73 :=
  upper_step 8 23 173 73 0
    (by decide) prime_8 upper_8_173 (lower_trivial (oddPrimorial 8) 7)

theorem upper_10_173 : Upper (oddPrimorial 10) 173 73 :=
  upper_step 9 29 173 73 0
    (by decide) prime_9 upper_9_173 (lower_trivial (oddPrimorial 9) 5)

theorem upper_11_173 : Upper (oddPrimorial 11) 173 73 :=
  upper_step 10 31 173 73 0
    (by decide) prime_10 upper_10_173 (lower_trivial (oddPrimorial 10) 5)

theorem upper_12_173 : Upper (oddPrimorial 12) 173 73 :=
  upper_step 11 37 173 73 0
    (by decide) prime_11 upper_11_173 (lower_trivial (oddPrimorial 11) 4)

theorem upper_13_173 : Upper (oddPrimorial 13) 173 73 :=
  upper_step 12 41 173 73 0
    (by decide) prime_12 upper_12_173 (lower_trivial (oddPrimorial 12) 4)

theorem upper_14_173 : Upper (oddPrimorial 14) 173 73 :=
  upper_step 13 43 173 73 0
    (by decide) prime_13 upper_13_173 (lower_trivial (oddPrimorial 13) 4)

theorem upper_15_173 : Upper (oddPrimorial 15) 173 73 :=
  upper_step 14 47 173 73 0
    (by decide) prime_14 upper_14_173 (lower_trivial (oddPrimorial 14) 3)

theorem upper_16_173 : Upper (oddPrimorial 16) 173 73 :=
  upper_step 15 53 173 73 0
    (by decide) prime_15 upper_15_173 (lower_trivial (oddPrimorial 15) 3)

theorem upper_17_173 : Upper (oddPrimorial 17) 173 73 :=
  upper_step 16 59 173 73 0
    (by decide) prime_16 upper_16_173 (lower_trivial (oddPrimorial 16) 2)

theorem upper_18_173 : Upper (oddPrimorial 18) 173 73 :=
  upper_step 17 61 173 73 0
    (by decide) prime_17 upper_17_173 (lower_trivial (oddPrimorial 17) 2)

theorem upper_19_173 : Upper (oddPrimorial 19) 173 73 :=
  upper_step 18 67 173 73 0
    (by decide) prime_18 upper_18_173 (lower_trivial (oddPrimorial 18) 2)

theorem upper_20_173 : Upper (oddPrimorial 20) 173 73 :=
  upper_step 19 71 173 73 0
    (by decide) prime_19 upper_19_173 (lower_trivial (oddPrimorial 19) 2)

theorem upper_21_173 : Upper (oddPrimorial 21) 173 73 :=
  upper_step 20 73 173 73 0
    (by decide) prime_20 upper_20_173 (lower_trivial (oddPrimorial 20) 2)

theorem upper_22_173 : Upper (oddPrimorial 22) 173 73 :=
  upper_step 21 79 173 73 0
    (by decide) prime_21 upper_21_173 (lower_trivial (oddPrimorial 21) 2)

theorem upper_23_173 : Upper (oddPrimorial 23) 173 73 :=
  upper_step 22 83 173 73 0
    (by decide) prime_22 upper_22_173 (lower_trivial (oddPrimorial 22) 2)

theorem upper_24_173 : Upper (oddPrimorial 24) 173 73 :=
  upper_step 23 89 173 73 0
    (by decide) prime_23 upper_23_173 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_173 : Upper (oddPrimorial 25) 173 73 :=
  upper_step 24 97 173 73 0
    (by decide) prime_24 upper_24_173 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_173 : Upper (oddPrimorial 26) 173 73 :=
  upper_step 25 101 173 73 0
    (by decide) prime_25 upper_25_173 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_173 : Upper (oddPrimorial 27) 173 73 :=
  upper_step 26 103 173 73 0
    (by decide) prime_26 upper_26_173 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_173 : Upper (oddPrimorial 28) 173 73 :=
  upper_step 27 107 173 73 0
    (by decide) prime_27 upper_27_173 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_173 : Upper (oddPrimorial 29) 173 73 :=
  upper_step 28 109 173 73 0
    (by decide) prime_28 upper_28_173 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_173 : Upper (oddPrimorial 30) 173 73 :=
  upper_step 29 113 173 73 0
    (by decide) prime_29 upper_29_173 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_173 : Upper (oddPrimorial 31) 173 73 :=
  upper_step 30 127 173 73 0
    (by decide) prime_30 upper_30_173 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_173 : Upper (oddPrimorial 32) 173 73 :=
  upper_step 31 131 173 73 0
    (by decide) prime_31 upper_31_173 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_173 : Upper (oddPrimorial 33) 173 73 :=
  upper_step 32 137 173 73 0
    (by decide) prime_32 upper_32_173 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_173 : Upper (oddPrimorial 34) 173 73 :=
  upper_step 33 139 173 73 0
    (by decide) prime_33 upper_33_173 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_173 : Upper (oddPrimorial 35) 173 73 :=
  upper_step 34 149 173 73 0
    (by decide) prime_34 upper_34_173 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_173 : Upper (oddPrimorial 36) 173 73 :=
  upper_step 35 151 173 73 0
    (by decide) prime_35 upper_35_173 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_173 : Upper (oddPrimorial 37) 173 73 :=
  upper_step 36 157 173 73 0
    (by decide) prime_36 upper_36_173 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_173 : Upper (oddPrimorial 38) 173 73 :=
  upper_step 37 163 173 73 0
    (by decide) prime_37 upper_37_173 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_173 : Upper (oddPrimorial 39) 173 73 :=
  upper_step 38 167 173 73 0
    (by decide) prime_38 upper_38_173 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_173 : Upper (oddPrimorial 40) 173 73 :=
  upper_step 39 173 173 73 0
    (by decide) prime_39 upper_39_173 (lower_trivial (oddPrimorial 39) 1)

theorem upper_4_1293 : Upper (oddPrimorial 4) 1293 593 :=
  upper_base 1293 17 wheel_upper_33

theorem upper_5_1293 : Upper (oddPrimorial 5) 1293 541 :=
  upper_step 4 11 1293 593 52
    (by decide) prime_4 upper_4_1293 lower_4_117

theorem upper_6_1293 : Upper (oddPrimorial 6) 1293 503 :=
  upper_step 5 13 1293 541 38
    (by decide) prime_5 upper_5_1293 lower_5_99

theorem upper_7_1293 : Upper (oddPrimorial 7) 1293 479 :=
  upper_step 6 17 1293 503 24
    (by decide) prime_6 upper_6_1293 lower_6_76

theorem upper_8_1293 : Upper (oddPrimorial 8) 1293 462 :=
  upper_step 7 19 1293 479 17
    (by decide) prime_7 upper_7_1293 lower_7_68

theorem upper_9_1293 : Upper (oddPrimorial 9) 1293 451 :=
  upper_step 8 23 1293 462 11
    (by decide) prime_8 upper_8_1293 lower_8_56

theorem upper_10_1293 : Upper (oddPrimorial 10) 1293 445 :=
  upper_step 9 29 1293 451 6
    (by decide) prime_9 upper_9_1293 lower_9_44

theorem upper_11_1293 : Upper (oddPrimorial 11) 1293 442 :=
  upper_step 10 31 1293 445 3
    (by decide) prime_10 upper_10_1293 lower_10_41

theorem upper_12_1293 : Upper (oddPrimorial 12) 1293 442 :=
  upper_step 11 37 1293 442 0
    (by decide) prime_11 upper_11_1293 (lower_trivial (oddPrimorial 11) 34)

theorem upper_13_1293 : Upper (oddPrimorial 13) 1293 442 :=
  upper_step 12 41 1293 442 0
    (by decide) prime_12 upper_12_1293 (lower_trivial (oddPrimorial 12) 31)

theorem upper_14_1293 : Upper (oddPrimorial 14) 1293 442 :=
  upper_step 13 43 1293 442 0
    (by decide) prime_13 upper_13_1293 (lower_trivial (oddPrimorial 13) 30)

theorem upper_15_1293 : Upper (oddPrimorial 15) 1293 442 :=
  upper_step 14 47 1293 442 0
    (by decide) prime_14 upper_14_1293 (lower_trivial (oddPrimorial 14) 27)

theorem upper_16_1293 : Upper (oddPrimorial 16) 1293 442 :=
  upper_step 15 53 1293 442 0
    (by decide) prime_15 upper_15_1293 (lower_trivial (oddPrimorial 15) 24)

theorem upper_17_1293 : Upper (oddPrimorial 17) 1293 442 :=
  upper_step 16 59 1293 442 0
    (by decide) prime_16 upper_16_1293 (lower_trivial (oddPrimorial 16) 21)

theorem upper_18_1293 : Upper (oddPrimorial 18) 1293 442 :=
  upper_step 17 61 1293 442 0
    (by decide) prime_17 upper_17_1293 (lower_trivial (oddPrimorial 17) 21)

theorem upper_19_1293 : Upper (oddPrimorial 19) 1293 442 :=
  upper_step 18 67 1293 442 0
    (by decide) prime_18 upper_18_1293 (lower_trivial (oddPrimorial 18) 19)

theorem upper_20_1293 : Upper (oddPrimorial 20) 1293 442 :=
  upper_step 19 71 1293 442 0
    (by decide) prime_19 upper_19_1293 (lower_trivial (oddPrimorial 19) 18)

theorem upper_21_1293 : Upper (oddPrimorial 21) 1293 442 :=
  upper_step 20 73 1293 442 0
    (by decide) prime_20 upper_20_1293 (lower_trivial (oddPrimorial 20) 17)

theorem upper_22_1293 : Upper (oddPrimorial 22) 1293 442 :=
  upper_step 21 79 1293 442 0
    (by decide) prime_21 upper_21_1293 (lower_trivial (oddPrimorial 21) 16)

theorem upper_23_1293 : Upper (oddPrimorial 23) 1293 442 :=
  upper_step 22 83 1293 442 0
    (by decide) prime_22 upper_22_1293 (lower_trivial (oddPrimorial 22) 15)

theorem upper_24_1293 : Upper (oddPrimorial 24) 1293 442 :=
  upper_step 23 89 1293 442 0
    (by decide) prime_23 upper_23_1293 (lower_trivial (oddPrimorial 23) 14)

theorem upper_25_1293 : Upper (oddPrimorial 25) 1293 442 :=
  upper_step 24 97 1293 442 0
    (by decide) prime_24 upper_24_1293 (lower_trivial (oddPrimorial 24) 13)

theorem upper_26_1293 : Upper (oddPrimorial 26) 1293 442 :=
  upper_step 25 101 1293 442 0
    (by decide) prime_25 upper_25_1293 (lower_trivial (oddPrimorial 25) 12)

theorem upper_27_1293 : Upper (oddPrimorial 27) 1293 442 :=
  upper_step 26 103 1293 442 0
    (by decide) prime_26 upper_26_1293 (lower_trivial (oddPrimorial 26) 12)

theorem upper_28_1293 : Upper (oddPrimorial 28) 1293 442 :=
  upper_step 27 107 1293 442 0
    (by decide) prime_27 upper_27_1293 (lower_trivial (oddPrimorial 27) 12)

theorem upper_29_1293 : Upper (oddPrimorial 29) 1293 442 :=
  upper_step 28 109 1293 442 0
    (by decide) prime_28 upper_28_1293 (lower_trivial (oddPrimorial 28) 11)

theorem upper_30_1293 : Upper (oddPrimorial 30) 1293 442 :=
  upper_step 29 113 1293 442 0
    (by decide) prime_29 upper_29_1293 (lower_trivial (oddPrimorial 29) 11)

theorem upper_31_1293 : Upper (oddPrimorial 31) 1293 442 :=
  upper_step 30 127 1293 442 0
    (by decide) prime_30 upper_30_1293 (lower_trivial (oddPrimorial 30) 10)

theorem upper_32_1293 : Upper (oddPrimorial 32) 1293 442 :=
  upper_step 31 131 1293 442 0
    (by decide) prime_31 upper_31_1293 (lower_trivial (oddPrimorial 31) 9)

theorem upper_33_1293 : Upper (oddPrimorial 33) 1293 442 :=
  upper_step 32 137 1293 442 0
    (by decide) prime_32 upper_32_1293 (lower_trivial (oddPrimorial 32) 9)

theorem upper_34_1293 : Upper (oddPrimorial 34) 1293 442 :=
  upper_step 33 139 1293 442 0
    (by decide) prime_33 upper_33_1293 (lower_trivial (oddPrimorial 33) 9)

theorem upper_35_1293 : Upper (oddPrimorial 35) 1293 442 :=
  upper_step 34 149 1293 442 0
    (by decide) prime_34 upper_34_1293 (lower_trivial (oddPrimorial 34) 8)

theorem upper_36_1293 : Upper (oddPrimorial 36) 1293 442 :=
  upper_step 35 151 1293 442 0
    (by decide) prime_35 upper_35_1293 (lower_trivial (oddPrimorial 35) 8)

theorem upper_37_1293 : Upper (oddPrimorial 37) 1293 442 :=
  upper_step 36 157 1293 442 0
    (by decide) prime_36 upper_36_1293 (lower_trivial (oddPrimorial 36) 8)

theorem upper_38_1293 : Upper (oddPrimorial 38) 1293 442 :=
  upper_step 37 163 1293 442 0
    (by decide) prime_37 upper_37_1293 (lower_trivial (oddPrimorial 37) 7)

theorem upper_39_1293 : Upper (oddPrimorial 39) 1293 442 :=
  upper_step 38 167 1293 442 0
    (by decide) prime_38 upper_38_1293 (lower_trivial (oddPrimorial 38) 7)

theorem lower_4_152 : Lower (oddPrimorial 4) 152 68 :=
  lower_base 152 20 wheel_lower_47

theorem lower_5_152 : Lower (oddPrimorial 5) 152 60 :=
  lower_step 4 11 152 68 8
    (by decide) prime_4 lower_4_152 upper_4_14

theorem upper_4_152 : Upper (oddPrimorial 4) 152 71 :=
  upper_base 152 23 wheel_upper_47

theorem upper_5_152 : Upper (oddPrimorial 5) 152 67 :=
  upper_step 4 11 152 71 4
    (by decide) prime_4 upper_4_152 lower_4_13

theorem upper_6_152 : Upper (oddPrimorial 6) 152 65 :=
  upper_step 5 13 152 67 2
    (by decide) prime_5 upper_5_152 lower_5_11

theorem upper_7_152 : Upper (oddPrimorial 7) 152 65 :=
  upper_step 6 17 152 65 0
    (by decide) prime_6 upper_6_152 (lower_trivial (oddPrimorial 6) 8)

theorem upper_8_152 : Upper (oddPrimorial 8) 152 65 :=
  upper_step 7 19 152 65 0
    (by decide) prime_7 upper_7_152 (lower_trivial (oddPrimorial 7) 8)

theorem upper_9_152 : Upper (oddPrimorial 9) 152 65 :=
  upper_step 8 23 152 65 0
    (by decide) prime_8 upper_8_152 (lower_trivial (oddPrimorial 8) 6)

theorem upper_10_152 : Upper (oddPrimorial 10) 152 65 :=
  upper_step 9 29 152 65 0
    (by decide) prime_9 upper_9_152 (lower_trivial (oddPrimorial 9) 5)

theorem upper_11_152 : Upper (oddPrimorial 11) 152 65 :=
  upper_step 10 31 152 65 0
    (by decide) prime_10 upper_10_152 (lower_trivial (oddPrimorial 10) 4)

theorem upper_12_152 : Upper (oddPrimorial 12) 152 65 :=
  upper_step 11 37 152 65 0
    (by decide) prime_11 upper_11_152 (lower_trivial (oddPrimorial 11) 4)

theorem upper_13_152 : Upper (oddPrimorial 13) 152 65 :=
  upper_step 12 41 152 65 0
    (by decide) prime_12 upper_12_152 (lower_trivial (oddPrimorial 12) 3)

theorem upper_14_152 : Upper (oddPrimorial 14) 152 65 :=
  upper_step 13 43 152 65 0
    (by decide) prime_13 upper_13_152 (lower_trivial (oddPrimorial 13) 3)

theorem upper_15_152 : Upper (oddPrimorial 15) 152 65 :=
  upper_step 14 47 152 65 0
    (by decide) prime_14 upper_14_152 (lower_trivial (oddPrimorial 14) 3)

theorem upper_16_152 : Upper (oddPrimorial 16) 152 65 :=
  upper_step 15 53 152 65 0
    (by decide) prime_15 upper_15_152 (lower_trivial (oddPrimorial 15) 2)

theorem upper_17_152 : Upper (oddPrimorial 17) 152 65 :=
  upper_step 16 59 152 65 0
    (by decide) prime_16 upper_16_152 (lower_trivial (oddPrimorial 16) 2)

theorem upper_18_152 : Upper (oddPrimorial 18) 152 65 :=
  upper_step 17 61 152 65 0
    (by decide) prime_17 upper_17_152 (lower_trivial (oddPrimorial 17) 2)

theorem upper_19_152 : Upper (oddPrimorial 19) 152 65 :=
  upper_step 18 67 152 65 0
    (by decide) prime_18 upper_18_152 (lower_trivial (oddPrimorial 18) 2)

theorem upper_20_152 : Upper (oddPrimorial 20) 152 65 :=
  upper_step 19 71 152 65 0
    (by decide) prime_19 upper_19_152 (lower_trivial (oddPrimorial 19) 2)

theorem upper_21_152 : Upper (oddPrimorial 21) 152 65 :=
  upper_step 20 73 152 65 0
    (by decide) prime_20 upper_20_152 (lower_trivial (oddPrimorial 20) 2)

theorem upper_22_152 : Upper (oddPrimorial 22) 152 65 :=
  upper_step 21 79 152 65 0
    (by decide) prime_21 upper_21_152 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_152 : Upper (oddPrimorial 23) 152 65 :=
  upper_step 22 83 152 65 0
    (by decide) prime_22 upper_22_152 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_152 : Upper (oddPrimorial 24) 152 65 :=
  upper_step 23 89 152 65 0
    (by decide) prime_23 upper_23_152 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_152 : Upper (oddPrimorial 25) 152 65 :=
  upper_step 24 97 152 65 0
    (by decide) prime_24 upper_24_152 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_152 : Upper (oddPrimorial 26) 152 65 :=
  upper_step 25 101 152 65 0
    (by decide) prime_25 upper_25_152 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_152 : Upper (oddPrimorial 27) 152 65 :=
  upper_step 26 103 152 65 0
    (by decide) prime_26 upper_26_152 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_152 : Upper (oddPrimorial 28) 152 65 :=
  upper_step 27 107 152 65 0
    (by decide) prime_27 upper_27_152 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_152 : Upper (oddPrimorial 29) 152 65 :=
  upper_step 28 109 152 65 0
    (by decide) prime_28 upper_28_152 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_152 : Upper (oddPrimorial 30) 152 65 :=
  upper_step 29 113 152 65 0
    (by decide) prime_29 upper_29_152 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_152 : Upper (oddPrimorial 31) 152 65 :=
  upper_step 30 127 152 65 0
    (by decide) prime_30 upper_30_152 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_152 : Upper (oddPrimorial 32) 152 65 :=
  upper_step 31 131 152 65 0
    (by decide) prime_31 upper_31_152 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_152 : Upper (oddPrimorial 33) 152 65 :=
  upper_step 32 137 152 65 0
    (by decide) prime_32 upper_32_152 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_152 : Upper (oddPrimorial 34) 152 65 :=
  upper_step 33 139 152 65 0
    (by decide) prime_33 upper_33_152 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_152 : Upper (oddPrimorial 35) 152 65 :=
  upper_step 34 149 152 65 0
    (by decide) prime_34 upper_34_152 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_152 : Upper (oddPrimorial 36) 152 65 :=
  upper_step 35 151 152 65 0
    (by decide) prime_35 upper_35_152 (lower_trivial (oddPrimorial 35) 1)

theorem lower_4_130 : Lower (oddPrimorial 4) 130 58 :=
  lower_base 130 10 wheel_lower_25

theorem lower_5_130 : Lower (oddPrimorial 5) 130 51 :=
  lower_step 4 11 130 58 7
    (by decide) prime_4 lower_4_130 upper_4_12

theorem lower_6_130 : Lower (oddPrimorial 6) 130 45 :=
  lower_step 5 13 130 51 6
    (by decide) prime_5 lower_5_130 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_10)

theorem lower_7_130 : Lower (oddPrimorial 7) 130 40 :=
  lower_step 6 17 130 45 5
    (by decide) prime_6 lower_6_130 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_8)

theorem lower_8_130 : Lower (oddPrimorial 8) 130 35 :=
  lower_step 7 19 130 40 5
    (by decide) prime_7 lower_7_130 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_7)

theorem lower_9_130 : Lower (oddPrimorial 9) 130 31 :=
  lower_step 8 23 130 35 4
    (by decide) prime_8 lower_8_130 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_6)

theorem upper_4_130 : Upper (oddPrimorial 4) 130 61 :=
  upper_base 130 13 wheel_upper_25

theorem upper_5_130 : Upper (oddPrimorial 5) 130 58 :=
  upper_step 4 11 130 61 3
    (by decide) prime_4 upper_4_130 lower_4_11

theorem upper_6_130 : Upper (oddPrimorial 6) 130 57 :=
  upper_step 5 13 130 58 1
    (by decide) prime_5 upper_5_130 lower_5_10

theorem upper_7_130 : Upper (oddPrimorial 7) 130 57 :=
  upper_step 6 17 130 57 0
    (by decide) prime_6 upper_6_130 (lower_trivial (oddPrimorial 6) 7)

theorem upper_8_130 : Upper (oddPrimorial 8) 130 57 :=
  upper_step 7 19 130 57 0
    (by decide) prime_7 upper_7_130 (lower_trivial (oddPrimorial 7) 6)

theorem upper_9_130 : Upper (oddPrimorial 9) 130 57 :=
  upper_step 8 23 130 57 0
    (by decide) prime_8 upper_8_130 (lower_trivial (oddPrimorial 8) 5)

theorem upper_10_130 : Upper (oddPrimorial 10) 130 57 :=
  upper_step 9 29 130 57 0
    (by decide) prime_9 upper_9_130 (lower_trivial (oddPrimorial 9) 4)

theorem upper_11_130 : Upper (oddPrimorial 11) 130 57 :=
  upper_step 10 31 130 57 0
    (by decide) prime_10 upper_10_130 (lower_trivial (oddPrimorial 10) 4)

theorem upper_12_130 : Upper (oddPrimorial 12) 130 57 :=
  upper_step 11 37 130 57 0
    (by decide) prime_11 upper_11_130 (lower_trivial (oddPrimorial 11) 3)

theorem upper_13_130 : Upper (oddPrimorial 13) 130 57 :=
  upper_step 12 41 130 57 0
    (by decide) prime_12 upper_12_130 (lower_trivial (oddPrimorial 12) 3)

theorem upper_14_130 : Upper (oddPrimorial 14) 130 57 :=
  upper_step 13 43 130 57 0
    (by decide) prime_13 upper_13_130 (lower_trivial (oddPrimorial 13) 3)

theorem upper_15_130 : Upper (oddPrimorial 15) 130 57 :=
  upper_step 14 47 130 57 0
    (by decide) prime_14 upper_14_130 (lower_trivial (oddPrimorial 14) 2)

theorem upper_16_130 : Upper (oddPrimorial 16) 130 57 :=
  upper_step 15 53 130 57 0
    (by decide) prime_15 upper_15_130 (lower_trivial (oddPrimorial 15) 2)

theorem upper_17_130 : Upper (oddPrimorial 17) 130 57 :=
  upper_step 16 59 130 57 0
    (by decide) prime_16 upper_16_130 (lower_trivial (oddPrimorial 16) 2)

theorem upper_18_130 : Upper (oddPrimorial 18) 130 57 :=
  upper_step 17 61 130 57 0
    (by decide) prime_17 upper_17_130 (lower_trivial (oddPrimorial 17) 2)

theorem upper_19_130 : Upper (oddPrimorial 19) 130 57 :=
  upper_step 18 67 130 57 0
    (by decide) prime_18 upper_18_130 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_130 : Upper (oddPrimorial 20) 130 57 :=
  upper_step 19 71 130 57 0
    (by decide) prime_19 upper_19_130 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_130 : Upper (oddPrimorial 21) 130 57 :=
  upper_step 20 73 130 57 0
    (by decide) prime_20 upper_20_130 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_130 : Upper (oddPrimorial 22) 130 57 :=
  upper_step 21 79 130 57 0
    (by decide) prime_21 upper_21_130 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_130 : Upper (oddPrimorial 23) 130 57 :=
  upper_step 22 83 130 57 0
    (by decide) prime_22 upper_22_130 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_130 : Upper (oddPrimorial 24) 130 57 :=
  upper_step 23 89 130 57 0
    (by decide) prime_23 upper_23_130 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_130 : Upper (oddPrimorial 25) 130 57 :=
  upper_step 24 97 130 57 0
    (by decide) prime_24 upper_24_130 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_130 : Upper (oddPrimorial 26) 130 57 :=
  upper_step 25 101 130 57 0
    (by decide) prime_25 upper_25_130 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_130 : Upper (oddPrimorial 27) 130 57 :=
  upper_step 26 103 130 57 0
    (by decide) prime_26 upper_26_130 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_130 : Upper (oddPrimorial 28) 130 57 :=
  upper_step 27 107 130 57 0
    (by decide) prime_27 upper_27_130 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_130 : Upper (oddPrimorial 29) 130 57 :=
  upper_step 28 109 130 57 0
    (by decide) prime_28 upper_28_130 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_130 : Upper (oddPrimorial 30) 130 57 :=
  upper_step 29 113 130 57 0
    (by decide) prime_29 upper_29_130 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_130 : Upper (oddPrimorial 31) 130 57 :=
  upper_step 30 127 130 57 0
    (by decide) prime_30 upper_30_130 (lower_trivial (oddPrimorial 30) 1)

theorem lower_4_155 : Lower (oddPrimorial 4) 155 69 :=
  lower_base 155 21 wheel_lower_50

theorem upper_4_155 : Upper (oddPrimorial 4) 155 73 :=
  upper_base 155 25 wheel_upper_50

theorem upper_5_155 : Upper (oddPrimorial 5) 155 68 :=
  upper_step 4 11 155 73 5
    (by decide) prime_4 upper_4_155 lower_4_14

theorem upper_6_155 : Upper (oddPrimorial 6) 155 66 :=
  upper_step 5 13 155 68 2
    (by decide) prime_5 upper_5_155 lower_5_11

theorem upper_7_155 : Upper (oddPrimorial 7) 155 66 :=
  upper_step 6 17 155 66 0
    (by decide) prime_6 upper_6_155 (lower_trivial (oddPrimorial 6) 9)

theorem upper_8_155 : Upper (oddPrimorial 8) 155 66 :=
  upper_step 7 19 155 66 0
    (by decide) prime_7 upper_7_155 (lower_trivial (oddPrimorial 7) 8)

theorem upper_9_155 : Upper (oddPrimorial 9) 155 66 :=
  upper_step 8 23 155 66 0
    (by decide) prime_8 upper_8_155 (lower_trivial (oddPrimorial 8) 6)

theorem upper_10_155 : Upper (oddPrimorial 10) 155 66 :=
  upper_step 9 29 155 66 0
    (by decide) prime_9 upper_9_155 (lower_trivial (oddPrimorial 9) 5)

theorem upper_11_155 : Upper (oddPrimorial 11) 155 66 :=
  upper_step 10 31 155 66 0
    (by decide) prime_10 upper_10_155 (lower_trivial (oddPrimorial 10) 5)

theorem upper_12_155 : Upper (oddPrimorial 12) 155 66 :=
  upper_step 11 37 155 66 0
    (by decide) prime_11 upper_11_155 (lower_trivial (oddPrimorial 11) 4)

theorem upper_13_155 : Upper (oddPrimorial 13) 155 66 :=
  upper_step 12 41 155 66 0
    (by decide) prime_12 upper_12_155 (lower_trivial (oddPrimorial 12) 3)

theorem upper_14_155 : Upper (oddPrimorial 14) 155 66 :=
  upper_step 13 43 155 66 0
    (by decide) prime_13 upper_13_155 (lower_trivial (oddPrimorial 13) 3)

theorem upper_15_155 : Upper (oddPrimorial 15) 155 66 :=
  upper_step 14 47 155 66 0
    (by decide) prime_14 upper_14_155 (lower_trivial (oddPrimorial 14) 3)

theorem upper_16_155 : Upper (oddPrimorial 16) 155 66 :=
  upper_step 15 53 155 66 0
    (by decide) prime_15 upper_15_155 (lower_trivial (oddPrimorial 15) 2)

theorem upper_17_155 : Upper (oddPrimorial 17) 155 66 :=
  upper_step 16 59 155 66 0
    (by decide) prime_16 upper_16_155 (lower_trivial (oddPrimorial 16) 2)

theorem upper_18_155 : Upper (oddPrimorial 18) 155 66 :=
  upper_step 17 61 155 66 0
    (by decide) prime_17 upper_17_155 (lower_trivial (oddPrimorial 17) 2)

theorem upper_19_155 : Upper (oddPrimorial 19) 155 66 :=
  upper_step 18 67 155 66 0
    (by decide) prime_18 upper_18_155 (lower_trivial (oddPrimorial 18) 2)

theorem upper_20_155 : Upper (oddPrimorial 20) 155 66 :=
  upper_step 19 71 155 66 0
    (by decide) prime_19 upper_19_155 (lower_trivial (oddPrimorial 19) 2)

theorem upper_21_155 : Upper (oddPrimorial 21) 155 66 :=
  upper_step 20 73 155 66 0
    (by decide) prime_20 upper_20_155 (lower_trivial (oddPrimorial 20) 2)

theorem upper_22_155 : Upper (oddPrimorial 22) 155 66 :=
  upper_step 21 79 155 66 0
    (by decide) prime_21 upper_21_155 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_155 : Upper (oddPrimorial 23) 155 66 :=
  upper_step 22 83 155 66 0
    (by decide) prime_22 upper_22_155 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_155 : Upper (oddPrimorial 24) 155 66 :=
  upper_step 23 89 155 66 0
    (by decide) prime_23 upper_23_155 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_155 : Upper (oddPrimorial 25) 155 66 :=
  upper_step 24 97 155 66 0
    (by decide) prime_24 upper_24_155 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_155 : Upper (oddPrimorial 26) 155 66 :=
  upper_step 25 101 155 66 0
    (by decide) prime_25 upper_25_155 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_155 : Upper (oddPrimorial 27) 155 66 :=
  upper_step 26 103 155 66 0
    (by decide) prime_26 upper_26_155 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_155 : Upper (oddPrimorial 28) 155 66 :=
  upper_step 27 107 155 66 0
    (by decide) prime_27 upper_27_155 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_155 : Upper (oddPrimorial 29) 155 66 :=
  upper_step 28 109 155 66 0
    (by decide) prime_28 upper_28_155 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_155 : Upper (oddPrimorial 30) 155 66 :=
  upper_step 29 113 155 66 0
    (by decide) prime_29 upper_29_155 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_155 : Upper (oddPrimorial 31) 155 66 :=
  upper_step 30 127 155 66 0
    (by decide) prime_30 upper_30_155 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_155 : Upper (oddPrimorial 32) 155 66 :=
  upper_step 31 131 155 66 0
    (by decide) prime_31 upper_31_155 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_155 : Upper (oddPrimorial 33) 155 66 :=
  upper_step 32 137 155 66 0
    (by decide) prime_32 upper_32_155 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_155 : Upper (oddPrimorial 34) 155 66 :=
  upper_step 33 139 155 66 0
    (by decide) prime_33 upper_33_155 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_155 : Upper (oddPrimorial 35) 155 66 :=
  upper_step 34 149 155 66 0
    (by decide) prime_34 upper_34_155 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_155 : Upper (oddPrimorial 36) 155 66 :=
  upper_step 35 151 155 66 0
    (by decide) prime_35 upper_35_155 (lower_trivial (oddPrimorial 35) 1)

theorem lower_4_123 : Lower (oddPrimorial 4) 123 55 :=
  lower_base 123 7 wheel_lower_18

theorem lower_5_123 : Lower (oddPrimorial 5) 123 48 :=
  lower_step 4 11 123 55 7
    (by decide) prime_4 lower_4_123 upper_4_12

theorem lower_6_123 : Lower (oddPrimorial 6) 123 42 :=
  lower_step 5 13 123 48 6
    (by decide) prime_5 lower_5_123 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_10)

theorem lower_7_123 : Lower (oddPrimorial 7) 123 37 :=
  lower_step 6 17 123 42 5
    (by decide) prime_6 lower_6_123 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_8)

theorem lower_8_123 : Lower (oddPrimorial 8) 123 32 :=
  lower_step 7 19 123 37 5
    (by decide) prime_7 lower_7_123 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_7)

theorem upper_4_123 : Upper (oddPrimorial 4) 123 58 :=
  upper_base 123 10 wheel_upper_18

theorem upper_5_123 : Upper (oddPrimorial 5) 123 55 :=
  upper_step 4 11 123 58 3
    (by decide) prime_4 upper_4_123 lower_4_11

theorem upper_6_123 : Upper (oddPrimorial 6) 123 54 :=
  upper_step 5 13 123 55 1
    (by decide) prime_5 upper_5_123 lower_5_9

theorem upper_7_123 : Upper (oddPrimorial 7) 123 54 :=
  upper_step 6 17 123 54 0
    (by decide) prime_6 upper_6_123 (lower_trivial (oddPrimorial 6) 7)

theorem upper_8_123 : Upper (oddPrimorial 8) 123 54 :=
  upper_step 7 19 123 54 0
    (by decide) prime_7 upper_7_123 (lower_trivial (oddPrimorial 7) 6)

theorem upper_9_123 : Upper (oddPrimorial 9) 123 54 :=
  upper_step 8 23 123 54 0
    (by decide) prime_8 upper_8_123 (lower_trivial (oddPrimorial 8) 5)

theorem upper_10_123 : Upper (oddPrimorial 10) 123 54 :=
  upper_step 9 29 123 54 0
    (by decide) prime_9 upper_9_123 (lower_trivial (oddPrimorial 9) 4)

theorem upper_11_123 : Upper (oddPrimorial 11) 123 54 :=
  upper_step 10 31 123 54 0
    (by decide) prime_10 upper_10_123 (lower_trivial (oddPrimorial 10) 3)

theorem upper_12_123 : Upper (oddPrimorial 12) 123 54 :=
  upper_step 11 37 123 54 0
    (by decide) prime_11 upper_11_123 (lower_trivial (oddPrimorial 11) 3)

theorem upper_13_123 : Upper (oddPrimorial 13) 123 54 :=
  upper_step 12 41 123 54 0
    (by decide) prime_12 upper_12_123 (lower_trivial (oddPrimorial 12) 3)

theorem upper_14_123 : Upper (oddPrimorial 14) 123 54 :=
  upper_step 13 43 123 54 0
    (by decide) prime_13 upper_13_123 (lower_trivial (oddPrimorial 13) 2)

theorem upper_15_123 : Upper (oddPrimorial 15) 123 54 :=
  upper_step 14 47 123 54 0
    (by decide) prime_14 upper_14_123 (lower_trivial (oddPrimorial 14) 2)

theorem upper_16_123 : Upper (oddPrimorial 16) 123 54 :=
  upper_step 15 53 123 54 0
    (by decide) prime_15 upper_15_123 (lower_trivial (oddPrimorial 15) 2)

theorem upper_17_123 : Upper (oddPrimorial 17) 123 54 :=
  upper_step 16 59 123 54 0
    (by decide) prime_16 upper_16_123 (lower_trivial (oddPrimorial 16) 2)

theorem upper_18_123 : Upper (oddPrimorial 18) 123 54 :=
  upper_step 17 61 123 54 0
    (by decide) prime_17 upper_17_123 (lower_trivial (oddPrimorial 17) 2)

theorem upper_19_123 : Upper (oddPrimorial 19) 123 54 :=
  upper_step 18 67 123 54 0
    (by decide) prime_18 upper_18_123 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_123 : Upper (oddPrimorial 20) 123 54 :=
  upper_step 19 71 123 54 0
    (by decide) prime_19 upper_19_123 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_123 : Upper (oddPrimorial 21) 123 54 :=
  upper_step 20 73 123 54 0
    (by decide) prime_20 upper_20_123 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_123 : Upper (oddPrimorial 22) 123 54 :=
  upper_step 21 79 123 54 0
    (by decide) prime_21 upper_21_123 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_123 : Upper (oddPrimorial 23) 123 54 :=
  upper_step 22 83 123 54 0
    (by decide) prime_22 upper_22_123 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_123 : Upper (oddPrimorial 24) 123 54 :=
  upper_step 23 89 123 54 0
    (by decide) prime_23 upper_23_123 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_123 : Upper (oddPrimorial 25) 123 54 :=
  upper_step 24 97 123 54 0
    (by decide) prime_24 upper_24_123 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_123 : Upper (oddPrimorial 26) 123 54 :=
  upper_step 25 101 123 54 0
    (by decide) prime_25 upper_25_123 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_123 : Upper (oddPrimorial 27) 123 54 :=
  upper_step 26 103 123 54 0
    (by decide) prime_26 upper_26_123 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_123 : Upper (oddPrimorial 28) 123 54 :=
  upper_step 27 107 123 54 0
    (by decide) prime_27 upper_27_123 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_123 : Upper (oddPrimorial 29) 123 54 :=
  upper_step 28 109 123 54 0
    (by decide) prime_28 upper_28_123 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_123 : Upper (oddPrimorial 30) 123 54 :=
  upper_step 29 113 123 54 0
    (by decide) prime_29 upper_29_123 (lower_trivial (oddPrimorial 29) 1)

theorem lower_4_148 : Lower (oddPrimorial 4) 148 66 :=
  lower_base 148 18 wheel_lower_43

theorem upper_4_148 : Upper (oddPrimorial 4) 148 69 :=
  upper_base 148 21 wheel_upper_43

theorem upper_5_148 : Upper (oddPrimorial 5) 148 65 :=
  upper_step 4 11 148 69 4
    (by decide) prime_4 upper_4_148 lower_4_13

theorem upper_6_148 : Upper (oddPrimorial 6) 148 63 :=
  upper_step 5 13 148 65 2
    (by decide) prime_5 upper_5_148 lower_5_11

theorem upper_7_148 : Upper (oddPrimorial 7) 148 63 :=
  upper_step 6 17 148 63 0
    (by decide) prime_6 upper_6_148 (lower_trivial (oddPrimorial 6) 8)

theorem upper_8_148 : Upper (oddPrimorial 8) 148 63 :=
  upper_step 7 19 148 63 0
    (by decide) prime_7 upper_7_148 (lower_trivial (oddPrimorial 7) 7)

theorem upper_9_148 : Upper (oddPrimorial 9) 148 63 :=
  upper_step 8 23 148 63 0
    (by decide) prime_8 upper_8_148 (lower_trivial (oddPrimorial 8) 6)

theorem upper_10_148 : Upper (oddPrimorial 10) 148 63 :=
  upper_step 9 29 148 63 0
    (by decide) prime_9 upper_9_148 (lower_trivial (oddPrimorial 9) 5)

theorem upper_11_148 : Upper (oddPrimorial 11) 148 63 :=
  upper_step 10 31 148 63 0
    (by decide) prime_10 upper_10_148 (lower_trivial (oddPrimorial 10) 4)

theorem upper_12_148 : Upper (oddPrimorial 12) 148 63 :=
  upper_step 11 37 148 63 0
    (by decide) prime_11 upper_11_148 (lower_trivial (oddPrimorial 11) 4)

theorem upper_13_148 : Upper (oddPrimorial 13) 148 63 :=
  upper_step 12 41 148 63 0
    (by decide) prime_12 upper_12_148 (lower_trivial (oddPrimorial 12) 3)

theorem upper_14_148 : Upper (oddPrimorial 14) 148 63 :=
  upper_step 13 43 148 63 0
    (by decide) prime_13 upper_13_148 (lower_trivial (oddPrimorial 13) 3)

theorem upper_15_148 : Upper (oddPrimorial 15) 148 63 :=
  upper_step 14 47 148 63 0
    (by decide) prime_14 upper_14_148 (lower_trivial (oddPrimorial 14) 3)

theorem upper_16_148 : Upper (oddPrimorial 16) 148 63 :=
  upper_step 15 53 148 63 0
    (by decide) prime_15 upper_15_148 (lower_trivial (oddPrimorial 15) 2)

theorem upper_17_148 : Upper (oddPrimorial 17) 148 63 :=
  upper_step 16 59 148 63 0
    (by decide) prime_16 upper_16_148 (lower_trivial (oddPrimorial 16) 2)

theorem upper_18_148 : Upper (oddPrimorial 18) 148 63 :=
  upper_step 17 61 148 63 0
    (by decide) prime_17 upper_17_148 (lower_trivial (oddPrimorial 17) 2)

theorem upper_19_148 : Upper (oddPrimorial 19) 148 63 :=
  upper_step 18 67 148 63 0
    (by decide) prime_18 upper_18_148 (lower_trivial (oddPrimorial 18) 2)

theorem upper_20_148 : Upper (oddPrimorial 20) 148 63 :=
  upper_step 19 71 148 63 0
    (by decide) prime_19 upper_19_148 (lower_trivial (oddPrimorial 19) 2)

theorem upper_21_148 : Upper (oddPrimorial 21) 148 63 :=
  upper_step 20 73 148 63 0
    (by decide) prime_20 upper_20_148 (lower_trivial (oddPrimorial 20) 2)

theorem upper_22_148 : Upper (oddPrimorial 22) 148 63 :=
  upper_step 21 79 148 63 0
    (by decide) prime_21 upper_21_148 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_148 : Upper (oddPrimorial 23) 148 63 :=
  upper_step 22 83 148 63 0
    (by decide) prime_22 upper_22_148 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_148 : Upper (oddPrimorial 24) 148 63 :=
  upper_step 23 89 148 63 0
    (by decide) prime_23 upper_23_148 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_148 : Upper (oddPrimorial 25) 148 63 :=
  upper_step 24 97 148 63 0
    (by decide) prime_24 upper_24_148 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_148 : Upper (oddPrimorial 26) 148 63 :=
  upper_step 25 101 148 63 0
    (by decide) prime_25 upper_25_148 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_148 : Upper (oddPrimorial 27) 148 63 :=
  upper_step 26 103 148 63 0
    (by decide) prime_26 upper_26_148 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_148 : Upper (oddPrimorial 28) 148 63 :=
  upper_step 27 107 148 63 0
    (by decide) prime_27 upper_27_148 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_148 : Upper (oddPrimorial 29) 148 63 :=
  upper_step 28 109 148 63 0
    (by decide) prime_28 upper_28_148 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_148 : Upper (oddPrimorial 30) 148 63 :=
  upper_step 29 113 148 63 0
    (by decide) prime_29 upper_29_148 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_148 : Upper (oddPrimorial 31) 148 63 :=
  upper_step 30 127 148 63 0
    (by decide) prime_30 upper_30_148 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_148 : Upper (oddPrimorial 32) 148 63 :=
  upper_step 31 131 148 63 0
    (by decide) prime_31 upper_31_148 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_148 : Upper (oddPrimorial 33) 148 63 :=
  upper_step 32 137 148 63 0
    (by decide) prime_32 upper_32_148 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_148 : Upper (oddPrimorial 34) 148 63 :=
  upper_step 33 139 148 63 0
    (by decide) prime_33 upper_33_148 (lower_trivial (oddPrimorial 33) 1)

theorem upper_4_139 : Upper (oddPrimorial 4) 139 65 :=
  upper_base 139 17 wheel_upper_34

theorem upper_5_139 : Upper (oddPrimorial 5) 139 61 :=
  upper_step 4 11 139 65 4
    (by decide) prime_4 upper_4_139 lower_4_12

theorem upper_6_139 : Upper (oddPrimorial 6) 139 60 :=
  upper_step 5 13 139 61 1
    (by decide) prime_5 upper_5_139 lower_5_10

theorem upper_7_139 : Upper (oddPrimorial 7) 139 60 :=
  upper_step 6 17 139 60 0
    (by decide) prime_6 upper_6_139 (lower_trivial (oddPrimorial 6) 8)

theorem upper_8_139 : Upper (oddPrimorial 8) 139 60 :=
  upper_step 7 19 139 60 0
    (by decide) prime_7 upper_7_139 (lower_trivial (oddPrimorial 7) 7)

theorem upper_9_139 : Upper (oddPrimorial 9) 139 60 :=
  upper_step 8 23 139 60 0
    (by decide) prime_8 upper_8_139 (lower_trivial (oddPrimorial 8) 6)

theorem upper_10_139 : Upper (oddPrimorial 10) 139 60 :=
  upper_step 9 29 139 60 0
    (by decide) prime_9 upper_9_139 (lower_trivial (oddPrimorial 9) 4)

theorem upper_11_139 : Upper (oddPrimorial 11) 139 60 :=
  upper_step 10 31 139 60 0
    (by decide) prime_10 upper_10_139 (lower_trivial (oddPrimorial 10) 4)

theorem upper_12_139 : Upper (oddPrimorial 12) 139 60 :=
  upper_step 11 37 139 60 0
    (by decide) prime_11 upper_11_139 (lower_trivial (oddPrimorial 11) 3)

theorem upper_13_139 : Upper (oddPrimorial 13) 139 60 :=
  upper_step 12 41 139 60 0
    (by decide) prime_12 upper_12_139 (lower_trivial (oddPrimorial 12) 3)

theorem upper_14_139 : Upper (oddPrimorial 14) 139 60 :=
  upper_step 13 43 139 60 0
    (by decide) prime_13 upper_13_139 (lower_trivial (oddPrimorial 13) 3)

theorem upper_15_139 : Upper (oddPrimorial 15) 139 60 :=
  upper_step 14 47 139 60 0
    (by decide) prime_14 upper_14_139 (lower_trivial (oddPrimorial 14) 2)

theorem upper_16_139 : Upper (oddPrimorial 16) 139 60 :=
  upper_step 15 53 139 60 0
    (by decide) prime_15 upper_15_139 (lower_trivial (oddPrimorial 15) 2)

theorem upper_17_139 : Upper (oddPrimorial 17) 139 60 :=
  upper_step 16 59 139 60 0
    (by decide) prime_16 upper_16_139 (lower_trivial (oddPrimorial 16) 2)

theorem upper_18_139 : Upper (oddPrimorial 18) 139 60 :=
  upper_step 17 61 139 60 0
    (by decide) prime_17 upper_17_139 (lower_trivial (oddPrimorial 17) 2)

theorem upper_19_139 : Upper (oddPrimorial 19) 139 60 :=
  upper_step 18 67 139 60 0
    (by decide) prime_18 upper_18_139 (lower_trivial (oddPrimorial 18) 2)

theorem upper_20_139 : Upper (oddPrimorial 20) 139 60 :=
  upper_step 19 71 139 60 0
    (by decide) prime_19 upper_19_139 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_139 : Upper (oddPrimorial 21) 139 60 :=
  upper_step 20 73 139 60 0
    (by decide) prime_20 upper_20_139 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_139 : Upper (oddPrimorial 22) 139 60 :=
  upper_step 21 79 139 60 0
    (by decide) prime_21 upper_21_139 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_139 : Upper (oddPrimorial 23) 139 60 :=
  upper_step 22 83 139 60 0
    (by decide) prime_22 upper_22_139 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_139 : Upper (oddPrimorial 24) 139 60 :=
  upper_step 23 89 139 60 0
    (by decide) prime_23 upper_23_139 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_139 : Upper (oddPrimorial 25) 139 60 :=
  upper_step 24 97 139 60 0
    (by decide) prime_24 upper_24_139 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_139 : Upper (oddPrimorial 26) 139 60 :=
  upper_step 25 101 139 60 0
    (by decide) prime_25 upper_25_139 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_139 : Upper (oddPrimorial 27) 139 60 :=
  upper_step 26 103 139 60 0
    (by decide) prime_26 upper_26_139 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_139 : Upper (oddPrimorial 28) 139 60 :=
  upper_step 27 107 139 60 0
    (by decide) prime_27 upper_27_139 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_139 : Upper (oddPrimorial 29) 139 60 :=
  upper_step 28 109 139 60 0
    (by decide) prime_28 upper_28_139 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_139 : Upper (oddPrimorial 30) 139 60 :=
  upper_step 29 113 139 60 0
    (by decide) prime_29 upper_29_139 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_139 : Upper (oddPrimorial 31) 139 60 :=
  upper_step 30 127 139 60 0
    (by decide) prime_30 upper_30_139 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_139 : Upper (oddPrimorial 32) 139 60 :=
  upper_step 31 131 139 60 0
    (by decide) prime_31 upper_31_139 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_139 : Upper (oddPrimorial 33) 139 60 :=
  upper_step 32 137 139 60 0
    (by decide) prime_32 upper_32_139 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_139 : Upper (oddPrimorial 34) 139 60 :=
  upper_step 33 139 139 60 0
    (by decide) prime_33 upper_33_139 (lower_trivial (oddPrimorial 33) 1)

theorem lower_4_129 : Lower (oddPrimorial 4) 129 57 :=
  lower_base 129 9 wheel_lower_24

theorem upper_4_129 : Upper (oddPrimorial 4) 129 60 :=
  upper_base 129 12 wheel_upper_24

theorem upper_5_129 : Upper (oddPrimorial 5) 129 57 :=
  upper_step 4 11 129 60 3
    (by decide) prime_4 upper_4_129 lower_4_11

theorem upper_6_129 : Upper (oddPrimorial 6) 129 56 :=
  upper_step 5 13 129 57 1
    (by decide) prime_5 upper_5_129 lower_5_9

theorem upper_7_129 : Upper (oddPrimorial 7) 129 56 :=
  upper_step 6 17 129 56 0
    (by decide) prime_6 upper_6_129 (lower_trivial (oddPrimorial 6) 7)

theorem upper_8_129 : Upper (oddPrimorial 8) 129 56 :=
  upper_step 7 19 129 56 0
    (by decide) prime_7 upper_7_129 (lower_trivial (oddPrimorial 7) 6)

theorem upper_9_129 : Upper (oddPrimorial 9) 129 56 :=
  upper_step 8 23 129 56 0
    (by decide) prime_8 upper_8_129 (lower_trivial (oddPrimorial 8) 5)

theorem upper_10_129 : Upper (oddPrimorial 10) 129 56 :=
  upper_step 9 29 129 56 0
    (by decide) prime_9 upper_9_129 (lower_trivial (oddPrimorial 9) 4)

theorem upper_11_129 : Upper (oddPrimorial 11) 129 56 :=
  upper_step 10 31 129 56 0
    (by decide) prime_10 upper_10_129 (lower_trivial (oddPrimorial 10) 4)

theorem upper_12_129 : Upper (oddPrimorial 12) 129 56 :=
  upper_step 11 37 129 56 0
    (by decide) prime_11 upper_11_129 (lower_trivial (oddPrimorial 11) 3)

theorem upper_13_129 : Upper (oddPrimorial 13) 129 56 :=
  upper_step 12 41 129 56 0
    (by decide) prime_12 upper_12_129 (lower_trivial (oddPrimorial 12) 3)

theorem upper_14_129 : Upper (oddPrimorial 14) 129 56 :=
  upper_step 13 43 129 56 0
    (by decide) prime_13 upper_13_129 (lower_trivial (oddPrimorial 13) 3)

theorem upper_15_129 : Upper (oddPrimorial 15) 129 56 :=
  upper_step 14 47 129 56 0
    (by decide) prime_14 upper_14_129 (lower_trivial (oddPrimorial 14) 2)

theorem upper_16_129 : Upper (oddPrimorial 16) 129 56 :=
  upper_step 15 53 129 56 0
    (by decide) prime_15 upper_15_129 (lower_trivial (oddPrimorial 15) 2)

theorem upper_17_129 : Upper (oddPrimorial 17) 129 56 :=
  upper_step 16 59 129 56 0
    (by decide) prime_16 upper_16_129 (lower_trivial (oddPrimorial 16) 2)

theorem upper_18_129 : Upper (oddPrimorial 18) 129 56 :=
  upper_step 17 61 129 56 0
    (by decide) prime_17 upper_17_129 (lower_trivial (oddPrimorial 17) 2)

theorem upper_19_129 : Upper (oddPrimorial 19) 129 56 :=
  upper_step 18 67 129 56 0
    (by decide) prime_18 upper_18_129 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_129 : Upper (oddPrimorial 20) 129 56 :=
  upper_step 19 71 129 56 0
    (by decide) prime_19 upper_19_129 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_129 : Upper (oddPrimorial 21) 129 56 :=
  upper_step 20 73 129 56 0
    (by decide) prime_20 upper_20_129 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_129 : Upper (oddPrimorial 22) 129 56 :=
  upper_step 21 79 129 56 0
    (by decide) prime_21 upper_21_129 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_129 : Upper (oddPrimorial 23) 129 56 :=
  upper_step 22 83 129 56 0
    (by decide) prime_22 upper_22_129 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_129 : Upper (oddPrimorial 24) 129 56 :=
  upper_step 23 89 129 56 0
    (by decide) prime_23 upper_23_129 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_129 : Upper (oddPrimorial 25) 129 56 :=
  upper_step 24 97 129 56 0
    (by decide) prime_24 upper_24_129 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_129 : Upper (oddPrimorial 26) 129 56 :=
  upper_step 25 101 129 56 0
    (by decide) prime_25 upper_25_129 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_129 : Upper (oddPrimorial 27) 129 56 :=
  upper_step 26 103 129 56 0
    (by decide) prime_26 upper_26_129 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_129 : Upper (oddPrimorial 28) 129 56 :=
  upper_step 27 107 129 56 0
    (by decide) prime_27 upper_27_129 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_129 : Upper (oddPrimorial 29) 129 56 :=
  upper_step 28 109 129 56 0
    (by decide) prime_28 upper_28_129 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_129 : Upper (oddPrimorial 30) 129 56 :=
  upper_step 29 113 129 56 0
    (by decide) prime_29 upper_29_129 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_129 : Upper (oddPrimorial 31) 129 56 :=
  upper_step 30 127 129 56 0
    (by decide) prime_30 upper_30_129 (lower_trivial (oddPrimorial 30) 1)

theorem lower_4_167 : Lower (oddPrimorial 4) 167 75 :=
  lower_base 167 27 wheel_lower_62

theorem lower_5_167 : Lower (oddPrimorial 5) 167 66 :=
  lower_step 4 11 167 75 9
    (by decide) prime_4 lower_4_167 upper_4_16

theorem lower_6_167 : Lower (oddPrimorial 6) 167 59 :=
  lower_step 5 13 167 66 7
    (by decide) prime_5 lower_5_167 upper_5_13

theorem lower_7_167 : Lower (oddPrimorial 7) 167 53 :=
  lower_step 6 17 167 59 6
    (by decide) prime_6 lower_6_167 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_10)

theorem lower_8_167 : Lower (oddPrimorial 8) 167 47 :=
  lower_step 7 19 167 53 6
    (by decide) prime_7 lower_7_167 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_9)

theorem lower_9_167 : Lower (oddPrimorial 9) 167 42 :=
  lower_step 8 23 167 47 5
    (by decide) prime_8 lower_8_167 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_8)

theorem lower_10_167 : Lower (oddPrimorial 10) 167 38 :=
  lower_step 9 29 167 42 4
    (by decide) prime_9 lower_9_167 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_6)

theorem lower_4_248 : Lower (oddPrimorial 4) 248 112 :=
  lower_base 248 16 wheel_lower_38

theorem lower_5_248 : Lower (oddPrimorial 5) 248 100 :=
  lower_step 4 11 248 112 12
    (by decide) prime_4 lower_4_248 upper_4_23

theorem lower_6_248 : Lower (oddPrimorial 6) 248 89 :=
  lower_step 5 13 248 100 11
    (by decide) prime_5 lower_5_248 upper_5_20

theorem lower_7_248 : Lower (oddPrimorial 7) 248 81 :=
  lower_step 6 17 248 89 8
    (by decide) prime_6 lower_6_248 upper_6_15

theorem lower_8_248 : Lower (oddPrimorial 8) 248 73 :=
  lower_step 7 19 248 81 8
    (by decide) prime_7 lower_7_248 (upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 7 by decide)) upper_6_14)

theorem lower_9_248 : Lower (oddPrimorial 9) 248 66 :=
  lower_step 8 23 248 73 7
    (by decide) prime_8 lower_8_248 (upper_divisor_mono (oddPrimorial_dvd (show 5 ≤ 8 by decide)) upper_5_11)

theorem lower_4_335 : Lower (oddPrimorial 4) 335 152 :=
  lower_base 335 8 wheel_lower_20

theorem lower_5_335 : Lower (oddPrimorial 5) 335 136 :=
  lower_step 4 11 335 152 16
    (by decide) prime_4 lower_4_335 upper_4_31

theorem lower_6_335 : Lower (oddPrimorial 6) 335 122 :=
  lower_step 5 13 335 136 14
    (by decide) prime_5 lower_5_335 upper_5_26

theorem lower_7_335 : Lower (oddPrimorial 7) 335 111 :=
  lower_step 6 17 335 122 11
    (by decide) prime_6 lower_6_335 upper_6_20

theorem lower_8_335 : Lower (oddPrimorial 8) 335 101 :=
  lower_step 7 19 335 111 10
    (by decide) prime_7 lower_7_335 upper_7_18

theorem lower_4_511 : Lower (oddPrimorial 4) 511 232 :=
  lower_base 511 40 wheel_lower_91

theorem lower_5_511 : Lower (oddPrimorial 5) 511 209 :=
  lower_step 4 11 511 232 23
    (by decide) prime_4 lower_4_511 upper_4_47

theorem lower_6_511 : Lower (oddPrimorial 6) 511 189 :=
  lower_step 5 13 511 209 20
    (by decide) prime_5 lower_5_511 upper_5_40

theorem lower_7_511 : Lower (oddPrimorial 7) 511 173 :=
  lower_step 6 17 511 189 16
    (by decide) prime_6 lower_6_511 upper_6_31

theorem lower_4_318 : Lower (oddPrimorial 4) 318 144 :=
  lower_base 318 0 wheel_lower_3

theorem lower_5_318 : Lower (oddPrimorial 5) 318 129 :=
  lower_step 4 11 318 144 15
    (by decide) prime_4 lower_4_318 upper_4_29

theorem lower_6_318 : Lower (oddPrimorial 6) 318 116 :=
  lower_step 5 13 318 129 13
    (by decide) prime_5 lower_5_318 upper_5_25

theorem lower_7_318 : Lower (oddPrimorial 7) 318 105 :=
  lower_step 6 17 318 116 11
    (by decide) prime_6 lower_6_318 upper_6_19

theorem lower_4_192 : Lower (oddPrimorial 4) 192 86 :=
  lower_base 192 38 wheel_lower_87

theorem lower_5_192 : Lower (oddPrimorial 5) 192 76 :=
  lower_step 4 11 192 86 10
    (by decide) prime_4 lower_4_192 upper_4_18

theorem lower_6_192 : Lower (oddPrimorial 6) 192 68 :=
  lower_step 5 13 192 76 8
    (by decide) prime_5 lower_5_192 upper_5_15

theorem lower_7_192 : Lower (oddPrimorial 7) 192 61 :=
  lower_step 6 17 192 68 7
    (by decide) prime_6 lower_6_192 (upper_divisor_mono (oddPrimorial_dvd (show 5 ≤ 6 by decide)) upper_5_12)

theorem lower_4_571 : Lower (oddPrimorial 4) 571 259 :=
  lower_base 571 19 wheel_lower_46

theorem lower_5_571 : Lower (oddPrimorial 5) 571 233 :=
  lower_step 4 11 571 259 26
    (by decide) prime_4 lower_4_571 upper_4_52

theorem lower_6_571 : Lower (oddPrimorial 6) 571 211 :=
  lower_step 5 13 571 233 22
    (by decide) prime_5 lower_5_571 upper_5_44

theorem lower_4_305 : Lower (oddPrimorial 4) 305 138 :=
  lower_base 305 42 wheel_lower_95

theorem lower_5_305 : Lower (oddPrimorial 5) 305 124 :=
  lower_step 4 11 305 138 14
    (by decide) prime_4 lower_4_305 upper_4_28

theorem lower_6_305 : Lower (oddPrimorial 6) 305 112 :=
  lower_step 5 13 305 124 12
    (by decide) prime_5 lower_5_305 upper_5_24

theorem lower_4_166 : Lower (oddPrimorial 4) 166 74 :=
  lower_base 166 26 wheel_lower_61

theorem lower_5_166 : Lower (oddPrimorial 5) 166 65 :=
  lower_step 4 11 166 74 9
    (by decide) prime_4 lower_4_166 upper_4_16

theorem lower_6_166 : Lower (oddPrimorial 6) 166 58 :=
  lower_step 5 13 166 65 7
    (by decide) prime_5 lower_5_166 upper_5_13

theorem lower_4_554 : Lower (oddPrimorial 4) 554 252 :=
  lower_base 554 12 wheel_lower_29

theorem lower_5_554 : Lower (oddPrimorial 5) 554 227 :=
  lower_step 4 11 554 252 25
    (by decide) prime_4 lower_4_554 upper_4_51

theorem lower_4_366 : Lower (oddPrimorial 4) 366 166 :=
  lower_base 366 22 wheel_lower_51

theorem lower_5_366 : Lower (oddPrimorial 5) 366 149 :=
  lower_step 4 11 366 166 17
    (by decide) prime_4 lower_4_366 upper_4_34

theorem lower_4_207 : Lower (oddPrimorial 4) 207 94 :=
  lower_base 207 46 wheel_lower_102

theorem lower_5_207 : Lower (oddPrimorial 5) 207 83 :=
  lower_step 4 11 207 94 11
    (by decide) prime_4 lower_4_207 upper_4_19

theorem lower_4_883 : Lower (oddPrimorial 4) 883 402 :=
  lower_base 883 18 wheel_lower_43

theorem lower_4_495 : Lower (oddPrimorial 4) 495 225 :=
  lower_base 495 33 wheel_lower_75

theorem lower_4_344 : Lower (oddPrimorial 4) 344 156 :=
  lower_base 344 12 wheel_lower_29

theorem lower_4_209 : Lower (oddPrimorial 4) 209 95 :=
  lower_base 209 47 wheel_lower_104

end JacobsthalH612
