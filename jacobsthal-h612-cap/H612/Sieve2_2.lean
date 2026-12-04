import H612.Sieve1_0
import H612.Sieve1_1
import H612.Sieve1_2
import H612.Sieve1_3


namespace JacobsthalH612
open JacobsthalFormal

theorem upper_4_483 : Upper (oddPrimorial 4) 483 222 :=
  upper_base 483 30 wheel_upper_63

theorem upper_5_483 : Upper (oddPrimorial 5) 483 204 :=
  upper_step 4 11 483 222 18
    (by decide) prime_4 upper_4_483 lower_4_43

theorem upper_6_483 : Upper (oddPrimorial 6) 483 192 :=
  upper_step 5 13 483 204 12
    (by decide) prime_5 upper_5_483 lower_5_37

theorem upper_7_483 : Upper (oddPrimorial 7) 483 185 :=
  upper_step 6 17 483 192 7
    (by decide) prime_6 upper_6_483 lower_6_28

theorem upper_8_483 : Upper (oddPrimorial 8) 483 181 :=
  upper_step 7 19 483 185 4
    (by decide) prime_7 upper_7_483 lower_7_25

theorem upper_9_483 : Upper (oddPrimorial 9) 483 181 :=
  upper_step 8 23 483 181 0
    (by decide) prime_8 upper_8_483 (lower_trivial (oddPrimorial 8) 21)

theorem upper_10_483 : Upper (oddPrimorial 10) 483 181 :=
  upper_step 9 29 483 181 0
    (by decide) prime_9 upper_9_483 (lower_trivial (oddPrimorial 9) 16)

theorem upper_11_483 : Upper (oddPrimorial 11) 483 181 :=
  upper_step 10 31 483 181 0
    (by decide) prime_10 upper_10_483 (lower_trivial (oddPrimorial 10) 15)

theorem upper_12_483 : Upper (oddPrimorial 12) 483 181 :=
  upper_step 11 37 483 181 0
    (by decide) prime_11 upper_11_483 (lower_trivial (oddPrimorial 11) 13)

theorem upper_13_483 : Upper (oddPrimorial 13) 483 181 :=
  upper_step 12 41 483 181 0
    (by decide) prime_12 upper_12_483 (lower_trivial (oddPrimorial 12) 11)

theorem upper_14_483 : Upper (oddPrimorial 14) 483 181 :=
  upper_step 13 43 483 181 0
    (by decide) prime_13 upper_13_483 (lower_trivial (oddPrimorial 13) 11)

theorem upper_15_483 : Upper (oddPrimorial 15) 483 181 :=
  upper_step 14 47 483 181 0
    (by decide) prime_14 upper_14_483 (lower_trivial (oddPrimorial 14) 10)

theorem upper_16_483 : Upper (oddPrimorial 16) 483 181 :=
  upper_step 15 53 483 181 0
    (by decide) prime_15 upper_15_483 (lower_trivial (oddPrimorial 15) 9)

theorem upper_17_483 : Upper (oddPrimorial 17) 483 181 :=
  upper_step 16 59 483 181 0
    (by decide) prime_16 upper_16_483 (lower_trivial (oddPrimorial 16) 8)

theorem upper_18_483 : Upper (oddPrimorial 18) 483 181 :=
  upper_step 17 61 483 181 0
    (by decide) prime_17 upper_17_483 (lower_trivial (oddPrimorial 17) 7)

theorem upper_19_483 : Upper (oddPrimorial 19) 483 181 :=
  upper_step 18 67 483 181 0
    (by decide) prime_18 upper_18_483 (lower_trivial (oddPrimorial 18) 7)

theorem upper_20_483 : Upper (oddPrimorial 20) 483 181 :=
  upper_step 19 71 483 181 0
    (by decide) prime_19 upper_19_483 (lower_trivial (oddPrimorial 19) 6)

theorem upper_21_483 : Upper (oddPrimorial 21) 483 181 :=
  upper_step 20 73 483 181 0
    (by decide) prime_20 upper_20_483 (lower_trivial (oddPrimorial 20) 6)

theorem upper_22_483 : Upper (oddPrimorial 22) 483 181 :=
  upper_step 21 79 483 181 0
    (by decide) prime_21 upper_21_483 (lower_trivial (oddPrimorial 21) 6)

theorem upper_23_483 : Upper (oddPrimorial 23) 483 181 :=
  upper_step 22 83 483 181 0
    (by decide) prime_22 upper_22_483 (lower_trivial (oddPrimorial 22) 5)

theorem upper_24_483 : Upper (oddPrimorial 24) 483 181 :=
  upper_step 23 89 483 181 0
    (by decide) prime_23 upper_23_483 (lower_trivial (oddPrimorial 23) 5)

theorem upper_25_483 : Upper (oddPrimorial 25) 483 181 :=
  upper_step 24 97 483 181 0
    (by decide) prime_24 upper_24_483 (lower_trivial (oddPrimorial 24) 4)

theorem upper_26_483 : Upper (oddPrimorial 26) 483 181 :=
  upper_step 25 101 483 181 0
    (by decide) prime_25 upper_25_483 (lower_trivial (oddPrimorial 25) 4)

theorem upper_27_483 : Upper (oddPrimorial 27) 483 181 :=
  upper_step 26 103 483 181 0
    (by decide) prime_26 upper_26_483 (lower_trivial (oddPrimorial 26) 4)

theorem upper_28_483 : Upper (oddPrimorial 28) 483 181 :=
  upper_step 27 107 483 181 0
    (by decide) prime_27 upper_27_483 (lower_trivial (oddPrimorial 27) 4)

theorem upper_29_483 : Upper (oddPrimorial 29) 483 181 :=
  upper_step 28 109 483 181 0
    (by decide) prime_28 upper_28_483 (lower_trivial (oddPrimorial 28) 4)

theorem upper_30_483 : Upper (oddPrimorial 30) 483 181 :=
  upper_step 29 113 483 181 0
    (by decide) prime_29 upper_29_483 (lower_trivial (oddPrimorial 29) 4)

theorem upper_31_483 : Upper (oddPrimorial 31) 483 181 :=
  upper_step 30 127 483 181 0
    (by decide) prime_30 upper_30_483 (lower_trivial (oddPrimorial 30) 3)

theorem upper_32_483 : Upper (oddPrimorial 32) 483 181 :=
  upper_step 31 131 483 181 0
    (by decide) prime_31 upper_31_483 (lower_trivial (oddPrimorial 31) 3)

theorem upper_33_483 : Upper (oddPrimorial 33) 483 181 :=
  upper_step 32 137 483 181 0
    (by decide) prime_32 upper_32_483 (lower_trivial (oddPrimorial 32) 3)

theorem upper_34_483 : Upper (oddPrimorial 34) 483 181 :=
  upper_step 33 139 483 181 0
    (by decide) prime_33 upper_33_483 (lower_trivial (oddPrimorial 33) 3)

theorem upper_35_483 : Upper (oddPrimorial 35) 483 181 :=
  upper_step 34 149 483 181 0
    (by decide) prime_34 upper_34_483 (lower_trivial (oddPrimorial 34) 3)

theorem upper_36_483 : Upper (oddPrimorial 36) 483 181 :=
  upper_step 35 151 483 181 0
    (by decide) prime_35 upper_35_483 (lower_trivial (oddPrimorial 35) 3)

theorem upper_37_483 : Upper (oddPrimorial 37) 483 181 :=
  upper_step 36 157 483 181 0
    (by decide) prime_36 upper_36_483 (lower_trivial (oddPrimorial 36) 3)

theorem upper_38_483 : Upper (oddPrimorial 38) 483 181 :=
  upper_step 37 163 483 181 0
    (by decide) prime_37 upper_37_483 (lower_trivial (oddPrimorial 37) 2)

theorem upper_39_483 : Upper (oddPrimorial 39) 483 181 :=
  upper_step 38 167 483 181 0
    (by decide) prime_38 upper_38_483 (lower_trivial (oddPrimorial 38) 2)

theorem upper_40_483 : Upper (oddPrimorial 40) 483 181 :=
  upper_step 39 173 483 181 0
    (by decide) prime_39 upper_39_483 (lower_trivial (oddPrimorial 39) 2)

theorem upper_41_483 : Upper (oddPrimorial 41) 483 181 :=
  upper_step 40 179 483 181 0
    (by decide) prime_40 upper_40_483 (lower_trivial (oddPrimorial 40) 2)

theorem upper_42_483 : Upper (oddPrimorial 42) 483 181 :=
  upper_step 41 181 483 181 0
    (by decide) prime_41 upper_41_483 (lower_trivial (oddPrimorial 41) 2)

theorem upper_43_483 : Upper (oddPrimorial 43) 483 181 :=
  upper_step 42 191 483 181 0
    (by decide) prime_42 upper_42_483 (lower_trivial (oddPrimorial 42) 2)

theorem upper_44_483 : Upper (oddPrimorial 44) 483 181 :=
  upper_step 43 193 483 181 0
    (by decide) prime_43 upper_43_483 (lower_trivial (oddPrimorial 43) 2)

theorem upper_45_483 : Upper (oddPrimorial 45) 483 181 :=
  upper_step 44 197 483 181 0
    (by decide) prime_44 upper_44_483 (lower_trivial (oddPrimorial 44) 2)

theorem upper_46_483 : Upper (oddPrimorial 46) 483 181 :=
  upper_step 45 199 483 181 0
    (by decide) prime_45 upper_45_483 (lower_trivial (oddPrimorial 45) 2)

theorem upper_47_483 : Upper (oddPrimorial 47) 483 181 :=
  upper_step 46 211 483 181 0
    (by decide) prime_46 upper_46_483 (lower_trivial (oddPrimorial 46) 2)

theorem upper_48_483 : Upper (oddPrimorial 48) 483 181 :=
  upper_step 47 223 483 181 0
    (by decide) prime_47 upper_47_483 (lower_trivial (oddPrimorial 47) 2)

theorem upper_49_483 : Upper (oddPrimorial 49) 483 181 :=
  upper_step 48 227 483 181 0
    (by decide) prime_48 upper_48_483 (lower_trivial (oddPrimorial 48) 2)

theorem upper_50_483 : Upper (oddPrimorial 50) 483 181 :=
  upper_step 49 229 483 181 0
    (by decide) prime_49 upper_49_483 (lower_trivial (oddPrimorial 49) 2)

theorem upper_51_483 : Upper (oddPrimorial 51) 483 181 :=
  upper_step 50 233 483 181 0
    (by decide) prime_50 upper_50_483 (lower_trivial (oddPrimorial 50) 2)

theorem upper_52_483 : Upper (oddPrimorial 52) 483 181 :=
  upper_step 51 239 483 181 0
    (by decide) prime_51 upper_51_483 (lower_trivial (oddPrimorial 51) 2)

theorem upper_53_483 : Upper (oddPrimorial 53) 483 181 :=
  upper_step 52 241 483 181 0
    (by decide) prime_52 upper_52_483 (lower_trivial (oddPrimorial 52) 2)

theorem upper_54_483 : Upper (oddPrimorial 54) 483 181 :=
  upper_step 53 251 483 181 0
    (by decide) prime_53 upper_53_483 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_483 : Upper (oddPrimorial 55) 483 181 :=
  upper_step 54 257 483 181 0
    (by decide) prime_54 upper_54_483 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_483 : Upper (oddPrimorial 56) 483 181 :=
  upper_step 55 263 483 181 0
    (by decide) prime_55 upper_55_483 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_483 : Upper (oddPrimorial 57) 483 181 :=
  upper_step 56 269 483 181 0
    (by decide) prime_56 upper_56_483 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_483 : Upper (oddPrimorial 58) 483 181 :=
  upper_step 57 271 483 181 0
    (by decide) prime_57 upper_57_483 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_483 : Upper (oddPrimorial 59) 483 181 :=
  upper_step 58 277 483 181 0
    (by decide) prime_58 upper_58_483 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_483 : Upper (oddPrimorial 60) 483 181 :=
  upper_step 59 281 483 181 0
    (by decide) prime_59 upper_59_483 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_483 : Upper (oddPrimorial 61) 483 181 :=
  upper_step 60 283 483 181 0
    (by decide) prime_60 upper_60_483 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_483 : Upper (oddPrimorial 62) 483 181 :=
  upper_step 61 293 483 181 0
    (by decide) prime_61 upper_61_483 (lower_trivial (oddPrimorial 61) 1)

theorem upper_63_483 : Upper (oddPrimorial 63) 483 181 :=
  upper_step 62 307 483 181 0
    (by decide) prime_62 upper_62_483 (lower_trivial (oddPrimorial 62) 1)

theorem upper_64_483 : Upper (oddPrimorial 64) 483 181 :=
  upper_step 63 311 483 181 0
    (by decide) prime_63 upper_63_483 (lower_trivial (oddPrimorial 63) 1)

theorem upper_65_483 : Upper (oddPrimorial 65) 483 181 :=
  upper_step 64 313 483 181 0
    (by decide) prime_64 upper_64_483 (lower_trivial (oddPrimorial 64) 1)

theorem upper_66_483 : Upper (oddPrimorial 66) 483 181 :=
  upper_step 65 317 483 181 0
    (by decide) prime_65 upper_65_483 (lower_trivial (oddPrimorial 65) 1)

theorem upper_67_483 : Upper (oddPrimorial 67) 483 181 :=
  upper_step 66 331 483 181 0
    (by decide) prime_66 upper_66_483 (lower_trivial (oddPrimorial 66) 1)

theorem upper_68_483 : Upper (oddPrimorial 68) 483 181 :=
  upper_step 67 337 483 181 0
    (by decide) prime_67 upper_67_483 (lower_trivial (oddPrimorial 67) 1)

theorem upper_69_483 : Upper (oddPrimorial 69) 483 181 :=
  upper_step 68 347 483 181 0
    (by decide) prime_68 upper_68_483 (lower_trivial (oddPrimorial 68) 1)

theorem upper_70_483 : Upper (oddPrimorial 70) 483 181 :=
  upper_step 69 349 483 181 0
    (by decide) prime_69 upper_69_483 (lower_trivial (oddPrimorial 69) 1)

theorem upper_71_483 : Upper (oddPrimorial 71) 483 181 :=
  upper_step 70 353 483 181 0
    (by decide) prime_70 upper_70_483 (lower_trivial (oddPrimorial 70) 1)

theorem upper_72_483 : Upper (oddPrimorial 72) 483 181 :=
  upper_step 71 359 483 181 0
    (by decide) prime_71 upper_71_483 (lower_trivial (oddPrimorial 71) 1)

theorem upper_73_483 : Upper (oddPrimorial 73) 483 181 :=
  upper_step 72 367 483 181 0
    (by decide) prime_72 upper_72_483 (lower_trivial (oddPrimorial 72) 1)

theorem upper_74_483 : Upper (oddPrimorial 74) 483 181 :=
  upper_step 73 373 483 181 0
    (by decide) prime_73 upper_73_483 (lower_trivial (oddPrimorial 73) 1)

theorem upper_75_483 : Upper (oddPrimorial 75) 483 181 :=
  upper_step 74 379 483 181 0
    (by decide) prime_74 upper_74_483 (lower_trivial (oddPrimorial 74) 1)

theorem upper_76_483 : Upper (oddPrimorial 76) 483 181 :=
  upper_step 75 383 483 181 0
    (by decide) prime_75 upper_75_483 (lower_trivial (oddPrimorial 75) 1)

theorem upper_77_483 : Upper (oddPrimorial 77) 483 181 :=
  upper_step 76 389 483 181 0
    (by decide) prime_76 upper_76_483 (lower_trivial (oddPrimorial 76) 1)

theorem upper_78_483 : Upper (oddPrimorial 78) 483 181 :=
  upper_step 77 397 483 181 0
    (by decide) prime_77 upper_77_483 (lower_trivial (oddPrimorial 77) 1)

theorem upper_79_483 : Upper (oddPrimorial 79) 483 181 :=
  upper_step 78 401 483 181 0
    (by decide) prime_78 upper_78_483 (lower_trivial (oddPrimorial 78) 1)

theorem upper_80_483 : Upper (oddPrimorial 80) 483 181 :=
  upper_step 79 409 483 181 0
    (by decide) prime_79 upper_79_483 (lower_trivial (oddPrimorial 79) 1)

theorem upper_81_483 : Upper (oddPrimorial 81) 483 181 :=
  upper_step 80 419 483 181 0
    (by decide) prime_80 upper_80_483 (lower_trivial (oddPrimorial 80) 1)

theorem upper_82_483 : Upper (oddPrimorial 82) 483 181 :=
  upper_step 81 421 483 181 0
    (by decide) prime_81 upper_81_483 (lower_trivial (oddPrimorial 81) 1)

theorem upper_83_483 : Upper (oddPrimorial 83) 483 181 :=
  upper_step 82 431 483 181 0
    (by decide) prime_82 upper_82_483 (lower_trivial (oddPrimorial 82) 1)

theorem upper_84_483 : Upper (oddPrimorial 84) 483 181 :=
  upper_step 83 433 483 181 0
    (by decide) prime_83 upper_83_483 (lower_trivial (oddPrimorial 83) 1)

theorem upper_85_483 : Upper (oddPrimorial 85) 483 181 :=
  upper_step 84 439 483 181 0
    (by decide) prime_84 upper_84_483 (lower_trivial (oddPrimorial 84) 1)

theorem upper_86_483 : Upper (oddPrimorial 86) 483 181 :=
  upper_step 85 443 483 181 0
    (by decide) prime_85 upper_85_483 (lower_trivial (oddPrimorial 85) 1)

theorem upper_87_483 : Upper (oddPrimorial 87) 483 181 :=
  upper_step 86 449 483 181 0
    (by decide) prime_86 upper_86_483 (lower_trivial (oddPrimorial 86) 1)

theorem upper_88_483 : Upper (oddPrimorial 88) 483 181 :=
  upper_step 87 457 483 181 0
    (by decide) prime_87 upper_87_483 (lower_trivial (oddPrimorial 87) 1)

theorem upper_89_483 : Upper (oddPrimorial 89) 483 181 :=
  upper_step 88 461 483 181 0
    (by decide) prime_88 upper_88_483 (lower_trivial (oddPrimorial 88) 1)

theorem upper_4_490 : Upper (oddPrimorial 4) 490 225 :=
  upper_base 490 33 wheel_upper_70

theorem upper_5_490 : Upper (oddPrimorial 5) 490 207 :=
  upper_step 4 11 490 225 18
    (by decide) prime_4 upper_4_490 lower_4_44

theorem upper_6_490 : Upper (oddPrimorial 6) 490 195 :=
  upper_step 5 13 490 207 12
    (by decide) prime_5 upper_5_490 lower_5_37

theorem upper_7_490 : Upper (oddPrimorial 7) 490 188 :=
  upper_step 6 17 490 195 7
    (by decide) prime_6 upper_6_490 lower_6_28

theorem upper_8_490 : Upper (oddPrimorial 8) 490 184 :=
  upper_step 7 19 490 188 4
    (by decide) prime_7 upper_7_490 lower_7_25

theorem upper_9_490 : Upper (oddPrimorial 9) 490 184 :=
  upper_step 8 23 490 184 0
    (by decide) prime_8 upper_8_490 (lower_trivial (oddPrimorial 8) 21)

theorem upper_10_490 : Upper (oddPrimorial 10) 490 184 :=
  upper_step 9 29 490 184 0
    (by decide) prime_9 upper_9_490 (lower_trivial (oddPrimorial 9) 16)

theorem upper_11_490 : Upper (oddPrimorial 11) 490 184 :=
  upper_step 10 31 490 184 0
    (by decide) prime_10 upper_10_490 (lower_trivial (oddPrimorial 10) 15)

theorem upper_12_490 : Upper (oddPrimorial 12) 490 184 :=
  upper_step 11 37 490 184 0
    (by decide) prime_11 upper_11_490 (lower_trivial (oddPrimorial 11) 13)

theorem upper_13_490 : Upper (oddPrimorial 13) 490 184 :=
  upper_step 12 41 490 184 0
    (by decide) prime_12 upper_12_490 (lower_trivial (oddPrimorial 12) 11)

theorem upper_14_490 : Upper (oddPrimorial 14) 490 184 :=
  upper_step 13 43 490 184 0
    (by decide) prime_13 upper_13_490 (lower_trivial (oddPrimorial 13) 11)

theorem upper_15_490 : Upper (oddPrimorial 15) 490 184 :=
  upper_step 14 47 490 184 0
    (by decide) prime_14 upper_14_490 (lower_trivial (oddPrimorial 14) 10)

theorem upper_16_490 : Upper (oddPrimorial 16) 490 184 :=
  upper_step 15 53 490 184 0
    (by decide) prime_15 upper_15_490 (lower_trivial (oddPrimorial 15) 9)

theorem upper_17_490 : Upper (oddPrimorial 17) 490 184 :=
  upper_step 16 59 490 184 0
    (by decide) prime_16 upper_16_490 (lower_trivial (oddPrimorial 16) 8)

theorem upper_18_490 : Upper (oddPrimorial 18) 490 184 :=
  upper_step 17 61 490 184 0
    (by decide) prime_17 upper_17_490 (lower_trivial (oddPrimorial 17) 8)

theorem upper_19_490 : Upper (oddPrimorial 19) 490 184 :=
  upper_step 18 67 490 184 0
    (by decide) prime_18 upper_18_490 (lower_trivial (oddPrimorial 18) 7)

theorem upper_20_490 : Upper (oddPrimorial 20) 490 184 :=
  upper_step 19 71 490 184 0
    (by decide) prime_19 upper_19_490 (lower_trivial (oddPrimorial 19) 6)

theorem upper_21_490 : Upper (oddPrimorial 21) 490 184 :=
  upper_step 20 73 490 184 0
    (by decide) prime_20 upper_20_490 (lower_trivial (oddPrimorial 20) 6)

theorem upper_22_490 : Upper (oddPrimorial 22) 490 184 :=
  upper_step 21 79 490 184 0
    (by decide) prime_21 upper_21_490 (lower_trivial (oddPrimorial 21) 6)

theorem upper_23_490 : Upper (oddPrimorial 23) 490 184 :=
  upper_step 22 83 490 184 0
    (by decide) prime_22 upper_22_490 (lower_trivial (oddPrimorial 22) 5)

theorem upper_24_490 : Upper (oddPrimorial 24) 490 184 :=
  upper_step 23 89 490 184 0
    (by decide) prime_23 upper_23_490 (lower_trivial (oddPrimorial 23) 5)

theorem upper_25_490 : Upper (oddPrimorial 25) 490 184 :=
  upper_step 24 97 490 184 0
    (by decide) prime_24 upper_24_490 (lower_trivial (oddPrimorial 24) 5)

theorem upper_26_490 : Upper (oddPrimorial 26) 490 184 :=
  upper_step 25 101 490 184 0
    (by decide) prime_25 upper_25_490 (lower_trivial (oddPrimorial 25) 4)

theorem upper_27_490 : Upper (oddPrimorial 27) 490 184 :=
  upper_step 26 103 490 184 0
    (by decide) prime_26 upper_26_490 (lower_trivial (oddPrimorial 26) 4)

theorem upper_28_490 : Upper (oddPrimorial 28) 490 184 :=
  upper_step 27 107 490 184 0
    (by decide) prime_27 upper_27_490 (lower_trivial (oddPrimorial 27) 4)

theorem upper_29_490 : Upper (oddPrimorial 29) 490 184 :=
  upper_step 28 109 490 184 0
    (by decide) prime_28 upper_28_490 (lower_trivial (oddPrimorial 28) 4)

theorem upper_30_490 : Upper (oddPrimorial 30) 490 184 :=
  upper_step 29 113 490 184 0
    (by decide) prime_29 upper_29_490 (lower_trivial (oddPrimorial 29) 4)

theorem upper_31_490 : Upper (oddPrimorial 31) 490 184 :=
  upper_step 30 127 490 184 0
    (by decide) prime_30 upper_30_490 (lower_trivial (oddPrimorial 30) 3)

theorem upper_32_490 : Upper (oddPrimorial 32) 490 184 :=
  upper_step 31 131 490 184 0
    (by decide) prime_31 upper_31_490 (lower_trivial (oddPrimorial 31) 3)

theorem upper_33_490 : Upper (oddPrimorial 33) 490 184 :=
  upper_step 32 137 490 184 0
    (by decide) prime_32 upper_32_490 (lower_trivial (oddPrimorial 32) 3)

theorem upper_34_490 : Upper (oddPrimorial 34) 490 184 :=
  upper_step 33 139 490 184 0
    (by decide) prime_33 upper_33_490 (lower_trivial (oddPrimorial 33) 3)

theorem upper_35_490 : Upper (oddPrimorial 35) 490 184 :=
  upper_step 34 149 490 184 0
    (by decide) prime_34 upper_34_490 (lower_trivial (oddPrimorial 34) 3)

theorem upper_36_490 : Upper (oddPrimorial 36) 490 184 :=
  upper_step 35 151 490 184 0
    (by decide) prime_35 upper_35_490 (lower_trivial (oddPrimorial 35) 3)

theorem upper_37_490 : Upper (oddPrimorial 37) 490 184 :=
  upper_step 36 157 490 184 0
    (by decide) prime_36 upper_36_490 (lower_trivial (oddPrimorial 36) 3)

theorem upper_38_490 : Upper (oddPrimorial 38) 490 184 :=
  upper_step 37 163 490 184 0
    (by decide) prime_37 upper_37_490 (lower_trivial (oddPrimorial 37) 3)

theorem upper_39_490 : Upper (oddPrimorial 39) 490 184 :=
  upper_step 38 167 490 184 0
    (by decide) prime_38 upper_38_490 (lower_trivial (oddPrimorial 38) 2)

theorem upper_40_490 : Upper (oddPrimorial 40) 490 184 :=
  upper_step 39 173 490 184 0
    (by decide) prime_39 upper_39_490 (lower_trivial (oddPrimorial 39) 2)

theorem upper_41_490 : Upper (oddPrimorial 41) 490 184 :=
  upper_step 40 179 490 184 0
    (by decide) prime_40 upper_40_490 (lower_trivial (oddPrimorial 40) 2)

theorem upper_42_490 : Upper (oddPrimorial 42) 490 184 :=
  upper_step 41 181 490 184 0
    (by decide) prime_41 upper_41_490 (lower_trivial (oddPrimorial 41) 2)

theorem upper_43_490 : Upper (oddPrimorial 43) 490 184 :=
  upper_step 42 191 490 184 0
    (by decide) prime_42 upper_42_490 (lower_trivial (oddPrimorial 42) 2)

theorem upper_44_490 : Upper (oddPrimorial 44) 490 184 :=
  upper_step 43 193 490 184 0
    (by decide) prime_43 upper_43_490 (lower_trivial (oddPrimorial 43) 2)

theorem upper_45_490 : Upper (oddPrimorial 45) 490 184 :=
  upper_step 44 197 490 184 0
    (by decide) prime_44 upper_44_490 (lower_trivial (oddPrimorial 44) 2)

theorem upper_46_490 : Upper (oddPrimorial 46) 490 184 :=
  upper_step 45 199 490 184 0
    (by decide) prime_45 upper_45_490 (lower_trivial (oddPrimorial 45) 2)

theorem upper_47_490 : Upper (oddPrimorial 47) 490 184 :=
  upper_step 46 211 490 184 0
    (by decide) prime_46 upper_46_490 (lower_trivial (oddPrimorial 46) 2)

theorem upper_48_490 : Upper (oddPrimorial 48) 490 184 :=
  upper_step 47 223 490 184 0
    (by decide) prime_47 upper_47_490 (lower_trivial (oddPrimorial 47) 2)

theorem upper_49_490 : Upper (oddPrimorial 49) 490 184 :=
  upper_step 48 227 490 184 0
    (by decide) prime_48 upper_48_490 (lower_trivial (oddPrimorial 48) 2)

theorem upper_50_490 : Upper (oddPrimorial 50) 490 184 :=
  upper_step 49 229 490 184 0
    (by decide) prime_49 upper_49_490 (lower_trivial (oddPrimorial 49) 2)

theorem upper_51_490 : Upper (oddPrimorial 51) 490 184 :=
  upper_step 50 233 490 184 0
    (by decide) prime_50 upper_50_490 (lower_trivial (oddPrimorial 50) 2)

theorem upper_52_490 : Upper (oddPrimorial 52) 490 184 :=
  upper_step 51 239 490 184 0
    (by decide) prime_51 upper_51_490 (lower_trivial (oddPrimorial 51) 2)

theorem upper_53_490 : Upper (oddPrimorial 53) 490 184 :=
  upper_step 52 241 490 184 0
    (by decide) prime_52 upper_52_490 (lower_trivial (oddPrimorial 52) 2)

theorem upper_54_490 : Upper (oddPrimorial 54) 490 184 :=
  upper_step 53 251 490 184 0
    (by decide) prime_53 upper_53_490 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_490 : Upper (oddPrimorial 55) 490 184 :=
  upper_step 54 257 490 184 0
    (by decide) prime_54 upper_54_490 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_490 : Upper (oddPrimorial 56) 490 184 :=
  upper_step 55 263 490 184 0
    (by decide) prime_55 upper_55_490 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_490 : Upper (oddPrimorial 57) 490 184 :=
  upper_step 56 269 490 184 0
    (by decide) prime_56 upper_56_490 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_490 : Upper (oddPrimorial 58) 490 184 :=
  upper_step 57 271 490 184 0
    (by decide) prime_57 upper_57_490 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_490 : Upper (oddPrimorial 59) 490 184 :=
  upper_step 58 277 490 184 0
    (by decide) prime_58 upper_58_490 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_490 : Upper (oddPrimorial 60) 490 184 :=
  upper_step 59 281 490 184 0
    (by decide) prime_59 upper_59_490 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_490 : Upper (oddPrimorial 61) 490 184 :=
  upper_step 60 283 490 184 0
    (by decide) prime_60 upper_60_490 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_490 : Upper (oddPrimorial 62) 490 184 :=
  upper_step 61 293 490 184 0
    (by decide) prime_61 upper_61_490 (lower_trivial (oddPrimorial 61) 1)

theorem upper_63_490 : Upper (oddPrimorial 63) 490 184 :=
  upper_step 62 307 490 184 0
    (by decide) prime_62 upper_62_490 (lower_trivial (oddPrimorial 62) 1)

theorem upper_64_490 : Upper (oddPrimorial 64) 490 184 :=
  upper_step 63 311 490 184 0
    (by decide) prime_63 upper_63_490 (lower_trivial (oddPrimorial 63) 1)

theorem upper_65_490 : Upper (oddPrimorial 65) 490 184 :=
  upper_step 64 313 490 184 0
    (by decide) prime_64 upper_64_490 (lower_trivial (oddPrimorial 64) 1)

theorem upper_66_490 : Upper (oddPrimorial 66) 490 184 :=
  upper_step 65 317 490 184 0
    (by decide) prime_65 upper_65_490 (lower_trivial (oddPrimorial 65) 1)

theorem upper_67_490 : Upper (oddPrimorial 67) 490 184 :=
  upper_step 66 331 490 184 0
    (by decide) prime_66 upper_66_490 (lower_trivial (oddPrimorial 66) 1)

theorem upper_68_490 : Upper (oddPrimorial 68) 490 184 :=
  upper_step 67 337 490 184 0
    (by decide) prime_67 upper_67_490 (lower_trivial (oddPrimorial 67) 1)

theorem upper_69_490 : Upper (oddPrimorial 69) 490 184 :=
  upper_step 68 347 490 184 0
    (by decide) prime_68 upper_68_490 (lower_trivial (oddPrimorial 68) 1)

theorem upper_70_490 : Upper (oddPrimorial 70) 490 184 :=
  upper_step 69 349 490 184 0
    (by decide) prime_69 upper_69_490 (lower_trivial (oddPrimorial 69) 1)

theorem upper_71_490 : Upper (oddPrimorial 71) 490 184 :=
  upper_step 70 353 490 184 0
    (by decide) prime_70 upper_70_490 (lower_trivial (oddPrimorial 70) 1)

theorem upper_72_490 : Upper (oddPrimorial 72) 490 184 :=
  upper_step 71 359 490 184 0
    (by decide) prime_71 upper_71_490 (lower_trivial (oddPrimorial 71) 1)

theorem upper_73_490 : Upper (oddPrimorial 73) 490 184 :=
  upper_step 72 367 490 184 0
    (by decide) prime_72 upper_72_490 (lower_trivial (oddPrimorial 72) 1)

theorem upper_74_490 : Upper (oddPrimorial 74) 490 184 :=
  upper_step 73 373 490 184 0
    (by decide) prime_73 upper_73_490 (lower_trivial (oddPrimorial 73) 1)

theorem upper_75_490 : Upper (oddPrimorial 75) 490 184 :=
  upper_step 74 379 490 184 0
    (by decide) prime_74 upper_74_490 (lower_trivial (oddPrimorial 74) 1)

theorem upper_76_490 : Upper (oddPrimorial 76) 490 184 :=
  upper_step 75 383 490 184 0
    (by decide) prime_75 upper_75_490 (lower_trivial (oddPrimorial 75) 1)

theorem upper_77_490 : Upper (oddPrimorial 77) 490 184 :=
  upper_step 76 389 490 184 0
    (by decide) prime_76 upper_76_490 (lower_trivial (oddPrimorial 76) 1)

theorem upper_78_490 : Upper (oddPrimorial 78) 490 184 :=
  upper_step 77 397 490 184 0
    (by decide) prime_77 upper_77_490 (lower_trivial (oddPrimorial 77) 1)

theorem upper_79_490 : Upper (oddPrimorial 79) 490 184 :=
  upper_step 78 401 490 184 0
    (by decide) prime_78 upper_78_490 (lower_trivial (oddPrimorial 78) 1)

theorem upper_80_490 : Upper (oddPrimorial 80) 490 184 :=
  upper_step 79 409 490 184 0
    (by decide) prime_79 upper_79_490 (lower_trivial (oddPrimorial 79) 1)

theorem upper_81_490 : Upper (oddPrimorial 81) 490 184 :=
  upper_step 80 419 490 184 0
    (by decide) prime_80 upper_80_490 (lower_trivial (oddPrimorial 80) 1)

theorem upper_82_490 : Upper (oddPrimorial 82) 490 184 :=
  upper_step 81 421 490 184 0
    (by decide) prime_81 upper_81_490 (lower_trivial (oddPrimorial 81) 1)

theorem upper_83_490 : Upper (oddPrimorial 83) 490 184 :=
  upper_step 82 431 490 184 0
    (by decide) prime_82 upper_82_490 (lower_trivial (oddPrimorial 82) 1)

theorem upper_84_490 : Upper (oddPrimorial 84) 490 184 :=
  upper_step 83 433 490 184 0
    (by decide) prime_83 upper_83_490 (lower_trivial (oddPrimorial 83) 1)

theorem upper_85_490 : Upper (oddPrimorial 85) 490 184 :=
  upper_step 84 439 490 184 0
    (by decide) prime_84 upper_84_490 (lower_trivial (oddPrimorial 84) 1)

theorem upper_86_490 : Upper (oddPrimorial 86) 490 184 :=
  upper_step 85 443 490 184 0
    (by decide) prime_85 upper_85_490 (lower_trivial (oddPrimorial 85) 1)

theorem upper_87_490 : Upper (oddPrimorial 87) 490 184 :=
  upper_step 86 449 490 184 0
    (by decide) prime_86 upper_86_490 (lower_trivial (oddPrimorial 86) 1)

theorem upper_4_498 : Upper (oddPrimorial 4) 498 229 :=
  upper_base 498 37 wheel_upper_78

theorem upper_5_498 : Upper (oddPrimorial 5) 498 210 :=
  upper_step 4 11 498 229 19
    (by decide) prime_4 upper_4_498 lower_4_45

theorem upper_6_498 : Upper (oddPrimorial 6) 498 197 :=
  upper_step 5 13 498 210 13
    (by decide) prime_5 upper_5_498 lower_5_38

theorem upper_7_498 : Upper (oddPrimorial 7) 498 189 :=
  upper_step 6 17 498 197 8
    (by decide) prime_6 upper_6_498 lower_6_29

theorem upper_8_498 : Upper (oddPrimorial 8) 498 185 :=
  upper_step 7 19 498 189 4
    (by decide) prime_7 upper_7_498 lower_7_26

theorem upper_9_498 : Upper (oddPrimorial 9) 498 185 :=
  upper_step 8 23 498 185 0
    (by decide) prime_8 upper_8_498 (lower_trivial (oddPrimorial 8) 21)

theorem upper_10_498 : Upper (oddPrimorial 10) 498 185 :=
  upper_step 9 29 498 185 0
    (by decide) prime_9 upper_9_498 (lower_trivial (oddPrimorial 9) 17)

theorem upper_11_498 : Upper (oddPrimorial 11) 498 185 :=
  upper_step 10 31 498 185 0
    (by decide) prime_10 upper_10_498 (lower_trivial (oddPrimorial 10) 16)

theorem upper_12_498 : Upper (oddPrimorial 12) 498 185 :=
  upper_step 11 37 498 185 0
    (by decide) prime_11 upper_11_498 (lower_trivial (oddPrimorial 11) 13)

theorem upper_13_498 : Upper (oddPrimorial 13) 498 185 :=
  upper_step 12 41 498 185 0
    (by decide) prime_12 upper_12_498 (lower_trivial (oddPrimorial 12) 12)

theorem upper_14_498 : Upper (oddPrimorial 14) 498 185 :=
  upper_step 13 43 498 185 0
    (by decide) prime_13 upper_13_498 (lower_trivial (oddPrimorial 13) 11)

theorem upper_15_498 : Upper (oddPrimorial 15) 498 185 :=
  upper_step 14 47 498 185 0
    (by decide) prime_14 upper_14_498 (lower_trivial (oddPrimorial 14) 10)

theorem upper_16_498 : Upper (oddPrimorial 16) 498 185 :=
  upper_step 15 53 498 185 0
    (by decide) prime_15 upper_15_498 (lower_trivial (oddPrimorial 15) 9)

theorem upper_17_498 : Upper (oddPrimorial 17) 498 185 :=
  upper_step 16 59 498 185 0
    (by decide) prime_16 upper_16_498 (lower_trivial (oddPrimorial 16) 8)

theorem upper_18_498 : Upper (oddPrimorial 18) 498 185 :=
  upper_step 17 61 498 185 0
    (by decide) prime_17 upper_17_498 (lower_trivial (oddPrimorial 17) 8)

theorem upper_19_498 : Upper (oddPrimorial 19) 498 185 :=
  upper_step 18 67 498 185 0
    (by decide) prime_18 upper_18_498 (lower_trivial (oddPrimorial 18) 7)

theorem upper_20_498 : Upper (oddPrimorial 20) 498 185 :=
  upper_step 19 71 498 185 0
    (by decide) prime_19 upper_19_498 (lower_trivial (oddPrimorial 19) 7)

theorem upper_21_498 : Upper (oddPrimorial 21) 498 185 :=
  upper_step 20 73 498 185 0
    (by decide) prime_20 upper_20_498 (lower_trivial (oddPrimorial 20) 6)

theorem upper_22_498 : Upper (oddPrimorial 22) 498 185 :=
  upper_step 21 79 498 185 0
    (by decide) prime_21 upper_21_498 (lower_trivial (oddPrimorial 21) 6)

theorem upper_23_498 : Upper (oddPrimorial 23) 498 185 :=
  upper_step 22 83 498 185 0
    (by decide) prime_22 upper_22_498 (lower_trivial (oddPrimorial 22) 6)

theorem upper_24_498 : Upper (oddPrimorial 24) 498 185 :=
  upper_step 23 89 498 185 0
    (by decide) prime_23 upper_23_498 (lower_trivial (oddPrimorial 23) 5)

theorem upper_25_498 : Upper (oddPrimorial 25) 498 185 :=
  upper_step 24 97 498 185 0
    (by decide) prime_24 upper_24_498 (lower_trivial (oddPrimorial 24) 5)

theorem upper_26_498 : Upper (oddPrimorial 26) 498 185 :=
  upper_step 25 101 498 185 0
    (by decide) prime_25 upper_25_498 (lower_trivial (oddPrimorial 25) 4)

theorem upper_27_498 : Upper (oddPrimorial 27) 498 185 :=
  upper_step 26 103 498 185 0
    (by decide) prime_26 upper_26_498 (lower_trivial (oddPrimorial 26) 4)

theorem upper_28_498 : Upper (oddPrimorial 28) 498 185 :=
  upper_step 27 107 498 185 0
    (by decide) prime_27 upper_27_498 (lower_trivial (oddPrimorial 27) 4)

theorem upper_29_498 : Upper (oddPrimorial 29) 498 185 :=
  upper_step 28 109 498 185 0
    (by decide) prime_28 upper_28_498 (lower_trivial (oddPrimorial 28) 4)

theorem upper_30_498 : Upper (oddPrimorial 30) 498 185 :=
  upper_step 29 113 498 185 0
    (by decide) prime_29 upper_29_498 (lower_trivial (oddPrimorial 29) 4)

theorem upper_31_498 : Upper (oddPrimorial 31) 498 185 :=
  upper_step 30 127 498 185 0
    (by decide) prime_30 upper_30_498 (lower_trivial (oddPrimorial 30) 3)

theorem upper_32_498 : Upper (oddPrimorial 32) 498 185 :=
  upper_step 31 131 498 185 0
    (by decide) prime_31 upper_31_498 (lower_trivial (oddPrimorial 31) 3)

theorem upper_33_498 : Upper (oddPrimorial 33) 498 185 :=
  upper_step 32 137 498 185 0
    (by decide) prime_32 upper_32_498 (lower_trivial (oddPrimorial 32) 3)

theorem upper_34_498 : Upper (oddPrimorial 34) 498 185 :=
  upper_step 33 139 498 185 0
    (by decide) prime_33 upper_33_498 (lower_trivial (oddPrimorial 33) 3)

theorem upper_35_498 : Upper (oddPrimorial 35) 498 185 :=
  upper_step 34 149 498 185 0
    (by decide) prime_34 upper_34_498 (lower_trivial (oddPrimorial 34) 3)

theorem upper_36_498 : Upper (oddPrimorial 36) 498 185 :=
  upper_step 35 151 498 185 0
    (by decide) prime_35 upper_35_498 (lower_trivial (oddPrimorial 35) 3)

theorem upper_37_498 : Upper (oddPrimorial 37) 498 185 :=
  upper_step 36 157 498 185 0
    (by decide) prime_36 upper_36_498 (lower_trivial (oddPrimorial 36) 3)

theorem upper_38_498 : Upper (oddPrimorial 38) 498 185 :=
  upper_step 37 163 498 185 0
    (by decide) prime_37 upper_37_498 (lower_trivial (oddPrimorial 37) 3)

theorem upper_39_498 : Upper (oddPrimorial 39) 498 185 :=
  upper_step 38 167 498 185 0
    (by decide) prime_38 upper_38_498 (lower_trivial (oddPrimorial 38) 2)

theorem upper_40_498 : Upper (oddPrimorial 40) 498 185 :=
  upper_step 39 173 498 185 0
    (by decide) prime_39 upper_39_498 (lower_trivial (oddPrimorial 39) 2)

theorem upper_41_498 : Upper (oddPrimorial 41) 498 185 :=
  upper_step 40 179 498 185 0
    (by decide) prime_40 upper_40_498 (lower_trivial (oddPrimorial 40) 2)

theorem upper_42_498 : Upper (oddPrimorial 42) 498 185 :=
  upper_step 41 181 498 185 0
    (by decide) prime_41 upper_41_498 (lower_trivial (oddPrimorial 41) 2)

theorem upper_43_498 : Upper (oddPrimorial 43) 498 185 :=
  upper_step 42 191 498 185 0
    (by decide) prime_42 upper_42_498 (lower_trivial (oddPrimorial 42) 2)

theorem upper_44_498 : Upper (oddPrimorial 44) 498 185 :=
  upper_step 43 193 498 185 0
    (by decide) prime_43 upper_43_498 (lower_trivial (oddPrimorial 43) 2)

theorem upper_45_498 : Upper (oddPrimorial 45) 498 185 :=
  upper_step 44 197 498 185 0
    (by decide) prime_44 upper_44_498 (lower_trivial (oddPrimorial 44) 2)

theorem upper_46_498 : Upper (oddPrimorial 46) 498 185 :=
  upper_step 45 199 498 185 0
    (by decide) prime_45 upper_45_498 (lower_trivial (oddPrimorial 45) 2)

theorem upper_47_498 : Upper (oddPrimorial 47) 498 185 :=
  upper_step 46 211 498 185 0
    (by decide) prime_46 upper_46_498 (lower_trivial (oddPrimorial 46) 2)

theorem upper_48_498 : Upper (oddPrimorial 48) 498 185 :=
  upper_step 47 223 498 185 0
    (by decide) prime_47 upper_47_498 (lower_trivial (oddPrimorial 47) 2)

theorem upper_49_498 : Upper (oddPrimorial 49) 498 185 :=
  upper_step 48 227 498 185 0
    (by decide) prime_48 upper_48_498 (lower_trivial (oddPrimorial 48) 2)

theorem upper_50_498 : Upper (oddPrimorial 50) 498 185 :=
  upper_step 49 229 498 185 0
    (by decide) prime_49 upper_49_498 (lower_trivial (oddPrimorial 49) 2)

theorem upper_51_498 : Upper (oddPrimorial 51) 498 185 :=
  upper_step 50 233 498 185 0
    (by decide) prime_50 upper_50_498 (lower_trivial (oddPrimorial 50) 2)

theorem upper_52_498 : Upper (oddPrimorial 52) 498 185 :=
  upper_step 51 239 498 185 0
    (by decide) prime_51 upper_51_498 (lower_trivial (oddPrimorial 51) 2)

theorem upper_53_498 : Upper (oddPrimorial 53) 498 185 :=
  upper_step 52 241 498 185 0
    (by decide) prime_52 upper_52_498 (lower_trivial (oddPrimorial 52) 2)

theorem upper_54_498 : Upper (oddPrimorial 54) 498 185 :=
  upper_step 53 251 498 185 0
    (by decide) prime_53 upper_53_498 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_498 : Upper (oddPrimorial 55) 498 185 :=
  upper_step 54 257 498 185 0
    (by decide) prime_54 upper_54_498 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_498 : Upper (oddPrimorial 56) 498 185 :=
  upper_step 55 263 498 185 0
    (by decide) prime_55 upper_55_498 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_498 : Upper (oddPrimorial 57) 498 185 :=
  upper_step 56 269 498 185 0
    (by decide) prime_56 upper_56_498 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_498 : Upper (oddPrimorial 58) 498 185 :=
  upper_step 57 271 498 185 0
    (by decide) prime_57 upper_57_498 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_498 : Upper (oddPrimorial 59) 498 185 :=
  upper_step 58 277 498 185 0
    (by decide) prime_58 upper_58_498 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_498 : Upper (oddPrimorial 60) 498 185 :=
  upper_step 59 281 498 185 0
    (by decide) prime_59 upper_59_498 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_498 : Upper (oddPrimorial 61) 498 185 :=
  upper_step 60 283 498 185 0
    (by decide) prime_60 upper_60_498 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_498 : Upper (oddPrimorial 62) 498 185 :=
  upper_step 61 293 498 185 0
    (by decide) prime_61 upper_61_498 (lower_trivial (oddPrimorial 61) 1)

theorem upper_63_498 : Upper (oddPrimorial 63) 498 185 :=
  upper_step 62 307 498 185 0
    (by decide) prime_62 upper_62_498 (lower_trivial (oddPrimorial 62) 1)

theorem upper_64_498 : Upper (oddPrimorial 64) 498 185 :=
  upper_step 63 311 498 185 0
    (by decide) prime_63 upper_63_498 (lower_trivial (oddPrimorial 63) 1)

theorem upper_65_498 : Upper (oddPrimorial 65) 498 185 :=
  upper_step 64 313 498 185 0
    (by decide) prime_64 upper_64_498 (lower_trivial (oddPrimorial 64) 1)

theorem upper_66_498 : Upper (oddPrimorial 66) 498 185 :=
  upper_step 65 317 498 185 0
    (by decide) prime_65 upper_65_498 (lower_trivial (oddPrimorial 65) 1)

theorem upper_67_498 : Upper (oddPrimorial 67) 498 185 :=
  upper_step 66 331 498 185 0
    (by decide) prime_66 upper_66_498 (lower_trivial (oddPrimorial 66) 1)

theorem upper_68_498 : Upper (oddPrimorial 68) 498 185 :=
  upper_step 67 337 498 185 0
    (by decide) prime_67 upper_67_498 (lower_trivial (oddPrimorial 67) 1)

theorem upper_69_498 : Upper (oddPrimorial 69) 498 185 :=
  upper_step 68 347 498 185 0
    (by decide) prime_68 upper_68_498 (lower_trivial (oddPrimorial 68) 1)

theorem upper_70_498 : Upper (oddPrimorial 70) 498 185 :=
  upper_step 69 349 498 185 0
    (by decide) prime_69 upper_69_498 (lower_trivial (oddPrimorial 69) 1)

theorem upper_71_498 : Upper (oddPrimorial 71) 498 185 :=
  upper_step 70 353 498 185 0
    (by decide) prime_70 upper_70_498 (lower_trivial (oddPrimorial 70) 1)

theorem upper_72_498 : Upper (oddPrimorial 72) 498 185 :=
  upper_step 71 359 498 185 0
    (by decide) prime_71 upper_71_498 (lower_trivial (oddPrimorial 71) 1)

theorem upper_73_498 : Upper (oddPrimorial 73) 498 185 :=
  upper_step 72 367 498 185 0
    (by decide) prime_72 upper_72_498 (lower_trivial (oddPrimorial 72) 1)

theorem upper_74_498 : Upper (oddPrimorial 74) 498 185 :=
  upper_step 73 373 498 185 0
    (by decide) prime_73 upper_73_498 (lower_trivial (oddPrimorial 73) 1)

theorem upper_75_498 : Upper (oddPrimorial 75) 498 185 :=
  upper_step 74 379 498 185 0
    (by decide) prime_74 upper_74_498 (lower_trivial (oddPrimorial 74) 1)

theorem upper_76_498 : Upper (oddPrimorial 76) 498 185 :=
  upper_step 75 383 498 185 0
    (by decide) prime_75 upper_75_498 (lower_trivial (oddPrimorial 75) 1)

theorem upper_77_498 : Upper (oddPrimorial 77) 498 185 :=
  upper_step 76 389 498 185 0
    (by decide) prime_76 upper_76_498 (lower_trivial (oddPrimorial 76) 1)

theorem upper_78_498 : Upper (oddPrimorial 78) 498 185 :=
  upper_step 77 397 498 185 0
    (by decide) prime_77 upper_77_498 (lower_trivial (oddPrimorial 77) 1)

theorem upper_79_498 : Upper (oddPrimorial 79) 498 185 :=
  upper_step 78 401 498 185 0
    (by decide) prime_78 upper_78_498 (lower_trivial (oddPrimorial 78) 1)

theorem upper_80_498 : Upper (oddPrimorial 80) 498 185 :=
  upper_step 79 409 498 185 0
    (by decide) prime_79 upper_79_498 (lower_trivial (oddPrimorial 79) 1)

theorem upper_81_498 : Upper (oddPrimorial 81) 498 185 :=
  upper_step 80 419 498 185 0
    (by decide) prime_80 upper_80_498 (lower_trivial (oddPrimorial 80) 1)

theorem upper_82_498 : Upper (oddPrimorial 82) 498 185 :=
  upper_step 81 421 498 185 0
    (by decide) prime_81 upper_81_498 (lower_trivial (oddPrimorial 81) 1)

theorem upper_83_498 : Upper (oddPrimorial 83) 498 185 :=
  upper_step 82 431 498 185 0
    (by decide) prime_82 upper_82_498 (lower_trivial (oddPrimorial 82) 1)

theorem upper_84_498 : Upper (oddPrimorial 84) 498 185 :=
  upper_step 83 433 498 185 0
    (by decide) prime_83 upper_83_498 (lower_trivial (oddPrimorial 83) 1)

theorem upper_85_498 : Upper (oddPrimorial 85) 498 185 :=
  upper_step 84 439 498 185 0
    (by decide) prime_84 upper_84_498 (lower_trivial (oddPrimorial 84) 1)

theorem upper_86_498 : Upper (oddPrimorial 86) 498 185 :=
  upper_step 85 443 498 185 0
    (by decide) prime_85 upper_85_498 (lower_trivial (oddPrimorial 85) 1)

theorem upper_4_517 : Upper (oddPrimorial 4) 517 238 :=
  upper_base 517 46 wheel_upper_97

theorem upper_5_517 : Upper (oddPrimorial 5) 517 218 :=
  upper_step 4 11 517 238 20
    (by decide) prime_4 upper_4_517 lower_4_47

theorem upper_6_517 : Upper (oddPrimorial 6) 517 205 :=
  upper_step 5 13 517 218 13
    (by decide) prime_5 upper_5_517 lower_5_39

theorem upper_7_517 : Upper (oddPrimorial 7) 517 197 :=
  upper_step 6 17 517 205 8
    (by decide) prime_6 upper_6_517 lower_6_30

theorem upper_8_517 : Upper (oddPrimorial 8) 517 192 :=
  upper_step 7 19 517 197 5
    (by decide) prime_7 upper_7_517 lower_7_27

theorem upper_9_517 : Upper (oddPrimorial 9) 517 191 :=
  upper_step 8 23 517 192 1
    (by decide) prime_8 upper_8_517 lower_8_22

theorem upper_10_517 : Upper (oddPrimorial 10) 517 191 :=
  upper_step 9 29 517 191 0
    (by decide) prime_9 upper_9_517 (lower_trivial (oddPrimorial 9) 17)

theorem upper_11_517 : Upper (oddPrimorial 11) 517 191 :=
  upper_step 10 31 517 191 0
    (by decide) prime_10 upper_10_517 (lower_trivial (oddPrimorial 10) 16)

theorem upper_12_517 : Upper (oddPrimorial 12) 517 191 :=
  upper_step 11 37 517 191 0
    (by decide) prime_11 upper_11_517 (lower_trivial (oddPrimorial 11) 13)

theorem upper_13_517 : Upper (oddPrimorial 13) 517 191 :=
  upper_step 12 41 517 191 0
    (by decide) prime_12 upper_12_517 (lower_trivial (oddPrimorial 12) 12)

theorem upper_14_517 : Upper (oddPrimorial 14) 517 191 :=
  upper_step 13 43 517 191 0
    (by decide) prime_13 upper_13_517 (lower_trivial (oddPrimorial 13) 12)

theorem upper_15_517 : Upper (oddPrimorial 15) 517 191 :=
  upper_step 14 47 517 191 0
    (by decide) prime_14 upper_14_517 (lower_trivial (oddPrimorial 14) 11)

theorem upper_16_517 : Upper (oddPrimorial 16) 517 191 :=
  upper_step 15 53 517 191 0
    (by decide) prime_15 upper_15_517 (lower_trivial (oddPrimorial 15) 9)

theorem upper_17_517 : Upper (oddPrimorial 17) 517 191 :=
  upper_step 16 59 517 191 0
    (by decide) prime_16 upper_16_517 (lower_trivial (oddPrimorial 16) 8)

theorem upper_18_517 : Upper (oddPrimorial 18) 517 191 :=
  upper_step 17 61 517 191 0
    (by decide) prime_17 upper_17_517 (lower_trivial (oddPrimorial 17) 8)

theorem upper_19_517 : Upper (oddPrimorial 19) 517 191 :=
  upper_step 18 67 517 191 0
    (by decide) prime_18 upper_18_517 (lower_trivial (oddPrimorial 18) 7)

theorem upper_20_517 : Upper (oddPrimorial 20) 517 191 :=
  upper_step 19 71 517 191 0
    (by decide) prime_19 upper_19_517 (lower_trivial (oddPrimorial 19) 7)

theorem upper_21_517 : Upper (oddPrimorial 21) 517 191 :=
  upper_step 20 73 517 191 0
    (by decide) prime_20 upper_20_517 (lower_trivial (oddPrimorial 20) 7)

theorem upper_22_517 : Upper (oddPrimorial 22) 517 191 :=
  upper_step 21 79 517 191 0
    (by decide) prime_21 upper_21_517 (lower_trivial (oddPrimorial 21) 6)

theorem upper_23_517 : Upper (oddPrimorial 23) 517 191 :=
  upper_step 22 83 517 191 0
    (by decide) prime_22 upper_22_517 (lower_trivial (oddPrimorial 22) 6)

theorem upper_24_517 : Upper (oddPrimorial 24) 517 191 :=
  upper_step 23 89 517 191 0
    (by decide) prime_23 upper_23_517 (lower_trivial (oddPrimorial 23) 5)

theorem upper_25_517 : Upper (oddPrimorial 25) 517 191 :=
  upper_step 24 97 517 191 0
    (by decide) prime_24 upper_24_517 (lower_trivial (oddPrimorial 24) 5)

theorem upper_26_517 : Upper (oddPrimorial 26) 517 191 :=
  upper_step 25 101 517 191 0
    (by decide) prime_25 upper_25_517 (lower_trivial (oddPrimorial 25) 5)

theorem upper_27_517 : Upper (oddPrimorial 27) 517 191 :=
  upper_step 26 103 517 191 0
    (by decide) prime_26 upper_26_517 (lower_trivial (oddPrimorial 26) 5)

theorem upper_28_517 : Upper (oddPrimorial 28) 517 191 :=
  upper_step 27 107 517 191 0
    (by decide) prime_27 upper_27_517 (lower_trivial (oddPrimorial 27) 4)

theorem upper_29_517 : Upper (oddPrimorial 29) 517 191 :=
  upper_step 28 109 517 191 0
    (by decide) prime_28 upper_28_517 (lower_trivial (oddPrimorial 28) 4)

theorem upper_30_517 : Upper (oddPrimorial 30) 517 191 :=
  upper_step 29 113 517 191 0
    (by decide) prime_29 upper_29_517 (lower_trivial (oddPrimorial 29) 4)

theorem upper_31_517 : Upper (oddPrimorial 31) 517 191 :=
  upper_step 30 127 517 191 0
    (by decide) prime_30 upper_30_517 (lower_trivial (oddPrimorial 30) 4)

theorem upper_32_517 : Upper (oddPrimorial 32) 517 191 :=
  upper_step 31 131 517 191 0
    (by decide) prime_31 upper_31_517 (lower_trivial (oddPrimorial 31) 3)

theorem upper_33_517 : Upper (oddPrimorial 33) 517 191 :=
  upper_step 32 137 517 191 0
    (by decide) prime_32 upper_32_517 (lower_trivial (oddPrimorial 32) 3)

theorem upper_34_517 : Upper (oddPrimorial 34) 517 191 :=
  upper_step 33 139 517 191 0
    (by decide) prime_33 upper_33_517 (lower_trivial (oddPrimorial 33) 3)

theorem upper_35_517 : Upper (oddPrimorial 35) 517 191 :=
  upper_step 34 149 517 191 0
    (by decide) prime_34 upper_34_517 (lower_trivial (oddPrimorial 34) 3)

theorem upper_36_517 : Upper (oddPrimorial 36) 517 191 :=
  upper_step 35 151 517 191 0
    (by decide) prime_35 upper_35_517 (lower_trivial (oddPrimorial 35) 3)

theorem upper_37_517 : Upper (oddPrimorial 37) 517 191 :=
  upper_step 36 157 517 191 0
    (by decide) prime_36 upper_36_517 (lower_trivial (oddPrimorial 36) 3)

theorem upper_38_517 : Upper (oddPrimorial 38) 517 191 :=
  upper_step 37 163 517 191 0
    (by decide) prime_37 upper_37_517 (lower_trivial (oddPrimorial 37) 3)

theorem upper_39_517 : Upper (oddPrimorial 39) 517 191 :=
  upper_step 38 167 517 191 0
    (by decide) prime_38 upper_38_517 (lower_trivial (oddPrimorial 38) 3)

theorem upper_40_517 : Upper (oddPrimorial 40) 517 191 :=
  upper_step 39 173 517 191 0
    (by decide) prime_39 upper_39_517 (lower_trivial (oddPrimorial 39) 2)

theorem upper_41_517 : Upper (oddPrimorial 41) 517 191 :=
  upper_step 40 179 517 191 0
    (by decide) prime_40 upper_40_517 (lower_trivial (oddPrimorial 40) 2)

theorem upper_42_517 : Upper (oddPrimorial 42) 517 191 :=
  upper_step 41 181 517 191 0
    (by decide) prime_41 upper_41_517 (lower_trivial (oddPrimorial 41) 2)

theorem upper_43_517 : Upper (oddPrimorial 43) 517 191 :=
  upper_step 42 191 517 191 0
    (by decide) prime_42 upper_42_517 (lower_trivial (oddPrimorial 42) 2)

theorem upper_44_517 : Upper (oddPrimorial 44) 517 191 :=
  upper_step 43 193 517 191 0
    (by decide) prime_43 upper_43_517 (lower_trivial (oddPrimorial 43) 2)

theorem upper_45_517 : Upper (oddPrimorial 45) 517 191 :=
  upper_step 44 197 517 191 0
    (by decide) prime_44 upper_44_517 (lower_trivial (oddPrimorial 44) 2)

theorem upper_46_517 : Upper (oddPrimorial 46) 517 191 :=
  upper_step 45 199 517 191 0
    (by decide) prime_45 upper_45_517 (lower_trivial (oddPrimorial 45) 2)

theorem upper_47_517 : Upper (oddPrimorial 47) 517 191 :=
  upper_step 46 211 517 191 0
    (by decide) prime_46 upper_46_517 (lower_trivial (oddPrimorial 46) 2)

theorem upper_48_517 : Upper (oddPrimorial 48) 517 191 :=
  upper_step 47 223 517 191 0
    (by decide) prime_47 upper_47_517 (lower_trivial (oddPrimorial 47) 2)

theorem upper_49_517 : Upper (oddPrimorial 49) 517 191 :=
  upper_step 48 227 517 191 0
    (by decide) prime_48 upper_48_517 (lower_trivial (oddPrimorial 48) 2)

theorem upper_50_517 : Upper (oddPrimorial 50) 517 191 :=
  upper_step 49 229 517 191 0
    (by decide) prime_49 upper_49_517 (lower_trivial (oddPrimorial 49) 2)

theorem upper_51_517 : Upper (oddPrimorial 51) 517 191 :=
  upper_step 50 233 517 191 0
    (by decide) prime_50 upper_50_517 (lower_trivial (oddPrimorial 50) 2)

theorem upper_52_517 : Upper (oddPrimorial 52) 517 191 :=
  upper_step 51 239 517 191 0
    (by decide) prime_51 upper_51_517 (lower_trivial (oddPrimorial 51) 2)

theorem upper_53_517 : Upper (oddPrimorial 53) 517 191 :=
  upper_step 52 241 517 191 0
    (by decide) prime_52 upper_52_517 (lower_trivial (oddPrimorial 52) 2)

theorem upper_54_517 : Upper (oddPrimorial 54) 517 191 :=
  upper_step 53 251 517 191 0
    (by decide) prime_53 upper_53_517 (lower_trivial (oddPrimorial 53) 2)

theorem upper_55_517 : Upper (oddPrimorial 55) 517 191 :=
  upper_step 54 257 517 191 0
    (by decide) prime_54 upper_54_517 (lower_trivial (oddPrimorial 54) 2)

theorem upper_56_517 : Upper (oddPrimorial 56) 517 191 :=
  upper_step 55 263 517 191 0
    (by decide) prime_55 upper_55_517 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_517 : Upper (oddPrimorial 57) 517 191 :=
  upper_step 56 269 517 191 0
    (by decide) prime_56 upper_56_517 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_517 : Upper (oddPrimorial 58) 517 191 :=
  upper_step 57 271 517 191 0
    (by decide) prime_57 upper_57_517 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_517 : Upper (oddPrimorial 59) 517 191 :=
  upper_step 58 277 517 191 0
    (by decide) prime_58 upper_58_517 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_517 : Upper (oddPrimorial 60) 517 191 :=
  upper_step 59 281 517 191 0
    (by decide) prime_59 upper_59_517 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_517 : Upper (oddPrimorial 61) 517 191 :=
  upper_step 60 283 517 191 0
    (by decide) prime_60 upper_60_517 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_517 : Upper (oddPrimorial 62) 517 191 :=
  upper_step 61 293 517 191 0
    (by decide) prime_61 upper_61_517 (lower_trivial (oddPrimorial 61) 1)

theorem upper_63_517 : Upper (oddPrimorial 63) 517 191 :=
  upper_step 62 307 517 191 0
    (by decide) prime_62 upper_62_517 (lower_trivial (oddPrimorial 62) 1)

theorem upper_64_517 : Upper (oddPrimorial 64) 517 191 :=
  upper_step 63 311 517 191 0
    (by decide) prime_63 upper_63_517 (lower_trivial (oddPrimorial 63) 1)

theorem upper_65_517 : Upper (oddPrimorial 65) 517 191 :=
  upper_step 64 313 517 191 0
    (by decide) prime_64 upper_64_517 (lower_trivial (oddPrimorial 64) 1)

theorem upper_66_517 : Upper (oddPrimorial 66) 517 191 :=
  upper_step 65 317 517 191 0
    (by decide) prime_65 upper_65_517 (lower_trivial (oddPrimorial 65) 1)

theorem upper_67_517 : Upper (oddPrimorial 67) 517 191 :=
  upper_step 66 331 517 191 0
    (by decide) prime_66 upper_66_517 (lower_trivial (oddPrimorial 66) 1)

theorem upper_68_517 : Upper (oddPrimorial 68) 517 191 :=
  upper_step 67 337 517 191 0
    (by decide) prime_67 upper_67_517 (lower_trivial (oddPrimorial 67) 1)

theorem upper_69_517 : Upper (oddPrimorial 69) 517 191 :=
  upper_step 68 347 517 191 0
    (by decide) prime_68 upper_68_517 (lower_trivial (oddPrimorial 68) 1)

theorem upper_70_517 : Upper (oddPrimorial 70) 517 191 :=
  upper_step 69 349 517 191 0
    (by decide) prime_69 upper_69_517 (lower_trivial (oddPrimorial 69) 1)

theorem upper_71_517 : Upper (oddPrimorial 71) 517 191 :=
  upper_step 70 353 517 191 0
    (by decide) prime_70 upper_70_517 (lower_trivial (oddPrimorial 70) 1)

theorem upper_72_517 : Upper (oddPrimorial 72) 517 191 :=
  upper_step 71 359 517 191 0
    (by decide) prime_71 upper_71_517 (lower_trivial (oddPrimorial 71) 1)

theorem upper_73_517 : Upper (oddPrimorial 73) 517 191 :=
  upper_step 72 367 517 191 0
    (by decide) prime_72 upper_72_517 (lower_trivial (oddPrimorial 72) 1)

theorem upper_74_517 : Upper (oddPrimorial 74) 517 191 :=
  upper_step 73 373 517 191 0
    (by decide) prime_73 upper_73_517 (lower_trivial (oddPrimorial 73) 1)

theorem upper_75_517 : Upper (oddPrimorial 75) 517 191 :=
  upper_step 74 379 517 191 0
    (by decide) prime_74 upper_74_517 (lower_trivial (oddPrimorial 74) 1)

theorem upper_76_517 : Upper (oddPrimorial 76) 517 191 :=
  upper_step 75 383 517 191 0
    (by decide) prime_75 upper_75_517 (lower_trivial (oddPrimorial 75) 1)

theorem upper_77_517 : Upper (oddPrimorial 77) 517 191 :=
  upper_step 76 389 517 191 0
    (by decide) prime_76 upper_76_517 (lower_trivial (oddPrimorial 76) 1)

theorem upper_78_517 : Upper (oddPrimorial 78) 517 191 :=
  upper_step 77 397 517 191 0
    (by decide) prime_77 upper_77_517 (lower_trivial (oddPrimorial 77) 1)

theorem upper_79_517 : Upper (oddPrimorial 79) 517 191 :=
  upper_step 78 401 517 191 0
    (by decide) prime_78 upper_78_517 (lower_trivial (oddPrimorial 78) 1)

theorem upper_80_517 : Upper (oddPrimorial 80) 517 191 :=
  upper_step 79 409 517 191 0
    (by decide) prime_79 upper_79_517 (lower_trivial (oddPrimorial 79) 1)

theorem upper_81_517 : Upper (oddPrimorial 81) 517 191 :=
  upper_step 80 419 517 191 0
    (by decide) prime_80 upper_80_517 (lower_trivial (oddPrimorial 80) 1)

theorem upper_82_517 : Upper (oddPrimorial 82) 517 191 :=
  upper_step 81 421 517 191 0
    (by decide) prime_81 upper_81_517 (lower_trivial (oddPrimorial 81) 1)

theorem upper_83_517 : Upper (oddPrimorial 83) 517 191 :=
  upper_step 82 431 517 191 0
    (by decide) prime_82 upper_82_517 (lower_trivial (oddPrimorial 82) 1)

theorem upper_4_534 : Upper (oddPrimorial 4) 534 246 :=
  upper_base 534 6 wheel_upper_9

theorem upper_5_534 : Upper (oddPrimorial 5) 534 225 :=
  upper_step 4 11 534 246 21
    (by decide) prime_4 upper_4_534 lower_4_48

theorem upper_6_534 : Upper (oddPrimorial 6) 534 211 :=
  upper_step 5 13 534 225 14
    (by decide) prime_5 upper_5_534 lower_5_41

theorem upper_7_534 : Upper (oddPrimorial 7) 534 203 :=
  upper_step 6 17 534 211 8
    (by decide) prime_6 upper_6_534 lower_6_31

theorem upper_8_534 : Upper (oddPrimorial 8) 534 198 :=
  upper_step 7 19 534 203 5
    (by decide) prime_7 upper_7_534 lower_7_28

theorem upper_9_534 : Upper (oddPrimorial 9) 534 197 :=
  upper_step 8 23 534 198 1
    (by decide) prime_8 upper_8_534 lower_8_23

theorem upper_10_534 : Upper (oddPrimorial 10) 534 197 :=
  upper_step 9 29 534 197 0
    (by decide) prime_9 upper_9_534 (lower_trivial (oddPrimorial 9) 18)

theorem upper_11_534 : Upper (oddPrimorial 11) 534 197 :=
  upper_step 10 31 534 197 0
    (by decide) prime_10 upper_10_534 (lower_trivial (oddPrimorial 10) 17)

theorem upper_12_534 : Upper (oddPrimorial 12) 534 197 :=
  upper_step 11 37 534 197 0
    (by decide) prime_11 upper_11_534 (lower_trivial (oddPrimorial 11) 14)

theorem upper_13_534 : Upper (oddPrimorial 13) 534 197 :=
  upper_step 12 41 534 197 0
    (by decide) prime_12 upper_12_534 (lower_trivial (oddPrimorial 12) 13)

theorem upper_14_534 : Upper (oddPrimorial 14) 534 197 :=
  upper_step 13 43 534 197 0
    (by decide) prime_13 upper_13_534 (lower_trivial (oddPrimorial 13) 12)

theorem upper_15_534 : Upper (oddPrimorial 15) 534 197 :=
  upper_step 14 47 534 197 0
    (by decide) prime_14 upper_14_534 (lower_trivial (oddPrimorial 14) 11)

theorem upper_16_534 : Upper (oddPrimorial 16) 534 197 :=
  upper_step 15 53 534 197 0
    (by decide) prime_15 upper_15_534 (lower_trivial (oddPrimorial 15) 10)

theorem upper_17_534 : Upper (oddPrimorial 17) 534 197 :=
  upper_step 16 59 534 197 0
    (by decide) prime_16 upper_16_534 (lower_trivial (oddPrimorial 16) 9)

theorem upper_18_534 : Upper (oddPrimorial 18) 534 197 :=
  upper_step 17 61 534 197 0
    (by decide) prime_17 upper_17_534 (lower_trivial (oddPrimorial 17) 8)

theorem upper_19_534 : Upper (oddPrimorial 19) 534 197 :=
  upper_step 18 67 534 197 0
    (by decide) prime_18 upper_18_534 (lower_trivial (oddPrimorial 18) 7)

theorem upper_20_534 : Upper (oddPrimorial 20) 534 197 :=
  upper_step 19 71 534 197 0
    (by decide) prime_19 upper_19_534 (lower_trivial (oddPrimorial 19) 7)

theorem upper_21_534 : Upper (oddPrimorial 21) 534 197 :=
  upper_step 20 73 534 197 0
    (by decide) prime_20 upper_20_534 (lower_trivial (oddPrimorial 20) 7)

theorem upper_22_534 : Upper (oddPrimorial 22) 534 197 :=
  upper_step 21 79 534 197 0
    (by decide) prime_21 upper_21_534 (lower_trivial (oddPrimorial 21) 6)

theorem upper_23_534 : Upper (oddPrimorial 23) 534 197 :=
  upper_step 22 83 534 197 0
    (by decide) prime_22 upper_22_534 (lower_trivial (oddPrimorial 22) 6)

theorem upper_24_534 : Upper (oddPrimorial 24) 534 197 :=
  upper_step 23 89 534 197 0
    (by decide) prime_23 upper_23_534 (lower_trivial (oddPrimorial 23) 6)

theorem upper_25_534 : Upper (oddPrimorial 25) 534 197 :=
  upper_step 24 97 534 197 0
    (by decide) prime_24 upper_24_534 (lower_trivial (oddPrimorial 24) 5)

theorem upper_26_534 : Upper (oddPrimorial 26) 534 197 :=
  upper_step 25 101 534 197 0
    (by decide) prime_25 upper_25_534 (lower_trivial (oddPrimorial 25) 5)

theorem upper_27_534 : Upper (oddPrimorial 27) 534 197 :=
  upper_step 26 103 534 197 0
    (by decide) prime_26 upper_26_534 (lower_trivial (oddPrimorial 26) 5)

theorem upper_28_534 : Upper (oddPrimorial 28) 534 197 :=
  upper_step 27 107 534 197 0
    (by decide) prime_27 upper_27_534 (lower_trivial (oddPrimorial 27) 4)

theorem upper_29_534 : Upper (oddPrimorial 29) 534 197 :=
  upper_step 28 109 534 197 0
    (by decide) prime_28 upper_28_534 (lower_trivial (oddPrimorial 28) 4)

theorem upper_30_534 : Upper (oddPrimorial 30) 534 197 :=
  upper_step 29 113 534 197 0
    (by decide) prime_29 upper_29_534 (lower_trivial (oddPrimorial 29) 4)

theorem upper_31_534 : Upper (oddPrimorial 31) 534 197 :=
  upper_step 30 127 534 197 0
    (by decide) prime_30 upper_30_534 (lower_trivial (oddPrimorial 30) 4)

theorem upper_32_534 : Upper (oddPrimorial 32) 534 197 :=
  upper_step 31 131 534 197 0
    (by decide) prime_31 upper_31_534 (lower_trivial (oddPrimorial 31) 4)

theorem upper_33_534 : Upper (oddPrimorial 33) 534 197 :=
  upper_step 32 137 534 197 0
    (by decide) prime_32 upper_32_534 (lower_trivial (oddPrimorial 32) 3)

theorem upper_34_534 : Upper (oddPrimorial 34) 534 197 :=
  upper_step 33 139 534 197 0
    (by decide) prime_33 upper_33_534 (lower_trivial (oddPrimorial 33) 3)

theorem upper_35_534 : Upper (oddPrimorial 35) 534 197 :=
  upper_step 34 149 534 197 0
    (by decide) prime_34 upper_34_534 (lower_trivial (oddPrimorial 34) 3)

theorem upper_36_534 : Upper (oddPrimorial 36) 534 197 :=
  upper_step 35 151 534 197 0
    (by decide) prime_35 upper_35_534 (lower_trivial (oddPrimorial 35) 3)

theorem upper_37_534 : Upper (oddPrimorial 37) 534 197 :=
  upper_step 36 157 534 197 0
    (by decide) prime_36 upper_36_534 (lower_trivial (oddPrimorial 36) 3)

theorem upper_38_534 : Upper (oddPrimorial 38) 534 197 :=
  upper_step 37 163 534 197 0
    (by decide) prime_37 upper_37_534 (lower_trivial (oddPrimorial 37) 3)

theorem upper_39_534 : Upper (oddPrimorial 39) 534 197 :=
  upper_step 38 167 534 197 0
    (by decide) prime_38 upper_38_534 (lower_trivial (oddPrimorial 38) 3)

theorem upper_40_534 : Upper (oddPrimorial 40) 534 197 :=
  upper_step 39 173 534 197 0
    (by decide) prime_39 upper_39_534 (lower_trivial (oddPrimorial 39) 3)

theorem upper_41_534 : Upper (oddPrimorial 41) 534 197 :=
  upper_step 40 179 534 197 0
    (by decide) prime_40 upper_40_534 (lower_trivial (oddPrimorial 40) 2)

theorem upper_42_534 : Upper (oddPrimorial 42) 534 197 :=
  upper_step 41 181 534 197 0
    (by decide) prime_41 upper_41_534 (lower_trivial (oddPrimorial 41) 2)

theorem upper_43_534 : Upper (oddPrimorial 43) 534 197 :=
  upper_step 42 191 534 197 0
    (by decide) prime_42 upper_42_534 (lower_trivial (oddPrimorial 42) 2)

theorem upper_44_534 : Upper (oddPrimorial 44) 534 197 :=
  upper_step 43 193 534 197 0
    (by decide) prime_43 upper_43_534 (lower_trivial (oddPrimorial 43) 2)

theorem upper_45_534 : Upper (oddPrimorial 45) 534 197 :=
  upper_step 44 197 534 197 0
    (by decide) prime_44 upper_44_534 (lower_trivial (oddPrimorial 44) 2)

theorem upper_46_534 : Upper (oddPrimorial 46) 534 197 :=
  upper_step 45 199 534 197 0
    (by decide) prime_45 upper_45_534 (lower_trivial (oddPrimorial 45) 2)

theorem upper_47_534 : Upper (oddPrimorial 47) 534 197 :=
  upper_step 46 211 534 197 0
    (by decide) prime_46 upper_46_534 (lower_trivial (oddPrimorial 46) 2)

theorem upper_48_534 : Upper (oddPrimorial 48) 534 197 :=
  upper_step 47 223 534 197 0
    (by decide) prime_47 upper_47_534 (lower_trivial (oddPrimorial 47) 2)

theorem upper_49_534 : Upper (oddPrimorial 49) 534 197 :=
  upper_step 48 227 534 197 0
    (by decide) prime_48 upper_48_534 (lower_trivial (oddPrimorial 48) 2)

theorem upper_50_534 : Upper (oddPrimorial 50) 534 197 :=
  upper_step 49 229 534 197 0
    (by decide) prime_49 upper_49_534 (lower_trivial (oddPrimorial 49) 2)

theorem upper_51_534 : Upper (oddPrimorial 51) 534 197 :=
  upper_step 50 233 534 197 0
    (by decide) prime_50 upper_50_534 (lower_trivial (oddPrimorial 50) 2)

theorem upper_52_534 : Upper (oddPrimorial 52) 534 197 :=
  upper_step 51 239 534 197 0
    (by decide) prime_51 upper_51_534 (lower_trivial (oddPrimorial 51) 2)

theorem upper_53_534 : Upper (oddPrimorial 53) 534 197 :=
  upper_step 52 241 534 197 0
    (by decide) prime_52 upper_52_534 (lower_trivial (oddPrimorial 52) 2)

theorem upper_54_534 : Upper (oddPrimorial 54) 534 197 :=
  upper_step 53 251 534 197 0
    (by decide) prime_53 upper_53_534 (lower_trivial (oddPrimorial 53) 2)

theorem upper_55_534 : Upper (oddPrimorial 55) 534 197 :=
  upper_step 54 257 534 197 0
    (by decide) prime_54 upper_54_534 (lower_trivial (oddPrimorial 54) 2)

theorem upper_56_534 : Upper (oddPrimorial 56) 534 197 :=
  upper_step 55 263 534 197 0
    (by decide) prime_55 upper_55_534 (lower_trivial (oddPrimorial 55) 2)

theorem upper_57_534 : Upper (oddPrimorial 57) 534 197 :=
  upper_step 56 269 534 197 0
    (by decide) prime_56 upper_56_534 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_534 : Upper (oddPrimorial 58) 534 197 :=
  upper_step 57 271 534 197 0
    (by decide) prime_57 upper_57_534 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_534 : Upper (oddPrimorial 59) 534 197 :=
  upper_step 58 277 534 197 0
    (by decide) prime_58 upper_58_534 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_534 : Upper (oddPrimorial 60) 534 197 :=
  upper_step 59 281 534 197 0
    (by decide) prime_59 upper_59_534 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_534 : Upper (oddPrimorial 61) 534 197 :=
  upper_step 60 283 534 197 0
    (by decide) prime_60 upper_60_534 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_534 : Upper (oddPrimorial 62) 534 197 :=
  upper_step 61 293 534 197 0
    (by decide) prime_61 upper_61_534 (lower_trivial (oddPrimorial 61) 1)

theorem upper_63_534 : Upper (oddPrimorial 63) 534 197 :=
  upper_step 62 307 534 197 0
    (by decide) prime_62 upper_62_534 (lower_trivial (oddPrimorial 62) 1)

theorem upper_64_534 : Upper (oddPrimorial 64) 534 197 :=
  upper_step 63 311 534 197 0
    (by decide) prime_63 upper_63_534 (lower_trivial (oddPrimorial 63) 1)

theorem upper_65_534 : Upper (oddPrimorial 65) 534 197 :=
  upper_step 64 313 534 197 0
    (by decide) prime_64 upper_64_534 (lower_trivial (oddPrimorial 64) 1)

theorem upper_66_534 : Upper (oddPrimorial 66) 534 197 :=
  upper_step 65 317 534 197 0
    (by decide) prime_65 upper_65_534 (lower_trivial (oddPrimorial 65) 1)

theorem upper_67_534 : Upper (oddPrimorial 67) 534 197 :=
  upper_step 66 331 534 197 0
    (by decide) prime_66 upper_66_534 (lower_trivial (oddPrimorial 66) 1)

theorem upper_68_534 : Upper (oddPrimorial 68) 534 197 :=
  upper_step 67 337 534 197 0
    (by decide) prime_67 upper_67_534 (lower_trivial (oddPrimorial 67) 1)

theorem upper_69_534 : Upper (oddPrimorial 69) 534 197 :=
  upper_step 68 347 534 197 0
    (by decide) prime_68 upper_68_534 (lower_trivial (oddPrimorial 68) 1)

theorem upper_70_534 : Upper (oddPrimorial 70) 534 197 :=
  upper_step 69 349 534 197 0
    (by decide) prime_69 upper_69_534 (lower_trivial (oddPrimorial 69) 1)

theorem upper_71_534 : Upper (oddPrimorial 71) 534 197 :=
  upper_step 70 353 534 197 0
    (by decide) prime_70 upper_70_534 (lower_trivial (oddPrimorial 70) 1)

theorem upper_72_534 : Upper (oddPrimorial 72) 534 197 :=
  upper_step 71 359 534 197 0
    (by decide) prime_71 upper_71_534 (lower_trivial (oddPrimorial 71) 1)

theorem upper_73_534 : Upper (oddPrimorial 73) 534 197 :=
  upper_step 72 367 534 197 0
    (by decide) prime_72 upper_72_534 (lower_trivial (oddPrimorial 72) 1)

theorem upper_74_534 : Upper (oddPrimorial 74) 534 197 :=
  upper_step 73 373 534 197 0
    (by decide) prime_73 upper_73_534 (lower_trivial (oddPrimorial 73) 1)

theorem upper_75_534 : Upper (oddPrimorial 75) 534 197 :=
  upper_step 74 379 534 197 0
    (by decide) prime_74 upper_74_534 (lower_trivial (oddPrimorial 74) 1)

theorem upper_76_534 : Upper (oddPrimorial 76) 534 197 :=
  upper_step 75 383 534 197 0
    (by decide) prime_75 upper_75_534 (lower_trivial (oddPrimorial 75) 1)

theorem upper_77_534 : Upper (oddPrimorial 77) 534 197 :=
  upper_step 76 389 534 197 0
    (by decide) prime_76 upper_76_534 (lower_trivial (oddPrimorial 76) 1)

theorem upper_78_534 : Upper (oddPrimorial 78) 534 197 :=
  upper_step 77 397 534 197 0
    (by decide) prime_77 upper_77_534 (lower_trivial (oddPrimorial 77) 1)

theorem upper_79_534 : Upper (oddPrimorial 79) 534 197 :=
  upper_step 78 401 534 197 0
    (by decide) prime_78 upper_78_534 (lower_trivial (oddPrimorial 78) 1)

theorem upper_80_534 : Upper (oddPrimorial 80) 534 197 :=
  upper_step 79 409 534 197 0
    (by decide) prime_79 upper_79_534 (lower_trivial (oddPrimorial 79) 1)

theorem upper_4_409 : Upper (oddPrimorial 4) 409 189 :=
  upper_base 409 45 wheel_upper_94

theorem upper_5_409 : Upper (oddPrimorial 5) 409 174 :=
  upper_step 4 11 409 189 15
    (by decide) prime_4 upper_4_409 lower_4_37

theorem upper_6_409 : Upper (oddPrimorial 6) 409 164 :=
  upper_step 5 13 409 174 10
    (by decide) prime_5 upper_5_409 lower_5_31

theorem upper_7_409 : Upper (oddPrimorial 7) 409 159 :=
  upper_step 6 17 409 164 5
    (by decide) prime_6 upper_6_409 lower_6_24

theorem upper_8_409 : Upper (oddPrimorial 8) 409 157 :=
  upper_step 7 19 409 159 2
    (by decide) prime_7 upper_7_409 lower_7_21

theorem upper_9_409 : Upper (oddPrimorial 9) 409 157 :=
  upper_step 8 23 409 157 0
    (by decide) prime_8 upper_8_409 (lower_trivial (oddPrimorial 8) 17)

theorem upper_10_409 : Upper (oddPrimorial 10) 409 157 :=
  upper_step 9 29 409 157 0
    (by decide) prime_9 upper_9_409 (lower_trivial (oddPrimorial 9) 14)

theorem upper_11_409 : Upper (oddPrimorial 11) 409 157 :=
  upper_step 10 31 409 157 0
    (by decide) prime_10 upper_10_409 (lower_trivial (oddPrimorial 10) 13)

theorem upper_12_409 : Upper (oddPrimorial 12) 409 157 :=
  upper_step 11 37 409 157 0
    (by decide) prime_11 upper_11_409 (lower_trivial (oddPrimorial 11) 11)

theorem upper_13_409 : Upper (oddPrimorial 13) 409 157 :=
  upper_step 12 41 409 157 0
    (by decide) prime_12 upper_12_409 (lower_trivial (oddPrimorial 12) 9)

theorem upper_14_409 : Upper (oddPrimorial 14) 409 157 :=
  upper_step 13 43 409 157 0
    (by decide) prime_13 upper_13_409 (lower_trivial (oddPrimorial 13) 9)

theorem upper_15_409 : Upper (oddPrimorial 15) 409 157 :=
  upper_step 14 47 409 157 0
    (by decide) prime_14 upper_14_409 (lower_trivial (oddPrimorial 14) 8)

theorem upper_16_409 : Upper (oddPrimorial 16) 409 157 :=
  upper_step 15 53 409 157 0
    (by decide) prime_15 upper_15_409 (lower_trivial (oddPrimorial 15) 7)

theorem upper_17_409 : Upper (oddPrimorial 17) 409 157 :=
  upper_step 16 59 409 157 0
    (by decide) prime_16 upper_16_409 (lower_trivial (oddPrimorial 16) 6)

theorem upper_18_409 : Upper (oddPrimorial 18) 409 157 :=
  upper_step 17 61 409 157 0
    (by decide) prime_17 upper_17_409 (lower_trivial (oddPrimorial 17) 6)

theorem upper_19_409 : Upper (oddPrimorial 19) 409 157 :=
  upper_step 18 67 409 157 0
    (by decide) prime_18 upper_18_409 (lower_trivial (oddPrimorial 18) 6)

theorem upper_20_409 : Upper (oddPrimorial 20) 409 157 :=
  upper_step 19 71 409 157 0
    (by decide) prime_19 upper_19_409 (lower_trivial (oddPrimorial 19) 5)

theorem upper_21_409 : Upper (oddPrimorial 21) 409 157 :=
  upper_step 20 73 409 157 0
    (by decide) prime_20 upper_20_409 (lower_trivial (oddPrimorial 20) 5)

theorem upper_22_409 : Upper (oddPrimorial 22) 409 157 :=
  upper_step 21 79 409 157 0
    (by decide) prime_21 upper_21_409 (lower_trivial (oddPrimorial 21) 5)

theorem upper_23_409 : Upper (oddPrimorial 23) 409 157 :=
  upper_step 22 83 409 157 0
    (by decide) prime_22 upper_22_409 (lower_trivial (oddPrimorial 22) 4)

theorem upper_24_409 : Upper (oddPrimorial 24) 409 157 :=
  upper_step 23 89 409 157 0
    (by decide) prime_23 upper_23_409 (lower_trivial (oddPrimorial 23) 4)

theorem upper_25_409 : Upper (oddPrimorial 25) 409 157 :=
  upper_step 24 97 409 157 0
    (by decide) prime_24 upper_24_409 (lower_trivial (oddPrimorial 24) 4)

theorem upper_26_409 : Upper (oddPrimorial 26) 409 157 :=
  upper_step 25 101 409 157 0
    (by decide) prime_25 upper_25_409 (lower_trivial (oddPrimorial 25) 4)

theorem upper_27_409 : Upper (oddPrimorial 27) 409 157 :=
  upper_step 26 103 409 157 0
    (by decide) prime_26 upper_26_409 (lower_trivial (oddPrimorial 26) 3)

theorem upper_28_409 : Upper (oddPrimorial 28) 409 157 :=
  upper_step 27 107 409 157 0
    (by decide) prime_27 upper_27_409 (lower_trivial (oddPrimorial 27) 3)

theorem upper_29_409 : Upper (oddPrimorial 29) 409 157 :=
  upper_step 28 109 409 157 0
    (by decide) prime_28 upper_28_409 (lower_trivial (oddPrimorial 28) 3)

theorem upper_30_409 : Upper (oddPrimorial 30) 409 157 :=
  upper_step 29 113 409 157 0
    (by decide) prime_29 upper_29_409 (lower_trivial (oddPrimorial 29) 3)

theorem upper_31_409 : Upper (oddPrimorial 31) 409 157 :=
  upper_step 30 127 409 157 0
    (by decide) prime_30 upper_30_409 (lower_trivial (oddPrimorial 30) 3)

theorem upper_32_409 : Upper (oddPrimorial 32) 409 157 :=
  upper_step 31 131 409 157 0
    (by decide) prime_31 upper_31_409 (lower_trivial (oddPrimorial 31) 3)

theorem upper_33_409 : Upper (oddPrimorial 33) 409 157 :=
  upper_step 32 137 409 157 0
    (by decide) prime_32 upper_32_409 (lower_trivial (oddPrimorial 32) 2)

theorem upper_34_409 : Upper (oddPrimorial 34) 409 157 :=
  upper_step 33 139 409 157 0
    (by decide) prime_33 upper_33_409 (lower_trivial (oddPrimorial 33) 2)

theorem upper_35_409 : Upper (oddPrimorial 35) 409 157 :=
  upper_step 34 149 409 157 0
    (by decide) prime_34 upper_34_409 (lower_trivial (oddPrimorial 34) 2)

theorem upper_36_409 : Upper (oddPrimorial 36) 409 157 :=
  upper_step 35 151 409 157 0
    (by decide) prime_35 upper_35_409 (lower_trivial (oddPrimorial 35) 2)

theorem upper_37_409 : Upper (oddPrimorial 37) 409 157 :=
  upper_step 36 157 409 157 0
    (by decide) prime_36 upper_36_409 (lower_trivial (oddPrimorial 36) 2)

theorem upper_38_409 : Upper (oddPrimorial 38) 409 157 :=
  upper_step 37 163 409 157 0
    (by decide) prime_37 upper_37_409 (lower_trivial (oddPrimorial 37) 2)

theorem upper_39_409 : Upper (oddPrimorial 39) 409 157 :=
  upper_step 38 167 409 157 0
    (by decide) prime_38 upper_38_409 (lower_trivial (oddPrimorial 38) 2)

theorem upper_40_409 : Upper (oddPrimorial 40) 409 157 :=
  upper_step 39 173 409 157 0
    (by decide) prime_39 upper_39_409 (lower_trivial (oddPrimorial 39) 2)

theorem upper_41_409 : Upper (oddPrimorial 41) 409 157 :=
  upper_step 40 179 409 157 0
    (by decide) prime_40 upper_40_409 (lower_trivial (oddPrimorial 40) 2)

theorem upper_42_409 : Upper (oddPrimorial 42) 409 157 :=
  upper_step 41 181 409 157 0
    (by decide) prime_41 upper_41_409 (lower_trivial (oddPrimorial 41) 2)

theorem upper_43_409 : Upper (oddPrimorial 43) 409 157 :=
  upper_step 42 191 409 157 0
    (by decide) prime_42 upper_42_409 (lower_trivial (oddPrimorial 42) 2)

theorem upper_44_409 : Upper (oddPrimorial 44) 409 157 :=
  upper_step 43 193 409 157 0
    (by decide) prime_43 upper_43_409 (lower_trivial (oddPrimorial 43) 2)

theorem upper_45_409 : Upper (oddPrimorial 45) 409 157 :=
  upper_step 44 197 409 157 0
    (by decide) prime_44 upper_44_409 (lower_trivial (oddPrimorial 44) 2)

theorem upper_46_409 : Upper (oddPrimorial 46) 409 157 :=
  upper_step 45 199 409 157 0
    (by decide) prime_45 upper_45_409 (lower_trivial (oddPrimorial 45) 2)

theorem upper_47_409 : Upper (oddPrimorial 47) 409 157 :=
  upper_step 46 211 409 157 0
    (by decide) prime_46 upper_46_409 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_409 : Upper (oddPrimorial 48) 409 157 :=
  upper_step 47 223 409 157 0
    (by decide) prime_47 upper_47_409 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_409 : Upper (oddPrimorial 49) 409 157 :=
  upper_step 48 227 409 157 0
    (by decide) prime_48 upper_48_409 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_409 : Upper (oddPrimorial 50) 409 157 :=
  upper_step 49 229 409 157 0
    (by decide) prime_49 upper_49_409 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_409 : Upper (oddPrimorial 51) 409 157 :=
  upper_step 50 233 409 157 0
    (by decide) prime_50 upper_50_409 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_409 : Upper (oddPrimorial 52) 409 157 :=
  upper_step 51 239 409 157 0
    (by decide) prime_51 upper_51_409 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_409 : Upper (oddPrimorial 53) 409 157 :=
  upper_step 52 241 409 157 0
    (by decide) prime_52 upper_52_409 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_409 : Upper (oddPrimorial 54) 409 157 :=
  upper_step 53 251 409 157 0
    (by decide) prime_53 upper_53_409 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_409 : Upper (oddPrimorial 55) 409 157 :=
  upper_step 54 257 409 157 0
    (by decide) prime_54 upper_54_409 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_409 : Upper (oddPrimorial 56) 409 157 :=
  upper_step 55 263 409 157 0
    (by decide) prime_55 upper_55_409 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_409 : Upper (oddPrimorial 57) 409 157 :=
  upper_step 56 269 409 157 0
    (by decide) prime_56 upper_56_409 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_409 : Upper (oddPrimorial 58) 409 157 :=
  upper_step 57 271 409 157 0
    (by decide) prime_57 upper_57_409 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_409 : Upper (oddPrimorial 59) 409 157 :=
  upper_step 58 277 409 157 0
    (by decide) prime_58 upper_58_409 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_409 : Upper (oddPrimorial 60) 409 157 :=
  upper_step 59 281 409 157 0
    (by decide) prime_59 upper_59_409 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_409 : Upper (oddPrimorial 61) 409 157 :=
  upper_step 60 283 409 157 0
    (by decide) prime_60 upper_60_409 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_409 : Upper (oddPrimorial 62) 409 157 :=
  upper_step 61 293 409 157 0
    (by decide) prime_61 upper_61_409 (lower_trivial (oddPrimorial 61) 1)

theorem upper_63_409 : Upper (oddPrimorial 63) 409 157 :=
  upper_step 62 307 409 157 0
    (by decide) prime_62 upper_62_409 (lower_trivial (oddPrimorial 62) 1)

theorem upper_64_409 : Upper (oddPrimorial 64) 409 157 :=
  upper_step 63 311 409 157 0
    (by decide) prime_63 upper_63_409 (lower_trivial (oddPrimorial 63) 1)

theorem upper_65_409 : Upper (oddPrimorial 65) 409 157 :=
  upper_step 64 313 409 157 0
    (by decide) prime_64 upper_64_409 (lower_trivial (oddPrimorial 64) 1)

theorem upper_66_409 : Upper (oddPrimorial 66) 409 157 :=
  upper_step 65 317 409 157 0
    (by decide) prime_65 upper_65_409 (lower_trivial (oddPrimorial 65) 1)

theorem upper_67_409 : Upper (oddPrimorial 67) 409 157 :=
  upper_step 66 331 409 157 0
    (by decide) prime_66 upper_66_409 (lower_trivial (oddPrimorial 66) 1)

theorem upper_68_409 : Upper (oddPrimorial 68) 409 157 :=
  upper_step 67 337 409 157 0
    (by decide) prime_67 upper_67_409 (lower_trivial (oddPrimorial 67) 1)

theorem upper_69_409 : Upper (oddPrimorial 69) 409 157 :=
  upper_step 68 347 409 157 0
    (by decide) prime_68 upper_68_409 (lower_trivial (oddPrimorial 68) 1)

theorem upper_70_409 : Upper (oddPrimorial 70) 409 157 :=
  upper_step 69 349 409 157 0
    (by decide) prime_69 upper_69_409 (lower_trivial (oddPrimorial 69) 1)

theorem upper_71_409 : Upper (oddPrimorial 71) 409 157 :=
  upper_step 70 353 409 157 0
    (by decide) prime_70 upper_70_409 (lower_trivial (oddPrimorial 70) 1)

theorem upper_72_409 : Upper (oddPrimorial 72) 409 157 :=
  upper_step 71 359 409 157 0
    (by decide) prime_71 upper_71_409 (lower_trivial (oddPrimorial 71) 1)

theorem upper_73_409 : Upper (oddPrimorial 73) 409 157 :=
  upper_step 72 367 409 157 0
    (by decide) prime_72 upper_72_409 (lower_trivial (oddPrimorial 72) 1)

theorem upper_74_409 : Upper (oddPrimorial 74) 409 157 :=
  upper_step 73 373 409 157 0
    (by decide) prime_73 upper_73_409 (lower_trivial (oddPrimorial 73) 1)

theorem upper_75_409 : Upper (oddPrimorial 75) 409 157 :=
  upper_step 74 379 409 157 0
    (by decide) prime_74 upper_74_409 (lower_trivial (oddPrimorial 74) 1)

theorem upper_76_409 : Upper (oddPrimorial 76) 409 157 :=
  upper_step 75 383 409 157 0
    (by decide) prime_75 upper_75_409 (lower_trivial (oddPrimorial 75) 1)

theorem upper_77_409 : Upper (oddPrimorial 77) 409 157 :=
  upper_step 76 389 409 157 0
    (by decide) prime_76 upper_76_409 (lower_trivial (oddPrimorial 76) 1)

theorem upper_78_409 : Upper (oddPrimorial 78) 409 157 :=
  upper_step 77 397 409 157 0
    (by decide) prime_77 upper_77_409 (lower_trivial (oddPrimorial 77) 1)

theorem upper_79_409 : Upper (oddPrimorial 79) 409 157 :=
  upper_step 78 401 409 157 0
    (by decide) prime_78 upper_78_409 (lower_trivial (oddPrimorial 78) 1)

theorem upper_80_409 : Upper (oddPrimorial 80) 409 157 :=
  upper_step 79 409 409 157 0
    (by decide) prime_79 upper_79_409 (lower_trivial (oddPrimorial 79) 1)

theorem upper_4_392 : Upper (oddPrimorial 4) 392 181 :=
  upper_base 392 37 wheel_upper_77

theorem upper_5_392 : Upper (oddPrimorial 5) 392 166 :=
  upper_step 4 11 392 181 15
    (by decide) prime_4 upper_4_392 lower_4_35

theorem upper_6_392 : Upper (oddPrimorial 6) 392 156 :=
  upper_step 5 13 392 166 10
    (by decide) prime_5 upper_5_392 lower_5_30

theorem upper_7_392 : Upper (oddPrimorial 7) 392 151 :=
  upper_step 6 17 392 156 5
    (by decide) prime_6 upper_6_392 lower_6_23

theorem upper_8_392 : Upper (oddPrimorial 8) 392 149 :=
  upper_step 7 19 392 151 2
    (by decide) prime_7 upper_7_392 lower_7_20

theorem upper_9_392 : Upper (oddPrimorial 9) 392 149 :=
  upper_step 8 23 392 149 0
    (by decide) prime_8 upper_8_392 (lower_trivial (oddPrimorial 8) 17)

theorem upper_10_392 : Upper (oddPrimorial 10) 392 149 :=
  upper_step 9 29 392 149 0
    (by decide) prime_9 upper_9_392 (lower_trivial (oddPrimorial 9) 13)

theorem upper_11_392 : Upper (oddPrimorial 11) 392 149 :=
  upper_step 10 31 392 149 0
    (by decide) prime_10 upper_10_392 (lower_trivial (oddPrimorial 10) 12)

theorem upper_12_392 : Upper (oddPrimorial 12) 392 149 :=
  upper_step 11 37 392 149 0
    (by decide) prime_11 upper_11_392 (lower_trivial (oddPrimorial 11) 10)

theorem upper_13_392 : Upper (oddPrimorial 13) 392 149 :=
  upper_step 12 41 392 149 0
    (by decide) prime_12 upper_12_392 (lower_trivial (oddPrimorial 12) 9)

theorem upper_14_392 : Upper (oddPrimorial 14) 392 149 :=
  upper_step 13 43 392 149 0
    (by decide) prime_13 upper_13_392 (lower_trivial (oddPrimorial 13) 9)

theorem upper_15_392 : Upper (oddPrimorial 15) 392 149 :=
  upper_step 14 47 392 149 0
    (by decide) prime_14 upper_14_392 (lower_trivial (oddPrimorial 14) 8)

theorem upper_16_392 : Upper (oddPrimorial 16) 392 149 :=
  upper_step 15 53 392 149 0
    (by decide) prime_15 upper_15_392 (lower_trivial (oddPrimorial 15) 7)

theorem upper_17_392 : Upper (oddPrimorial 17) 392 149 :=
  upper_step 16 59 392 149 0
    (by decide) prime_16 upper_16_392 (lower_trivial (oddPrimorial 16) 6)

theorem upper_18_392 : Upper (oddPrimorial 18) 392 149 :=
  upper_step 17 61 392 149 0
    (by decide) prime_17 upper_17_392 (lower_trivial (oddPrimorial 17) 6)

theorem upper_19_392 : Upper (oddPrimorial 19) 392 149 :=
  upper_step 18 67 392 149 0
    (by decide) prime_18 upper_18_392 (lower_trivial (oddPrimorial 18) 5)

theorem upper_20_392 : Upper (oddPrimorial 20) 392 149 :=
  upper_step 19 71 392 149 0
    (by decide) prime_19 upper_19_392 (lower_trivial (oddPrimorial 19) 5)

theorem upper_21_392 : Upper (oddPrimorial 21) 392 149 :=
  upper_step 20 73 392 149 0
    (by decide) prime_20 upper_20_392 (lower_trivial (oddPrimorial 20) 5)

theorem upper_22_392 : Upper (oddPrimorial 22) 392 149 :=
  upper_step 21 79 392 149 0
    (by decide) prime_21 upper_21_392 (lower_trivial (oddPrimorial 21) 4)

theorem upper_23_392 : Upper (oddPrimorial 23) 392 149 :=
  upper_step 22 83 392 149 0
    (by decide) prime_22 upper_22_392 (lower_trivial (oddPrimorial 22) 4)

theorem upper_24_392 : Upper (oddPrimorial 24) 392 149 :=
  upper_step 23 89 392 149 0
    (by decide) prime_23 upper_23_392 (lower_trivial (oddPrimorial 23) 4)

theorem upper_25_392 : Upper (oddPrimorial 25) 392 149 :=
  upper_step 24 97 392 149 0
    (by decide) prime_24 upper_24_392 (lower_trivial (oddPrimorial 24) 4)

theorem upper_26_392 : Upper (oddPrimorial 26) 392 149 :=
  upper_step 25 101 392 149 0
    (by decide) prime_25 upper_25_392 (lower_trivial (oddPrimorial 25) 3)

theorem upper_27_392 : Upper (oddPrimorial 27) 392 149 :=
  upper_step 26 103 392 149 0
    (by decide) prime_26 upper_26_392 (lower_trivial (oddPrimorial 26) 3)

theorem upper_28_392 : Upper (oddPrimorial 28) 392 149 :=
  upper_step 27 107 392 149 0
    (by decide) prime_27 upper_27_392 (lower_trivial (oddPrimorial 27) 3)

theorem upper_29_392 : Upper (oddPrimorial 29) 392 149 :=
  upper_step 28 109 392 149 0
    (by decide) prime_28 upper_28_392 (lower_trivial (oddPrimorial 28) 3)

theorem upper_30_392 : Upper (oddPrimorial 30) 392 149 :=
  upper_step 29 113 392 149 0
    (by decide) prime_29 upper_29_392 (lower_trivial (oddPrimorial 29) 3)

theorem upper_31_392 : Upper (oddPrimorial 31) 392 149 :=
  upper_step 30 127 392 149 0
    (by decide) prime_30 upper_30_392 (lower_trivial (oddPrimorial 30) 3)

theorem upper_32_392 : Upper (oddPrimorial 32) 392 149 :=
  upper_step 31 131 392 149 0
    (by decide) prime_31 upper_31_392 (lower_trivial (oddPrimorial 31) 2)

theorem upper_33_392 : Upper (oddPrimorial 33) 392 149 :=
  upper_step 32 137 392 149 0
    (by decide) prime_32 upper_32_392 (lower_trivial (oddPrimorial 32) 2)

theorem upper_34_392 : Upper (oddPrimorial 34) 392 149 :=
  upper_step 33 139 392 149 0
    (by decide) prime_33 upper_33_392 (lower_trivial (oddPrimorial 33) 2)

theorem upper_35_392 : Upper (oddPrimorial 35) 392 149 :=
  upper_step 34 149 392 149 0
    (by decide) prime_34 upper_34_392 (lower_trivial (oddPrimorial 34) 2)

theorem upper_36_392 : Upper (oddPrimorial 36) 392 149 :=
  upper_step 35 151 392 149 0
    (by decide) prime_35 upper_35_392 (lower_trivial (oddPrimorial 35) 2)

theorem upper_37_392 : Upper (oddPrimorial 37) 392 149 :=
  upper_step 36 157 392 149 0
    (by decide) prime_36 upper_36_392 (lower_trivial (oddPrimorial 36) 2)

theorem upper_38_392 : Upper (oddPrimorial 38) 392 149 :=
  upper_step 37 163 392 149 0
    (by decide) prime_37 upper_37_392 (lower_trivial (oddPrimorial 37) 2)

theorem upper_39_392 : Upper (oddPrimorial 39) 392 149 :=
  upper_step 38 167 392 149 0
    (by decide) prime_38 upper_38_392 (lower_trivial (oddPrimorial 38) 2)

theorem upper_40_392 : Upper (oddPrimorial 40) 392 149 :=
  upper_step 39 173 392 149 0
    (by decide) prime_39 upper_39_392 (lower_trivial (oddPrimorial 39) 2)

theorem upper_41_392 : Upper (oddPrimorial 41) 392 149 :=
  upper_step 40 179 392 149 0
    (by decide) prime_40 upper_40_392 (lower_trivial (oddPrimorial 40) 2)

theorem upper_42_392 : Upper (oddPrimorial 42) 392 149 :=
  upper_step 41 181 392 149 0
    (by decide) prime_41 upper_41_392 (lower_trivial (oddPrimorial 41) 2)

theorem upper_43_392 : Upper (oddPrimorial 43) 392 149 :=
  upper_step 42 191 392 149 0
    (by decide) prime_42 upper_42_392 (lower_trivial (oddPrimorial 42) 2)

theorem upper_44_392 : Upper (oddPrimorial 44) 392 149 :=
  upper_step 43 193 392 149 0
    (by decide) prime_43 upper_43_392 (lower_trivial (oddPrimorial 43) 2)

theorem upper_45_392 : Upper (oddPrimorial 45) 392 149 :=
  upper_step 44 197 392 149 0
    (by decide) prime_44 upper_44_392 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_392 : Upper (oddPrimorial 46) 392 149 :=
  upper_step 45 199 392 149 0
    (by decide) prime_45 upper_45_392 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_392 : Upper (oddPrimorial 47) 392 149 :=
  upper_step 46 211 392 149 0
    (by decide) prime_46 upper_46_392 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_392 : Upper (oddPrimorial 48) 392 149 :=
  upper_step 47 223 392 149 0
    (by decide) prime_47 upper_47_392 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_392 : Upper (oddPrimorial 49) 392 149 :=
  upper_step 48 227 392 149 0
    (by decide) prime_48 upper_48_392 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_392 : Upper (oddPrimorial 50) 392 149 :=
  upper_step 49 229 392 149 0
    (by decide) prime_49 upper_49_392 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_392 : Upper (oddPrimorial 51) 392 149 :=
  upper_step 50 233 392 149 0
    (by decide) prime_50 upper_50_392 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_392 : Upper (oddPrimorial 52) 392 149 :=
  upper_step 51 239 392 149 0
    (by decide) prime_51 upper_51_392 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_392 : Upper (oddPrimorial 53) 392 149 :=
  upper_step 52 241 392 149 0
    (by decide) prime_52 upper_52_392 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_392 : Upper (oddPrimorial 54) 392 149 :=
  upper_step 53 251 392 149 0
    (by decide) prime_53 upper_53_392 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_392 : Upper (oddPrimorial 55) 392 149 :=
  upper_step 54 257 392 149 0
    (by decide) prime_54 upper_54_392 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_392 : Upper (oddPrimorial 56) 392 149 :=
  upper_step 55 263 392 149 0
    (by decide) prime_55 upper_55_392 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_392 : Upper (oddPrimorial 57) 392 149 :=
  upper_step 56 269 392 149 0
    (by decide) prime_56 upper_56_392 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_392 : Upper (oddPrimorial 58) 392 149 :=
  upper_step 57 271 392 149 0
    (by decide) prime_57 upper_57_392 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_392 : Upper (oddPrimorial 59) 392 149 :=
  upper_step 58 277 392 149 0
    (by decide) prime_58 upper_58_392 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_392 : Upper (oddPrimorial 60) 392 149 :=
  upper_step 59 281 392 149 0
    (by decide) prime_59 upper_59_392 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_392 : Upper (oddPrimorial 61) 392 149 :=
  upper_step 60 283 392 149 0
    (by decide) prime_60 upper_60_392 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_392 : Upper (oddPrimorial 62) 392 149 :=
  upper_step 61 293 392 149 0
    (by decide) prime_61 upper_61_392 (lower_trivial (oddPrimorial 61) 1)

theorem upper_63_392 : Upper (oddPrimorial 63) 392 149 :=
  upper_step 62 307 392 149 0
    (by decide) prime_62 upper_62_392 (lower_trivial (oddPrimorial 62) 1)

theorem upper_64_392 : Upper (oddPrimorial 64) 392 149 :=
  upper_step 63 311 392 149 0
    (by decide) prime_63 upper_63_392 (lower_trivial (oddPrimorial 63) 1)

theorem upper_65_392 : Upper (oddPrimorial 65) 392 149 :=
  upper_step 64 313 392 149 0
    (by decide) prime_64 upper_64_392 (lower_trivial (oddPrimorial 64) 1)

theorem upper_66_392 : Upper (oddPrimorial 66) 392 149 :=
  upper_step 65 317 392 149 0
    (by decide) prime_65 upper_65_392 (lower_trivial (oddPrimorial 65) 1)

theorem upper_67_392 : Upper (oddPrimorial 67) 392 149 :=
  upper_step 66 331 392 149 0
    (by decide) prime_66 upper_66_392 (lower_trivial (oddPrimorial 66) 1)

theorem upper_68_392 : Upper (oddPrimorial 68) 392 149 :=
  upper_step 67 337 392 149 0
    (by decide) prime_67 upper_67_392 (lower_trivial (oddPrimorial 67) 1)

theorem upper_69_392 : Upper (oddPrimorial 69) 392 149 :=
  upper_step 68 347 392 149 0
    (by decide) prime_68 upper_68_392 (lower_trivial (oddPrimorial 68) 1)

theorem upper_70_392 : Upper (oddPrimorial 70) 392 149 :=
  upper_step 69 349 392 149 0
    (by decide) prime_69 upper_69_392 (lower_trivial (oddPrimorial 69) 1)

theorem upper_71_392 : Upper (oddPrimorial 71) 392 149 :=
  upper_step 70 353 392 149 0
    (by decide) prime_70 upper_70_392 (lower_trivial (oddPrimorial 70) 1)

theorem upper_72_392 : Upper (oddPrimorial 72) 392 149 :=
  upper_step 71 359 392 149 0
    (by decide) prime_71 upper_71_392 (lower_trivial (oddPrimorial 71) 1)

theorem upper_73_392 : Upper (oddPrimorial 73) 392 149 :=
  upper_step 72 367 392 149 0
    (by decide) prime_72 upper_72_392 (lower_trivial (oddPrimorial 72) 1)

theorem upper_74_392 : Upper (oddPrimorial 74) 392 149 :=
  upper_step 73 373 392 149 0
    (by decide) prime_73 upper_73_392 (lower_trivial (oddPrimorial 73) 1)

theorem upper_75_392 : Upper (oddPrimorial 75) 392 149 :=
  upper_step 74 379 392 149 0
    (by decide) prime_74 upper_74_392 (lower_trivial (oddPrimorial 74) 1)

theorem upper_76_392 : Upper (oddPrimorial 76) 392 149 :=
  upper_step 75 383 392 149 0
    (by decide) prime_75 upper_75_392 (lower_trivial (oddPrimorial 75) 1)

theorem upper_77_392 : Upper (oddPrimorial 77) 392 149 :=
  upper_step 76 389 392 149 0
    (by decide) prime_76 upper_76_392 (lower_trivial (oddPrimorial 76) 1)

theorem upper_4_584 : Upper (oddPrimorial 4) 584 269 :=
  upper_base 584 29 wheel_upper_59

theorem upper_5_584 : Upper (oddPrimorial 5) 584 247 :=
  upper_step 4 11 584 269 22
    (by decide) prime_4 upper_4_584 lower_4_53

theorem upper_6_584 : Upper (oddPrimorial 6) 584 232 :=
  upper_step 5 13 584 247 15
    (by decide) prime_5 upper_5_584 lower_5_44

theorem upper_7_584 : Upper (oddPrimorial 7) 584 223 :=
  upper_step 6 17 584 232 9
    (by decide) prime_6 upper_6_584 lower_6_34

theorem upper_8_584 : Upper (oddPrimorial 8) 584 217 :=
  upper_step 7 19 584 223 6
    (by decide) prime_7 upper_7_584 lower_7_30

theorem upper_9_584 : Upper (oddPrimorial 9) 584 215 :=
  upper_step 8 23 584 217 2
    (by decide) prime_8 upper_8_584 lower_8_25

theorem upper_10_584 : Upper (oddPrimorial 10) 584 215 :=
  upper_step 9 29 584 215 0
    (by decide) prime_9 upper_9_584 (lower_trivial (oddPrimorial 9) 20)

theorem upper_11_584 : Upper (oddPrimorial 11) 584 215 :=
  upper_step 10 31 584 215 0
    (by decide) prime_10 upper_10_584 (lower_trivial (oddPrimorial 10) 18)

theorem upper_12_584 : Upper (oddPrimorial 12) 584 215 :=
  upper_step 11 37 584 215 0
    (by decide) prime_11 upper_11_584 (lower_trivial (oddPrimorial 11) 15)

theorem upper_13_584 : Upper (oddPrimorial 13) 584 215 :=
  upper_step 12 41 584 215 0
    (by decide) prime_12 upper_12_584 (lower_trivial (oddPrimorial 12) 14)

theorem upper_14_584 : Upper (oddPrimorial 14) 584 215 :=
  upper_step 13 43 584 215 0
    (by decide) prime_13 upper_13_584 (lower_trivial (oddPrimorial 13) 13)

theorem upper_15_584 : Upper (oddPrimorial 15) 584 215 :=
  upper_step 14 47 584 215 0
    (by decide) prime_14 upper_14_584 (lower_trivial (oddPrimorial 14) 12)

theorem upper_16_584 : Upper (oddPrimorial 16) 584 215 :=
  upper_step 15 53 584 215 0
    (by decide) prime_15 upper_15_584 (lower_trivial (oddPrimorial 15) 11)

theorem upper_17_584 : Upper (oddPrimorial 17) 584 215 :=
  upper_step 16 59 584 215 0
    (by decide) prime_16 upper_16_584 (lower_trivial (oddPrimorial 16) 9)

theorem upper_18_584 : Upper (oddPrimorial 18) 584 215 :=
  upper_step 17 61 584 215 0
    (by decide) prime_17 upper_17_584 (lower_trivial (oddPrimorial 17) 9)

theorem upper_19_584 : Upper (oddPrimorial 19) 584 215 :=
  upper_step 18 67 584 215 0
    (by decide) prime_18 upper_18_584 (lower_trivial (oddPrimorial 18) 8)

theorem upper_20_584 : Upper (oddPrimorial 20) 584 215 :=
  upper_step 19 71 584 215 0
    (by decide) prime_19 upper_19_584 (lower_trivial (oddPrimorial 19) 8)

theorem upper_21_584 : Upper (oddPrimorial 21) 584 215 :=
  upper_step 20 73 584 215 0
    (by decide) prime_20 upper_20_584 (lower_trivial (oddPrimorial 20) 8)

theorem upper_22_584 : Upper (oddPrimorial 22) 584 215 :=
  upper_step 21 79 584 215 0
    (by decide) prime_21 upper_21_584 (lower_trivial (oddPrimorial 21) 7)

theorem upper_23_584 : Upper (oddPrimorial 23) 584 215 :=
  upper_step 22 83 584 215 0
    (by decide) prime_22 upper_22_584 (lower_trivial (oddPrimorial 22) 7)

theorem upper_24_584 : Upper (oddPrimorial 24) 584 215 :=
  upper_step 23 89 584 215 0
    (by decide) prime_23 upper_23_584 (lower_trivial (oddPrimorial 23) 6)

theorem upper_25_584 : Upper (oddPrimorial 25) 584 215 :=
  upper_step 24 97 584 215 0
    (by decide) prime_24 upper_24_584 (lower_trivial (oddPrimorial 24) 6)

theorem upper_26_584 : Upper (oddPrimorial 26) 584 215 :=
  upper_step 25 101 584 215 0
    (by decide) prime_25 upper_25_584 (lower_trivial (oddPrimorial 25) 5)

theorem upper_27_584 : Upper (oddPrimorial 27) 584 215 :=
  upper_step 26 103 584 215 0
    (by decide) prime_26 upper_26_584 (lower_trivial (oddPrimorial 26) 5)

theorem upper_28_584 : Upper (oddPrimorial 28) 584 215 :=
  upper_step 27 107 584 215 0
    (by decide) prime_27 upper_27_584 (lower_trivial (oddPrimorial 27) 5)

theorem upper_29_584 : Upper (oddPrimorial 29) 584 215 :=
  upper_step 28 109 584 215 0
    (by decide) prime_28 upper_28_584 (lower_trivial (oddPrimorial 28) 5)

theorem upper_30_584 : Upper (oddPrimorial 30) 584 215 :=
  upper_step 29 113 584 215 0
    (by decide) prime_29 upper_29_584 (lower_trivial (oddPrimorial 29) 5)

theorem upper_31_584 : Upper (oddPrimorial 31) 584 215 :=
  upper_step 30 127 584 215 0
    (by decide) prime_30 upper_30_584 (lower_trivial (oddPrimorial 30) 4)

theorem upper_32_584 : Upper (oddPrimorial 32) 584 215 :=
  upper_step 31 131 584 215 0
    (by decide) prime_31 upper_31_584 (lower_trivial (oddPrimorial 31) 4)

theorem upper_33_584 : Upper (oddPrimorial 33) 584 215 :=
  upper_step 32 137 584 215 0
    (by decide) prime_32 upper_32_584 (lower_trivial (oddPrimorial 32) 4)

theorem upper_34_584 : Upper (oddPrimorial 34) 584 215 :=
  upper_step 33 139 584 215 0
    (by decide) prime_33 upper_33_584 (lower_trivial (oddPrimorial 33) 4)

theorem upper_35_584 : Upper (oddPrimorial 35) 584 215 :=
  upper_step 34 149 584 215 0
    (by decide) prime_34 upper_34_584 (lower_trivial (oddPrimorial 34) 3)

theorem upper_36_584 : Upper (oddPrimorial 36) 584 215 :=
  upper_step 35 151 584 215 0
    (by decide) prime_35 upper_35_584 (lower_trivial (oddPrimorial 35) 3)

theorem upper_37_584 : Upper (oddPrimorial 37) 584 215 :=
  upper_step 36 157 584 215 0
    (by decide) prime_36 upper_36_584 (lower_trivial (oddPrimorial 36) 3)

theorem upper_38_584 : Upper (oddPrimorial 38) 584 215 :=
  upper_step 37 163 584 215 0
    (by decide) prime_37 upper_37_584 (lower_trivial (oddPrimorial 37) 3)

theorem upper_39_584 : Upper (oddPrimorial 39) 584 215 :=
  upper_step 38 167 584 215 0
    (by decide) prime_38 upper_38_584 (lower_trivial (oddPrimorial 38) 3)

theorem upper_40_584 : Upper (oddPrimorial 40) 584 215 :=
  upper_step 39 173 584 215 0
    (by decide) prime_39 upper_39_584 (lower_trivial (oddPrimorial 39) 3)

theorem upper_41_584 : Upper (oddPrimorial 41) 584 215 :=
  upper_step 40 179 584 215 0
    (by decide) prime_40 upper_40_584 (lower_trivial (oddPrimorial 40) 3)

theorem upper_42_584 : Upper (oddPrimorial 42) 584 215 :=
  upper_step 41 181 584 215 0
    (by decide) prime_41 upper_41_584 (lower_trivial (oddPrimorial 41) 3)

theorem upper_43_584 : Upper (oddPrimorial 43) 584 215 :=
  upper_step 42 191 584 215 0
    (by decide) prime_42 upper_42_584 (lower_trivial (oddPrimorial 42) 3)

theorem upper_44_584 : Upper (oddPrimorial 44) 584 215 :=
  upper_step 43 193 584 215 0
    (by decide) prime_43 upper_43_584 (lower_trivial (oddPrimorial 43) 3)

theorem upper_45_584 : Upper (oddPrimorial 45) 584 215 :=
  upper_step 44 197 584 215 0
    (by decide) prime_44 upper_44_584 (lower_trivial (oddPrimorial 44) 2)

theorem upper_46_584 : Upper (oddPrimorial 46) 584 215 :=
  upper_step 45 199 584 215 0
    (by decide) prime_45 upper_45_584 (lower_trivial (oddPrimorial 45) 2)

theorem upper_47_584 : Upper (oddPrimorial 47) 584 215 :=
  upper_step 46 211 584 215 0
    (by decide) prime_46 upper_46_584 (lower_trivial (oddPrimorial 46) 2)

theorem upper_48_584 : Upper (oddPrimorial 48) 584 215 :=
  upper_step 47 223 584 215 0
    (by decide) prime_47 upper_47_584 (lower_trivial (oddPrimorial 47) 2)

theorem upper_49_584 : Upper (oddPrimorial 49) 584 215 :=
  upper_step 48 227 584 215 0
    (by decide) prime_48 upper_48_584 (lower_trivial (oddPrimorial 48) 2)

theorem upper_50_584 : Upper (oddPrimorial 50) 584 215 :=
  upper_step 49 229 584 215 0
    (by decide) prime_49 upper_49_584 (lower_trivial (oddPrimorial 49) 2)

theorem upper_51_584 : Upper (oddPrimorial 51) 584 215 :=
  upper_step 50 233 584 215 0
    (by decide) prime_50 upper_50_584 (lower_trivial (oddPrimorial 50) 2)

theorem upper_52_584 : Upper (oddPrimorial 52) 584 215 :=
  upper_step 51 239 584 215 0
    (by decide) prime_51 upper_51_584 (lower_trivial (oddPrimorial 51) 2)

theorem upper_53_584 : Upper (oddPrimorial 53) 584 215 :=
  upper_step 52 241 584 215 0
    (by decide) prime_52 upper_52_584 (lower_trivial (oddPrimorial 52) 2)

theorem upper_54_584 : Upper (oddPrimorial 54) 584 215 :=
  upper_step 53 251 584 215 0
    (by decide) prime_53 upper_53_584 (lower_trivial (oddPrimorial 53) 2)

theorem upper_55_584 : Upper (oddPrimorial 55) 584 215 :=
  upper_step 54 257 584 215 0
    (by decide) prime_54 upper_54_584 (lower_trivial (oddPrimorial 54) 2)

theorem upper_56_584 : Upper (oddPrimorial 56) 584 215 :=
  upper_step 55 263 584 215 0
    (by decide) prime_55 upper_55_584 (lower_trivial (oddPrimorial 55) 2)

theorem upper_57_584 : Upper (oddPrimorial 57) 584 215 :=
  upper_step 56 269 584 215 0
    (by decide) prime_56 upper_56_584 (lower_trivial (oddPrimorial 56) 2)

theorem upper_58_584 : Upper (oddPrimorial 58) 584 215 :=
  upper_step 57 271 584 215 0
    (by decide) prime_57 upper_57_584 (lower_trivial (oddPrimorial 57) 2)

theorem upper_59_584 : Upper (oddPrimorial 59) 584 215 :=
  upper_step 58 277 584 215 0
    (by decide) prime_58 upper_58_584 (lower_trivial (oddPrimorial 58) 2)

theorem upper_60_584 : Upper (oddPrimorial 60) 584 215 :=
  upper_step 59 281 584 215 0
    (by decide) prime_59 upper_59_584 (lower_trivial (oddPrimorial 59) 2)

theorem upper_61_584 : Upper (oddPrimorial 61) 584 215 :=
  upper_step 60 283 584 215 0
    (by decide) prime_60 upper_60_584 (lower_trivial (oddPrimorial 60) 2)

theorem upper_62_584 : Upper (oddPrimorial 62) 584 215 :=
  upper_step 61 293 584 215 0
    (by decide) prime_61 upper_61_584 (lower_trivial (oddPrimorial 61) 1)

theorem upper_63_584 : Upper (oddPrimorial 63) 584 215 :=
  upper_step 62 307 584 215 0
    (by decide) prime_62 upper_62_584 (lower_trivial (oddPrimorial 62) 1)

theorem upper_64_584 : Upper (oddPrimorial 64) 584 215 :=
  upper_step 63 311 584 215 0
    (by decide) prime_63 upper_63_584 (lower_trivial (oddPrimorial 63) 1)

theorem upper_65_584 : Upper (oddPrimorial 65) 584 215 :=
  upper_step 64 313 584 215 0
    (by decide) prime_64 upper_64_584 (lower_trivial (oddPrimorial 64) 1)

theorem upper_66_584 : Upper (oddPrimorial 66) 584 215 :=
  upper_step 65 317 584 215 0
    (by decide) prime_65 upper_65_584 (lower_trivial (oddPrimorial 65) 1)

theorem upper_67_584 : Upper (oddPrimorial 67) 584 215 :=
  upper_step 66 331 584 215 0
    (by decide) prime_66 upper_66_584 (lower_trivial (oddPrimorial 66) 1)

theorem upper_68_584 : Upper (oddPrimorial 68) 584 215 :=
  upper_step 67 337 584 215 0
    (by decide) prime_67 upper_67_584 (lower_trivial (oddPrimorial 67) 1)

theorem upper_69_584 : Upper (oddPrimorial 69) 584 215 :=
  upper_step 68 347 584 215 0
    (by decide) prime_68 upper_68_584 (lower_trivial (oddPrimorial 68) 1)

theorem upper_70_584 : Upper (oddPrimorial 70) 584 215 :=
  upper_step 69 349 584 215 0
    (by decide) prime_69 upper_69_584 (lower_trivial (oddPrimorial 69) 1)

theorem upper_71_584 : Upper (oddPrimorial 71) 584 215 :=
  upper_step 70 353 584 215 0
    (by decide) prime_70 upper_70_584 (lower_trivial (oddPrimorial 70) 1)

theorem upper_72_584 : Upper (oddPrimorial 72) 584 215 :=
  upper_step 71 359 584 215 0
    (by decide) prime_71 upper_71_584 (lower_trivial (oddPrimorial 71) 1)

theorem upper_73_584 : Upper (oddPrimorial 73) 584 215 :=
  upper_step 72 367 584 215 0
    (by decide) prime_72 upper_72_584 (lower_trivial (oddPrimorial 72) 1)

theorem upper_74_584 : Upper (oddPrimorial 74) 584 215 :=
  upper_step 73 373 584 215 0
    (by decide) prime_73 upper_73_584 (lower_trivial (oddPrimorial 73) 1)

theorem upper_75_584 : Upper (oddPrimorial 75) 584 215 :=
  upper_step 74 379 584 215 0
    (by decide) prime_74 upper_74_584 (lower_trivial (oddPrimorial 74) 1)

theorem lower_4_355 : Lower (oddPrimorial 4) 355 161 :=
  lower_base 355 17 wheel_lower_40

theorem lower_5_355 : Lower (oddPrimorial 5) 355 144 :=
  lower_step 4 11 355 161 17
    (by decide) prime_4 lower_4_355 upper_4_33

theorem lower_6_355 : Lower (oddPrimorial 6) 355 130 :=
  lower_step 5 13 355 144 14
    (by decide) prime_5 lower_5_355 upper_5_28

theorem upper_4_355 : Upper (oddPrimorial 4) 355 164 :=
  upper_base 355 20 wheel_upper_40

theorem upper_5_355 : Upper (oddPrimorial 5) 355 151 :=
  upper_step 4 11 355 164 13
    (by decide) prime_4 upper_4_355 lower_4_32

theorem upper_6_355 : Upper (oddPrimorial 6) 355 142 :=
  upper_step 5 13 355 151 9
    (by decide) prime_5 upper_5_355 lower_5_27

theorem upper_7_355 : Upper (oddPrimorial 7) 355 138 :=
  upper_step 6 17 355 142 4
    (by decide) prime_6 upper_6_355 lower_6_20

theorem upper_8_355 : Upper (oddPrimorial 8) 355 137 :=
  upper_step 7 19 355 138 1
    (by decide) prime_7 upper_7_355 lower_7_18

theorem upper_9_355 : Upper (oddPrimorial 9) 355 137 :=
  upper_step 8 23 355 137 0
    (by decide) prime_8 upper_8_355 (lower_trivial (oddPrimorial 8) 15)

theorem upper_10_355 : Upper (oddPrimorial 10) 355 137 :=
  upper_step 9 29 355 137 0
    (by decide) prime_9 upper_9_355 (lower_trivial (oddPrimorial 9) 12)

theorem upper_11_355 : Upper (oddPrimorial 11) 355 137 :=
  upper_step 10 31 355 137 0
    (by decide) prime_10 upper_10_355 (lower_trivial (oddPrimorial 10) 11)

theorem upper_12_355 : Upper (oddPrimorial 12) 355 137 :=
  upper_step 11 37 355 137 0
    (by decide) prime_11 upper_11_355 (lower_trivial (oddPrimorial 11) 9)

theorem upper_13_355 : Upper (oddPrimorial 13) 355 137 :=
  upper_step 12 41 355 137 0
    (by decide) prime_12 upper_12_355 (lower_trivial (oddPrimorial 12) 8)

theorem upper_14_355 : Upper (oddPrimorial 14) 355 137 :=
  upper_step 13 43 355 137 0
    (by decide) prime_13 upper_13_355 (lower_trivial (oddPrimorial 13) 8)

theorem upper_15_355 : Upper (oddPrimorial 15) 355 137 :=
  upper_step 14 47 355 137 0
    (by decide) prime_14 upper_14_355 (lower_trivial (oddPrimorial 14) 7)

theorem upper_16_355 : Upper (oddPrimorial 16) 355 137 :=
  upper_step 15 53 355 137 0
    (by decide) prime_15 upper_15_355 (lower_trivial (oddPrimorial 15) 6)

theorem upper_17_355 : Upper (oddPrimorial 17) 355 137 :=
  upper_step 16 59 355 137 0
    (by decide) prime_16 upper_16_355 (lower_trivial (oddPrimorial 16) 6)

theorem upper_18_355 : Upper (oddPrimorial 18) 355 137 :=
  upper_step 17 61 355 137 0
    (by decide) prime_17 upper_17_355 (lower_trivial (oddPrimorial 17) 5)

theorem upper_19_355 : Upper (oddPrimorial 19) 355 137 :=
  upper_step 18 67 355 137 0
    (by decide) prime_18 upper_18_355 (lower_trivial (oddPrimorial 18) 5)

theorem upper_20_355 : Upper (oddPrimorial 20) 355 137 :=
  upper_step 19 71 355 137 0
    (by decide) prime_19 upper_19_355 (lower_trivial (oddPrimorial 19) 5)

theorem upper_21_355 : Upper (oddPrimorial 21) 355 137 :=
  upper_step 20 73 355 137 0
    (by decide) prime_20 upper_20_355 (lower_trivial (oddPrimorial 20) 4)

theorem upper_22_355 : Upper (oddPrimorial 22) 355 137 :=
  upper_step 21 79 355 137 0
    (by decide) prime_21 upper_21_355 (lower_trivial (oddPrimorial 21) 4)

theorem upper_23_355 : Upper (oddPrimorial 23) 355 137 :=
  upper_step 22 83 355 137 0
    (by decide) prime_22 upper_22_355 (lower_trivial (oddPrimorial 22) 4)

theorem upper_24_355 : Upper (oddPrimorial 24) 355 137 :=
  upper_step 23 89 355 137 0
    (by decide) prime_23 upper_23_355 (lower_trivial (oddPrimorial 23) 3)

theorem upper_25_355 : Upper (oddPrimorial 25) 355 137 :=
  upper_step 24 97 355 137 0
    (by decide) prime_24 upper_24_355 (lower_trivial (oddPrimorial 24) 3)

theorem upper_26_355 : Upper (oddPrimorial 26) 355 137 :=
  upper_step 25 101 355 137 0
    (by decide) prime_25 upper_25_355 (lower_trivial (oddPrimorial 25) 3)

theorem upper_27_355 : Upper (oddPrimorial 27) 355 137 :=
  upper_step 26 103 355 137 0
    (by decide) prime_26 upper_26_355 (lower_trivial (oddPrimorial 26) 3)

theorem upper_28_355 : Upper (oddPrimorial 28) 355 137 :=
  upper_step 27 107 355 137 0
    (by decide) prime_27 upper_27_355 (lower_trivial (oddPrimorial 27) 3)

theorem upper_29_355 : Upper (oddPrimorial 29) 355 137 :=
  upper_step 28 109 355 137 0
    (by decide) prime_28 upper_28_355 (lower_trivial (oddPrimorial 28) 3)

theorem upper_30_355 : Upper (oddPrimorial 30) 355 137 :=
  upper_step 29 113 355 137 0
    (by decide) prime_29 upper_29_355 (lower_trivial (oddPrimorial 29) 3)

theorem upper_31_355 : Upper (oddPrimorial 31) 355 137 :=
  upper_step 30 127 355 137 0
    (by decide) prime_30 upper_30_355 (lower_trivial (oddPrimorial 30) 2)

theorem upper_32_355 : Upper (oddPrimorial 32) 355 137 :=
  upper_step 31 131 355 137 0
    (by decide) prime_31 upper_31_355 (lower_trivial (oddPrimorial 31) 2)

theorem upper_33_355 : Upper (oddPrimorial 33) 355 137 :=
  upper_step 32 137 355 137 0
    (by decide) prime_32 upper_32_355 (lower_trivial (oddPrimorial 32) 2)

theorem upper_34_355 : Upper (oddPrimorial 34) 355 137 :=
  upper_step 33 139 355 137 0
    (by decide) prime_33 upper_33_355 (lower_trivial (oddPrimorial 33) 2)

theorem upper_35_355 : Upper (oddPrimorial 35) 355 137 :=
  upper_step 34 149 355 137 0
    (by decide) prime_34 upper_34_355 (lower_trivial (oddPrimorial 34) 2)

theorem upper_36_355 : Upper (oddPrimorial 36) 355 137 :=
  upper_step 35 151 355 137 0
    (by decide) prime_35 upper_35_355 (lower_trivial (oddPrimorial 35) 2)

theorem upper_37_355 : Upper (oddPrimorial 37) 355 137 :=
  upper_step 36 157 355 137 0
    (by decide) prime_36 upper_36_355 (lower_trivial (oddPrimorial 36) 2)

theorem upper_38_355 : Upper (oddPrimorial 38) 355 137 :=
  upper_step 37 163 355 137 0
    (by decide) prime_37 upper_37_355 (lower_trivial (oddPrimorial 37) 2)

theorem upper_39_355 : Upper (oddPrimorial 39) 355 137 :=
  upper_step 38 167 355 137 0
    (by decide) prime_38 upper_38_355 (lower_trivial (oddPrimorial 38) 2)

theorem upper_40_355 : Upper (oddPrimorial 40) 355 137 :=
  upper_step 39 173 355 137 0
    (by decide) prime_39 upper_39_355 (lower_trivial (oddPrimorial 39) 2)

theorem upper_41_355 : Upper (oddPrimorial 41) 355 137 :=
  upper_step 40 179 355 137 0
    (by decide) prime_40 upper_40_355 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_355 : Upper (oddPrimorial 42) 355 137 :=
  upper_step 41 181 355 137 0
    (by decide) prime_41 upper_41_355 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_355 : Upper (oddPrimorial 43) 355 137 :=
  upper_step 42 191 355 137 0
    (by decide) prime_42 upper_42_355 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_355 : Upper (oddPrimorial 44) 355 137 :=
  upper_step 43 193 355 137 0
    (by decide) prime_43 upper_43_355 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_355 : Upper (oddPrimorial 45) 355 137 :=
  upper_step 44 197 355 137 0
    (by decide) prime_44 upper_44_355 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_355 : Upper (oddPrimorial 46) 355 137 :=
  upper_step 45 199 355 137 0
    (by decide) prime_45 upper_45_355 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_355 : Upper (oddPrimorial 47) 355 137 :=
  upper_step 46 211 355 137 0
    (by decide) prime_46 upper_46_355 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_355 : Upper (oddPrimorial 48) 355 137 :=
  upper_step 47 223 355 137 0
    (by decide) prime_47 upper_47_355 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_355 : Upper (oddPrimorial 49) 355 137 :=
  upper_step 48 227 355 137 0
    (by decide) prime_48 upper_48_355 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_355 : Upper (oddPrimorial 50) 355 137 :=
  upper_step 49 229 355 137 0
    (by decide) prime_49 upper_49_355 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_355 : Upper (oddPrimorial 51) 355 137 :=
  upper_step 50 233 355 137 0
    (by decide) prime_50 upper_50_355 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_355 : Upper (oddPrimorial 52) 355 137 :=
  upper_step 51 239 355 137 0
    (by decide) prime_51 upper_51_355 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_355 : Upper (oddPrimorial 53) 355 137 :=
  upper_step 52 241 355 137 0
    (by decide) prime_52 upper_52_355 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_355 : Upper (oddPrimorial 54) 355 137 :=
  upper_step 53 251 355 137 0
    (by decide) prime_53 upper_53_355 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_355 : Upper (oddPrimorial 55) 355 137 :=
  upper_step 54 257 355 137 0
    (by decide) prime_54 upper_54_355 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_355 : Upper (oddPrimorial 56) 355 137 :=
  upper_step 55 263 355 137 0
    (by decide) prime_55 upper_55_355 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_355 : Upper (oddPrimorial 57) 355 137 :=
  upper_step 56 269 355 137 0
    (by decide) prime_56 upper_56_355 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_355 : Upper (oddPrimorial 58) 355 137 :=
  upper_step 57 271 355 137 0
    (by decide) prime_57 upper_57_355 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_355 : Upper (oddPrimorial 59) 355 137 :=
  upper_step 58 277 355 137 0
    (by decide) prime_58 upper_58_355 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_355 : Upper (oddPrimorial 60) 355 137 :=
  upper_step 59 281 355 137 0
    (by decide) prime_59 upper_59_355 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_355 : Upper (oddPrimorial 61) 355 137 :=
  upper_step 60 283 355 137 0
    (by decide) prime_60 upper_60_355 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_355 : Upper (oddPrimorial 62) 355 137 :=
  upper_step 61 293 355 137 0
    (by decide) prime_61 upper_61_355 (lower_trivial (oddPrimorial 61) 1)

theorem upper_63_355 : Upper (oddPrimorial 63) 355 137 :=
  upper_step 62 307 355 137 0
    (by decide) prime_62 upper_62_355 (lower_trivial (oddPrimorial 62) 1)

theorem upper_64_355 : Upper (oddPrimorial 64) 355 137 :=
  upper_step 63 311 355 137 0
    (by decide) prime_63 upper_63_355 (lower_trivial (oddPrimorial 63) 1)

theorem upper_65_355 : Upper (oddPrimorial 65) 355 137 :=
  upper_step 64 313 355 137 0
    (by decide) prime_64 upper_64_355 (lower_trivial (oddPrimorial 64) 1)

theorem upper_66_355 : Upper (oddPrimorial 66) 355 137 :=
  upper_step 65 317 355 137 0
    (by decide) prime_65 upper_65_355 (lower_trivial (oddPrimorial 65) 1)

theorem upper_67_355 : Upper (oddPrimorial 67) 355 137 :=
  upper_step 66 331 355 137 0
    (by decide) prime_66 upper_66_355 (lower_trivial (oddPrimorial 66) 1)

theorem upper_68_355 : Upper (oddPrimorial 68) 355 137 :=
  upper_step 67 337 355 137 0
    (by decide) prime_67 upper_67_355 (lower_trivial (oddPrimorial 67) 1)

theorem upper_69_355 : Upper (oddPrimorial 69) 355 137 :=
  upper_step 68 347 355 137 0
    (by decide) prime_68 upper_68_355 (lower_trivial (oddPrimorial 68) 1)

theorem upper_70_355 : Upper (oddPrimorial 70) 355 137 :=
  upper_step 69 349 355 137 0
    (by decide) prime_69 upper_69_355 (lower_trivial (oddPrimorial 69) 1)

theorem upper_71_355 : Upper (oddPrimorial 71) 355 137 :=
  upper_step 70 353 355 137 0
    (by decide) prime_70 upper_70_355 (lower_trivial (oddPrimorial 70) 1)

theorem upper_4_373 : Upper (oddPrimorial 4) 373 172 :=
  upper_base 373 28 wheel_upper_58

theorem upper_5_373 : Upper (oddPrimorial 5) 373 158 :=
  upper_step 4 11 373 172 14
    (by decide) prime_4 upper_4_373 lower_4_33

theorem upper_6_373 : Upper (oddPrimorial 6) 373 149 :=
  upper_step 5 13 373 158 9
    (by decide) prime_5 upper_5_373 lower_5_28

theorem upper_7_373 : Upper (oddPrimorial 7) 373 145 :=
  upper_step 6 17 373 149 4
    (by decide) prime_6 upper_6_373 lower_6_21

theorem upper_8_373 : Upper (oddPrimorial 8) 373 144 :=
  upper_step 7 19 373 145 1
    (by decide) prime_7 upper_7_373 lower_7_19

theorem upper_9_373 : Upper (oddPrimorial 9) 373 144 :=
  upper_step 8 23 373 144 0
    (by decide) prime_8 upper_8_373 (lower_trivial (oddPrimorial 8) 16)

theorem upper_10_373 : Upper (oddPrimorial 10) 373 144 :=
  upper_step 9 29 373 144 0
    (by decide) prime_9 upper_9_373 (lower_trivial (oddPrimorial 9) 12)

theorem upper_11_373 : Upper (oddPrimorial 11) 373 144 :=
  upper_step 10 31 373 144 0
    (by decide) prime_10 upper_10_373 (lower_trivial (oddPrimorial 10) 12)

theorem upper_12_373 : Upper (oddPrimorial 12) 373 144 :=
  upper_step 11 37 373 144 0
    (by decide) prime_11 upper_11_373 (lower_trivial (oddPrimorial 11) 10)

theorem upper_13_373 : Upper (oddPrimorial 13) 373 144 :=
  upper_step 12 41 373 144 0
    (by decide) prime_12 upper_12_373 (lower_trivial (oddPrimorial 12) 9)

theorem upper_14_373 : Upper (oddPrimorial 14) 373 144 :=
  upper_step 13 43 373 144 0
    (by decide) prime_13 upper_13_373 (lower_trivial (oddPrimorial 13) 8)

theorem upper_15_373 : Upper (oddPrimorial 15) 373 144 :=
  upper_step 14 47 373 144 0
    (by decide) prime_14 upper_14_373 (lower_trivial (oddPrimorial 14) 7)

theorem upper_16_373 : Upper (oddPrimorial 16) 373 144 :=
  upper_step 15 53 373 144 0
    (by decide) prime_15 upper_15_373 (lower_trivial (oddPrimorial 15) 7)

theorem upper_17_373 : Upper (oddPrimorial 17) 373 144 :=
  upper_step 16 59 373 144 0
    (by decide) prime_16 upper_16_373 (lower_trivial (oddPrimorial 16) 6)

theorem upper_18_373 : Upper (oddPrimorial 18) 373 144 :=
  upper_step 17 61 373 144 0
    (by decide) prime_17 upper_17_373 (lower_trivial (oddPrimorial 17) 6)

theorem upper_19_373 : Upper (oddPrimorial 19) 373 144 :=
  upper_step 18 67 373 144 0
    (by decide) prime_18 upper_18_373 (lower_trivial (oddPrimorial 18) 5)

theorem upper_20_373 : Upper (oddPrimorial 20) 373 144 :=
  upper_step 19 71 373 144 0
    (by decide) prime_19 upper_19_373 (lower_trivial (oddPrimorial 19) 5)

theorem upper_21_373 : Upper (oddPrimorial 21) 373 144 :=
  upper_step 20 73 373 144 0
    (by decide) prime_20 upper_20_373 (lower_trivial (oddPrimorial 20) 5)

theorem upper_22_373 : Upper (oddPrimorial 22) 373 144 :=
  upper_step 21 79 373 144 0
    (by decide) prime_21 upper_21_373 (lower_trivial (oddPrimorial 21) 4)

theorem upper_23_373 : Upper (oddPrimorial 23) 373 144 :=
  upper_step 22 83 373 144 0
    (by decide) prime_22 upper_22_373 (lower_trivial (oddPrimorial 22) 4)

theorem upper_24_373 : Upper (oddPrimorial 24) 373 144 :=
  upper_step 23 89 373 144 0
    (by decide) prime_23 upper_23_373 (lower_trivial (oddPrimorial 23) 4)

theorem upper_25_373 : Upper (oddPrimorial 25) 373 144 :=
  upper_step 24 97 373 144 0
    (by decide) prime_24 upper_24_373 (lower_trivial (oddPrimorial 24) 3)

theorem upper_26_373 : Upper (oddPrimorial 26) 373 144 :=
  upper_step 25 101 373 144 0
    (by decide) prime_25 upper_25_373 (lower_trivial (oddPrimorial 25) 3)

theorem upper_27_373 : Upper (oddPrimorial 27) 373 144 :=
  upper_step 26 103 373 144 0
    (by decide) prime_26 upper_26_373 (lower_trivial (oddPrimorial 26) 3)

theorem upper_28_373 : Upper (oddPrimorial 28) 373 144 :=
  upper_step 27 107 373 144 0
    (by decide) prime_27 upper_27_373 (lower_trivial (oddPrimorial 27) 3)

theorem upper_29_373 : Upper (oddPrimorial 29) 373 144 :=
  upper_step 28 109 373 144 0
    (by decide) prime_28 upper_28_373 (lower_trivial (oddPrimorial 28) 3)

theorem upper_30_373 : Upper (oddPrimorial 30) 373 144 :=
  upper_step 29 113 373 144 0
    (by decide) prime_29 upper_29_373 (lower_trivial (oddPrimorial 29) 3)

theorem upper_31_373 : Upper (oddPrimorial 31) 373 144 :=
  upper_step 30 127 373 144 0
    (by decide) prime_30 upper_30_373 (lower_trivial (oddPrimorial 30) 2)

theorem upper_32_373 : Upper (oddPrimorial 32) 373 144 :=
  upper_step 31 131 373 144 0
    (by decide) prime_31 upper_31_373 (lower_trivial (oddPrimorial 31) 2)

theorem upper_33_373 : Upper (oddPrimorial 33) 373 144 :=
  upper_step 32 137 373 144 0
    (by decide) prime_32 upper_32_373 (lower_trivial (oddPrimorial 32) 2)

theorem upper_34_373 : Upper (oddPrimorial 34) 373 144 :=
  upper_step 33 139 373 144 0
    (by decide) prime_33 upper_33_373 (lower_trivial (oddPrimorial 33) 2)

theorem upper_35_373 : Upper (oddPrimorial 35) 373 144 :=
  upper_step 34 149 373 144 0
    (by decide) prime_34 upper_34_373 (lower_trivial (oddPrimorial 34) 2)

theorem upper_36_373 : Upper (oddPrimorial 36) 373 144 :=
  upper_step 35 151 373 144 0
    (by decide) prime_35 upper_35_373 (lower_trivial (oddPrimorial 35) 2)

theorem upper_37_373 : Upper (oddPrimorial 37) 373 144 :=
  upper_step 36 157 373 144 0
    (by decide) prime_36 upper_36_373 (lower_trivial (oddPrimorial 36) 2)

theorem upper_38_373 : Upper (oddPrimorial 38) 373 144 :=
  upper_step 37 163 373 144 0
    (by decide) prime_37 upper_37_373 (lower_trivial (oddPrimorial 37) 2)

theorem upper_39_373 : Upper (oddPrimorial 39) 373 144 :=
  upper_step 38 167 373 144 0
    (by decide) prime_38 upper_38_373 (lower_trivial (oddPrimorial 38) 2)

theorem upper_40_373 : Upper (oddPrimorial 40) 373 144 :=
  upper_step 39 173 373 144 0
    (by decide) prime_39 upper_39_373 (lower_trivial (oddPrimorial 39) 2)

theorem upper_41_373 : Upper (oddPrimorial 41) 373 144 :=
  upper_step 40 179 373 144 0
    (by decide) prime_40 upper_40_373 (lower_trivial (oddPrimorial 40) 2)

theorem upper_42_373 : Upper (oddPrimorial 42) 373 144 :=
  upper_step 41 181 373 144 0
    (by decide) prime_41 upper_41_373 (lower_trivial (oddPrimorial 41) 2)

theorem upper_43_373 : Upper (oddPrimorial 43) 373 144 :=
  upper_step 42 191 373 144 0
    (by decide) prime_42 upper_42_373 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_373 : Upper (oddPrimorial 44) 373 144 :=
  upper_step 43 193 373 144 0
    (by decide) prime_43 upper_43_373 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_373 : Upper (oddPrimorial 45) 373 144 :=
  upper_step 44 197 373 144 0
    (by decide) prime_44 upper_44_373 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_373 : Upper (oddPrimorial 46) 373 144 :=
  upper_step 45 199 373 144 0
    (by decide) prime_45 upper_45_373 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_373 : Upper (oddPrimorial 47) 373 144 :=
  upper_step 46 211 373 144 0
    (by decide) prime_46 upper_46_373 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_373 : Upper (oddPrimorial 48) 373 144 :=
  upper_step 47 223 373 144 0
    (by decide) prime_47 upper_47_373 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_373 : Upper (oddPrimorial 49) 373 144 :=
  upper_step 48 227 373 144 0
    (by decide) prime_48 upper_48_373 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_373 : Upper (oddPrimorial 50) 373 144 :=
  upper_step 49 229 373 144 0
    (by decide) prime_49 upper_49_373 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_373 : Upper (oddPrimorial 51) 373 144 :=
  upper_step 50 233 373 144 0
    (by decide) prime_50 upper_50_373 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_373 : Upper (oddPrimorial 52) 373 144 :=
  upper_step 51 239 373 144 0
    (by decide) prime_51 upper_51_373 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_373 : Upper (oddPrimorial 53) 373 144 :=
  upper_step 52 241 373 144 0
    (by decide) prime_52 upper_52_373 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_373 : Upper (oddPrimorial 54) 373 144 :=
  upper_step 53 251 373 144 0
    (by decide) prime_53 upper_53_373 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_373 : Upper (oddPrimorial 55) 373 144 :=
  upper_step 54 257 373 144 0
    (by decide) prime_54 upper_54_373 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_373 : Upper (oddPrimorial 56) 373 144 :=
  upper_step 55 263 373 144 0
    (by decide) prime_55 upper_55_373 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_373 : Upper (oddPrimorial 57) 373 144 :=
  upper_step 56 269 373 144 0
    (by decide) prime_56 upper_56_373 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_373 : Upper (oddPrimorial 58) 373 144 :=
  upper_step 57 271 373 144 0
    (by decide) prime_57 upper_57_373 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_373 : Upper (oddPrimorial 59) 373 144 :=
  upper_step 58 277 373 144 0
    (by decide) prime_58 upper_58_373 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_373 : Upper (oddPrimorial 60) 373 144 :=
  upper_step 59 281 373 144 0
    (by decide) prime_59 upper_59_373 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_373 : Upper (oddPrimorial 61) 373 144 :=
  upper_step 60 283 373 144 0
    (by decide) prime_60 upper_60_373 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_373 : Upper (oddPrimorial 62) 373 144 :=
  upper_step 61 293 373 144 0
    (by decide) prime_61 upper_61_373 (lower_trivial (oddPrimorial 61) 1)

theorem upper_63_373 : Upper (oddPrimorial 63) 373 144 :=
  upper_step 62 307 373 144 0
    (by decide) prime_62 upper_62_373 (lower_trivial (oddPrimorial 62) 1)

theorem upper_64_373 : Upper (oddPrimorial 64) 373 144 :=
  upper_step 63 311 373 144 0
    (by decide) prime_63 upper_63_373 (lower_trivial (oddPrimorial 63) 1)

theorem upper_65_373 : Upper (oddPrimorial 65) 373 144 :=
  upper_step 64 313 373 144 0
    (by decide) prime_64 upper_64_373 (lower_trivial (oddPrimorial 64) 1)

theorem upper_66_373 : Upper (oddPrimorial 66) 373 144 :=
  upper_step 65 317 373 144 0
    (by decide) prime_65 upper_65_373 (lower_trivial (oddPrimorial 65) 1)

theorem upper_67_373 : Upper (oddPrimorial 67) 373 144 :=
  upper_step 66 331 373 144 0
    (by decide) prime_66 upper_66_373 (lower_trivial (oddPrimorial 66) 1)

theorem upper_68_373 : Upper (oddPrimorial 68) 373 144 :=
  upper_step 67 337 373 144 0
    (by decide) prime_67 upper_67_373 (lower_trivial (oddPrimorial 67) 1)

theorem upper_69_373 : Upper (oddPrimorial 69) 373 144 :=
  upper_step 68 347 373 144 0
    (by decide) prime_68 upper_68_373 (lower_trivial (oddPrimorial 68) 1)

theorem upper_70_373 : Upper (oddPrimorial 70) 373 144 :=
  upper_step 69 349 373 144 0
    (by decide) prime_69 upper_69_373 (lower_trivial (oddPrimorial 69) 1)

theorem upper_71_373 : Upper (oddPrimorial 71) 373 144 :=
  upper_step 70 353 373 144 0
    (by decide) prime_70 upper_70_373 (lower_trivial (oddPrimorial 70) 1)

theorem upper_72_373 : Upper (oddPrimorial 72) 373 144 :=
  upper_step 71 359 373 144 0
    (by decide) prime_71 upper_71_373 (lower_trivial (oddPrimorial 71) 1)

theorem upper_73_373 : Upper (oddPrimorial 73) 373 144 :=
  upper_step 72 367 373 144 0
    (by decide) prime_72 upper_72_373 (lower_trivial (oddPrimorial 72) 1)

theorem upper_74_373 : Upper (oddPrimorial 74) 373 144 :=
  upper_step 73 373 373 144 0
    (by decide) prime_73 upper_73_373 (lower_trivial (oddPrimorial 73) 1)

theorem upper_4_623 : Upper (oddPrimorial 4) 623 286 :=
  upper_base 623 46 wheel_upper_98

theorem upper_5_623 : Upper (oddPrimorial 5) 623 262 :=
  upper_step 4 11 623 286 24
    (by decide) prime_4 upper_4_623 lower_4_56

theorem upper_6_623 : Upper (oddPrimorial 6) 623 246 :=
  upper_step 5 13 623 262 16
    (by decide) prime_5 upper_5_623 lower_5_47

theorem upper_7_623 : Upper (oddPrimorial 7) 623 236 :=
  upper_step 6 17 623 246 10
    (by decide) prime_6 upper_6_623 lower_6_36

theorem upper_8_623 : Upper (oddPrimorial 8) 623 229 :=
  upper_step 7 19 623 236 7
    (by decide) prime_7 upper_7_623 lower_7_32

theorem upper_9_623 : Upper (oddPrimorial 9) 623 226 :=
  upper_step 8 23 623 229 3
    (by decide) prime_8 upper_8_623 lower_8_27

theorem upper_10_623 : Upper (oddPrimorial 10) 623 226 :=
  upper_step 9 29 623 226 0
    (by decide) prime_9 upper_9_623 (lower_trivial (oddPrimorial 9) 21)

theorem upper_11_623 : Upper (oddPrimorial 11) 623 226 :=
  upper_step 10 31 623 226 0
    (by decide) prime_10 upper_10_623 (lower_trivial (oddPrimorial 10) 20)

theorem upper_12_623 : Upper (oddPrimorial 12) 623 226 :=
  upper_step 11 37 623 226 0
    (by decide) prime_11 upper_11_623 (lower_trivial (oddPrimorial 11) 16)

theorem upper_13_623 : Upper (oddPrimorial 13) 623 226 :=
  upper_step 12 41 623 226 0
    (by decide) prime_12 upper_12_623 (lower_trivial (oddPrimorial 12) 15)

theorem upper_14_623 : Upper (oddPrimorial 14) 623 226 :=
  upper_step 13 43 623 226 0
    (by decide) prime_13 upper_13_623 (lower_trivial (oddPrimorial 13) 14)

theorem upper_15_623 : Upper (oddPrimorial 15) 623 226 :=
  upper_step 14 47 623 226 0
    (by decide) prime_14 upper_14_623 (lower_trivial (oddPrimorial 14) 13)

theorem upper_16_623 : Upper (oddPrimorial 16) 623 226 :=
  upper_step 15 53 623 226 0
    (by decide) prime_15 upper_15_623 (lower_trivial (oddPrimorial 15) 11)

theorem upper_17_623 : Upper (oddPrimorial 17) 623 226 :=
  upper_step 16 59 623 226 0
    (by decide) prime_16 upper_16_623 (lower_trivial (oddPrimorial 16) 10)

theorem upper_18_623 : Upper (oddPrimorial 18) 623 226 :=
  upper_step 17 61 623 226 0
    (by decide) prime_17 upper_17_623 (lower_trivial (oddPrimorial 17) 10)

theorem upper_19_623 : Upper (oddPrimorial 19) 623 226 :=
  upper_step 18 67 623 226 0
    (by decide) prime_18 upper_18_623 (lower_trivial (oddPrimorial 18) 9)

theorem upper_20_623 : Upper (oddPrimorial 20) 623 226 :=
  upper_step 19 71 623 226 0
    (by decide) prime_19 upper_19_623 (lower_trivial (oddPrimorial 19) 8)

theorem upper_21_623 : Upper (oddPrimorial 21) 623 226 :=
  upper_step 20 73 623 226 0
    (by decide) prime_20 upper_20_623 (lower_trivial (oddPrimorial 20) 8)

theorem upper_22_623 : Upper (oddPrimorial 22) 623 226 :=
  upper_step 21 79 623 226 0
    (by decide) prime_21 upper_21_623 (lower_trivial (oddPrimorial 21) 7)

theorem upper_23_623 : Upper (oddPrimorial 23) 623 226 :=
  upper_step 22 83 623 226 0
    (by decide) prime_22 upper_22_623 (lower_trivial (oddPrimorial 22) 7)

theorem upper_24_623 : Upper (oddPrimorial 24) 623 226 :=
  upper_step 23 89 623 226 0
    (by decide) prime_23 upper_23_623 (lower_trivial (oddPrimorial 23) 7)

theorem upper_25_623 : Upper (oddPrimorial 25) 623 226 :=
  upper_step 24 97 623 226 0
    (by decide) prime_24 upper_24_623 (lower_trivial (oddPrimorial 24) 6)

theorem upper_26_623 : Upper (oddPrimorial 26) 623 226 :=
  upper_step 25 101 623 226 0
    (by decide) prime_25 upper_25_623 (lower_trivial (oddPrimorial 25) 6)

theorem upper_27_623 : Upper (oddPrimorial 27) 623 226 :=
  upper_step 26 103 623 226 0
    (by decide) prime_26 upper_26_623 (lower_trivial (oddPrimorial 26) 6)

theorem upper_28_623 : Upper (oddPrimorial 28) 623 226 :=
  upper_step 27 107 623 226 0
    (by decide) prime_27 upper_27_623 (lower_trivial (oddPrimorial 27) 5)

theorem upper_29_623 : Upper (oddPrimorial 29) 623 226 :=
  upper_step 28 109 623 226 0
    (by decide) prime_28 upper_28_623 (lower_trivial (oddPrimorial 28) 5)

theorem upper_30_623 : Upper (oddPrimorial 30) 623 226 :=
  upper_step 29 113 623 226 0
    (by decide) prime_29 upper_29_623 (lower_trivial (oddPrimorial 29) 5)

theorem upper_31_623 : Upper (oddPrimorial 31) 623 226 :=
  upper_step 30 127 623 226 0
    (by decide) prime_30 upper_30_623 (lower_trivial (oddPrimorial 30) 4)

theorem upper_32_623 : Upper (oddPrimorial 32) 623 226 :=
  upper_step 31 131 623 226 0
    (by decide) prime_31 upper_31_623 (lower_trivial (oddPrimorial 31) 4)

theorem upper_33_623 : Upper (oddPrimorial 33) 623 226 :=
  upper_step 32 137 623 226 0
    (by decide) prime_32 upper_32_623 (lower_trivial (oddPrimorial 32) 4)

theorem upper_34_623 : Upper (oddPrimorial 34) 623 226 :=
  upper_step 33 139 623 226 0
    (by decide) prime_33 upper_33_623 (lower_trivial (oddPrimorial 33) 4)

theorem upper_35_623 : Upper (oddPrimorial 35) 623 226 :=
  upper_step 34 149 623 226 0
    (by decide) prime_34 upper_34_623 (lower_trivial (oddPrimorial 34) 4)

theorem upper_36_623 : Upper (oddPrimorial 36) 623 226 :=
  upper_step 35 151 623 226 0
    (by decide) prime_35 upper_35_623 (lower_trivial (oddPrimorial 35) 4)

theorem upper_37_623 : Upper (oddPrimorial 37) 623 226 :=
  upper_step 36 157 623 226 0
    (by decide) prime_36 upper_36_623 (lower_trivial (oddPrimorial 36) 3)

theorem upper_38_623 : Upper (oddPrimorial 38) 623 226 :=
  upper_step 37 163 623 226 0
    (by decide) prime_37 upper_37_623 (lower_trivial (oddPrimorial 37) 3)

theorem upper_39_623 : Upper (oddPrimorial 39) 623 226 :=
  upper_step 38 167 623 226 0
    (by decide) prime_38 upper_38_623 (lower_trivial (oddPrimorial 38) 3)

theorem upper_40_623 : Upper (oddPrimorial 40) 623 226 :=
  upper_step 39 173 623 226 0
    (by decide) prime_39 upper_39_623 (lower_trivial (oddPrimorial 39) 3)

theorem upper_41_623 : Upper (oddPrimorial 41) 623 226 :=
  upper_step 40 179 623 226 0
    (by decide) prime_40 upper_40_623 (lower_trivial (oddPrimorial 40) 3)

theorem upper_42_623 : Upper (oddPrimorial 42) 623 226 :=
  upper_step 41 181 623 226 0
    (by decide) prime_41 upper_41_623 (lower_trivial (oddPrimorial 41) 3)

theorem upper_43_623 : Upper (oddPrimorial 43) 623 226 :=
  upper_step 42 191 623 226 0
    (by decide) prime_42 upper_42_623 (lower_trivial (oddPrimorial 42) 3)

theorem upper_44_623 : Upper (oddPrimorial 44) 623 226 :=
  upper_step 43 193 623 226 0
    (by decide) prime_43 upper_43_623 (lower_trivial (oddPrimorial 43) 3)

theorem upper_45_623 : Upper (oddPrimorial 45) 623 226 :=
  upper_step 44 197 623 226 0
    (by decide) prime_44 upper_44_623 (lower_trivial (oddPrimorial 44) 3)

theorem upper_46_623 : Upper (oddPrimorial 46) 623 226 :=
  upper_step 45 199 623 226 0
    (by decide) prime_45 upper_45_623 (lower_trivial (oddPrimorial 45) 3)

theorem upper_47_623 : Upper (oddPrimorial 47) 623 226 :=
  upper_step 46 211 623 226 0
    (by decide) prime_46 upper_46_623 (lower_trivial (oddPrimorial 46) 2)

theorem upper_48_623 : Upper (oddPrimorial 48) 623 226 :=
  upper_step 47 223 623 226 0
    (by decide) prime_47 upper_47_623 (lower_trivial (oddPrimorial 47) 2)

theorem upper_49_623 : Upper (oddPrimorial 49) 623 226 :=
  upper_step 48 227 623 226 0
    (by decide) prime_48 upper_48_623 (lower_trivial (oddPrimorial 48) 2)

theorem upper_50_623 : Upper (oddPrimorial 50) 623 226 :=
  upper_step 49 229 623 226 0
    (by decide) prime_49 upper_49_623 (lower_trivial (oddPrimorial 49) 2)

theorem upper_51_623 : Upper (oddPrimorial 51) 623 226 :=
  upper_step 50 233 623 226 0
    (by decide) prime_50 upper_50_623 (lower_trivial (oddPrimorial 50) 2)

theorem upper_52_623 : Upper (oddPrimorial 52) 623 226 :=
  upper_step 51 239 623 226 0
    (by decide) prime_51 upper_51_623 (lower_trivial (oddPrimorial 51) 2)

theorem upper_53_623 : Upper (oddPrimorial 53) 623 226 :=
  upper_step 52 241 623 226 0
    (by decide) prime_52 upper_52_623 (lower_trivial (oddPrimorial 52) 2)

theorem upper_54_623 : Upper (oddPrimorial 54) 623 226 :=
  upper_step 53 251 623 226 0
    (by decide) prime_53 upper_53_623 (lower_trivial (oddPrimorial 53) 2)

theorem upper_55_623 : Upper (oddPrimorial 55) 623 226 :=
  upper_step 54 257 623 226 0
    (by decide) prime_54 upper_54_623 (lower_trivial (oddPrimorial 54) 2)

theorem upper_56_623 : Upper (oddPrimorial 56) 623 226 :=
  upper_step 55 263 623 226 0
    (by decide) prime_55 upper_55_623 (lower_trivial (oddPrimorial 55) 2)

theorem upper_57_623 : Upper (oddPrimorial 57) 623 226 :=
  upper_step 56 269 623 226 0
    (by decide) prime_56 upper_56_623 (lower_trivial (oddPrimorial 56) 2)

theorem upper_58_623 : Upper (oddPrimorial 58) 623 226 :=
  upper_step 57 271 623 226 0
    (by decide) prime_57 upper_57_623 (lower_trivial (oddPrimorial 57) 2)

theorem upper_59_623 : Upper (oddPrimorial 59) 623 226 :=
  upper_step 58 277 623 226 0
    (by decide) prime_58 upper_58_623 (lower_trivial (oddPrimorial 58) 2)

theorem upper_60_623 : Upper (oddPrimorial 60) 623 226 :=
  upper_step 59 281 623 226 0
    (by decide) prime_59 upper_59_623 (lower_trivial (oddPrimorial 59) 2)

theorem upper_61_623 : Upper (oddPrimorial 61) 623 226 :=
  upper_step 60 283 623 226 0
    (by decide) prime_60 upper_60_623 (lower_trivial (oddPrimorial 60) 2)

theorem upper_62_623 : Upper (oddPrimorial 62) 623 226 :=
  upper_step 61 293 623 226 0
    (by decide) prime_61 upper_61_623 (lower_trivial (oddPrimorial 61) 2)

theorem upper_63_623 : Upper (oddPrimorial 63) 623 226 :=
  upper_step 62 307 623 226 0
    (by decide) prime_62 upper_62_623 (lower_trivial (oddPrimorial 62) 2)

theorem upper_64_623 : Upper (oddPrimorial 64) 623 226 :=
  upper_step 63 311 623 226 0
    (by decide) prime_63 upper_63_623 (lower_trivial (oddPrimorial 63) 2)

theorem upper_65_623 : Upper (oddPrimorial 65) 623 226 :=
  upper_step 64 313 623 226 0
    (by decide) prime_64 upper_64_623 (lower_trivial (oddPrimorial 64) 1)

theorem upper_66_623 : Upper (oddPrimorial 66) 623 226 :=
  upper_step 65 317 623 226 0
    (by decide) prime_65 upper_65_623 (lower_trivial (oddPrimorial 65) 1)

theorem upper_67_623 : Upper (oddPrimorial 67) 623 226 :=
  upper_step 66 331 623 226 0
    (by decide) prime_66 upper_66_623 (lower_trivial (oddPrimorial 66) 1)

theorem upper_68_623 : Upper (oddPrimorial 68) 623 226 :=
  upper_step 67 337 623 226 0
    (by decide) prime_67 upper_67_623 (lower_trivial (oddPrimorial 67) 1)

theorem upper_69_623 : Upper (oddPrimorial 69) 623 226 :=
  upper_step 68 347 623 226 0
    (by decide) prime_68 upper_68_623 (lower_trivial (oddPrimorial 68) 1)

theorem upper_70_623 : Upper (oddPrimorial 70) 623 226 :=
  upper_step 69 349 623 226 0
    (by decide) prime_69 upper_69_623 (lower_trivial (oddPrimorial 69) 1)

theorem upper_71_623 : Upper (oddPrimorial 71) 623 226 :=
  upper_step 70 353 623 226 0
    (by decide) prime_70 upper_70_623 (lower_trivial (oddPrimorial 70) 1)

theorem upper_4_349 : Upper (oddPrimorial 4) 349 161 :=
  upper_base 349 17 wheel_upper_34

theorem upper_5_349 : Upper (oddPrimorial 5) 349 149 :=
  upper_step 4 11 349 161 12
    (by decide) prime_4 upper_4_349 lower_4_31

theorem upper_6_349 : Upper (oddPrimorial 6) 349 141 :=
  upper_step 5 13 349 149 8
    (by decide) prime_5 upper_5_349 lower_5_26

theorem upper_7_349 : Upper (oddPrimorial 7) 349 137 :=
  upper_step 6 17 349 141 4
    (by decide) prime_6 upper_6_349 lower_6_20

theorem upper_8_349 : Upper (oddPrimorial 8) 349 136 :=
  upper_step 7 19 349 137 1
    (by decide) prime_7 upper_7_349 lower_7_18

theorem upper_9_349 : Upper (oddPrimorial 9) 349 136 :=
  upper_step 8 23 349 136 0
    (by decide) prime_8 upper_8_349 (lower_trivial (oddPrimorial 8) 15)

theorem upper_10_349 : Upper (oddPrimorial 10) 349 136 :=
  upper_step 9 29 349 136 0
    (by decide) prime_9 upper_9_349 (lower_trivial (oddPrimorial 9) 12)

theorem upper_11_349 : Upper (oddPrimorial 11) 349 136 :=
  upper_step 10 31 349 136 0
    (by decide) prime_10 upper_10_349 (lower_trivial (oddPrimorial 10) 11)

theorem upper_12_349 : Upper (oddPrimorial 12) 349 136 :=
  upper_step 11 37 349 136 0
    (by decide) prime_11 upper_11_349 (lower_trivial (oddPrimorial 11) 9)

theorem upper_13_349 : Upper (oddPrimorial 13) 349 136 :=
  upper_step 12 41 349 136 0
    (by decide) prime_12 upper_12_349 (lower_trivial (oddPrimorial 12) 8)

theorem upper_14_349 : Upper (oddPrimorial 14) 349 136 :=
  upper_step 13 43 349 136 0
    (by decide) prime_13 upper_13_349 (lower_trivial (oddPrimorial 13) 8)

theorem upper_15_349 : Upper (oddPrimorial 15) 349 136 :=
  upper_step 14 47 349 136 0
    (by decide) prime_14 upper_14_349 (lower_trivial (oddPrimorial 14) 7)

theorem upper_16_349 : Upper (oddPrimorial 16) 349 136 :=
  upper_step 15 53 349 136 0
    (by decide) prime_15 upper_15_349 (lower_trivial (oddPrimorial 15) 6)

theorem upper_17_349 : Upper (oddPrimorial 17) 349 136 :=
  upper_step 16 59 349 136 0
    (by decide) prime_16 upper_16_349 (lower_trivial (oddPrimorial 16) 5)

theorem upper_18_349 : Upper (oddPrimorial 18) 349 136 :=
  upper_step 17 61 349 136 0
    (by decide) prime_17 upper_17_349 (lower_trivial (oddPrimorial 17) 5)

theorem upper_19_349 : Upper (oddPrimorial 19) 349 136 :=
  upper_step 18 67 349 136 0
    (by decide) prime_18 upper_18_349 (lower_trivial (oddPrimorial 18) 5)

theorem upper_20_349 : Upper (oddPrimorial 20) 349 136 :=
  upper_step 19 71 349 136 0
    (by decide) prime_19 upper_19_349 (lower_trivial (oddPrimorial 19) 4)

theorem upper_21_349 : Upper (oddPrimorial 21) 349 136 :=
  upper_step 20 73 349 136 0
    (by decide) prime_20 upper_20_349 (lower_trivial (oddPrimorial 20) 4)

theorem upper_22_349 : Upper (oddPrimorial 22) 349 136 :=
  upper_step 21 79 349 136 0
    (by decide) prime_21 upper_21_349 (lower_trivial (oddPrimorial 21) 4)

theorem upper_23_349 : Upper (oddPrimorial 23) 349 136 :=
  upper_step 22 83 349 136 0
    (by decide) prime_22 upper_22_349 (lower_trivial (oddPrimorial 22) 4)

theorem upper_24_349 : Upper (oddPrimorial 24) 349 136 :=
  upper_step 23 89 349 136 0
    (by decide) prime_23 upper_23_349 (lower_trivial (oddPrimorial 23) 3)

theorem upper_25_349 : Upper (oddPrimorial 25) 349 136 :=
  upper_step 24 97 349 136 0
    (by decide) prime_24 upper_24_349 (lower_trivial (oddPrimorial 24) 3)

theorem upper_26_349 : Upper (oddPrimorial 26) 349 136 :=
  upper_step 25 101 349 136 0
    (by decide) prime_25 upper_25_349 (lower_trivial (oddPrimorial 25) 3)

theorem upper_27_349 : Upper (oddPrimorial 27) 349 136 :=
  upper_step 26 103 349 136 0
    (by decide) prime_26 upper_26_349 (lower_trivial (oddPrimorial 26) 3)

theorem upper_28_349 : Upper (oddPrimorial 28) 349 136 :=
  upper_step 27 107 349 136 0
    (by decide) prime_27 upper_27_349 (lower_trivial (oddPrimorial 27) 3)

theorem upper_29_349 : Upper (oddPrimorial 29) 349 136 :=
  upper_step 28 109 349 136 0
    (by decide) prime_28 upper_28_349 (lower_trivial (oddPrimorial 28) 3)

theorem upper_30_349 : Upper (oddPrimorial 30) 349 136 :=
  upper_step 29 113 349 136 0
    (by decide) prime_29 upper_29_349 (lower_trivial (oddPrimorial 29) 3)

theorem upper_31_349 : Upper (oddPrimorial 31) 349 136 :=
  upper_step 30 127 349 136 0
    (by decide) prime_30 upper_30_349 (lower_trivial (oddPrimorial 30) 2)

theorem upper_32_349 : Upper (oddPrimorial 32) 349 136 :=
  upper_step 31 131 349 136 0
    (by decide) prime_31 upper_31_349 (lower_trivial (oddPrimorial 31) 2)

theorem upper_33_349 : Upper (oddPrimorial 33) 349 136 :=
  upper_step 32 137 349 136 0
    (by decide) prime_32 upper_32_349 (lower_trivial (oddPrimorial 32) 2)

theorem upper_34_349 : Upper (oddPrimorial 34) 349 136 :=
  upper_step 33 139 349 136 0
    (by decide) prime_33 upper_33_349 (lower_trivial (oddPrimorial 33) 2)

theorem upper_35_349 : Upper (oddPrimorial 35) 349 136 :=
  upper_step 34 149 349 136 0
    (by decide) prime_34 upper_34_349 (lower_trivial (oddPrimorial 34) 2)

theorem upper_36_349 : Upper (oddPrimorial 36) 349 136 :=
  upper_step 35 151 349 136 0
    (by decide) prime_35 upper_35_349 (lower_trivial (oddPrimorial 35) 2)

theorem upper_37_349 : Upper (oddPrimorial 37) 349 136 :=
  upper_step 36 157 349 136 0
    (by decide) prime_36 upper_36_349 (lower_trivial (oddPrimorial 36) 2)

theorem upper_38_349 : Upper (oddPrimorial 38) 349 136 :=
  upper_step 37 163 349 136 0
    (by decide) prime_37 upper_37_349 (lower_trivial (oddPrimorial 37) 2)

theorem upper_39_349 : Upper (oddPrimorial 39) 349 136 :=
  upper_step 38 167 349 136 0
    (by decide) prime_38 upper_38_349 (lower_trivial (oddPrimorial 38) 2)

theorem upper_40_349 : Upper (oddPrimorial 40) 349 136 :=
  upper_step 39 173 349 136 0
    (by decide) prime_39 upper_39_349 (lower_trivial (oddPrimorial 39) 2)

theorem upper_41_349 : Upper (oddPrimorial 41) 349 136 :=
  upper_step 40 179 349 136 0
    (by decide) prime_40 upper_40_349 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_349 : Upper (oddPrimorial 42) 349 136 :=
  upper_step 41 181 349 136 0
    (by decide) prime_41 upper_41_349 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_349 : Upper (oddPrimorial 43) 349 136 :=
  upper_step 42 191 349 136 0
    (by decide) prime_42 upper_42_349 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_349 : Upper (oddPrimorial 44) 349 136 :=
  upper_step 43 193 349 136 0
    (by decide) prime_43 upper_43_349 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_349 : Upper (oddPrimorial 45) 349 136 :=
  upper_step 44 197 349 136 0
    (by decide) prime_44 upper_44_349 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_349 : Upper (oddPrimorial 46) 349 136 :=
  upper_step 45 199 349 136 0
    (by decide) prime_45 upper_45_349 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_349 : Upper (oddPrimorial 47) 349 136 :=
  upper_step 46 211 349 136 0
    (by decide) prime_46 upper_46_349 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_349 : Upper (oddPrimorial 48) 349 136 :=
  upper_step 47 223 349 136 0
    (by decide) prime_47 upper_47_349 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_349 : Upper (oddPrimorial 49) 349 136 :=
  upper_step 48 227 349 136 0
    (by decide) prime_48 upper_48_349 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_349 : Upper (oddPrimorial 50) 349 136 :=
  upper_step 49 229 349 136 0
    (by decide) prime_49 upper_49_349 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_349 : Upper (oddPrimorial 51) 349 136 :=
  upper_step 50 233 349 136 0
    (by decide) prime_50 upper_50_349 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_349 : Upper (oddPrimorial 52) 349 136 :=
  upper_step 51 239 349 136 0
    (by decide) prime_51 upper_51_349 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_349 : Upper (oddPrimorial 53) 349 136 :=
  upper_step 52 241 349 136 0
    (by decide) prime_52 upper_52_349 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_349 : Upper (oddPrimorial 54) 349 136 :=
  upper_step 53 251 349 136 0
    (by decide) prime_53 upper_53_349 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_349 : Upper (oddPrimorial 55) 349 136 :=
  upper_step 54 257 349 136 0
    (by decide) prime_54 upper_54_349 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_349 : Upper (oddPrimorial 56) 349 136 :=
  upper_step 55 263 349 136 0
    (by decide) prime_55 upper_55_349 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_349 : Upper (oddPrimorial 57) 349 136 :=
  upper_step 56 269 349 136 0
    (by decide) prime_56 upper_56_349 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_349 : Upper (oddPrimorial 58) 349 136 :=
  upper_step 57 271 349 136 0
    (by decide) prime_57 upper_57_349 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_349 : Upper (oddPrimorial 59) 349 136 :=
  upper_step 58 277 349 136 0
    (by decide) prime_58 upper_58_349 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_349 : Upper (oddPrimorial 60) 349 136 :=
  upper_step 59 281 349 136 0
    (by decide) prime_59 upper_59_349 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_349 : Upper (oddPrimorial 61) 349 136 :=
  upper_step 60 283 349 136 0
    (by decide) prime_60 upper_60_349 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_349 : Upper (oddPrimorial 62) 349 136 :=
  upper_step 61 293 349 136 0
    (by decide) prime_61 upper_61_349 (lower_trivial (oddPrimorial 61) 1)

theorem upper_63_349 : Upper (oddPrimorial 63) 349 136 :=
  upper_step 62 307 349 136 0
    (by decide) prime_62 upper_62_349 (lower_trivial (oddPrimorial 62) 1)

theorem upper_64_349 : Upper (oddPrimorial 64) 349 136 :=
  upper_step 63 311 349 136 0
    (by decide) prime_63 upper_63_349 (lower_trivial (oddPrimorial 63) 1)

theorem upper_65_349 : Upper (oddPrimorial 65) 349 136 :=
  upper_step 64 313 349 136 0
    (by decide) prime_64 upper_64_349 (lower_trivial (oddPrimorial 64) 1)

theorem upper_66_349 : Upper (oddPrimorial 66) 349 136 :=
  upper_step 65 317 349 136 0
    (by decide) prime_65 upper_65_349 (lower_trivial (oddPrimorial 65) 1)

theorem upper_67_349 : Upper (oddPrimorial 67) 349 136 :=
  upper_step 66 331 349 136 0
    (by decide) prime_66 upper_66_349 (lower_trivial (oddPrimorial 66) 1)

theorem upper_68_349 : Upper (oddPrimorial 68) 349 136 :=
  upper_step 67 337 349 136 0
    (by decide) prime_67 upper_67_349 (lower_trivial (oddPrimorial 67) 1)

theorem upper_69_349 : Upper (oddPrimorial 69) 349 136 :=
  upper_step 68 347 349 136 0
    (by decide) prime_68 upper_68_349 (lower_trivial (oddPrimorial 68) 1)

theorem upper_70_349 : Upper (oddPrimorial 70) 349 136 :=
  upper_step 69 349 349 136 0
    (by decide) prime_69 upper_69_349 (lower_trivial (oddPrimorial 69) 1)

theorem upper_4_346 : Upper (oddPrimorial 4) 346 160 :=
  upper_base 346 16 wheel_upper_31

theorem upper_5_346 : Upper (oddPrimorial 5) 346 148 :=
  upper_step 4 11 346 160 12
    (by decide) prime_4 upper_4_346 lower_4_31

theorem upper_6_346 : Upper (oddPrimorial 6) 346 140 :=
  upper_step 5 13 346 148 8
    (by decide) prime_5 upper_5_346 lower_5_26

theorem upper_7_346 : Upper (oddPrimorial 7) 346 136 :=
  upper_step 6 17 346 140 4
    (by decide) prime_6 upper_6_346 lower_6_20

theorem upper_8_346 : Upper (oddPrimorial 8) 346 135 :=
  upper_step 7 19 346 136 1
    (by decide) prime_7 upper_7_346 lower_7_18

theorem upper_9_346 : Upper (oddPrimorial 9) 346 135 :=
  upper_step 8 23 346 135 0
    (by decide) prime_8 upper_8_346 (lower_trivial (oddPrimorial 8) 15)

theorem upper_10_346 : Upper (oddPrimorial 10) 346 135 :=
  upper_step 9 29 346 135 0
    (by decide) prime_9 upper_9_346 (lower_trivial (oddPrimorial 9) 11)

theorem upper_11_346 : Upper (oddPrimorial 11) 346 135 :=
  upper_step 10 31 346 135 0
    (by decide) prime_10 upper_10_346 (lower_trivial (oddPrimorial 10) 11)

theorem upper_12_346 : Upper (oddPrimorial 12) 346 135 :=
  upper_step 11 37 346 135 0
    (by decide) prime_11 upper_11_346 (lower_trivial (oddPrimorial 11) 9)

theorem upper_13_346 : Upper (oddPrimorial 13) 346 135 :=
  upper_step 12 41 346 135 0
    (by decide) prime_12 upper_12_346 (lower_trivial (oddPrimorial 12) 8)

theorem upper_14_346 : Upper (oddPrimorial 14) 346 135 :=
  upper_step 13 43 346 135 0
    (by decide) prime_13 upper_13_346 (lower_trivial (oddPrimorial 13) 8)

theorem upper_15_346 : Upper (oddPrimorial 15) 346 135 :=
  upper_step 14 47 346 135 0
    (by decide) prime_14 upper_14_346 (lower_trivial (oddPrimorial 14) 7)

theorem upper_16_346 : Upper (oddPrimorial 16) 346 135 :=
  upper_step 15 53 346 135 0
    (by decide) prime_15 upper_15_346 (lower_trivial (oddPrimorial 15) 6)

theorem upper_17_346 : Upper (oddPrimorial 17) 346 135 :=
  upper_step 16 59 346 135 0
    (by decide) prime_16 upper_16_346 (lower_trivial (oddPrimorial 16) 5)

theorem upper_18_346 : Upper (oddPrimorial 18) 346 135 :=
  upper_step 17 61 346 135 0
    (by decide) prime_17 upper_17_346 (lower_trivial (oddPrimorial 17) 5)

theorem upper_19_346 : Upper (oddPrimorial 19) 346 135 :=
  upper_step 18 67 346 135 0
    (by decide) prime_18 upper_18_346 (lower_trivial (oddPrimorial 18) 5)

theorem upper_20_346 : Upper (oddPrimorial 20) 346 135 :=
  upper_step 19 71 346 135 0
    (by decide) prime_19 upper_19_346 (lower_trivial (oddPrimorial 19) 4)

theorem upper_21_346 : Upper (oddPrimorial 21) 346 135 :=
  upper_step 20 73 346 135 0
    (by decide) prime_20 upper_20_346 (lower_trivial (oddPrimorial 20) 4)

theorem upper_22_346 : Upper (oddPrimorial 22) 346 135 :=
  upper_step 21 79 346 135 0
    (by decide) prime_21 upper_21_346 (lower_trivial (oddPrimorial 21) 4)

theorem upper_23_346 : Upper (oddPrimorial 23) 346 135 :=
  upper_step 22 83 346 135 0
    (by decide) prime_22 upper_22_346 (lower_trivial (oddPrimorial 22) 4)

theorem upper_24_346 : Upper (oddPrimorial 24) 346 135 :=
  upper_step 23 89 346 135 0
    (by decide) prime_23 upper_23_346 (lower_trivial (oddPrimorial 23) 3)

theorem upper_25_346 : Upper (oddPrimorial 25) 346 135 :=
  upper_step 24 97 346 135 0
    (by decide) prime_24 upper_24_346 (lower_trivial (oddPrimorial 24) 3)

theorem upper_26_346 : Upper (oddPrimorial 26) 346 135 :=
  upper_step 25 101 346 135 0
    (by decide) prime_25 upper_25_346 (lower_trivial (oddPrimorial 25) 3)

theorem upper_27_346 : Upper (oddPrimorial 27) 346 135 :=
  upper_step 26 103 346 135 0
    (by decide) prime_26 upper_26_346 (lower_trivial (oddPrimorial 26) 3)

theorem upper_28_346 : Upper (oddPrimorial 28) 346 135 :=
  upper_step 27 107 346 135 0
    (by decide) prime_27 upper_27_346 (lower_trivial (oddPrimorial 27) 3)

theorem upper_29_346 : Upper (oddPrimorial 29) 346 135 :=
  upper_step 28 109 346 135 0
    (by decide) prime_28 upper_28_346 (lower_trivial (oddPrimorial 28) 3)

theorem upper_30_346 : Upper (oddPrimorial 30) 346 135 :=
  upper_step 29 113 346 135 0
    (by decide) prime_29 upper_29_346 (lower_trivial (oddPrimorial 29) 3)

theorem upper_31_346 : Upper (oddPrimorial 31) 346 135 :=
  upper_step 30 127 346 135 0
    (by decide) prime_30 upper_30_346 (lower_trivial (oddPrimorial 30) 2)

theorem upper_32_346 : Upper (oddPrimorial 32) 346 135 :=
  upper_step 31 131 346 135 0
    (by decide) prime_31 upper_31_346 (lower_trivial (oddPrimorial 31) 2)

theorem upper_33_346 : Upper (oddPrimorial 33) 346 135 :=
  upper_step 32 137 346 135 0
    (by decide) prime_32 upper_32_346 (lower_trivial (oddPrimorial 32) 2)

theorem upper_34_346 : Upper (oddPrimorial 34) 346 135 :=
  upper_step 33 139 346 135 0
    (by decide) prime_33 upper_33_346 (lower_trivial (oddPrimorial 33) 2)

theorem upper_35_346 : Upper (oddPrimorial 35) 346 135 :=
  upper_step 34 149 346 135 0
    (by decide) prime_34 upper_34_346 (lower_trivial (oddPrimorial 34) 2)

theorem upper_36_346 : Upper (oddPrimorial 36) 346 135 :=
  upper_step 35 151 346 135 0
    (by decide) prime_35 upper_35_346 (lower_trivial (oddPrimorial 35) 2)

theorem upper_37_346 : Upper (oddPrimorial 37) 346 135 :=
  upper_step 36 157 346 135 0
    (by decide) prime_36 upper_36_346 (lower_trivial (oddPrimorial 36) 2)

theorem upper_38_346 : Upper (oddPrimorial 38) 346 135 :=
  upper_step 37 163 346 135 0
    (by decide) prime_37 upper_37_346 (lower_trivial (oddPrimorial 37) 2)

theorem upper_39_346 : Upper (oddPrimorial 39) 346 135 :=
  upper_step 38 167 346 135 0
    (by decide) prime_38 upper_38_346 (lower_trivial (oddPrimorial 38) 2)

theorem upper_40_346 : Upper (oddPrimorial 40) 346 135 :=
  upper_step 39 173 346 135 0
    (by decide) prime_39 upper_39_346 (lower_trivial (oddPrimorial 39) 2)

theorem upper_41_346 : Upper (oddPrimorial 41) 346 135 :=
  upper_step 40 179 346 135 0
    (by decide) prime_40 upper_40_346 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_346 : Upper (oddPrimorial 42) 346 135 :=
  upper_step 41 181 346 135 0
    (by decide) prime_41 upper_41_346 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_346 : Upper (oddPrimorial 43) 346 135 :=
  upper_step 42 191 346 135 0
    (by decide) prime_42 upper_42_346 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_346 : Upper (oddPrimorial 44) 346 135 :=
  upper_step 43 193 346 135 0
    (by decide) prime_43 upper_43_346 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_346 : Upper (oddPrimorial 45) 346 135 :=
  upper_step 44 197 346 135 0
    (by decide) prime_44 upper_44_346 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_346 : Upper (oddPrimorial 46) 346 135 :=
  upper_step 45 199 346 135 0
    (by decide) prime_45 upper_45_346 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_346 : Upper (oddPrimorial 47) 346 135 :=
  upper_step 46 211 346 135 0
    (by decide) prime_46 upper_46_346 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_346 : Upper (oddPrimorial 48) 346 135 :=
  upper_step 47 223 346 135 0
    (by decide) prime_47 upper_47_346 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_346 : Upper (oddPrimorial 49) 346 135 :=
  upper_step 48 227 346 135 0
    (by decide) prime_48 upper_48_346 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_346 : Upper (oddPrimorial 50) 346 135 :=
  upper_step 49 229 346 135 0
    (by decide) prime_49 upper_49_346 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_346 : Upper (oddPrimorial 51) 346 135 :=
  upper_step 50 233 346 135 0
    (by decide) prime_50 upper_50_346 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_346 : Upper (oddPrimorial 52) 346 135 :=
  upper_step 51 239 346 135 0
    (by decide) prime_51 upper_51_346 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_346 : Upper (oddPrimorial 53) 346 135 :=
  upper_step 52 241 346 135 0
    (by decide) prime_52 upper_52_346 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_346 : Upper (oddPrimorial 54) 346 135 :=
  upper_step 53 251 346 135 0
    (by decide) prime_53 upper_53_346 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_346 : Upper (oddPrimorial 55) 346 135 :=
  upper_step 54 257 346 135 0
    (by decide) prime_54 upper_54_346 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_346 : Upper (oddPrimorial 56) 346 135 :=
  upper_step 55 263 346 135 0
    (by decide) prime_55 upper_55_346 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_346 : Upper (oddPrimorial 57) 346 135 :=
  upper_step 56 269 346 135 0
    (by decide) prime_56 upper_56_346 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_346 : Upper (oddPrimorial 58) 346 135 :=
  upper_step 57 271 346 135 0
    (by decide) prime_57 upper_57_346 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_346 : Upper (oddPrimorial 59) 346 135 :=
  upper_step 58 277 346 135 0
    (by decide) prime_58 upper_58_346 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_346 : Upper (oddPrimorial 60) 346 135 :=
  upper_step 59 281 346 135 0
    (by decide) prime_59 upper_59_346 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_346 : Upper (oddPrimorial 61) 346 135 :=
  upper_step 60 283 346 135 0
    (by decide) prime_60 upper_60_346 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_346 : Upper (oddPrimorial 62) 346 135 :=
  upper_step 61 293 346 135 0
    (by decide) prime_61 upper_61_346 (lower_trivial (oddPrimorial 61) 1)

theorem upper_63_346 : Upper (oddPrimorial 63) 346 135 :=
  upper_step 62 307 346 135 0
    (by decide) prime_62 upper_62_346 (lower_trivial (oddPrimorial 62) 1)

theorem upper_64_346 : Upper (oddPrimorial 64) 346 135 :=
  upper_step 63 311 346 135 0
    (by decide) prime_63 upper_63_346 (lower_trivial (oddPrimorial 63) 1)

theorem upper_65_346 : Upper (oddPrimorial 65) 346 135 :=
  upper_step 64 313 346 135 0
    (by decide) prime_64 upper_64_346 (lower_trivial (oddPrimorial 64) 1)

theorem upper_66_346 : Upper (oddPrimorial 66) 346 135 :=
  upper_step 65 317 346 135 0
    (by decide) prime_65 upper_65_346 (lower_trivial (oddPrimorial 65) 1)

theorem upper_67_346 : Upper (oddPrimorial 67) 346 135 :=
  upper_step 66 331 346 135 0
    (by decide) prime_66 upper_66_346 (lower_trivial (oddPrimorial 66) 1)

theorem upper_68_346 : Upper (oddPrimorial 68) 346 135 :=
  upper_step 67 337 346 135 0
    (by decide) prime_67 upper_67_346 (lower_trivial (oddPrimorial 67) 1)

theorem upper_4_664 : Upper (oddPrimorial 4) 664 305 :=
  upper_base 664 17 wheel_upper_34

theorem upper_5_664 : Upper (oddPrimorial 5) 664 279 :=
  upper_step 4 11 664 305 26
    (by decide) prime_4 upper_4_664 lower_4_60

theorem upper_6_664 : Upper (oddPrimorial 6) 664 261 :=
  upper_step 5 13 664 279 18
    (by decide) prime_5 upper_5_664 lower_5_51

theorem upper_7_664 : Upper (oddPrimorial 7) 664 250 :=
  upper_step 6 17 664 261 11
    (by decide) prime_6 upper_6_664 lower_6_39

theorem upper_8_664 : Upper (oddPrimorial 8) 664 243 :=
  upper_step 7 19 664 250 7
    (by decide) prime_7 upper_7_664 lower_7_34

theorem upper_9_664 : Upper (oddPrimorial 9) 664 240 :=
  upper_step 8 23 664 243 3
    (by decide) prime_8 upper_8_664 lower_8_28

theorem upper_10_664 : Upper (oddPrimorial 10) 664 240 :=
  upper_step 9 29 664 240 0
    (by decide) prime_9 upper_9_664 (lower_trivial (oddPrimorial 9) 22)

theorem upper_11_664 : Upper (oddPrimorial 11) 664 240 :=
  upper_step 10 31 664 240 0
    (by decide) prime_10 upper_10_664 (lower_trivial (oddPrimorial 10) 21)

theorem upper_12_664 : Upper (oddPrimorial 12) 664 240 :=
  upper_step 11 37 664 240 0
    (by decide) prime_11 upper_11_664 (lower_trivial (oddPrimorial 11) 17)

theorem upper_13_664 : Upper (oddPrimorial 13) 664 240 :=
  upper_step 12 41 664 240 0
    (by decide) prime_12 upper_12_664 (lower_trivial (oddPrimorial 12) 16)

theorem upper_14_664 : Upper (oddPrimorial 14) 664 240 :=
  upper_step 13 43 664 240 0
    (by decide) prime_13 upper_13_664 (lower_trivial (oddPrimorial 13) 15)

theorem upper_15_664 : Upper (oddPrimorial 15) 664 240 :=
  upper_step 14 47 664 240 0
    (by decide) prime_14 upper_14_664 (lower_trivial (oddPrimorial 14) 14)

theorem upper_16_664 : Upper (oddPrimorial 16) 664 240 :=
  upper_step 15 53 664 240 0
    (by decide) prime_15 upper_15_664 (lower_trivial (oddPrimorial 15) 12)

theorem upper_17_664 : Upper (oddPrimorial 17) 664 240 :=
  upper_step 16 59 664 240 0
    (by decide) prime_16 upper_16_664 (lower_trivial (oddPrimorial 16) 11)

theorem upper_18_664 : Upper (oddPrimorial 18) 664 240 :=
  upper_step 17 61 664 240 0
    (by decide) prime_17 upper_17_664 (lower_trivial (oddPrimorial 17) 10)

theorem upper_19_664 : Upper (oddPrimorial 19) 664 240 :=
  upper_step 18 67 664 240 0
    (by decide) prime_18 upper_18_664 (lower_trivial (oddPrimorial 18) 9)

theorem upper_20_664 : Upper (oddPrimorial 20) 664 240 :=
  upper_step 19 71 664 240 0
    (by decide) prime_19 upper_19_664 (lower_trivial (oddPrimorial 19) 9)

theorem upper_21_664 : Upper (oddPrimorial 21) 664 240 :=
  upper_step 20 73 664 240 0
    (by decide) prime_20 upper_20_664 (lower_trivial (oddPrimorial 20) 9)

theorem upper_22_664 : Upper (oddPrimorial 22) 664 240 :=
  upper_step 21 79 664 240 0
    (by decide) prime_21 upper_21_664 (lower_trivial (oddPrimorial 21) 8)

theorem upper_23_664 : Upper (oddPrimorial 23) 664 240 :=
  upper_step 22 83 664 240 0
    (by decide) prime_22 upper_22_664 (lower_trivial (oddPrimorial 22) 8)

theorem upper_24_664 : Upper (oddPrimorial 24) 664 240 :=
  upper_step 23 89 664 240 0
    (by decide) prime_23 upper_23_664 (lower_trivial (oddPrimorial 23) 7)

theorem upper_25_664 : Upper (oddPrimorial 25) 664 240 :=
  upper_step 24 97 664 240 0
    (by decide) prime_24 upper_24_664 (lower_trivial (oddPrimorial 24) 6)

theorem upper_26_664 : Upper (oddPrimorial 26) 664 240 :=
  upper_step 25 101 664 240 0
    (by decide) prime_25 upper_25_664 (lower_trivial (oddPrimorial 25) 6)

theorem upper_27_664 : Upper (oddPrimorial 27) 664 240 :=
  upper_step 26 103 664 240 0
    (by decide) prime_26 upper_26_664 (lower_trivial (oddPrimorial 26) 6)

theorem upper_28_664 : Upper (oddPrimorial 28) 664 240 :=
  upper_step 27 107 664 240 0
    (by decide) prime_27 upper_27_664 (lower_trivial (oddPrimorial 27) 6)

theorem upper_29_664 : Upper (oddPrimorial 29) 664 240 :=
  upper_step 28 109 664 240 0
    (by decide) prime_28 upper_28_664 (lower_trivial (oddPrimorial 28) 6)

theorem upper_30_664 : Upper (oddPrimorial 30) 664 240 :=
  upper_step 29 113 664 240 0
    (by decide) prime_29 upper_29_664 (lower_trivial (oddPrimorial 29) 5)

theorem upper_31_664 : Upper (oddPrimorial 31) 664 240 :=
  upper_step 30 127 664 240 0
    (by decide) prime_30 upper_30_664 (lower_trivial (oddPrimorial 30) 5)

theorem upper_32_664 : Upper (oddPrimorial 32) 664 240 :=
  upper_step 31 131 664 240 0
    (by decide) prime_31 upper_31_664 (lower_trivial (oddPrimorial 31) 5)

theorem upper_33_664 : Upper (oddPrimorial 33) 664 240 :=
  upper_step 32 137 664 240 0
    (by decide) prime_32 upper_32_664 (lower_trivial (oddPrimorial 32) 4)

theorem upper_34_664 : Upper (oddPrimorial 34) 664 240 :=
  upper_step 33 139 664 240 0
    (by decide) prime_33 upper_33_664 (lower_trivial (oddPrimorial 33) 4)

theorem upper_35_664 : Upper (oddPrimorial 35) 664 240 :=
  upper_step 34 149 664 240 0
    (by decide) prime_34 upper_34_664 (lower_trivial (oddPrimorial 34) 4)

theorem upper_36_664 : Upper (oddPrimorial 36) 664 240 :=
  upper_step 35 151 664 240 0
    (by decide) prime_35 upper_35_664 (lower_trivial (oddPrimorial 35) 4)

theorem upper_37_664 : Upper (oddPrimorial 37) 664 240 :=
  upper_step 36 157 664 240 0
    (by decide) prime_36 upper_36_664 (lower_trivial (oddPrimorial 36) 4)

theorem upper_38_664 : Upper (oddPrimorial 38) 664 240 :=
  upper_step 37 163 664 240 0
    (by decide) prime_37 upper_37_664 (lower_trivial (oddPrimorial 37) 4)

theorem upper_39_664 : Upper (oddPrimorial 39) 664 240 :=
  upper_step 38 167 664 240 0
    (by decide) prime_38 upper_38_664 (lower_trivial (oddPrimorial 38) 3)

theorem upper_40_664 : Upper (oddPrimorial 40) 664 240 :=
  upper_step 39 173 664 240 0
    (by decide) prime_39 upper_39_664 (lower_trivial (oddPrimorial 39) 3)

theorem upper_41_664 : Upper (oddPrimorial 41) 664 240 :=
  upper_step 40 179 664 240 0
    (by decide) prime_40 upper_40_664 (lower_trivial (oddPrimorial 40) 3)

theorem upper_42_664 : Upper (oddPrimorial 42) 664 240 :=
  upper_step 41 181 664 240 0
    (by decide) prime_41 upper_41_664 (lower_trivial (oddPrimorial 41) 3)

theorem upper_43_664 : Upper (oddPrimorial 43) 664 240 :=
  upper_step 42 191 664 240 0
    (by decide) prime_42 upper_42_664 (lower_trivial (oddPrimorial 42) 3)

theorem upper_44_664 : Upper (oddPrimorial 44) 664 240 :=
  upper_step 43 193 664 240 0
    (by decide) prime_43 upper_43_664 (lower_trivial (oddPrimorial 43) 3)

theorem upper_45_664 : Upper (oddPrimorial 45) 664 240 :=
  upper_step 44 197 664 240 0
    (by decide) prime_44 upper_44_664 (lower_trivial (oddPrimorial 44) 3)

theorem upper_46_664 : Upper (oddPrimorial 46) 664 240 :=
  upper_step 45 199 664 240 0
    (by decide) prime_45 upper_45_664 (lower_trivial (oddPrimorial 45) 3)

theorem upper_47_664 : Upper (oddPrimorial 47) 664 240 :=
  upper_step 46 211 664 240 0
    (by decide) prime_46 upper_46_664 (lower_trivial (oddPrimorial 46) 3)

theorem upper_48_664 : Upper (oddPrimorial 48) 664 240 :=
  upper_step 47 223 664 240 0
    (by decide) prime_47 upper_47_664 (lower_trivial (oddPrimorial 47) 2)

theorem upper_49_664 : Upper (oddPrimorial 49) 664 240 :=
  upper_step 48 227 664 240 0
    (by decide) prime_48 upper_48_664 (lower_trivial (oddPrimorial 48) 2)

theorem upper_50_664 : Upper (oddPrimorial 50) 664 240 :=
  upper_step 49 229 664 240 0
    (by decide) prime_49 upper_49_664 (lower_trivial (oddPrimorial 49) 2)

theorem upper_51_664 : Upper (oddPrimorial 51) 664 240 :=
  upper_step 50 233 664 240 0
    (by decide) prime_50 upper_50_664 (lower_trivial (oddPrimorial 50) 2)

theorem upper_52_664 : Upper (oddPrimorial 52) 664 240 :=
  upper_step 51 239 664 240 0
    (by decide) prime_51 upper_51_664 (lower_trivial (oddPrimorial 51) 2)

theorem upper_53_664 : Upper (oddPrimorial 53) 664 240 :=
  upper_step 52 241 664 240 0
    (by decide) prime_52 upper_52_664 (lower_trivial (oddPrimorial 52) 2)

theorem upper_54_664 : Upper (oddPrimorial 54) 664 240 :=
  upper_step 53 251 664 240 0
    (by decide) prime_53 upper_53_664 (lower_trivial (oddPrimorial 53) 2)

theorem upper_55_664 : Upper (oddPrimorial 55) 664 240 :=
  upper_step 54 257 664 240 0
    (by decide) prime_54 upper_54_664 (lower_trivial (oddPrimorial 54) 2)

theorem upper_56_664 : Upper (oddPrimorial 56) 664 240 :=
  upper_step 55 263 664 240 0
    (by decide) prime_55 upper_55_664 (lower_trivial (oddPrimorial 55) 2)

theorem upper_57_664 : Upper (oddPrimorial 57) 664 240 :=
  upper_step 56 269 664 240 0
    (by decide) prime_56 upper_56_664 (lower_trivial (oddPrimorial 56) 2)

theorem upper_58_664 : Upper (oddPrimorial 58) 664 240 :=
  upper_step 57 271 664 240 0
    (by decide) prime_57 upper_57_664 (lower_trivial (oddPrimorial 57) 2)

theorem upper_59_664 : Upper (oddPrimorial 59) 664 240 :=
  upper_step 58 277 664 240 0
    (by decide) prime_58 upper_58_664 (lower_trivial (oddPrimorial 58) 2)

theorem upper_60_664 : Upper (oddPrimorial 60) 664 240 :=
  upper_step 59 281 664 240 0
    (by decide) prime_59 upper_59_664 (lower_trivial (oddPrimorial 59) 2)

theorem upper_61_664 : Upper (oddPrimorial 61) 664 240 :=
  upper_step 60 283 664 240 0
    (by decide) prime_60 upper_60_664 (lower_trivial (oddPrimorial 60) 2)

theorem upper_62_664 : Upper (oddPrimorial 62) 664 240 :=
  upper_step 61 293 664 240 0
    (by decide) prime_61 upper_61_664 (lower_trivial (oddPrimorial 61) 2)

theorem upper_63_664 : Upper (oddPrimorial 63) 664 240 :=
  upper_step 62 307 664 240 0
    (by decide) prime_62 upper_62_664 (lower_trivial (oddPrimorial 62) 2)

theorem upper_64_664 : Upper (oddPrimorial 64) 664 240 :=
  upper_step 63 311 664 240 0
    (by decide) prime_63 upper_63_664 (lower_trivial (oddPrimorial 63) 2)

theorem upper_65_664 : Upper (oddPrimorial 65) 664 240 :=
  upper_step 64 313 664 240 0
    (by decide) prime_64 upper_64_664 (lower_trivial (oddPrimorial 64) 2)

theorem upper_66_664 : Upper (oddPrimorial 66) 664 240 :=
  upper_step 65 317 664 240 0
    (by decide) prime_65 upper_65_664 (lower_trivial (oddPrimorial 65) 2)

theorem upper_67_664 : Upper (oddPrimorial 67) 664 240 :=
  upper_step 66 331 664 240 0
    (by decide) prime_66 upper_66_664 (lower_trivial (oddPrimorial 66) 2)

theorem upper_4_331 : Upper (oddPrimorial 4) 331 153 :=
  upper_base 331 9 wheel_upper_16

theorem upper_5_331 : Upper (oddPrimorial 5) 331 141 :=
  upper_step 4 11 331 153 12
    (by decide) prime_4 upper_4_331 lower_4_30

theorem upper_6_331 : Upper (oddPrimorial 6) 331 133 :=
  upper_step 5 13 331 141 8
    (by decide) prime_5 upper_5_331 lower_5_25

theorem upper_7_331 : Upper (oddPrimorial 7) 331 130 :=
  upper_step 6 17 331 133 3
    (by decide) prime_6 upper_6_331 lower_6_19

theorem upper_8_331 : Upper (oddPrimorial 8) 331 129 :=
  upper_step 7 19 331 130 1
    (by decide) prime_7 upper_7_331 lower_7_17

theorem upper_9_331 : Upper (oddPrimorial 9) 331 129 :=
  upper_step 8 23 331 129 0
    (by decide) prime_8 upper_8_331 (lower_trivial (oddPrimorial 8) 14)

theorem upper_10_331 : Upper (oddPrimorial 10) 331 129 :=
  upper_step 9 29 331 129 0
    (by decide) prime_9 upper_9_331 (lower_trivial (oddPrimorial 9) 11)

theorem upper_11_331 : Upper (oddPrimorial 11) 331 129 :=
  upper_step 10 31 331 129 0
    (by decide) prime_10 upper_10_331 (lower_trivial (oddPrimorial 10) 10)

theorem upper_12_331 : Upper (oddPrimorial 12) 331 129 :=
  upper_step 11 37 331 129 0
    (by decide) prime_11 upper_11_331 (lower_trivial (oddPrimorial 11) 8)

theorem upper_13_331 : Upper (oddPrimorial 13) 331 129 :=
  upper_step 12 41 331 129 0
    (by decide) prime_12 upper_12_331 (lower_trivial (oddPrimorial 12) 8)

theorem upper_14_331 : Upper (oddPrimorial 14) 331 129 :=
  upper_step 13 43 331 129 0
    (by decide) prime_13 upper_13_331 (lower_trivial (oddPrimorial 13) 7)

theorem upper_15_331 : Upper (oddPrimorial 15) 331 129 :=
  upper_step 14 47 331 129 0
    (by decide) prime_14 upper_14_331 (lower_trivial (oddPrimorial 14) 7)

theorem upper_16_331 : Upper (oddPrimorial 16) 331 129 :=
  upper_step 15 53 331 129 0
    (by decide) prime_15 upper_15_331 (lower_trivial (oddPrimorial 15) 6)

theorem upper_17_331 : Upper (oddPrimorial 17) 331 129 :=
  upper_step 16 59 331 129 0
    (by decide) prime_16 upper_16_331 (lower_trivial (oddPrimorial 16) 5)

theorem upper_18_331 : Upper (oddPrimorial 18) 331 129 :=
  upper_step 17 61 331 129 0
    (by decide) prime_17 upper_17_331 (lower_trivial (oddPrimorial 17) 5)

theorem upper_19_331 : Upper (oddPrimorial 19) 331 129 :=
  upper_step 18 67 331 129 0
    (by decide) prime_18 upper_18_331 (lower_trivial (oddPrimorial 18) 4)

theorem upper_20_331 : Upper (oddPrimorial 20) 331 129 :=
  upper_step 19 71 331 129 0
    (by decide) prime_19 upper_19_331 (lower_trivial (oddPrimorial 19) 4)

theorem upper_21_331 : Upper (oddPrimorial 21) 331 129 :=
  upper_step 20 73 331 129 0
    (by decide) prime_20 upper_20_331 (lower_trivial (oddPrimorial 20) 4)

theorem upper_22_331 : Upper (oddPrimorial 22) 331 129 :=
  upper_step 21 79 331 129 0
    (by decide) prime_21 upper_21_331 (lower_trivial (oddPrimorial 21) 4)

theorem upper_23_331 : Upper (oddPrimorial 23) 331 129 :=
  upper_step 22 83 331 129 0
    (by decide) prime_22 upper_22_331 (lower_trivial (oddPrimorial 22) 3)

theorem upper_24_331 : Upper (oddPrimorial 24) 331 129 :=
  upper_step 23 89 331 129 0
    (by decide) prime_23 upper_23_331 (lower_trivial (oddPrimorial 23) 3)

theorem upper_25_331 : Upper (oddPrimorial 25) 331 129 :=
  upper_step 24 97 331 129 0
    (by decide) prime_24 upper_24_331 (lower_trivial (oddPrimorial 24) 3)

theorem upper_26_331 : Upper (oddPrimorial 26) 331 129 :=
  upper_step 25 101 331 129 0
    (by decide) prime_25 upper_25_331 (lower_trivial (oddPrimorial 25) 3)

theorem upper_27_331 : Upper (oddPrimorial 27) 331 129 :=
  upper_step 26 103 331 129 0
    (by decide) prime_26 upper_26_331 (lower_trivial (oddPrimorial 26) 3)

theorem upper_28_331 : Upper (oddPrimorial 28) 331 129 :=
  upper_step 27 107 331 129 0
    (by decide) prime_27 upper_27_331 (lower_trivial (oddPrimorial 27) 3)

theorem upper_29_331 : Upper (oddPrimorial 29) 331 129 :=
  upper_step 28 109 331 129 0
    (by decide) prime_28 upper_28_331 (lower_trivial (oddPrimorial 28) 3)

theorem upper_30_331 : Upper (oddPrimorial 30) 331 129 :=
  upper_step 29 113 331 129 0
    (by decide) prime_29 upper_29_331 (lower_trivial (oddPrimorial 29) 2)

theorem upper_31_331 : Upper (oddPrimorial 31) 331 129 :=
  upper_step 30 127 331 129 0
    (by decide) prime_30 upper_30_331 (lower_trivial (oddPrimorial 30) 2)

theorem upper_32_331 : Upper (oddPrimorial 32) 331 129 :=
  upper_step 31 131 331 129 0
    (by decide) prime_31 upper_31_331 (lower_trivial (oddPrimorial 31) 2)

theorem upper_33_331 : Upper (oddPrimorial 33) 331 129 :=
  upper_step 32 137 331 129 0
    (by decide) prime_32 upper_32_331 (lower_trivial (oddPrimorial 32) 2)

theorem upper_34_331 : Upper (oddPrimorial 34) 331 129 :=
  upper_step 33 139 331 129 0
    (by decide) prime_33 upper_33_331 (lower_trivial (oddPrimorial 33) 2)

theorem upper_35_331 : Upper (oddPrimorial 35) 331 129 :=
  upper_step 34 149 331 129 0
    (by decide) prime_34 upper_34_331 (lower_trivial (oddPrimorial 34) 2)

theorem upper_36_331 : Upper (oddPrimorial 36) 331 129 :=
  upper_step 35 151 331 129 0
    (by decide) prime_35 upper_35_331 (lower_trivial (oddPrimorial 35) 2)

theorem upper_37_331 : Upper (oddPrimorial 37) 331 129 :=
  upper_step 36 157 331 129 0
    (by decide) prime_36 upper_36_331 (lower_trivial (oddPrimorial 36) 2)

theorem upper_38_331 : Upper (oddPrimorial 38) 331 129 :=
  upper_step 37 163 331 129 0
    (by decide) prime_37 upper_37_331 (lower_trivial (oddPrimorial 37) 2)

theorem upper_39_331 : Upper (oddPrimorial 39) 331 129 :=
  upper_step 38 167 331 129 0
    (by decide) prime_38 upper_38_331 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_331 : Upper (oddPrimorial 40) 331 129 :=
  upper_step 39 173 331 129 0
    (by decide) prime_39 upper_39_331 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_331 : Upper (oddPrimorial 41) 331 129 :=
  upper_step 40 179 331 129 0
    (by decide) prime_40 upper_40_331 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_331 : Upper (oddPrimorial 42) 331 129 :=
  upper_step 41 181 331 129 0
    (by decide) prime_41 upper_41_331 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_331 : Upper (oddPrimorial 43) 331 129 :=
  upper_step 42 191 331 129 0
    (by decide) prime_42 upper_42_331 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_331 : Upper (oddPrimorial 44) 331 129 :=
  upper_step 43 193 331 129 0
    (by decide) prime_43 upper_43_331 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_331 : Upper (oddPrimorial 45) 331 129 :=
  upper_step 44 197 331 129 0
    (by decide) prime_44 upper_44_331 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_331 : Upper (oddPrimorial 46) 331 129 :=
  upper_step 45 199 331 129 0
    (by decide) prime_45 upper_45_331 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_331 : Upper (oddPrimorial 47) 331 129 :=
  upper_step 46 211 331 129 0
    (by decide) prime_46 upper_46_331 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_331 : Upper (oddPrimorial 48) 331 129 :=
  upper_step 47 223 331 129 0
    (by decide) prime_47 upper_47_331 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_331 : Upper (oddPrimorial 49) 331 129 :=
  upper_step 48 227 331 129 0
    (by decide) prime_48 upper_48_331 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_331 : Upper (oddPrimorial 50) 331 129 :=
  upper_step 49 229 331 129 0
    (by decide) prime_49 upper_49_331 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_331 : Upper (oddPrimorial 51) 331 129 :=
  upper_step 50 233 331 129 0
    (by decide) prime_50 upper_50_331 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_331 : Upper (oddPrimorial 52) 331 129 :=
  upper_step 51 239 331 129 0
    (by decide) prime_51 upper_51_331 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_331 : Upper (oddPrimorial 53) 331 129 :=
  upper_step 52 241 331 129 0
    (by decide) prime_52 upper_52_331 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_331 : Upper (oddPrimorial 54) 331 129 :=
  upper_step 53 251 331 129 0
    (by decide) prime_53 upper_53_331 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_331 : Upper (oddPrimorial 55) 331 129 :=
  upper_step 54 257 331 129 0
    (by decide) prime_54 upper_54_331 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_331 : Upper (oddPrimorial 56) 331 129 :=
  upper_step 55 263 331 129 0
    (by decide) prime_55 upper_55_331 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_331 : Upper (oddPrimorial 57) 331 129 :=
  upper_step 56 269 331 129 0
    (by decide) prime_56 upper_56_331 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_331 : Upper (oddPrimorial 58) 331 129 :=
  upper_step 57 271 331 129 0
    (by decide) prime_57 upper_57_331 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_331 : Upper (oddPrimorial 59) 331 129 :=
  upper_step 58 277 331 129 0
    (by decide) prime_58 upper_58_331 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_331 : Upper (oddPrimorial 60) 331 129 :=
  upper_step 59 281 331 129 0
    (by decide) prime_59 upper_59_331 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_331 : Upper (oddPrimorial 61) 331 129 :=
  upper_step 60 283 331 129 0
    (by decide) prime_60 upper_60_331 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_331 : Upper (oddPrimorial 62) 331 129 :=
  upper_step 61 293 331 129 0
    (by decide) prime_61 upper_61_331 (lower_trivial (oddPrimorial 61) 1)

theorem upper_63_331 : Upper (oddPrimorial 63) 331 129 :=
  upper_step 62 307 331 129 0
    (by decide) prime_62 upper_62_331 (lower_trivial (oddPrimorial 62) 1)

theorem upper_64_331 : Upper (oddPrimorial 64) 331 129 :=
  upper_step 63 311 331 129 0
    (by decide) prime_63 upper_63_331 (lower_trivial (oddPrimorial 63) 1)

theorem upper_65_331 : Upper (oddPrimorial 65) 331 129 :=
  upper_step 64 313 331 129 0
    (by decide) prime_64 upper_64_331 (lower_trivial (oddPrimorial 64) 1)

theorem upper_66_331 : Upper (oddPrimorial 66) 331 129 :=
  upper_step 65 317 331 129 0
    (by decide) prime_65 upper_65_331 (lower_trivial (oddPrimorial 65) 1)

theorem upper_67_331 : Upper (oddPrimorial 67) 331 129 :=
  upper_step 66 331 331 129 0
    (by decide) prime_66 upper_66_331 (lower_trivial (oddPrimorial 66) 1)

theorem upper_4_311 : Upper (oddPrimorial 4) 311 144 :=
  upper_base 311 48 wheel_upper_101

theorem upper_5_311 : Upper (oddPrimorial 5) 311 133 :=
  upper_step 4 11 311 144 11
    (by decide) prime_4 upper_4_311 lower_4_28

theorem upper_6_311 : Upper (oddPrimorial 6) 311 126 :=
  upper_step 5 13 311 133 7
    (by decide) prime_5 upper_5_311 lower_5_23

theorem upper_7_311 : Upper (oddPrimorial 7) 311 123 :=
  upper_step 6 17 311 126 3
    (by decide) prime_6 upper_6_311 lower_6_18

theorem upper_8_311 : Upper (oddPrimorial 8) 311 122 :=
  upper_step 7 19 311 123 1
    (by decide) prime_7 upper_7_311 lower_7_16

theorem upper_9_311 : Upper (oddPrimorial 9) 311 122 :=
  upper_step 8 23 311 122 0
    (by decide) prime_8 upper_8_311 (lower_trivial (oddPrimorial 8) 13)

theorem upper_10_311 : Upper (oddPrimorial 10) 311 122 :=
  upper_step 9 29 311 122 0
    (by decide) prime_9 upper_9_311 (lower_trivial (oddPrimorial 9) 10)

theorem upper_11_311 : Upper (oddPrimorial 11) 311 122 :=
  upper_step 10 31 311 122 0
    (by decide) prime_10 upper_10_311 (lower_trivial (oddPrimorial 10) 10)

theorem upper_12_311 : Upper (oddPrimorial 12) 311 122 :=
  upper_step 11 37 311 122 0
    (by decide) prime_11 upper_11_311 (lower_trivial (oddPrimorial 11) 8)

theorem upper_13_311 : Upper (oddPrimorial 13) 311 122 :=
  upper_step 12 41 311 122 0
    (by decide) prime_12 upper_12_311 (lower_trivial (oddPrimorial 12) 7)

theorem upper_14_311 : Upper (oddPrimorial 14) 311 122 :=
  upper_step 13 43 311 122 0
    (by decide) prime_13 upper_13_311 (lower_trivial (oddPrimorial 13) 7)

theorem upper_15_311 : Upper (oddPrimorial 15) 311 122 :=
  upper_step 14 47 311 122 0
    (by decide) prime_14 upper_14_311 (lower_trivial (oddPrimorial 14) 6)

theorem upper_16_311 : Upper (oddPrimorial 16) 311 122 :=
  upper_step 15 53 311 122 0
    (by decide) prime_15 upper_15_311 (lower_trivial (oddPrimorial 15) 5)

theorem upper_17_311 : Upper (oddPrimorial 17) 311 122 :=
  upper_step 16 59 311 122 0
    (by decide) prime_16 upper_16_311 (lower_trivial (oddPrimorial 16) 5)

theorem upper_18_311 : Upper (oddPrimorial 18) 311 122 :=
  upper_step 17 61 311 122 0
    (by decide) prime_17 upper_17_311 (lower_trivial (oddPrimorial 17) 5)

theorem upper_19_311 : Upper (oddPrimorial 19) 311 122 :=
  upper_step 18 67 311 122 0
    (by decide) prime_18 upper_18_311 (lower_trivial (oddPrimorial 18) 4)

theorem upper_20_311 : Upper (oddPrimorial 20) 311 122 :=
  upper_step 19 71 311 122 0
    (by decide) prime_19 upper_19_311 (lower_trivial (oddPrimorial 19) 4)

theorem upper_21_311 : Upper (oddPrimorial 21) 311 122 :=
  upper_step 20 73 311 122 0
    (by decide) prime_20 upper_20_311 (lower_trivial (oddPrimorial 20) 4)

theorem upper_22_311 : Upper (oddPrimorial 22) 311 122 :=
  upper_step 21 79 311 122 0
    (by decide) prime_21 upper_21_311 (lower_trivial (oddPrimorial 21) 3)

theorem upper_23_311 : Upper (oddPrimorial 23) 311 122 :=
  upper_step 22 83 311 122 0
    (by decide) prime_22 upper_22_311 (lower_trivial (oddPrimorial 22) 3)

theorem upper_24_311 : Upper (oddPrimorial 24) 311 122 :=
  upper_step 23 89 311 122 0
    (by decide) prime_23 upper_23_311 (lower_trivial (oddPrimorial 23) 3)

theorem upper_25_311 : Upper (oddPrimorial 25) 311 122 :=
  upper_step 24 97 311 122 0
    (by decide) prime_24 upper_24_311 (lower_trivial (oddPrimorial 24) 3)

theorem upper_26_311 : Upper (oddPrimorial 26) 311 122 :=
  upper_step 25 101 311 122 0
    (by decide) prime_25 upper_25_311 (lower_trivial (oddPrimorial 25) 3)

theorem upper_27_311 : Upper (oddPrimorial 27) 311 122 :=
  upper_step 26 103 311 122 0
    (by decide) prime_26 upper_26_311 (lower_trivial (oddPrimorial 26) 3)

theorem upper_28_311 : Upper (oddPrimorial 28) 311 122 :=
  upper_step 27 107 311 122 0
    (by decide) prime_27 upper_27_311 (lower_trivial (oddPrimorial 27) 2)

theorem upper_29_311 : Upper (oddPrimorial 29) 311 122 :=
  upper_step 28 109 311 122 0
    (by decide) prime_28 upper_28_311 (lower_trivial (oddPrimorial 28) 2)

theorem upper_30_311 : Upper (oddPrimorial 30) 311 122 :=
  upper_step 29 113 311 122 0
    (by decide) prime_29 upper_29_311 (lower_trivial (oddPrimorial 29) 2)

theorem upper_31_311 : Upper (oddPrimorial 31) 311 122 :=
  upper_step 30 127 311 122 0
    (by decide) prime_30 upper_30_311 (lower_trivial (oddPrimorial 30) 2)

theorem upper_32_311 : Upper (oddPrimorial 32) 311 122 :=
  upper_step 31 131 311 122 0
    (by decide) prime_31 upper_31_311 (lower_trivial (oddPrimorial 31) 2)

theorem upper_33_311 : Upper (oddPrimorial 33) 311 122 :=
  upper_step 32 137 311 122 0
    (by decide) prime_32 upper_32_311 (lower_trivial (oddPrimorial 32) 2)

theorem upper_34_311 : Upper (oddPrimorial 34) 311 122 :=
  upper_step 33 139 311 122 0
    (by decide) prime_33 upper_33_311 (lower_trivial (oddPrimorial 33) 2)

theorem upper_35_311 : Upper (oddPrimorial 35) 311 122 :=
  upper_step 34 149 311 122 0
    (by decide) prime_34 upper_34_311 (lower_trivial (oddPrimorial 34) 2)

theorem upper_36_311 : Upper (oddPrimorial 36) 311 122 :=
  upper_step 35 151 311 122 0
    (by decide) prime_35 upper_35_311 (lower_trivial (oddPrimorial 35) 2)

theorem upper_37_311 : Upper (oddPrimorial 37) 311 122 :=
  upper_step 36 157 311 122 0
    (by decide) prime_36 upper_36_311 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_311 : Upper (oddPrimorial 38) 311 122 :=
  upper_step 37 163 311 122 0
    (by decide) prime_37 upper_37_311 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_311 : Upper (oddPrimorial 39) 311 122 :=
  upper_step 38 167 311 122 0
    (by decide) prime_38 upper_38_311 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_311 : Upper (oddPrimorial 40) 311 122 :=
  upper_step 39 173 311 122 0
    (by decide) prime_39 upper_39_311 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_311 : Upper (oddPrimorial 41) 311 122 :=
  upper_step 40 179 311 122 0
    (by decide) prime_40 upper_40_311 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_311 : Upper (oddPrimorial 42) 311 122 :=
  upper_step 41 181 311 122 0
    (by decide) prime_41 upper_41_311 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_311 : Upper (oddPrimorial 43) 311 122 :=
  upper_step 42 191 311 122 0
    (by decide) prime_42 upper_42_311 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_311 : Upper (oddPrimorial 44) 311 122 :=
  upper_step 43 193 311 122 0
    (by decide) prime_43 upper_43_311 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_311 : Upper (oddPrimorial 45) 311 122 :=
  upper_step 44 197 311 122 0
    (by decide) prime_44 upper_44_311 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_311 : Upper (oddPrimorial 46) 311 122 :=
  upper_step 45 199 311 122 0
    (by decide) prime_45 upper_45_311 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_311 : Upper (oddPrimorial 47) 311 122 :=
  upper_step 46 211 311 122 0
    (by decide) prime_46 upper_46_311 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_311 : Upper (oddPrimorial 48) 311 122 :=
  upper_step 47 223 311 122 0
    (by decide) prime_47 upper_47_311 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_311 : Upper (oddPrimorial 49) 311 122 :=
  upper_step 48 227 311 122 0
    (by decide) prime_48 upper_48_311 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_311 : Upper (oddPrimorial 50) 311 122 :=
  upper_step 49 229 311 122 0
    (by decide) prime_49 upper_49_311 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_311 : Upper (oddPrimorial 51) 311 122 :=
  upper_step 50 233 311 122 0
    (by decide) prime_50 upper_50_311 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_311 : Upper (oddPrimorial 52) 311 122 :=
  upper_step 51 239 311 122 0
    (by decide) prime_51 upper_51_311 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_311 : Upper (oddPrimorial 53) 311 122 :=
  upper_step 52 241 311 122 0
    (by decide) prime_52 upper_52_311 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_311 : Upper (oddPrimorial 54) 311 122 :=
  upper_step 53 251 311 122 0
    (by decide) prime_53 upper_53_311 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_311 : Upper (oddPrimorial 55) 311 122 :=
  upper_step 54 257 311 122 0
    (by decide) prime_54 upper_54_311 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_311 : Upper (oddPrimorial 56) 311 122 :=
  upper_step 55 263 311 122 0
    (by decide) prime_55 upper_55_311 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_311 : Upper (oddPrimorial 57) 311 122 :=
  upper_step 56 269 311 122 0
    (by decide) prime_56 upper_56_311 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_311 : Upper (oddPrimorial 58) 311 122 :=
  upper_step 57 271 311 122 0
    (by decide) prime_57 upper_57_311 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_311 : Upper (oddPrimorial 59) 311 122 :=
  upper_step 58 277 311 122 0
    (by decide) prime_58 upper_58_311 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_311 : Upper (oddPrimorial 60) 311 122 :=
  upper_step 59 281 311 122 0
    (by decide) prime_59 upper_59_311 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_311 : Upper (oddPrimorial 61) 311 122 :=
  upper_step 60 283 311 122 0
    (by decide) prime_60 upper_60_311 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_311 : Upper (oddPrimorial 62) 311 122 :=
  upper_step 61 293 311 122 0
    (by decide) prime_61 upper_61_311 (lower_trivial (oddPrimorial 61) 1)

theorem upper_63_311 : Upper (oddPrimorial 63) 311 122 :=
  upper_step 62 307 311 122 0
    (by decide) prime_62 upper_62_311 (lower_trivial (oddPrimorial 62) 1)

theorem upper_64_311 : Upper (oddPrimorial 64) 311 122 :=
  upper_step 63 311 311 122 0
    (by decide) prime_63 upper_63_311 (lower_trivial (oddPrimorial 63) 1)

theorem lower_4_303 : Lower (oddPrimorial 4) 303 137 :=
  lower_base 303 41 wheel_lower_93

theorem upper_4_303 : Upper (oddPrimorial 4) 303 140 :=
  upper_base 303 44 wheel_upper_93

theorem upper_5_303 : Upper (oddPrimorial 5) 303 129 :=
  upper_step 4 11 303 140 11
    (by decide) prime_4 upper_4_303 lower_4_27

theorem upper_6_303 : Upper (oddPrimorial 6) 303 122 :=
  upper_step 5 13 303 129 7
    (by decide) prime_5 upper_5_303 lower_5_23

theorem upper_7_303 : Upper (oddPrimorial 7) 303 120 :=
  upper_step 6 17 303 122 2
    (by decide) prime_6 upper_6_303 lower_6_17

theorem upper_8_303 : Upper (oddPrimorial 8) 303 119 :=
  upper_step 7 19 303 120 1
    (by decide) prime_7 upper_7_303 lower_7_15

theorem upper_9_303 : Upper (oddPrimorial 9) 303 119 :=
  upper_step 8 23 303 119 0
    (by decide) prime_8 upper_8_303 (lower_trivial (oddPrimorial 8) 13)

theorem upper_10_303 : Upper (oddPrimorial 10) 303 119 :=
  upper_step 9 29 303 119 0
    (by decide) prime_9 upper_9_303 (lower_trivial (oddPrimorial 9) 10)

theorem upper_11_303 : Upper (oddPrimorial 11) 303 119 :=
  upper_step 10 31 303 119 0
    (by decide) prime_10 upper_10_303 (lower_trivial (oddPrimorial 10) 9)

theorem upper_12_303 : Upper (oddPrimorial 12) 303 119 :=
  upper_step 11 37 303 119 0
    (by decide) prime_11 upper_11_303 (lower_trivial (oddPrimorial 11) 8)

theorem upper_13_303 : Upper (oddPrimorial 13) 303 119 :=
  upper_step 12 41 303 119 0
    (by decide) prime_12 upper_12_303 (lower_trivial (oddPrimorial 12) 7)

theorem upper_14_303 : Upper (oddPrimorial 14) 303 119 :=
  upper_step 13 43 303 119 0
    (by decide) prime_13 upper_13_303 (lower_trivial (oddPrimorial 13) 7)

theorem upper_15_303 : Upper (oddPrimorial 15) 303 119 :=
  upper_step 14 47 303 119 0
    (by decide) prime_14 upper_14_303 (lower_trivial (oddPrimorial 14) 6)

theorem upper_16_303 : Upper (oddPrimorial 16) 303 119 :=
  upper_step 15 53 303 119 0
    (by decide) prime_15 upper_15_303 (lower_trivial (oddPrimorial 15) 5)

theorem upper_17_303 : Upper (oddPrimorial 17) 303 119 :=
  upper_step 16 59 303 119 0
    (by decide) prime_16 upper_16_303 (lower_trivial (oddPrimorial 16) 5)

theorem upper_18_303 : Upper (oddPrimorial 18) 303 119 :=
  upper_step 17 61 303 119 0
    (by decide) prime_17 upper_17_303 (lower_trivial (oddPrimorial 17) 4)

theorem upper_19_303 : Upper (oddPrimorial 19) 303 119 :=
  upper_step 18 67 303 119 0
    (by decide) prime_18 upper_18_303 (lower_trivial (oddPrimorial 18) 4)

theorem upper_20_303 : Upper (oddPrimorial 20) 303 119 :=
  upper_step 19 71 303 119 0
    (by decide) prime_19 upper_19_303 (lower_trivial (oddPrimorial 19) 4)

theorem upper_21_303 : Upper (oddPrimorial 21) 303 119 :=
  upper_step 20 73 303 119 0
    (by decide) prime_20 upper_20_303 (lower_trivial (oddPrimorial 20) 4)

theorem upper_22_303 : Upper (oddPrimorial 22) 303 119 :=
  upper_step 21 79 303 119 0
    (by decide) prime_21 upper_21_303 (lower_trivial (oddPrimorial 21) 3)

theorem upper_23_303 : Upper (oddPrimorial 23) 303 119 :=
  upper_step 22 83 303 119 0
    (by decide) prime_22 upper_22_303 (lower_trivial (oddPrimorial 22) 3)

theorem upper_24_303 : Upper (oddPrimorial 24) 303 119 :=
  upper_step 23 89 303 119 0
    (by decide) prime_23 upper_23_303 (lower_trivial (oddPrimorial 23) 3)

theorem upper_25_303 : Upper (oddPrimorial 25) 303 119 :=
  upper_step 24 97 303 119 0
    (by decide) prime_24 upper_24_303 (lower_trivial (oddPrimorial 24) 3)

theorem upper_26_303 : Upper (oddPrimorial 26) 303 119 :=
  upper_step 25 101 303 119 0
    (by decide) prime_25 upper_25_303 (lower_trivial (oddPrimorial 25) 3)

theorem upper_27_303 : Upper (oddPrimorial 27) 303 119 :=
  upper_step 26 103 303 119 0
    (by decide) prime_26 upper_26_303 (lower_trivial (oddPrimorial 26) 2)

theorem upper_28_303 : Upper (oddPrimorial 28) 303 119 :=
  upper_step 27 107 303 119 0
    (by decide) prime_27 upper_27_303 (lower_trivial (oddPrimorial 27) 2)

theorem upper_29_303 : Upper (oddPrimorial 29) 303 119 :=
  upper_step 28 109 303 119 0
    (by decide) prime_28 upper_28_303 (lower_trivial (oddPrimorial 28) 2)

theorem upper_30_303 : Upper (oddPrimorial 30) 303 119 :=
  upper_step 29 113 303 119 0
    (by decide) prime_29 upper_29_303 (lower_trivial (oddPrimorial 29) 2)

theorem upper_31_303 : Upper (oddPrimorial 31) 303 119 :=
  upper_step 30 127 303 119 0
    (by decide) prime_30 upper_30_303 (lower_trivial (oddPrimorial 30) 2)

theorem upper_32_303 : Upper (oddPrimorial 32) 303 119 :=
  upper_step 31 131 303 119 0
    (by decide) prime_31 upper_31_303 (lower_trivial (oddPrimorial 31) 2)

theorem upper_33_303 : Upper (oddPrimorial 33) 303 119 :=
  upper_step 32 137 303 119 0
    (by decide) prime_32 upper_32_303 (lower_trivial (oddPrimorial 32) 2)

theorem upper_34_303 : Upper (oddPrimorial 34) 303 119 :=
  upper_step 33 139 303 119 0
    (by decide) prime_33 upper_33_303 (lower_trivial (oddPrimorial 33) 2)

theorem upper_35_303 : Upper (oddPrimorial 35) 303 119 :=
  upper_step 34 149 303 119 0
    (by decide) prime_34 upper_34_303 (lower_trivial (oddPrimorial 34) 2)

theorem upper_36_303 : Upper (oddPrimorial 36) 303 119 :=
  upper_step 35 151 303 119 0
    (by decide) prime_35 upper_35_303 (lower_trivial (oddPrimorial 35) 2)

theorem upper_37_303 : Upper (oddPrimorial 37) 303 119 :=
  upper_step 36 157 303 119 0
    (by decide) prime_36 upper_36_303 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_303 : Upper (oddPrimorial 38) 303 119 :=
  upper_step 37 163 303 119 0
    (by decide) prime_37 upper_37_303 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_303 : Upper (oddPrimorial 39) 303 119 :=
  upper_step 38 167 303 119 0
    (by decide) prime_38 upper_38_303 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_303 : Upper (oddPrimorial 40) 303 119 :=
  upper_step 39 173 303 119 0
    (by decide) prime_39 upper_39_303 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_303 : Upper (oddPrimorial 41) 303 119 :=
  upper_step 40 179 303 119 0
    (by decide) prime_40 upper_40_303 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_303 : Upper (oddPrimorial 42) 303 119 :=
  upper_step 41 181 303 119 0
    (by decide) prime_41 upper_41_303 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_303 : Upper (oddPrimorial 43) 303 119 :=
  upper_step 42 191 303 119 0
    (by decide) prime_42 upper_42_303 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_303 : Upper (oddPrimorial 44) 303 119 :=
  upper_step 43 193 303 119 0
    (by decide) prime_43 upper_43_303 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_303 : Upper (oddPrimorial 45) 303 119 :=
  upper_step 44 197 303 119 0
    (by decide) prime_44 upper_44_303 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_303 : Upper (oddPrimorial 46) 303 119 :=
  upper_step 45 199 303 119 0
    (by decide) prime_45 upper_45_303 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_303 : Upper (oddPrimorial 47) 303 119 :=
  upper_step 46 211 303 119 0
    (by decide) prime_46 upper_46_303 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_303 : Upper (oddPrimorial 48) 303 119 :=
  upper_step 47 223 303 119 0
    (by decide) prime_47 upper_47_303 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_303 : Upper (oddPrimorial 49) 303 119 :=
  upper_step 48 227 303 119 0
    (by decide) prime_48 upper_48_303 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_303 : Upper (oddPrimorial 50) 303 119 :=
  upper_step 49 229 303 119 0
    (by decide) prime_49 upper_49_303 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_303 : Upper (oddPrimorial 51) 303 119 :=
  upper_step 50 233 303 119 0
    (by decide) prime_50 upper_50_303 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_303 : Upper (oddPrimorial 52) 303 119 :=
  upper_step 51 239 303 119 0
    (by decide) prime_51 upper_51_303 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_303 : Upper (oddPrimorial 53) 303 119 :=
  upper_step 52 241 303 119 0
    (by decide) prime_52 upper_52_303 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_303 : Upper (oddPrimorial 54) 303 119 :=
  upper_step 53 251 303 119 0
    (by decide) prime_53 upper_53_303 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_303 : Upper (oddPrimorial 55) 303 119 :=
  upper_step 54 257 303 119 0
    (by decide) prime_54 upper_54_303 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_303 : Upper (oddPrimorial 56) 303 119 :=
  upper_step 55 263 303 119 0
    (by decide) prime_55 upper_55_303 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_303 : Upper (oddPrimorial 57) 303 119 :=
  upper_step 56 269 303 119 0
    (by decide) prime_56 upper_56_303 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_303 : Upper (oddPrimorial 58) 303 119 :=
  upper_step 57 271 303 119 0
    (by decide) prime_57 upper_57_303 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_303 : Upper (oddPrimorial 59) 303 119 :=
  upper_step 58 277 303 119 0
    (by decide) prime_58 upper_58_303 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_303 : Upper (oddPrimorial 60) 303 119 :=
  upper_step 59 281 303 119 0
    (by decide) prime_59 upper_59_303 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_303 : Upper (oddPrimorial 61) 303 119 :=
  upper_step 60 283 303 119 0
    (by decide) prime_60 upper_60_303 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_303 : Upper (oddPrimorial 62) 303 119 :=
  upper_step 61 293 303 119 0
    (by decide) prime_61 upper_61_303 (lower_trivial (oddPrimorial 61) 1)

theorem upper_4_729 : Upper (oddPrimorial 4) 729 335 :=
  upper_base 729 47 wheel_upper_99

theorem upper_5_729 : Upper (oddPrimorial 5) 729 306 :=
  upper_step 4 11 729 335 29
    (by decide) prime_4 upper_4_729 lower_4_66

theorem upper_6_729 : Upper (oddPrimorial 6) 729 286 :=
  upper_step 5 13 729 306 20
    (by decide) prime_5 upper_5_729 lower_5_56

theorem upper_7_729 : Upper (oddPrimorial 7) 729 274 :=
  upper_step 6 17 729 286 12
    (by decide) prime_6 upper_6_729 lower_6_42

theorem upper_8_729 : Upper (oddPrimorial 8) 729 265 :=
  upper_step 7 19 729 274 9
    (by decide) prime_7 upper_7_729 lower_7_38

theorem upper_9_729 : Upper (oddPrimorial 9) 729 261 :=
  upper_step 8 23 729 265 4
    (by decide) prime_8 upper_8_729 lower_8_31

theorem upper_10_729 : Upper (oddPrimorial 10) 729 261 :=
  upper_step 9 29 729 261 0
    (by decide) prime_9 upper_9_729 (lower_trivial (oddPrimorial 9) 25)

theorem upper_11_729 : Upper (oddPrimorial 11) 729 261 :=
  upper_step 10 31 729 261 0
    (by decide) prime_10 upper_10_729 (lower_trivial (oddPrimorial 10) 23)

theorem upper_12_729 : Upper (oddPrimorial 12) 729 261 :=
  upper_step 11 37 729 261 0
    (by decide) prime_11 upper_11_729 (lower_trivial (oddPrimorial 11) 19)

theorem upper_13_729 : Upper (oddPrimorial 13) 729 261 :=
  upper_step 12 41 729 261 0
    (by decide) prime_12 upper_12_729 (lower_trivial (oddPrimorial 12) 17)

theorem upper_14_729 : Upper (oddPrimorial 14) 729 261 :=
  upper_step 13 43 729 261 0
    (by decide) prime_13 upper_13_729 (lower_trivial (oddPrimorial 13) 16)

theorem upper_15_729 : Upper (oddPrimorial 15) 729 261 :=
  upper_step 14 47 729 261 0
    (by decide) prime_14 upper_14_729 (lower_trivial (oddPrimorial 14) 15)

theorem upper_16_729 : Upper (oddPrimorial 16) 729 261 :=
  upper_step 15 53 729 261 0
    (by decide) prime_15 upper_15_729 (lower_trivial (oddPrimorial 15) 13)

theorem upper_17_729 : Upper (oddPrimorial 17) 729 261 :=
  upper_step 16 59 729 261 0
    (by decide) prime_16 upper_16_729 (lower_trivial (oddPrimorial 16) 12)

theorem upper_18_729 : Upper (oddPrimorial 18) 729 261 :=
  upper_step 17 61 729 261 0
    (by decide) prime_17 upper_17_729 (lower_trivial (oddPrimorial 17) 11)

theorem upper_19_729 : Upper (oddPrimorial 19) 729 261 :=
  upper_step 18 67 729 261 0
    (by decide) prime_18 upper_18_729 (lower_trivial (oddPrimorial 18) 10)

theorem upper_20_729 : Upper (oddPrimorial 20) 729 261 :=
  upper_step 19 71 729 261 0
    (by decide) prime_19 upper_19_729 (lower_trivial (oddPrimorial 19) 10)

theorem upper_21_729 : Upper (oddPrimorial 21) 729 261 :=
  upper_step 20 73 729 261 0
    (by decide) prime_20 upper_20_729 (lower_trivial (oddPrimorial 20) 9)

theorem upper_22_729 : Upper (oddPrimorial 22) 729 261 :=
  upper_step 21 79 729 261 0
    (by decide) prime_21 upper_21_729 (lower_trivial (oddPrimorial 21) 9)

theorem upper_23_729 : Upper (oddPrimorial 23) 729 261 :=
  upper_step 22 83 729 261 0
    (by decide) prime_22 upper_22_729 (lower_trivial (oddPrimorial 22) 8)

theorem upper_24_729 : Upper (oddPrimorial 24) 729 261 :=
  upper_step 23 89 729 261 0
    (by decide) prime_23 upper_23_729 (lower_trivial (oddPrimorial 23) 8)

theorem upper_25_729 : Upper (oddPrimorial 25) 729 261 :=
  upper_step 24 97 729 261 0
    (by decide) prime_24 upper_24_729 (lower_trivial (oddPrimorial 24) 7)

theorem upper_26_729 : Upper (oddPrimorial 26) 729 261 :=
  upper_step 25 101 729 261 0
    (by decide) prime_25 upper_25_729 (lower_trivial (oddPrimorial 25) 7)

theorem upper_27_729 : Upper (oddPrimorial 27) 729 261 :=
  upper_step 26 103 729 261 0
    (by decide) prime_26 upper_26_729 (lower_trivial (oddPrimorial 26) 7)

theorem upper_28_729 : Upper (oddPrimorial 28) 729 261 :=
  upper_step 27 107 729 261 0
    (by decide) prime_27 upper_27_729 (lower_trivial (oddPrimorial 27) 6)

theorem upper_29_729 : Upper (oddPrimorial 29) 729 261 :=
  upper_step 28 109 729 261 0
    (by decide) prime_28 upper_28_729 (lower_trivial (oddPrimorial 28) 6)

theorem upper_30_729 : Upper (oddPrimorial 30) 729 261 :=
  upper_step 29 113 729 261 0
    (by decide) prime_29 upper_29_729 (lower_trivial (oddPrimorial 29) 6)

theorem upper_31_729 : Upper (oddPrimorial 31) 729 261 :=
  upper_step 30 127 729 261 0
    (by decide) prime_30 upper_30_729 (lower_trivial (oddPrimorial 30) 5)

theorem upper_32_729 : Upper (oddPrimorial 32) 729 261 :=
  upper_step 31 131 729 261 0
    (by decide) prime_31 upper_31_729 (lower_trivial (oddPrimorial 31) 5)

theorem upper_33_729 : Upper (oddPrimorial 33) 729 261 :=
  upper_step 32 137 729 261 0
    (by decide) prime_32 upper_32_729 (lower_trivial (oddPrimorial 32) 5)

theorem upper_34_729 : Upper (oddPrimorial 34) 729 261 :=
  upper_step 33 139 729 261 0
    (by decide) prime_33 upper_33_729 (lower_trivial (oddPrimorial 33) 5)

theorem upper_35_729 : Upper (oddPrimorial 35) 729 261 :=
  upper_step 34 149 729 261 0
    (by decide) prime_34 upper_34_729 (lower_trivial (oddPrimorial 34) 4)

theorem upper_36_729 : Upper (oddPrimorial 36) 729 261 :=
  upper_step 35 151 729 261 0
    (by decide) prime_35 upper_35_729 (lower_trivial (oddPrimorial 35) 4)

theorem upper_37_729 : Upper (oddPrimorial 37) 729 261 :=
  upper_step 36 157 729 261 0
    (by decide) prime_36 upper_36_729 (lower_trivial (oddPrimorial 36) 4)

theorem upper_38_729 : Upper (oddPrimorial 38) 729 261 :=
  upper_step 37 163 729 261 0
    (by decide) prime_37 upper_37_729 (lower_trivial (oddPrimorial 37) 4)

theorem upper_39_729 : Upper (oddPrimorial 39) 729 261 :=
  upper_step 38 167 729 261 0
    (by decide) prime_38 upper_38_729 (lower_trivial (oddPrimorial 38) 4)

theorem upper_40_729 : Upper (oddPrimorial 40) 729 261 :=
  upper_step 39 173 729 261 0
    (by decide) prime_39 upper_39_729 (lower_trivial (oddPrimorial 39) 4)

theorem upper_41_729 : Upper (oddPrimorial 41) 729 261 :=
  upper_step 40 179 729 261 0
    (by decide) prime_40 upper_40_729 (lower_trivial (oddPrimorial 40) 4)

theorem upper_42_729 : Upper (oddPrimorial 42) 729 261 :=
  upper_step 41 181 729 261 0
    (by decide) prime_41 upper_41_729 (lower_trivial (oddPrimorial 41) 4)

theorem upper_43_729 : Upper (oddPrimorial 43) 729 261 :=
  upper_step 42 191 729 261 0
    (by decide) prime_42 upper_42_729 (lower_trivial (oddPrimorial 42) 3)

theorem upper_44_729 : Upper (oddPrimorial 44) 729 261 :=
  upper_step 43 193 729 261 0
    (by decide) prime_43 upper_43_729 (lower_trivial (oddPrimorial 43) 3)

theorem upper_45_729 : Upper (oddPrimorial 45) 729 261 :=
  upper_step 44 197 729 261 0
    (by decide) prime_44 upper_44_729 (lower_trivial (oddPrimorial 44) 3)

theorem upper_46_729 : Upper (oddPrimorial 46) 729 261 :=
  upper_step 45 199 729 261 0
    (by decide) prime_45 upper_45_729 (lower_trivial (oddPrimorial 45) 3)

theorem upper_47_729 : Upper (oddPrimorial 47) 729 261 :=
  upper_step 46 211 729 261 0
    (by decide) prime_46 upper_46_729 (lower_trivial (oddPrimorial 46) 3)

theorem upper_48_729 : Upper (oddPrimorial 48) 729 261 :=
  upper_step 47 223 729 261 0
    (by decide) prime_47 upper_47_729 (lower_trivial (oddPrimorial 47) 3)

theorem upper_49_729 : Upper (oddPrimorial 49) 729 261 :=
  upper_step 48 227 729 261 0
    (by decide) prime_48 upper_48_729 (lower_trivial (oddPrimorial 48) 3)

theorem upper_50_729 : Upper (oddPrimorial 50) 729 261 :=
  upper_step 49 229 729 261 0
    (by decide) prime_49 upper_49_729 (lower_trivial (oddPrimorial 49) 3)

theorem upper_51_729 : Upper (oddPrimorial 51) 729 261 :=
  upper_step 50 233 729 261 0
    (by decide) prime_50 upper_50_729 (lower_trivial (oddPrimorial 50) 3)

theorem upper_52_729 : Upper (oddPrimorial 52) 729 261 :=
  upper_step 51 239 729 261 0
    (by decide) prime_51 upper_51_729 (lower_trivial (oddPrimorial 51) 3)

theorem upper_53_729 : Upper (oddPrimorial 53) 729 261 :=
  upper_step 52 241 729 261 0
    (by decide) prime_52 upper_52_729 (lower_trivial (oddPrimorial 52) 3)

theorem upper_54_729 : Upper (oddPrimorial 54) 729 261 :=
  upper_step 53 251 729 261 0
    (by decide) prime_53 upper_53_729 (lower_trivial (oddPrimorial 53) 2)

theorem upper_55_729 : Upper (oddPrimorial 55) 729 261 :=
  upper_step 54 257 729 261 0
    (by decide) prime_54 upper_54_729 (lower_trivial (oddPrimorial 54) 2)

theorem upper_56_729 : Upper (oddPrimorial 56) 729 261 :=
  upper_step 55 263 729 261 0
    (by decide) prime_55 upper_55_729 (lower_trivial (oddPrimorial 55) 2)

theorem upper_57_729 : Upper (oddPrimorial 57) 729 261 :=
  upper_step 56 269 729 261 0
    (by decide) prime_56 upper_56_729 (lower_trivial (oddPrimorial 56) 2)

theorem upper_58_729 : Upper (oddPrimorial 58) 729 261 :=
  upper_step 57 271 729 261 0
    (by decide) prime_57 upper_57_729 (lower_trivial (oddPrimorial 57) 2)

theorem upper_59_729 : Upper (oddPrimorial 59) 729 261 :=
  upper_step 58 277 729 261 0
    (by decide) prime_58 upper_58_729 (lower_trivial (oddPrimorial 58) 2)

theorem upper_60_729 : Upper (oddPrimorial 60) 729 261 :=
  upper_step 59 281 729 261 0
    (by decide) prime_59 upper_59_729 (lower_trivial (oddPrimorial 59) 2)

theorem upper_61_729 : Upper (oddPrimorial 61) 729 261 :=
  upper_step 60 283 729 261 0
    (by decide) prime_60 upper_60_729 (lower_trivial (oddPrimorial 60) 2)

theorem upper_62_729 : Upper (oddPrimorial 62) 729 261 :=
  upper_step 61 293 729 261 0
    (by decide) prime_61 upper_61_729 (lower_trivial (oddPrimorial 61) 2)

theorem upper_4_296 : Upper (oddPrimorial 4) 296 137 :=
  upper_base 296 41 wheel_upper_86

theorem upper_5_296 : Upper (oddPrimorial 5) 296 127 :=
  upper_step 4 11 296 137 10
    (by decide) prime_4 upper_4_296 lower_4_26

theorem upper_6_296 : Upper (oddPrimorial 6) 296 120 :=
  upper_step 5 13 296 127 7
    (by decide) prime_5 upper_5_296 lower_5_22

theorem upper_7_296 : Upper (oddPrimorial 7) 296 118 :=
  upper_step 6 17 296 120 2
    (by decide) prime_6 upper_6_296 lower_6_17

theorem upper_8_296 : Upper (oddPrimorial 8) 296 117 :=
  upper_step 7 19 296 118 1
    (by decide) prime_7 upper_7_296 lower_7_15

theorem upper_9_296 : Upper (oddPrimorial 9) 296 117 :=
  upper_step 8 23 296 117 0
    (by decide) prime_8 upper_8_296 (lower_trivial (oddPrimorial 8) 12)

theorem upper_10_296 : Upper (oddPrimorial 10) 296 117 :=
  upper_step 9 29 296 117 0
    (by decide) prime_9 upper_9_296 (lower_trivial (oddPrimorial 9) 10)

theorem upper_11_296 : Upper (oddPrimorial 11) 296 117 :=
  upper_step 10 31 296 117 0
    (by decide) prime_10 upper_10_296 (lower_trivial (oddPrimorial 10) 9)

theorem upper_12_296 : Upper (oddPrimorial 12) 296 117 :=
  upper_step 11 37 296 117 0
    (by decide) prime_11 upper_11_296 (lower_trivial (oddPrimorial 11) 8)

theorem upper_13_296 : Upper (oddPrimorial 13) 296 117 :=
  upper_step 12 41 296 117 0
    (by decide) prime_12 upper_12_296 (lower_trivial (oddPrimorial 12) 7)

theorem upper_14_296 : Upper (oddPrimorial 14) 296 117 :=
  upper_step 13 43 296 117 0
    (by decide) prime_13 upper_13_296 (lower_trivial (oddPrimorial 13) 6)

theorem upper_15_296 : Upper (oddPrimorial 15) 296 117 :=
  upper_step 14 47 296 117 0
    (by decide) prime_14 upper_14_296 (lower_trivial (oddPrimorial 14) 6)

theorem upper_16_296 : Upper (oddPrimorial 16) 296 117 :=
  upper_step 15 53 296 117 0
    (by decide) prime_15 upper_15_296 (lower_trivial (oddPrimorial 15) 5)

theorem upper_17_296 : Upper (oddPrimorial 17) 296 117 :=
  upper_step 16 59 296 117 0
    (by decide) prime_16 upper_16_296 (lower_trivial (oddPrimorial 16) 5)

theorem upper_18_296 : Upper (oddPrimorial 18) 296 117 :=
  upper_step 17 61 296 117 0
    (by decide) prime_17 upper_17_296 (lower_trivial (oddPrimorial 17) 4)

theorem upper_19_296 : Upper (oddPrimorial 19) 296 117 :=
  upper_step 18 67 296 117 0
    (by decide) prime_18 upper_18_296 (lower_trivial (oddPrimorial 18) 4)

theorem upper_20_296 : Upper (oddPrimorial 20) 296 117 :=
  upper_step 19 71 296 117 0
    (by decide) prime_19 upper_19_296 (lower_trivial (oddPrimorial 19) 4)

theorem upper_21_296 : Upper (oddPrimorial 21) 296 117 :=
  upper_step 20 73 296 117 0
    (by decide) prime_20 upper_20_296 (lower_trivial (oddPrimorial 20) 4)

theorem upper_22_296 : Upper (oddPrimorial 22) 296 117 :=
  upper_step 21 79 296 117 0
    (by decide) prime_21 upper_21_296 (lower_trivial (oddPrimorial 21) 3)

theorem upper_23_296 : Upper (oddPrimorial 23) 296 117 :=
  upper_step 22 83 296 117 0
    (by decide) prime_22 upper_22_296 (lower_trivial (oddPrimorial 22) 3)

theorem upper_24_296 : Upper (oddPrimorial 24) 296 117 :=
  upper_step 23 89 296 117 0
    (by decide) prime_23 upper_23_296 (lower_trivial (oddPrimorial 23) 3)

theorem upper_25_296 : Upper (oddPrimorial 25) 296 117 :=
  upper_step 24 97 296 117 0
    (by decide) prime_24 upper_24_296 (lower_trivial (oddPrimorial 24) 3)

theorem upper_26_296 : Upper (oddPrimorial 26) 296 117 :=
  upper_step 25 101 296 117 0
    (by decide) prime_25 upper_25_296 (lower_trivial (oddPrimorial 25) 2)

theorem upper_27_296 : Upper (oddPrimorial 27) 296 117 :=
  upper_step 26 103 296 117 0
    (by decide) prime_26 upper_26_296 (lower_trivial (oddPrimorial 26) 2)

theorem upper_28_296 : Upper (oddPrimorial 28) 296 117 :=
  upper_step 27 107 296 117 0
    (by decide) prime_27 upper_27_296 (lower_trivial (oddPrimorial 27) 2)

theorem upper_29_296 : Upper (oddPrimorial 29) 296 117 :=
  upper_step 28 109 296 117 0
    (by decide) prime_28 upper_28_296 (lower_trivial (oddPrimorial 28) 2)

theorem upper_30_296 : Upper (oddPrimorial 30) 296 117 :=
  upper_step 29 113 296 117 0
    (by decide) prime_29 upper_29_296 (lower_trivial (oddPrimorial 29) 2)

theorem upper_31_296 : Upper (oddPrimorial 31) 296 117 :=
  upper_step 30 127 296 117 0
    (by decide) prime_30 upper_30_296 (lower_trivial (oddPrimorial 30) 2)

theorem upper_32_296 : Upper (oddPrimorial 32) 296 117 :=
  upper_step 31 131 296 117 0
    (by decide) prime_31 upper_31_296 (lower_trivial (oddPrimorial 31) 2)

theorem upper_33_296 : Upper (oddPrimorial 33) 296 117 :=
  upper_step 32 137 296 117 0
    (by decide) prime_32 upper_32_296 (lower_trivial (oddPrimorial 32) 2)

theorem upper_34_296 : Upper (oddPrimorial 34) 296 117 :=
  upper_step 33 139 296 117 0
    (by decide) prime_33 upper_33_296 (lower_trivial (oddPrimorial 33) 2)

theorem upper_35_296 : Upper (oddPrimorial 35) 296 117 :=
  upper_step 34 149 296 117 0
    (by decide) prime_34 upper_34_296 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_296 : Upper (oddPrimorial 36) 296 117 :=
  upper_step 35 151 296 117 0
    (by decide) prime_35 upper_35_296 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_296 : Upper (oddPrimorial 37) 296 117 :=
  upper_step 36 157 296 117 0
    (by decide) prime_36 upper_36_296 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_296 : Upper (oddPrimorial 38) 296 117 :=
  upper_step 37 163 296 117 0
    (by decide) prime_37 upper_37_296 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_296 : Upper (oddPrimorial 39) 296 117 :=
  upper_step 38 167 296 117 0
    (by decide) prime_38 upper_38_296 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_296 : Upper (oddPrimorial 40) 296 117 :=
  upper_step 39 173 296 117 0
    (by decide) prime_39 upper_39_296 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_296 : Upper (oddPrimorial 41) 296 117 :=
  upper_step 40 179 296 117 0
    (by decide) prime_40 upper_40_296 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_296 : Upper (oddPrimorial 42) 296 117 :=
  upper_step 41 181 296 117 0
    (by decide) prime_41 upper_41_296 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_296 : Upper (oddPrimorial 43) 296 117 :=
  upper_step 42 191 296 117 0
    (by decide) prime_42 upper_42_296 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_296 : Upper (oddPrimorial 44) 296 117 :=
  upper_step 43 193 296 117 0
    (by decide) prime_43 upper_43_296 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_296 : Upper (oddPrimorial 45) 296 117 :=
  upper_step 44 197 296 117 0
    (by decide) prime_44 upper_44_296 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_296 : Upper (oddPrimorial 46) 296 117 :=
  upper_step 45 199 296 117 0
    (by decide) prime_45 upper_45_296 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_296 : Upper (oddPrimorial 47) 296 117 :=
  upper_step 46 211 296 117 0
    (by decide) prime_46 upper_46_296 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_296 : Upper (oddPrimorial 48) 296 117 :=
  upper_step 47 223 296 117 0
    (by decide) prime_47 upper_47_296 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_296 : Upper (oddPrimorial 49) 296 117 :=
  upper_step 48 227 296 117 0
    (by decide) prime_48 upper_48_296 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_296 : Upper (oddPrimorial 50) 296 117 :=
  upper_step 49 229 296 117 0
    (by decide) prime_49 upper_49_296 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_296 : Upper (oddPrimorial 51) 296 117 :=
  upper_step 50 233 296 117 0
    (by decide) prime_50 upper_50_296 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_296 : Upper (oddPrimorial 52) 296 117 :=
  upper_step 51 239 296 117 0
    (by decide) prime_51 upper_51_296 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_296 : Upper (oddPrimorial 53) 296 117 :=
  upper_step 52 241 296 117 0
    (by decide) prime_52 upper_52_296 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_296 : Upper (oddPrimorial 54) 296 117 :=
  upper_step 53 251 296 117 0
    (by decide) prime_53 upper_53_296 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_296 : Upper (oddPrimorial 55) 296 117 :=
  upper_step 54 257 296 117 0
    (by decide) prime_54 upper_54_296 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_296 : Upper (oddPrimorial 56) 296 117 :=
  upper_step 55 263 296 117 0
    (by decide) prime_55 upper_55_296 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_296 : Upper (oddPrimorial 57) 296 117 :=
  upper_step 56 269 296 117 0
    (by decide) prime_56 upper_56_296 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_296 : Upper (oddPrimorial 58) 296 117 :=
  upper_step 57 271 296 117 0
    (by decide) prime_57 upper_57_296 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_296 : Upper (oddPrimorial 59) 296 117 :=
  upper_step 58 277 296 117 0
    (by decide) prime_58 upper_58_296 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_296 : Upper (oddPrimorial 60) 296 117 :=
  upper_step 59 281 296 117 0
    (by decide) prime_59 upper_59_296 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_296 : Upper (oddPrimorial 61) 296 117 :=
  upper_step 60 283 296 117 0
    (by decide) prime_60 upper_60_296 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_296 : Upper (oddPrimorial 62) 296 117 :=
  upper_step 61 293 296 117 0
    (by decide) prime_61 upper_61_296 (lower_trivial (oddPrimorial 61) 1)

theorem upper_4_791 : Upper (oddPrimorial 4) 791 363 :=
  upper_base 791 27 wheel_upper_56

theorem upper_5_791 : Upper (oddPrimorial 5) 791 332 :=
  upper_step 4 11 791 363 31
    (by decide) prime_4 upper_4_791 lower_4_71

theorem upper_6_791 : Upper (oddPrimorial 6) 791 310 :=
  upper_step 5 13 791 332 22
    (by decide) prime_5 upper_5_791 lower_5_60

theorem upper_7_791 : Upper (oddPrimorial 7) 791 298 :=
  upper_step 6 17 791 310 12
    (by decide) prime_6 upper_6_791 lower_6_46

theorem upper_8_791 : Upper (oddPrimorial 8) 791 289 :=
  upper_step 7 19 791 298 9
    (by decide) prime_7 upper_7_791 lower_7_41

theorem upper_9_791 : Upper (oddPrimorial 9) 791 284 :=
  upper_step 8 23 791 289 5
    (by decide) prime_8 upper_8_791 lower_8_34

theorem upper_10_791 : Upper (oddPrimorial 10) 791 283 :=
  upper_step 9 29 791 284 1
    (by decide) prime_9 upper_9_791 lower_9_27

theorem upper_11_791 : Upper (oddPrimorial 11) 791 283 :=
  upper_step 10 31 791 283 0
    (by decide) prime_10 upper_10_791 (lower_trivial (oddPrimorial 10) 25)

theorem upper_12_791 : Upper (oddPrimorial 12) 791 283 :=
  upper_step 11 37 791 283 0
    (by decide) prime_11 upper_11_791 (lower_trivial (oddPrimorial 11) 21)

theorem upper_13_791 : Upper (oddPrimorial 13) 791 283 :=
  upper_step 12 41 791 283 0
    (by decide) prime_12 upper_12_791 (lower_trivial (oddPrimorial 12) 19)

theorem upper_14_791 : Upper (oddPrimorial 14) 791 283 :=
  upper_step 13 43 791 283 0
    (by decide) prime_13 upper_13_791 (lower_trivial (oddPrimorial 13) 18)

theorem upper_15_791 : Upper (oddPrimorial 15) 791 283 :=
  upper_step 14 47 791 283 0
    (by decide) prime_14 upper_14_791 (lower_trivial (oddPrimorial 14) 16)

theorem upper_16_791 : Upper (oddPrimorial 16) 791 283 :=
  upper_step 15 53 791 283 0
    (by decide) prime_15 upper_15_791 (lower_trivial (oddPrimorial 15) 14)

theorem upper_17_791 : Upper (oddPrimorial 17) 791 283 :=
  upper_step 16 59 791 283 0
    (by decide) prime_16 upper_16_791 (lower_trivial (oddPrimorial 16) 13)

theorem upper_18_791 : Upper (oddPrimorial 18) 791 283 :=
  upper_step 17 61 791 283 0
    (by decide) prime_17 upper_17_791 (lower_trivial (oddPrimorial 17) 12)

theorem upper_19_791 : Upper (oddPrimorial 19) 791 283 :=
  upper_step 18 67 791 283 0
    (by decide) prime_18 upper_18_791 (lower_trivial (oddPrimorial 18) 11)

theorem upper_20_791 : Upper (oddPrimorial 20) 791 283 :=
  upper_step 19 71 791 283 0
    (by decide) prime_19 upper_19_791 (lower_trivial (oddPrimorial 19) 11)

theorem upper_21_791 : Upper (oddPrimorial 21) 791 283 :=
  upper_step 20 73 791 283 0
    (by decide) prime_20 upper_20_791 (lower_trivial (oddPrimorial 20) 10)

theorem upper_22_791 : Upper (oddPrimorial 22) 791 283 :=
  upper_step 21 79 791 283 0
    (by decide) prime_21 upper_21_791 (lower_trivial (oddPrimorial 21) 10)

theorem upper_23_791 : Upper (oddPrimorial 23) 791 283 :=
  upper_step 22 83 791 283 0
    (by decide) prime_22 upper_22_791 (lower_trivial (oddPrimorial 22) 9)

theorem upper_24_791 : Upper (oddPrimorial 24) 791 283 :=
  upper_step 23 89 791 283 0
    (by decide) prime_23 upper_23_791 (lower_trivial (oddPrimorial 23) 8)

theorem upper_25_791 : Upper (oddPrimorial 25) 791 283 :=
  upper_step 24 97 791 283 0
    (by decide) prime_24 upper_24_791 (lower_trivial (oddPrimorial 24) 8)

theorem upper_26_791 : Upper (oddPrimorial 26) 791 283 :=
  upper_step 25 101 791 283 0
    (by decide) prime_25 upper_25_791 (lower_trivial (oddPrimorial 25) 7)

theorem upper_27_791 : Upper (oddPrimorial 27) 791 283 :=
  upper_step 26 103 791 283 0
    (by decide) prime_26 upper_26_791 (lower_trivial (oddPrimorial 26) 7)

theorem upper_28_791 : Upper (oddPrimorial 28) 791 283 :=
  upper_step 27 107 791 283 0
    (by decide) prime_27 upper_27_791 (lower_trivial (oddPrimorial 27) 7)

theorem upper_29_791 : Upper (oddPrimorial 29) 791 283 :=
  upper_step 28 109 791 283 0
    (by decide) prime_28 upper_28_791 (lower_trivial (oddPrimorial 28) 7)

theorem upper_30_791 : Upper (oddPrimorial 30) 791 283 :=
  upper_step 29 113 791 283 0
    (by decide) prime_29 upper_29_791 (lower_trivial (oddPrimorial 29) 7)

theorem upper_31_791 : Upper (oddPrimorial 31) 791 283 :=
  upper_step 30 127 791 283 0
    (by decide) prime_30 upper_30_791 (lower_trivial (oddPrimorial 30) 6)

theorem upper_32_791 : Upper (oddPrimorial 32) 791 283 :=
  upper_step 31 131 791 283 0
    (by decide) prime_31 upper_31_791 (lower_trivial (oddPrimorial 31) 6)

theorem upper_33_791 : Upper (oddPrimorial 33) 791 283 :=
  upper_step 32 137 791 283 0
    (by decide) prime_32 upper_32_791 (lower_trivial (oddPrimorial 32) 5)

theorem upper_34_791 : Upper (oddPrimorial 34) 791 283 :=
  upper_step 33 139 791 283 0
    (by decide) prime_33 upper_33_791 (lower_trivial (oddPrimorial 33) 5)

theorem upper_35_791 : Upper (oddPrimorial 35) 791 283 :=
  upper_step 34 149 791 283 0
    (by decide) prime_34 upper_34_791 (lower_trivial (oddPrimorial 34) 5)

theorem upper_36_791 : Upper (oddPrimorial 36) 791 283 :=
  upper_step 35 151 791 283 0
    (by decide) prime_35 upper_35_791 (lower_trivial (oddPrimorial 35) 5)

theorem upper_37_791 : Upper (oddPrimorial 37) 791 283 :=
  upper_step 36 157 791 283 0
    (by decide) prime_36 upper_36_791 (lower_trivial (oddPrimorial 36) 5)

theorem upper_38_791 : Upper (oddPrimorial 38) 791 283 :=
  upper_step 37 163 791 283 0
    (by decide) prime_37 upper_37_791 (lower_trivial (oddPrimorial 37) 4)

theorem upper_39_791 : Upper (oddPrimorial 39) 791 283 :=
  upper_step 38 167 791 283 0
    (by decide) prime_38 upper_38_791 (lower_trivial (oddPrimorial 38) 4)

theorem upper_40_791 : Upper (oddPrimorial 40) 791 283 :=
  upper_step 39 173 791 283 0
    (by decide) prime_39 upper_39_791 (lower_trivial (oddPrimorial 39) 4)

theorem upper_41_791 : Upper (oddPrimorial 41) 791 283 :=
  upper_step 40 179 791 283 0
    (by decide) prime_40 upper_40_791 (lower_trivial (oddPrimorial 40) 4)

theorem upper_42_791 : Upper (oddPrimorial 42) 791 283 :=
  upper_step 41 181 791 283 0
    (by decide) prime_41 upper_41_791 (lower_trivial (oddPrimorial 41) 4)

theorem upper_43_791 : Upper (oddPrimorial 43) 791 283 :=
  upper_step 42 191 791 283 0
    (by decide) prime_42 upper_42_791 (lower_trivial (oddPrimorial 42) 4)

theorem upper_44_791 : Upper (oddPrimorial 44) 791 283 :=
  upper_step 43 193 791 283 0
    (by decide) prime_43 upper_43_791 (lower_trivial (oddPrimorial 43) 4)

theorem upper_45_791 : Upper (oddPrimorial 45) 791 283 :=
  upper_step 44 197 791 283 0
    (by decide) prime_44 upper_44_791 (lower_trivial (oddPrimorial 44) 4)

theorem upper_46_791 : Upper (oddPrimorial 46) 791 283 :=
  upper_step 45 199 791 283 0
    (by decide) prime_45 upper_45_791 (lower_trivial (oddPrimorial 45) 3)

theorem upper_47_791 : Upper (oddPrimorial 47) 791 283 :=
  upper_step 46 211 791 283 0
    (by decide) prime_46 upper_46_791 (lower_trivial (oddPrimorial 46) 3)

theorem upper_48_791 : Upper (oddPrimorial 48) 791 283 :=
  upper_step 47 223 791 283 0
    (by decide) prime_47 upper_47_791 (lower_trivial (oddPrimorial 47) 3)

theorem upper_49_791 : Upper (oddPrimorial 49) 791 283 :=
  upper_step 48 227 791 283 0
    (by decide) prime_48 upper_48_791 (lower_trivial (oddPrimorial 48) 3)

theorem upper_50_791 : Upper (oddPrimorial 50) 791 283 :=
  upper_step 49 229 791 283 0
    (by decide) prime_49 upper_49_791 (lower_trivial (oddPrimorial 49) 3)

theorem upper_51_791 : Upper (oddPrimorial 51) 791 283 :=
  upper_step 50 233 791 283 0
    (by decide) prime_50 upper_50_791 (lower_trivial (oddPrimorial 50) 3)

theorem upper_52_791 : Upper (oddPrimorial 52) 791 283 :=
  upper_step 51 239 791 283 0
    (by decide) prime_51 upper_51_791 (lower_trivial (oddPrimorial 51) 3)

theorem upper_53_791 : Upper (oddPrimorial 53) 791 283 :=
  upper_step 52 241 791 283 0
    (by decide) prime_52 upper_52_791 (lower_trivial (oddPrimorial 52) 3)

theorem upper_54_791 : Upper (oddPrimorial 54) 791 283 :=
  upper_step 53 251 791 283 0
    (by decide) prime_53 upper_53_791 (lower_trivial (oddPrimorial 53) 3)

theorem upper_55_791 : Upper (oddPrimorial 55) 791 283 :=
  upper_step 54 257 791 283 0
    (by decide) prime_54 upper_54_791 (lower_trivial (oddPrimorial 54) 3)

theorem upper_56_791 : Upper (oddPrimorial 56) 791 283 :=
  upper_step 55 263 791 283 0
    (by decide) prime_55 upper_55_791 (lower_trivial (oddPrimorial 55) 3)

theorem upper_57_791 : Upper (oddPrimorial 57) 791 283 :=
  upper_step 56 269 791 283 0
    (by decide) prime_56 upper_56_791 (lower_trivial (oddPrimorial 56) 2)

theorem upper_58_791 : Upper (oddPrimorial 58) 791 283 :=
  upper_step 57 271 791 283 0
    (by decide) prime_57 upper_57_791 (lower_trivial (oddPrimorial 57) 2)

theorem upper_59_791 : Upper (oddPrimorial 59) 791 283 :=
  upper_step 58 277 791 283 0
    (by decide) prime_58 upper_58_791 (lower_trivial (oddPrimorial 58) 2)

theorem upper_60_791 : Upper (oddPrimorial 60) 791 283 :=
  upper_step 59 281 791 283 0
    (by decide) prime_59 upper_59_791 (lower_trivial (oddPrimorial 59) 2)

theorem upper_4_796 : Upper (oddPrimorial 4) 796 366 :=
  upper_base 796 30 wheel_upper_61

theorem upper_5_796 : Upper (oddPrimorial 5) 796 335 :=
  upper_step 4 11 796 366 31
    (by decide) prime_4 upper_4_796 lower_4_72

theorem upper_6_796 : Upper (oddPrimorial 6) 796 313 :=
  upper_step 5 13 796 335 22
    (by decide) prime_5 upper_5_796 lower_5_61

theorem upper_7_796 : Upper (oddPrimorial 7) 796 301 :=
  upper_step 6 17 796 313 12
    (by decide) prime_6 upper_6_796 lower_6_46

theorem upper_8_796 : Upper (oddPrimorial 8) 796 292 :=
  upper_step 7 19 796 301 9
    (by decide) prime_7 upper_7_796 lower_7_41

theorem upper_9_796 : Upper (oddPrimorial 9) 796 287 :=
  upper_step 8 23 796 292 5
    (by decide) prime_8 upper_8_796 lower_8_34

theorem upper_10_796 : Upper (oddPrimorial 10) 796 286 :=
  upper_step 9 29 796 287 1
    (by decide) prime_9 upper_9_796 lower_9_27

theorem upper_11_796 : Upper (oddPrimorial 11) 796 286 :=
  upper_step 10 31 796 286 0
    (by decide) prime_10 upper_10_796 (lower_trivial (oddPrimorial 10) 25)

theorem upper_12_796 : Upper (oddPrimorial 12) 796 286 :=
  upper_step 11 37 796 286 0
    (by decide) prime_11 upper_11_796 (lower_trivial (oddPrimorial 11) 21)

theorem upper_13_796 : Upper (oddPrimorial 13) 796 286 :=
  upper_step 12 41 796 286 0
    (by decide) prime_12 upper_12_796 (lower_trivial (oddPrimorial 12) 19)

theorem upper_14_796 : Upper (oddPrimorial 14) 796 286 :=
  upper_step 13 43 796 286 0
    (by decide) prime_13 upper_13_796 (lower_trivial (oddPrimorial 13) 18)

theorem upper_15_796 : Upper (oddPrimorial 15) 796 286 :=
  upper_step 14 47 796 286 0
    (by decide) prime_14 upper_14_796 (lower_trivial (oddPrimorial 14) 16)

theorem upper_16_796 : Upper (oddPrimorial 16) 796 286 :=
  upper_step 15 53 796 286 0
    (by decide) prime_15 upper_15_796 (lower_trivial (oddPrimorial 15) 15)

theorem upper_17_796 : Upper (oddPrimorial 17) 796 286 :=
  upper_step 16 59 796 286 0
    (by decide) prime_16 upper_16_796 (lower_trivial (oddPrimorial 16) 13)

theorem upper_18_796 : Upper (oddPrimorial 18) 796 286 :=
  upper_step 17 61 796 286 0
    (by decide) prime_17 upper_17_796 (lower_trivial (oddPrimorial 17) 13)

theorem upper_19_796 : Upper (oddPrimorial 19) 796 286 :=
  upper_step 18 67 796 286 0
    (by decide) prime_18 upper_18_796 (lower_trivial (oddPrimorial 18) 11)

theorem upper_20_796 : Upper (oddPrimorial 20) 796 286 :=
  upper_step 19 71 796 286 0
    (by decide) prime_19 upper_19_796 (lower_trivial (oddPrimorial 19) 11)

theorem upper_21_796 : Upper (oddPrimorial 21) 796 286 :=
  upper_step 20 73 796 286 0
    (by decide) prime_20 upper_20_796 (lower_trivial (oddPrimorial 20) 10)

theorem upper_22_796 : Upper (oddPrimorial 22) 796 286 :=
  upper_step 21 79 796 286 0
    (by decide) prime_21 upper_21_796 (lower_trivial (oddPrimorial 21) 10)

theorem upper_23_796 : Upper (oddPrimorial 23) 796 286 :=
  upper_step 22 83 796 286 0
    (by decide) prime_22 upper_22_796 (lower_trivial (oddPrimorial 22) 9)

theorem upper_24_796 : Upper (oddPrimorial 24) 796 286 :=
  upper_step 23 89 796 286 0
    (by decide) prime_23 upper_23_796 (lower_trivial (oddPrimorial 23) 8)

theorem upper_25_796 : Upper (oddPrimorial 25) 796 286 :=
  upper_step 24 97 796 286 0
    (by decide) prime_24 upper_24_796 (lower_trivial (oddPrimorial 24) 8)

theorem upper_26_796 : Upper (oddPrimorial 26) 796 286 :=
  upper_step 25 101 796 286 0
    (by decide) prime_25 upper_25_796 (lower_trivial (oddPrimorial 25) 7)

theorem upper_27_796 : Upper (oddPrimorial 27) 796 286 :=
  upper_step 26 103 796 286 0
    (by decide) prime_26 upper_26_796 (lower_trivial (oddPrimorial 26) 7)

theorem upper_28_796 : Upper (oddPrimorial 28) 796 286 :=
  upper_step 27 107 796 286 0
    (by decide) prime_27 upper_27_796 (lower_trivial (oddPrimorial 27) 7)

theorem upper_29_796 : Upper (oddPrimorial 29) 796 286 :=
  upper_step 28 109 796 286 0
    (by decide) prime_28 upper_28_796 (lower_trivial (oddPrimorial 28) 7)

theorem upper_30_796 : Upper (oddPrimorial 30) 796 286 :=
  upper_step 29 113 796 286 0
    (by decide) prime_29 upper_29_796 (lower_trivial (oddPrimorial 29) 7)

theorem upper_31_796 : Upper (oddPrimorial 31) 796 286 :=
  upper_step 30 127 796 286 0
    (by decide) prime_30 upper_30_796 (lower_trivial (oddPrimorial 30) 6)

theorem upper_32_796 : Upper (oddPrimorial 32) 796 286 :=
  upper_step 31 131 796 286 0
    (by decide) prime_31 upper_31_796 (lower_trivial (oddPrimorial 31) 6)

theorem upper_33_796 : Upper (oddPrimorial 33) 796 286 :=
  upper_step 32 137 796 286 0
    (by decide) prime_32 upper_32_796 (lower_trivial (oddPrimorial 32) 5)

theorem upper_34_796 : Upper (oddPrimorial 34) 796 286 :=
  upper_step 33 139 796 286 0
    (by decide) prime_33 upper_33_796 (lower_trivial (oddPrimorial 33) 5)

theorem upper_35_796 : Upper (oddPrimorial 35) 796 286 :=
  upper_step 34 149 796 286 0
    (by decide) prime_34 upper_34_796 (lower_trivial (oddPrimorial 34) 5)

theorem upper_36_796 : Upper (oddPrimorial 36) 796 286 :=
  upper_step 35 151 796 286 0
    (by decide) prime_35 upper_35_796 (lower_trivial (oddPrimorial 35) 5)

theorem upper_37_796 : Upper (oddPrimorial 37) 796 286 :=
  upper_step 36 157 796 286 0
    (by decide) prime_36 upper_36_796 (lower_trivial (oddPrimorial 36) 5)

theorem upper_38_796 : Upper (oddPrimorial 38) 796 286 :=
  upper_step 37 163 796 286 0
    (by decide) prime_37 upper_37_796 (lower_trivial (oddPrimorial 37) 4)

theorem upper_39_796 : Upper (oddPrimorial 39) 796 286 :=
  upper_step 38 167 796 286 0
    (by decide) prime_38 upper_38_796 (lower_trivial (oddPrimorial 38) 4)

theorem upper_40_796 : Upper (oddPrimorial 40) 796 286 :=
  upper_step 39 173 796 286 0
    (by decide) prime_39 upper_39_796 (lower_trivial (oddPrimorial 39) 4)

theorem upper_41_796 : Upper (oddPrimorial 41) 796 286 :=
  upper_step 40 179 796 286 0
    (by decide) prime_40 upper_40_796 (lower_trivial (oddPrimorial 40) 4)

theorem upper_42_796 : Upper (oddPrimorial 42) 796 286 :=
  upper_step 41 181 796 286 0
    (by decide) prime_41 upper_41_796 (lower_trivial (oddPrimorial 41) 4)

theorem upper_43_796 : Upper (oddPrimorial 43) 796 286 :=
  upper_step 42 191 796 286 0
    (by decide) prime_42 upper_42_796 (lower_trivial (oddPrimorial 42) 4)

theorem upper_44_796 : Upper (oddPrimorial 44) 796 286 :=
  upper_step 43 193 796 286 0
    (by decide) prime_43 upper_43_796 (lower_trivial (oddPrimorial 43) 4)

theorem upper_45_796 : Upper (oddPrimorial 45) 796 286 :=
  upper_step 44 197 796 286 0
    (by decide) prime_44 upper_44_796 (lower_trivial (oddPrimorial 44) 4)

theorem upper_46_796 : Upper (oddPrimorial 46) 796 286 :=
  upper_step 45 199 796 286 0
    (by decide) prime_45 upper_45_796 (lower_trivial (oddPrimorial 45) 4)

theorem upper_47_796 : Upper (oddPrimorial 47) 796 286 :=
  upper_step 46 211 796 286 0
    (by decide) prime_46 upper_46_796 (lower_trivial (oddPrimorial 46) 3)

theorem upper_48_796 : Upper (oddPrimorial 48) 796 286 :=
  upper_step 47 223 796 286 0
    (by decide) prime_47 upper_47_796 (lower_trivial (oddPrimorial 47) 3)

theorem upper_49_796 : Upper (oddPrimorial 49) 796 286 :=
  upper_step 48 227 796 286 0
    (by decide) prime_48 upper_48_796 (lower_trivial (oddPrimorial 48) 3)

theorem upper_50_796 : Upper (oddPrimorial 50) 796 286 :=
  upper_step 49 229 796 286 0
    (by decide) prime_49 upper_49_796 (lower_trivial (oddPrimorial 49) 3)

theorem upper_51_796 : Upper (oddPrimorial 51) 796 286 :=
  upper_step 50 233 796 286 0
    (by decide) prime_50 upper_50_796 (lower_trivial (oddPrimorial 50) 3)

theorem upper_52_796 : Upper (oddPrimorial 52) 796 286 :=
  upper_step 51 239 796 286 0
    (by decide) prime_51 upper_51_796 (lower_trivial (oddPrimorial 51) 3)

theorem upper_53_796 : Upper (oddPrimorial 53) 796 286 :=
  upper_step 52 241 796 286 0
    (by decide) prime_52 upper_52_796 (lower_trivial (oddPrimorial 52) 3)

theorem upper_54_796 : Upper (oddPrimorial 54) 796 286 :=
  upper_step 53 251 796 286 0
    (by decide) prime_53 upper_53_796 (lower_trivial (oddPrimorial 53) 3)

theorem upper_55_796 : Upper (oddPrimorial 55) 796 286 :=
  upper_step 54 257 796 286 0
    (by decide) prime_54 upper_54_796 (lower_trivial (oddPrimorial 54) 3)

theorem upper_56_796 : Upper (oddPrimorial 56) 796 286 :=
  upper_step 55 263 796 286 0
    (by decide) prime_55 upper_55_796 (lower_trivial (oddPrimorial 55) 3)

theorem upper_57_796 : Upper (oddPrimorial 57) 796 286 :=
  upper_step 56 269 796 286 0
    (by decide) prime_56 upper_56_796 (lower_trivial (oddPrimorial 56) 2)

theorem upper_58_796 : Upper (oddPrimorial 58) 796 286 :=
  upper_step 57 271 796 286 0
    (by decide) prime_57 upper_57_796 (lower_trivial (oddPrimorial 57) 2)

theorem upper_59_796 : Upper (oddPrimorial 59) 796 286 :=
  upper_step 58 277 796 286 0
    (by decide) prime_58 upper_58_796 (lower_trivial (oddPrimorial 58) 2)

theorem upper_4_826 : Upper (oddPrimorial 4) 826 379 :=
  upper_base 826 43 wheel_upper_91

theorem upper_5_826 : Upper (oddPrimorial 5) 826 346 :=
  upper_step 4 11 826 379 33
    (by decide) prime_4 upper_4_826 lower_4_75

theorem upper_6_826 : Upper (oddPrimorial 6) 826 322 :=
  upper_step 5 13 826 346 24
    (by decide) prime_5 upper_5_826 lower_5_63

theorem upper_7_826 : Upper (oddPrimorial 7) 826 308 :=
  upper_step 6 17 826 322 14
    (by decide) prime_6 upper_6_826 lower_6_48

theorem upper_8_826 : Upper (oddPrimorial 8) 826 298 :=
  upper_step 7 19 826 308 10
    (by decide) prime_7 upper_7_826 lower_7_43

theorem upper_9_826 : Upper (oddPrimorial 9) 826 292 :=
  upper_step 8 23 826 298 6
    (by decide) prime_8 upper_8_826 lower_8_35

theorem upper_10_826 : Upper (oddPrimorial 10) 826 291 :=
  upper_step 9 29 826 292 1
    (by decide) prime_9 upper_9_826 lower_9_28

theorem upper_11_826 : Upper (oddPrimorial 11) 826 291 :=
  upper_step 10 31 826 291 0
    (by decide) prime_10 upper_10_826 (lower_trivial (oddPrimorial 10) 26)

theorem upper_12_826 : Upper (oddPrimorial 12) 826 291 :=
  upper_step 11 37 826 291 0
    (by decide) prime_11 upper_11_826 (lower_trivial (oddPrimorial 11) 22)

theorem upper_13_826 : Upper (oddPrimorial 13) 826 291 :=
  upper_step 12 41 826 291 0
    (by decide) prime_12 upper_12_826 (lower_trivial (oddPrimorial 12) 20)

theorem upper_14_826 : Upper (oddPrimorial 14) 826 291 :=
  upper_step 13 43 826 291 0
    (by decide) prime_13 upper_13_826 (lower_trivial (oddPrimorial 13) 19)

theorem upper_15_826 : Upper (oddPrimorial 15) 826 291 :=
  upper_step 14 47 826 291 0
    (by decide) prime_14 upper_14_826 (lower_trivial (oddPrimorial 14) 17)

theorem upper_16_826 : Upper (oddPrimorial 16) 826 291 :=
  upper_step 15 53 826 291 0
    (by decide) prime_15 upper_15_826 (lower_trivial (oddPrimorial 15) 15)

theorem upper_17_826 : Upper (oddPrimorial 17) 826 291 :=
  upper_step 16 59 826 291 0
    (by decide) prime_16 upper_16_826 (lower_trivial (oddPrimorial 16) 14)

theorem upper_18_826 : Upper (oddPrimorial 18) 826 291 :=
  upper_step 17 61 826 291 0
    (by decide) prime_17 upper_17_826 (lower_trivial (oddPrimorial 17) 13)

theorem upper_19_826 : Upper (oddPrimorial 19) 826 291 :=
  upper_step 18 67 826 291 0
    (by decide) prime_18 upper_18_826 (lower_trivial (oddPrimorial 18) 12)

theorem upper_20_826 : Upper (oddPrimorial 20) 826 291 :=
  upper_step 19 71 826 291 0
    (by decide) prime_19 upper_19_826 (lower_trivial (oddPrimorial 19) 11)

theorem upper_21_826 : Upper (oddPrimorial 21) 826 291 :=
  upper_step 20 73 826 291 0
    (by decide) prime_20 upper_20_826 (lower_trivial (oddPrimorial 20) 11)

theorem upper_22_826 : Upper (oddPrimorial 22) 826 291 :=
  upper_step 21 79 826 291 0
    (by decide) prime_21 upper_21_826 (lower_trivial (oddPrimorial 21) 10)

theorem upper_23_826 : Upper (oddPrimorial 23) 826 291 :=
  upper_step 22 83 826 291 0
    (by decide) prime_22 upper_22_826 (lower_trivial (oddPrimorial 22) 9)

theorem upper_24_826 : Upper (oddPrimorial 24) 826 291 :=
  upper_step 23 89 826 291 0
    (by decide) prime_23 upper_23_826 (lower_trivial (oddPrimorial 23) 9)

theorem upper_25_826 : Upper (oddPrimorial 25) 826 291 :=
  upper_step 24 97 826 291 0
    (by decide) prime_24 upper_24_826 (lower_trivial (oddPrimorial 24) 8)

theorem upper_26_826 : Upper (oddPrimorial 26) 826 291 :=
  upper_step 25 101 826 291 0
    (by decide) prime_25 upper_25_826 (lower_trivial (oddPrimorial 25) 8)

theorem upper_27_826 : Upper (oddPrimorial 27) 826 291 :=
  upper_step 26 103 826 291 0
    (by decide) prime_26 upper_26_826 (lower_trivial (oddPrimorial 26) 8)

theorem upper_28_826 : Upper (oddPrimorial 28) 826 291 :=
  upper_step 27 107 826 291 0
    (by decide) prime_27 upper_27_826 (lower_trivial (oddPrimorial 27) 7)

theorem upper_29_826 : Upper (oddPrimorial 29) 826 291 :=
  upper_step 28 109 826 291 0
    (by decide) prime_28 upper_28_826 (lower_trivial (oddPrimorial 28) 7)

theorem upper_30_826 : Upper (oddPrimorial 30) 826 291 :=
  upper_step 29 113 826 291 0
    (by decide) prime_29 upper_29_826 (lower_trivial (oddPrimorial 29) 7)

theorem upper_31_826 : Upper (oddPrimorial 31) 826 291 :=
  upper_step 30 127 826 291 0
    (by decide) prime_30 upper_30_826 (lower_trivial (oddPrimorial 30) 6)

theorem upper_32_826 : Upper (oddPrimorial 32) 826 291 :=
  upper_step 31 131 826 291 0
    (by decide) prime_31 upper_31_826 (lower_trivial (oddPrimorial 31) 6)

theorem upper_33_826 : Upper (oddPrimorial 33) 826 291 :=
  upper_step 32 137 826 291 0
    (by decide) prime_32 upper_32_826 (lower_trivial (oddPrimorial 32) 6)

theorem upper_34_826 : Upper (oddPrimorial 34) 826 291 :=
  upper_step 33 139 826 291 0
    (by decide) prime_33 upper_33_826 (lower_trivial (oddPrimorial 33) 5)

theorem upper_35_826 : Upper (oddPrimorial 35) 826 291 :=
  upper_step 34 149 826 291 0
    (by decide) prime_34 upper_34_826 (lower_trivial (oddPrimorial 34) 5)

theorem upper_36_826 : Upper (oddPrimorial 36) 826 291 :=
  upper_step 35 151 826 291 0
    (by decide) prime_35 upper_35_826 (lower_trivial (oddPrimorial 35) 5)

theorem upper_37_826 : Upper (oddPrimorial 37) 826 291 :=
  upper_step 36 157 826 291 0
    (by decide) prime_36 upper_36_826 (lower_trivial (oddPrimorial 36) 5)

theorem upper_38_826 : Upper (oddPrimorial 38) 826 291 :=
  upper_step 37 163 826 291 0
    (by decide) prime_37 upper_37_826 (lower_trivial (oddPrimorial 37) 5)

theorem upper_39_826 : Upper (oddPrimorial 39) 826 291 :=
  upper_step 38 167 826 291 0
    (by decide) prime_38 upper_38_826 (lower_trivial (oddPrimorial 38) 4)

theorem upper_40_826 : Upper (oddPrimorial 40) 826 291 :=
  upper_step 39 173 826 291 0
    (by decide) prime_39 upper_39_826 (lower_trivial (oddPrimorial 39) 4)

theorem upper_41_826 : Upper (oddPrimorial 41) 826 291 :=
  upper_step 40 179 826 291 0
    (by decide) prime_40 upper_40_826 (lower_trivial (oddPrimorial 40) 4)

theorem upper_42_826 : Upper (oddPrimorial 42) 826 291 :=
  upper_step 41 181 826 291 0
    (by decide) prime_41 upper_41_826 (lower_trivial (oddPrimorial 41) 4)

theorem upper_43_826 : Upper (oddPrimorial 43) 826 291 :=
  upper_step 42 191 826 291 0
    (by decide) prime_42 upper_42_826 (lower_trivial (oddPrimorial 42) 4)

theorem upper_44_826 : Upper (oddPrimorial 44) 826 291 :=
  upper_step 43 193 826 291 0
    (by decide) prime_43 upper_43_826 (lower_trivial (oddPrimorial 43) 4)

theorem upper_45_826 : Upper (oddPrimorial 45) 826 291 :=
  upper_step 44 197 826 291 0
    (by decide) prime_44 upper_44_826 (lower_trivial (oddPrimorial 44) 4)

theorem upper_46_826 : Upper (oddPrimorial 46) 826 291 :=
  upper_step 45 199 826 291 0
    (by decide) prime_45 upper_45_826 (lower_trivial (oddPrimorial 45) 4)

theorem upper_47_826 : Upper (oddPrimorial 47) 826 291 :=
  upper_step 46 211 826 291 0
    (by decide) prime_46 upper_46_826 (lower_trivial (oddPrimorial 46) 3)

theorem upper_48_826 : Upper (oddPrimorial 48) 826 291 :=
  upper_step 47 223 826 291 0
    (by decide) prime_47 upper_47_826 (lower_trivial (oddPrimorial 47) 3)

theorem upper_49_826 : Upper (oddPrimorial 49) 826 291 :=
  upper_step 48 227 826 291 0
    (by decide) prime_48 upper_48_826 (lower_trivial (oddPrimorial 48) 3)

theorem upper_50_826 : Upper (oddPrimorial 50) 826 291 :=
  upper_step 49 229 826 291 0
    (by decide) prime_49 upper_49_826 (lower_trivial (oddPrimorial 49) 3)

theorem upper_51_826 : Upper (oddPrimorial 51) 826 291 :=
  upper_step 50 233 826 291 0
    (by decide) prime_50 upper_50_826 (lower_trivial (oddPrimorial 50) 3)

theorem upper_52_826 : Upper (oddPrimorial 52) 826 291 :=
  upper_step 51 239 826 291 0
    (by decide) prime_51 upper_51_826 (lower_trivial (oddPrimorial 51) 3)

theorem upper_53_826 : Upper (oddPrimorial 53) 826 291 :=
  upper_step 52 241 826 291 0
    (by decide) prime_52 upper_52_826 (lower_trivial (oddPrimorial 52) 3)

theorem upper_54_826 : Upper (oddPrimorial 54) 826 291 :=
  upper_step 53 251 826 291 0
    (by decide) prime_53 upper_53_826 (lower_trivial (oddPrimorial 53) 3)

theorem upper_55_826 : Upper (oddPrimorial 55) 826 291 :=
  upper_step 54 257 826 291 0
    (by decide) prime_54 upper_54_826 (lower_trivial (oddPrimorial 54) 3)

theorem upper_56_826 : Upper (oddPrimorial 56) 826 291 :=
  upper_step 55 263 826 291 0
    (by decide) prime_55 upper_55_826 (lower_trivial (oddPrimorial 55) 3)

theorem upper_57_826 : Upper (oddPrimorial 57) 826 291 :=
  upper_step 56 269 826 291 0
    (by decide) prime_56 upper_56_826 (lower_trivial (oddPrimorial 56) 3)

theorem lower_4_237 : Lower (oddPrimorial 4) 237 107 :=
  lower_base 237 11 wheel_lower_27

theorem lower_5_237 : Lower (oddPrimorial 5) 237 95 :=
  lower_step 4 11 237 107 12
    (by decide) prime_4 lower_4_237 upper_4_22

theorem lower_6_237 : Lower (oddPrimorial 6) 237 84 :=
  lower_step 5 13 237 95 11
    (by decide) prime_5 lower_5_237 upper_5_19

theorem lower_7_237 : Lower (oddPrimorial 7) 237 76 :=
  lower_step 6 17 237 84 8
    (by decide) prime_6 lower_6_237 upper_6_14

theorem lower_8_237 : Lower (oddPrimorial 8) 237 69 :=
  lower_step 7 19 237 76 7
    (by decide) prime_7 lower_7_237 (upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 7 by decide)) upper_6_13)

theorem upper_4_237 : Upper (oddPrimorial 4) 237 110 :=
  upper_base 237 14 wheel_upper_27

theorem upper_5_237 : Upper (oddPrimorial 5) 237 102 :=
  upper_step 4 11 237 110 8
    (by decide) prime_4 upper_4_237 lower_4_21

theorem upper_6_237 : Upper (oddPrimorial 6) 237 97 :=
  upper_step 5 13 237 102 5
    (by decide) prime_5 upper_5_237 lower_5_18

theorem upper_7_237 : Upper (oddPrimorial 7) 237 96 :=
  upper_step 6 17 237 97 1
    (by decide) prime_6 upper_6_237 lower_6_13

theorem upper_8_237 : Upper (oddPrimorial 8) 237 96 :=
  upper_step 7 19 237 96 0
    (by decide) prime_7 upper_7_237 (lower_trivial (oddPrimorial 7) 12)

theorem upper_9_237 : Upper (oddPrimorial 9) 237 96 :=
  upper_step 8 23 237 96 0
    (by decide) prime_8 upper_8_237 (lower_trivial (oddPrimorial 8) 10)

theorem upper_10_237 : Upper (oddPrimorial 10) 237 96 :=
  upper_step 9 29 237 96 0
    (by decide) prime_9 upper_9_237 (lower_trivial (oddPrimorial 9) 8)

theorem upper_11_237 : Upper (oddPrimorial 11) 237 96 :=
  upper_step 10 31 237 96 0
    (by decide) prime_10 upper_10_237 (lower_trivial (oddPrimorial 10) 7)

theorem upper_12_237 : Upper (oddPrimorial 12) 237 96 :=
  upper_step 11 37 237 96 0
    (by decide) prime_11 upper_11_237 (lower_trivial (oddPrimorial 11) 6)

theorem upper_13_237 : Upper (oddPrimorial 13) 237 96 :=
  upper_step 12 41 237 96 0
    (by decide) prime_12 upper_12_237 (lower_trivial (oddPrimorial 12) 5)

theorem upper_14_237 : Upper (oddPrimorial 14) 237 96 :=
  upper_step 13 43 237 96 0
    (by decide) prime_13 upper_13_237 (lower_trivial (oddPrimorial 13) 5)

theorem upper_15_237 : Upper (oddPrimorial 15) 237 96 :=
  upper_step 14 47 237 96 0
    (by decide) prime_14 upper_14_237 (lower_trivial (oddPrimorial 14) 5)

theorem upper_16_237 : Upper (oddPrimorial 16) 237 96 :=
  upper_step 15 53 237 96 0
    (by decide) prime_15 upper_15_237 (lower_trivial (oddPrimorial 15) 4)

theorem upper_17_237 : Upper (oddPrimorial 17) 237 96 :=
  upper_step 16 59 237 96 0
    (by decide) prime_16 upper_16_237 (lower_trivial (oddPrimorial 16) 4)

theorem upper_18_237 : Upper (oddPrimorial 18) 237 96 :=
  upper_step 17 61 237 96 0
    (by decide) prime_17 upper_17_237 (lower_trivial (oddPrimorial 17) 3)

theorem upper_19_237 : Upper (oddPrimorial 19) 237 96 :=
  upper_step 18 67 237 96 0
    (by decide) prime_18 upper_18_237 (lower_trivial (oddPrimorial 18) 3)

theorem upper_20_237 : Upper (oddPrimorial 20) 237 96 :=
  upper_step 19 71 237 96 0
    (by decide) prime_19 upper_19_237 (lower_trivial (oddPrimorial 19) 3)

theorem upper_21_237 : Upper (oddPrimorial 21) 237 96 :=
  upper_step 20 73 237 96 0
    (by decide) prime_20 upper_20_237 (lower_trivial (oddPrimorial 20) 3)

theorem upper_22_237 : Upper (oddPrimorial 22) 237 96 :=
  upper_step 21 79 237 96 0
    (by decide) prime_21 upper_21_237 (lower_trivial (oddPrimorial 21) 3)

theorem upper_23_237 : Upper (oddPrimorial 23) 237 96 :=
  upper_step 22 83 237 96 0
    (by decide) prime_22 upper_22_237 (lower_trivial (oddPrimorial 22) 2)

theorem upper_24_237 : Upper (oddPrimorial 24) 237 96 :=
  upper_step 23 89 237 96 0
    (by decide) prime_23 upper_23_237 (lower_trivial (oddPrimorial 23) 2)

theorem upper_25_237 : Upper (oddPrimorial 25) 237 96 :=
  upper_step 24 97 237 96 0
    (by decide) prime_24 upper_24_237 (lower_trivial (oddPrimorial 24) 2)

theorem upper_26_237 : Upper (oddPrimorial 26) 237 96 :=
  upper_step 25 101 237 96 0
    (by decide) prime_25 upper_25_237 (lower_trivial (oddPrimorial 25) 2)

theorem upper_27_237 : Upper (oddPrimorial 27) 237 96 :=
  upper_step 26 103 237 96 0
    (by decide) prime_26 upper_26_237 (lower_trivial (oddPrimorial 26) 2)

theorem upper_28_237 : Upper (oddPrimorial 28) 237 96 :=
  upper_step 27 107 237 96 0
    (by decide) prime_27 upper_27_237 (lower_trivial (oddPrimorial 27) 2)

theorem upper_29_237 : Upper (oddPrimorial 29) 237 96 :=
  upper_step 28 109 237 96 0
    (by decide) prime_28 upper_28_237 (lower_trivial (oddPrimorial 28) 2)

theorem upper_30_237 : Upper (oddPrimorial 30) 237 96 :=
  upper_step 29 113 237 96 0
    (by decide) prime_29 upper_29_237 (lower_trivial (oddPrimorial 29) 2)

theorem upper_31_237 : Upper (oddPrimorial 31) 237 96 :=
  upper_step 30 127 237 96 0
    (by decide) prime_30 upper_30_237 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_237 : Upper (oddPrimorial 32) 237 96 :=
  upper_step 31 131 237 96 0
    (by decide) prime_31 upper_31_237 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_237 : Upper (oddPrimorial 33) 237 96 :=
  upper_step 32 137 237 96 0
    (by decide) prime_32 upper_32_237 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_237 : Upper (oddPrimorial 34) 237 96 :=
  upper_step 33 139 237 96 0
    (by decide) prime_33 upper_33_237 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_237 : Upper (oddPrimorial 35) 237 96 :=
  upper_step 34 149 237 96 0
    (by decide) prime_34 upper_34_237 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_237 : Upper (oddPrimorial 36) 237 96 :=
  upper_step 35 151 237 96 0
    (by decide) prime_35 upper_35_237 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_237 : Upper (oddPrimorial 37) 237 96 :=
  upper_step 36 157 237 96 0
    (by decide) prime_36 upper_36_237 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_237 : Upper (oddPrimorial 38) 237 96 :=
  upper_step 37 163 237 96 0
    (by decide) prime_37 upper_37_237 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_237 : Upper (oddPrimorial 39) 237 96 :=
  upper_step 38 167 237 96 0
    (by decide) prime_38 upper_38_237 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_237 : Upper (oddPrimorial 40) 237 96 :=
  upper_step 39 173 237 96 0
    (by decide) prime_39 upper_39_237 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_237 : Upper (oddPrimorial 41) 237 96 :=
  upper_step 40 179 237 96 0
    (by decide) prime_40 upper_40_237 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_237 : Upper (oddPrimorial 42) 237 96 :=
  upper_step 41 181 237 96 0
    (by decide) prime_41 upper_41_237 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_237 : Upper (oddPrimorial 43) 237 96 :=
  upper_step 42 191 237 96 0
    (by decide) prime_42 upper_42_237 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_237 : Upper (oddPrimorial 44) 237 96 :=
  upper_step 43 193 237 96 0
    (by decide) prime_43 upper_43_237 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_237 : Upper (oddPrimorial 45) 237 96 :=
  upper_step 44 197 237 96 0
    (by decide) prime_44 upper_44_237 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_237 : Upper (oddPrimorial 46) 237 96 :=
  upper_step 45 199 237 96 0
    (by decide) prime_45 upper_45_237 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_237 : Upper (oddPrimorial 47) 237 96 :=
  upper_step 46 211 237 96 0
    (by decide) prime_46 upper_46_237 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_237 : Upper (oddPrimorial 48) 237 96 :=
  upper_step 47 223 237 96 0
    (by decide) prime_47 upper_47_237 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_237 : Upper (oddPrimorial 49) 237 96 :=
  upper_step 48 227 237 96 0
    (by decide) prime_48 upper_48_237 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_237 : Upper (oddPrimorial 50) 237 96 :=
  upper_step 49 229 237 96 0
    (by decide) prime_49 upper_49_237 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_237 : Upper (oddPrimorial 51) 237 96 :=
  upper_step 50 233 237 96 0
    (by decide) prime_50 upper_50_237 (lower_trivial (oddPrimorial 50) 1)

theorem upper_4_851 : Upper (oddPrimorial 4) 851 391 :=
  upper_base 851 7 wheel_upper_11

theorem upper_5_851 : Upper (oddPrimorial 5) 851 357 :=
  upper_step 4 11 851 391 34
    (by decide) prime_4 upper_4_851 lower_4_77

theorem upper_6_851 : Upper (oddPrimorial 6) 851 333 :=
  upper_step 5 13 851 357 24
    (by decide) prime_5 upper_5_851 lower_5_65

theorem upper_7_851 : Upper (oddPrimorial 7) 851 319 :=
  upper_step 6 17 851 333 14
    (by decide) prime_6 upper_6_851 lower_6_50

theorem upper_8_851 : Upper (oddPrimorial 8) 851 309 :=
  upper_step 7 19 851 319 10
    (by decide) prime_7 upper_7_851 lower_7_44

theorem upper_9_851 : Upper (oddPrimorial 9) 851 303 :=
  upper_step 8 23 851 309 6
    (by decide) prime_8 upper_8_851 lower_8_37

theorem upper_10_851 : Upper (oddPrimorial 10) 851 301 :=
  upper_step 9 29 851 303 2
    (by decide) prime_9 upper_9_851 lower_9_29

theorem upper_11_851 : Upper (oddPrimorial 11) 851 301 :=
  upper_step 10 31 851 301 0
    (by decide) prime_10 upper_10_851 (lower_trivial (oddPrimorial 10) 27)

theorem upper_12_851 : Upper (oddPrimorial 12) 851 301 :=
  upper_step 11 37 851 301 0
    (by decide) prime_11 upper_11_851 (lower_trivial (oddPrimorial 11) 23)

theorem upper_13_851 : Upper (oddPrimorial 13) 851 301 :=
  upper_step 12 41 851 301 0
    (by decide) prime_12 upper_12_851 (lower_trivial (oddPrimorial 12) 20)

theorem upper_14_851 : Upper (oddPrimorial 14) 851 301 :=
  upper_step 13 43 851 301 0
    (by decide) prime_13 upper_13_851 (lower_trivial (oddPrimorial 13) 19)

theorem upper_15_851 : Upper (oddPrimorial 15) 851 301 :=
  upper_step 14 47 851 301 0
    (by decide) prime_14 upper_14_851 (lower_trivial (oddPrimorial 14) 18)

theorem upper_16_851 : Upper (oddPrimorial 16) 851 301 :=
  upper_step 15 53 851 301 0
    (by decide) prime_15 upper_15_851 (lower_trivial (oddPrimorial 15) 16)

theorem upper_17_851 : Upper (oddPrimorial 17) 851 301 :=
  upper_step 16 59 851 301 0
    (by decide) prime_16 upper_16_851 (lower_trivial (oddPrimorial 16) 14)

theorem upper_18_851 : Upper (oddPrimorial 18) 851 301 :=
  upper_step 17 61 851 301 0
    (by decide) prime_17 upper_17_851 (lower_trivial (oddPrimorial 17) 13)

theorem upper_19_851 : Upper (oddPrimorial 19) 851 301 :=
  upper_step 18 67 851 301 0
    (by decide) prime_18 upper_18_851 (lower_trivial (oddPrimorial 18) 12)

theorem upper_20_851 : Upper (oddPrimorial 20) 851 301 :=
  upper_step 19 71 851 301 0
    (by decide) prime_19 upper_19_851 (lower_trivial (oddPrimorial 19) 11)

theorem upper_21_851 : Upper (oddPrimorial 21) 851 301 :=
  upper_step 20 73 851 301 0
    (by decide) prime_20 upper_20_851 (lower_trivial (oddPrimorial 20) 11)

theorem upper_22_851 : Upper (oddPrimorial 22) 851 301 :=
  upper_step 21 79 851 301 0
    (by decide) prime_21 upper_21_851 (lower_trivial (oddPrimorial 21) 10)

theorem upper_23_851 : Upper (oddPrimorial 23) 851 301 :=
  upper_step 22 83 851 301 0
    (by decide) prime_22 upper_22_851 (lower_trivial (oddPrimorial 22) 10)

theorem upper_24_851 : Upper (oddPrimorial 24) 851 301 :=
  upper_step 23 89 851 301 0
    (by decide) prime_23 upper_23_851 (lower_trivial (oddPrimorial 23) 9)

theorem upper_25_851 : Upper (oddPrimorial 25) 851 301 :=
  upper_step 24 97 851 301 0
    (by decide) prime_24 upper_24_851 (lower_trivial (oddPrimorial 24) 8)

theorem upper_26_851 : Upper (oddPrimorial 26) 851 301 :=
  upper_step 25 101 851 301 0
    (by decide) prime_25 upper_25_851 (lower_trivial (oddPrimorial 25) 8)

theorem upper_27_851 : Upper (oddPrimorial 27) 851 301 :=
  upper_step 26 103 851 301 0
    (by decide) prime_26 upper_26_851 (lower_trivial (oddPrimorial 26) 8)

theorem upper_28_851 : Upper (oddPrimorial 28) 851 301 :=
  upper_step 27 107 851 301 0
    (by decide) prime_27 upper_27_851 (lower_trivial (oddPrimorial 27) 7)

theorem upper_29_851 : Upper (oddPrimorial 29) 851 301 :=
  upper_step 28 109 851 301 0
    (by decide) prime_28 upper_28_851 (lower_trivial (oddPrimorial 28) 7)

theorem upper_30_851 : Upper (oddPrimorial 30) 851 301 :=
  upper_step 29 113 851 301 0
    (by decide) prime_29 upper_29_851 (lower_trivial (oddPrimorial 29) 7)

theorem upper_31_851 : Upper (oddPrimorial 31) 851 301 :=
  upper_step 30 127 851 301 0
    (by decide) prime_30 upper_30_851 (lower_trivial (oddPrimorial 30) 6)

theorem upper_32_851 : Upper (oddPrimorial 32) 851 301 :=
  upper_step 31 131 851 301 0
    (by decide) prime_31 upper_31_851 (lower_trivial (oddPrimorial 31) 6)

theorem upper_33_851 : Upper (oddPrimorial 33) 851 301 :=
  upper_step 32 137 851 301 0
    (by decide) prime_32 upper_32_851 (lower_trivial (oddPrimorial 32) 6)

theorem upper_34_851 : Upper (oddPrimorial 34) 851 301 :=
  upper_step 33 139 851 301 0
    (by decide) prime_33 upper_33_851 (lower_trivial (oddPrimorial 33) 6)

theorem upper_35_851 : Upper (oddPrimorial 35) 851 301 :=
  upper_step 34 149 851 301 0
    (by decide) prime_34 upper_34_851 (lower_trivial (oddPrimorial 34) 5)

theorem upper_36_851 : Upper (oddPrimorial 36) 851 301 :=
  upper_step 35 151 851 301 0
    (by decide) prime_35 upper_35_851 (lower_trivial (oddPrimorial 35) 5)

theorem upper_37_851 : Upper (oddPrimorial 37) 851 301 :=
  upper_step 36 157 851 301 0
    (by decide) prime_36 upper_36_851 (lower_trivial (oddPrimorial 36) 5)

theorem upper_38_851 : Upper (oddPrimorial 38) 851 301 :=
  upper_step 37 163 851 301 0
    (by decide) prime_37 upper_37_851 (lower_trivial (oddPrimorial 37) 5)

theorem upper_39_851 : Upper (oddPrimorial 39) 851 301 :=
  upper_step 38 167 851 301 0
    (by decide) prime_38 upper_38_851 (lower_trivial (oddPrimorial 38) 5)

theorem upper_40_851 : Upper (oddPrimorial 40) 851 301 :=
  upper_step 39 173 851 301 0
    (by decide) prime_39 upper_39_851 (lower_trivial (oddPrimorial 39) 4)

theorem upper_41_851 : Upper (oddPrimorial 41) 851 301 :=
  upper_step 40 179 851 301 0
    (by decide) prime_40 upper_40_851 (lower_trivial (oddPrimorial 40) 4)

theorem upper_42_851 : Upper (oddPrimorial 42) 851 301 :=
  upper_step 41 181 851 301 0
    (by decide) prime_41 upper_41_851 (lower_trivial (oddPrimorial 41) 4)

theorem upper_43_851 : Upper (oddPrimorial 43) 851 301 :=
  upper_step 42 191 851 301 0
    (by decide) prime_42 upper_42_851 (lower_trivial (oddPrimorial 42) 4)

theorem upper_44_851 : Upper (oddPrimorial 44) 851 301 :=
  upper_step 43 193 851 301 0
    (by decide) prime_43 upper_43_851 (lower_trivial (oddPrimorial 43) 4)

theorem upper_45_851 : Upper (oddPrimorial 45) 851 301 :=
  upper_step 44 197 851 301 0
    (by decide) prime_44 upper_44_851 (lower_trivial (oddPrimorial 44) 4)

theorem upper_46_851 : Upper (oddPrimorial 46) 851 301 :=
  upper_step 45 199 851 301 0
    (by decide) prime_45 upper_45_851 (lower_trivial (oddPrimorial 45) 4)

theorem upper_47_851 : Upper (oddPrimorial 47) 851 301 :=
  upper_step 46 211 851 301 0
    (by decide) prime_46 upper_46_851 (lower_trivial (oddPrimorial 46) 4)

theorem upper_48_851 : Upper (oddPrimorial 48) 851 301 :=
  upper_step 47 223 851 301 0
    (by decide) prime_47 upper_47_851 (lower_trivial (oddPrimorial 47) 3)

theorem upper_49_851 : Upper (oddPrimorial 49) 851 301 :=
  upper_step 48 227 851 301 0
    (by decide) prime_48 upper_48_851 (lower_trivial (oddPrimorial 48) 3)

theorem upper_50_851 : Upper (oddPrimorial 50) 851 301 :=
  upper_step 49 229 851 301 0
    (by decide) prime_49 upper_49_851 (lower_trivial (oddPrimorial 49) 3)

theorem upper_51_851 : Upper (oddPrimorial 51) 851 301 :=
  upper_step 50 233 851 301 0
    (by decide) prime_50 upper_50_851 (lower_trivial (oddPrimorial 50) 3)

theorem upper_52_851 : Upper (oddPrimorial 52) 851 301 :=
  upper_step 51 239 851 301 0
    (by decide) prime_51 upper_51_851 (lower_trivial (oddPrimorial 51) 3)

theorem upper_53_851 : Upper (oddPrimorial 53) 851 301 :=
  upper_step 52 241 851 301 0
    (by decide) prime_52 upper_52_851 (lower_trivial (oddPrimorial 52) 3)

theorem upper_54_851 : Upper (oddPrimorial 54) 851 301 :=
  upper_step 53 251 851 301 0
    (by decide) prime_53 upper_53_851 (lower_trivial (oddPrimorial 53) 3)

theorem upper_55_851 : Upper (oddPrimorial 55) 851 301 :=
  upper_step 54 257 851 301 0
    (by decide) prime_54 upper_54_851 (lower_trivial (oddPrimorial 54) 3)

theorem upper_4_255 : Upper (oddPrimorial 4) 255 118 :=
  upper_base 255 22 wheel_upper_45

theorem upper_5_255 : Upper (oddPrimorial 5) 255 109 :=
  upper_step 4 11 255 118 9
    (by decide) prime_4 upper_4_255 lower_4_23

theorem upper_6_255 : Upper (oddPrimorial 6) 255 104 :=
  upper_step 5 13 255 109 5
    (by decide) prime_5 upper_5_255 lower_5_19

theorem upper_7_255 : Upper (oddPrimorial 7) 255 102 :=
  upper_step 6 17 255 104 2
    (by decide) prime_6 upper_6_255 lower_6_15

theorem upper_8_255 : Upper (oddPrimorial 8) 255 102 :=
  upper_step 7 19 255 102 0
    (by decide) prime_7 upper_7_255 (lower_trivial (oddPrimorial 7) 13)

theorem upper_9_255 : Upper (oddPrimorial 9) 255 102 :=
  upper_step 8 23 255 102 0
    (by decide) prime_8 upper_8_255 (lower_trivial (oddPrimorial 8) 11)

theorem upper_10_255 : Upper (oddPrimorial 10) 255 102 :=
  upper_step 9 29 255 102 0
    (by decide) prime_9 upper_9_255 (lower_trivial (oddPrimorial 9) 8)

theorem upper_11_255 : Upper (oddPrimorial 11) 255 102 :=
  upper_step 10 31 255 102 0
    (by decide) prime_10 upper_10_255 (lower_trivial (oddPrimorial 10) 8)

theorem upper_12_255 : Upper (oddPrimorial 12) 255 102 :=
  upper_step 11 37 255 102 0
    (by decide) prime_11 upper_11_255 (lower_trivial (oddPrimorial 11) 6)

theorem upper_13_255 : Upper (oddPrimorial 13) 255 102 :=
  upper_step 12 41 255 102 0
    (by decide) prime_12 upper_12_255 (lower_trivial (oddPrimorial 12) 6)

theorem upper_14_255 : Upper (oddPrimorial 14) 255 102 :=
  upper_step 13 43 255 102 0
    (by decide) prime_13 upper_13_255 (lower_trivial (oddPrimorial 13) 5)

theorem upper_15_255 : Upper (oddPrimorial 15) 255 102 :=
  upper_step 14 47 255 102 0
    (by decide) prime_14 upper_14_255 (lower_trivial (oddPrimorial 14) 5)

theorem upper_16_255 : Upper (oddPrimorial 16) 255 102 :=
  upper_step 15 53 255 102 0
    (by decide) prime_15 upper_15_255 (lower_trivial (oddPrimorial 15) 4)

theorem upper_17_255 : Upper (oddPrimorial 17) 255 102 :=
  upper_step 16 59 255 102 0
    (by decide) prime_16 upper_16_255 (lower_trivial (oddPrimorial 16) 4)

theorem upper_18_255 : Upper (oddPrimorial 18) 255 102 :=
  upper_step 17 61 255 102 0
    (by decide) prime_17 upper_17_255 (lower_trivial (oddPrimorial 17) 4)

theorem upper_19_255 : Upper (oddPrimorial 19) 255 102 :=
  upper_step 18 67 255 102 0
    (by decide) prime_18 upper_18_255 (lower_trivial (oddPrimorial 18) 3)

theorem upper_20_255 : Upper (oddPrimorial 20) 255 102 :=
  upper_step 19 71 255 102 0
    (by decide) prime_19 upper_19_255 (lower_trivial (oddPrimorial 19) 3)

theorem upper_21_255 : Upper (oddPrimorial 21) 255 102 :=
  upper_step 20 73 255 102 0
    (by decide) prime_20 upper_20_255 (lower_trivial (oddPrimorial 20) 3)

theorem upper_22_255 : Upper (oddPrimorial 22) 255 102 :=
  upper_step 21 79 255 102 0
    (by decide) prime_21 upper_21_255 (lower_trivial (oddPrimorial 21) 3)

theorem upper_23_255 : Upper (oddPrimorial 23) 255 102 :=
  upper_step 22 83 255 102 0
    (by decide) prime_22 upper_22_255 (lower_trivial (oddPrimorial 22) 3)

theorem upper_24_255 : Upper (oddPrimorial 24) 255 102 :=
  upper_step 23 89 255 102 0
    (by decide) prime_23 upper_23_255 (lower_trivial (oddPrimorial 23) 2)

theorem upper_25_255 : Upper (oddPrimorial 25) 255 102 :=
  upper_step 24 97 255 102 0
    (by decide) prime_24 upper_24_255 (lower_trivial (oddPrimorial 24) 2)

theorem upper_26_255 : Upper (oddPrimorial 26) 255 102 :=
  upper_step 25 101 255 102 0
    (by decide) prime_25 upper_25_255 (lower_trivial (oddPrimorial 25) 2)

theorem upper_27_255 : Upper (oddPrimorial 27) 255 102 :=
  upper_step 26 103 255 102 0
    (by decide) prime_26 upper_26_255 (lower_trivial (oddPrimorial 26) 2)

theorem upper_28_255 : Upper (oddPrimorial 28) 255 102 :=
  upper_step 27 107 255 102 0
    (by decide) prime_27 upper_27_255 (lower_trivial (oddPrimorial 27) 2)

theorem upper_29_255 : Upper (oddPrimorial 29) 255 102 :=
  upper_step 28 109 255 102 0
    (by decide) prime_28 upper_28_255 (lower_trivial (oddPrimorial 28) 2)

theorem upper_30_255 : Upper (oddPrimorial 30) 255 102 :=
  upper_step 29 113 255 102 0
    (by decide) prime_29 upper_29_255 (lower_trivial (oddPrimorial 29) 2)

theorem upper_31_255 : Upper (oddPrimorial 31) 255 102 :=
  upper_step 30 127 255 102 0
    (by decide) prime_30 upper_30_255 (lower_trivial (oddPrimorial 30) 2)

theorem upper_32_255 : Upper (oddPrimorial 32) 255 102 :=
  upper_step 31 131 255 102 0
    (by decide) prime_31 upper_31_255 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_255 : Upper (oddPrimorial 33) 255 102 :=
  upper_step 32 137 255 102 0
    (by decide) prime_32 upper_32_255 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_255 : Upper (oddPrimorial 34) 255 102 :=
  upper_step 33 139 255 102 0
    (by decide) prime_33 upper_33_255 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_255 : Upper (oddPrimorial 35) 255 102 :=
  upper_step 34 149 255 102 0
    (by decide) prime_34 upper_34_255 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_255 : Upper (oddPrimorial 36) 255 102 :=
  upper_step 35 151 255 102 0
    (by decide) prime_35 upper_35_255 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_255 : Upper (oddPrimorial 37) 255 102 :=
  upper_step 36 157 255 102 0
    (by decide) prime_36 upper_36_255 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_255 : Upper (oddPrimorial 38) 255 102 :=
  upper_step 37 163 255 102 0
    (by decide) prime_37 upper_37_255 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_255 : Upper (oddPrimorial 39) 255 102 :=
  upper_step 38 167 255 102 0
    (by decide) prime_38 upper_38_255 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_255 : Upper (oddPrimorial 40) 255 102 :=
  upper_step 39 173 255 102 0
    (by decide) prime_39 upper_39_255 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_255 : Upper (oddPrimorial 41) 255 102 :=
  upper_step 40 179 255 102 0
    (by decide) prime_40 upper_40_255 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_255 : Upper (oddPrimorial 42) 255 102 :=
  upper_step 41 181 255 102 0
    (by decide) prime_41 upper_41_255 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_255 : Upper (oddPrimorial 43) 255 102 :=
  upper_step 42 191 255 102 0
    (by decide) prime_42 upper_42_255 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_255 : Upper (oddPrimorial 44) 255 102 :=
  upper_step 43 193 255 102 0
    (by decide) prime_43 upper_43_255 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_255 : Upper (oddPrimorial 45) 255 102 :=
  upper_step 44 197 255 102 0
    (by decide) prime_44 upper_44_255 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_255 : Upper (oddPrimorial 46) 255 102 :=
  upper_step 45 199 255 102 0
    (by decide) prime_45 upper_45_255 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_255 : Upper (oddPrimorial 47) 255 102 :=
  upper_step 46 211 255 102 0
    (by decide) prime_46 upper_46_255 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_255 : Upper (oddPrimorial 48) 255 102 :=
  upper_step 47 223 255 102 0
    (by decide) prime_47 upper_47_255 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_255 : Upper (oddPrimorial 49) 255 102 :=
  upper_step 48 227 255 102 0
    (by decide) prime_48 upper_48_255 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_255 : Upper (oddPrimorial 50) 255 102 :=
  upper_step 49 229 255 102 0
    (by decide) prime_49 upper_49_255 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_255 : Upper (oddPrimorial 51) 255 102 :=
  upper_step 50 233 255 102 0
    (by decide) prime_50 upper_50_255 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_255 : Upper (oddPrimorial 52) 255 102 :=
  upper_step 51 239 255 102 0
    (by decide) prime_51 upper_51_255 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_255 : Upper (oddPrimorial 53) 255 102 :=
  upper_step 52 241 255 102 0
    (by decide) prime_52 upper_52_255 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_255 : Upper (oddPrimorial 54) 255 102 :=
  upper_step 53 251 255 102 0
    (by decide) prime_53 upper_53_255 (lower_trivial (oddPrimorial 53) 1)

theorem lower_4_235 : Lower (oddPrimorial 4) 235 106 :=
  lower_base 235 10 wheel_lower_25

theorem lower_5_235 : Lower (oddPrimorial 5) 235 94 :=
  lower_step 4 11 235 106 12
    (by decide) prime_4 lower_4_235 upper_4_22

theorem upper_4_235 : Upper (oddPrimorial 4) 235 109 :=
  upper_base 235 13 wheel_upper_25

theorem upper_5_235 : Upper (oddPrimorial 5) 235 101 :=
  upper_step 4 11 235 109 8
    (by decide) prime_4 upper_4_235 lower_4_21

theorem upper_6_235 : Upper (oddPrimorial 6) 235 96 :=
  upper_step 5 13 235 101 5
    (by decide) prime_5 upper_5_235 lower_5_18

theorem upper_7_235 : Upper (oddPrimorial 7) 235 95 :=
  upper_step 6 17 235 96 1
    (by decide) prime_6 upper_6_235 lower_6_13

theorem upper_8_235 : Upper (oddPrimorial 8) 235 95 :=
  upper_step 7 19 235 95 0
    (by decide) prime_7 upper_7_235 (lower_trivial (oddPrimorial 7) 12)

theorem upper_9_235 : Upper (oddPrimorial 9) 235 95 :=
  upper_step 8 23 235 95 0
    (by decide) prime_8 upper_8_235 (lower_trivial (oddPrimorial 8) 10)

theorem upper_10_235 : Upper (oddPrimorial 10) 235 95 :=
  upper_step 9 29 235 95 0
    (by decide) prime_9 upper_9_235 (lower_trivial (oddPrimorial 9) 8)

theorem upper_11_235 : Upper (oddPrimorial 11) 235 95 :=
  upper_step 10 31 235 95 0
    (by decide) prime_10 upper_10_235 (lower_trivial (oddPrimorial 10) 7)

theorem upper_12_235 : Upper (oddPrimorial 12) 235 95 :=
  upper_step 11 37 235 95 0
    (by decide) prime_11 upper_11_235 (lower_trivial (oddPrimorial 11) 6)

theorem upper_13_235 : Upper (oddPrimorial 13) 235 95 :=
  upper_step 12 41 235 95 0
    (by decide) prime_12 upper_12_235 (lower_trivial (oddPrimorial 12) 5)

theorem upper_14_235 : Upper (oddPrimorial 14) 235 95 :=
  upper_step 13 43 235 95 0
    (by decide) prime_13 upper_13_235 (lower_trivial (oddPrimorial 13) 5)

theorem upper_15_235 : Upper (oddPrimorial 15) 235 95 :=
  upper_step 14 47 235 95 0
    (by decide) prime_14 upper_14_235 (lower_trivial (oddPrimorial 14) 5)

theorem upper_16_235 : Upper (oddPrimorial 16) 235 95 :=
  upper_step 15 53 235 95 0
    (by decide) prime_15 upper_15_235 (lower_trivial (oddPrimorial 15) 4)

theorem upper_17_235 : Upper (oddPrimorial 17) 235 95 :=
  upper_step 16 59 235 95 0
    (by decide) prime_16 upper_16_235 (lower_trivial (oddPrimorial 16) 3)

theorem upper_18_235 : Upper (oddPrimorial 18) 235 95 :=
  upper_step 17 61 235 95 0
    (by decide) prime_17 upper_17_235 (lower_trivial (oddPrimorial 17) 3)

theorem upper_19_235 : Upper (oddPrimorial 19) 235 95 :=
  upper_step 18 67 235 95 0
    (by decide) prime_18 upper_18_235 (lower_trivial (oddPrimorial 18) 3)

theorem upper_20_235 : Upper (oddPrimorial 20) 235 95 :=
  upper_step 19 71 235 95 0
    (by decide) prime_19 upper_19_235 (lower_trivial (oddPrimorial 19) 3)

theorem upper_21_235 : Upper (oddPrimorial 21) 235 95 :=
  upper_step 20 73 235 95 0
    (by decide) prime_20 upper_20_235 (lower_trivial (oddPrimorial 20) 3)

theorem upper_22_235 : Upper (oddPrimorial 22) 235 95 :=
  upper_step 21 79 235 95 0
    (by decide) prime_21 upper_21_235 (lower_trivial (oddPrimorial 21) 2)

theorem upper_23_235 : Upper (oddPrimorial 23) 235 95 :=
  upper_step 22 83 235 95 0
    (by decide) prime_22 upper_22_235 (lower_trivial (oddPrimorial 22) 2)

theorem upper_24_235 : Upper (oddPrimorial 24) 235 95 :=
  upper_step 23 89 235 95 0
    (by decide) prime_23 upper_23_235 (lower_trivial (oddPrimorial 23) 2)

theorem upper_25_235 : Upper (oddPrimorial 25) 235 95 :=
  upper_step 24 97 235 95 0
    (by decide) prime_24 upper_24_235 (lower_trivial (oddPrimorial 24) 2)

theorem upper_26_235 : Upper (oddPrimorial 26) 235 95 :=
  upper_step 25 101 235 95 0
    (by decide) prime_25 upper_25_235 (lower_trivial (oddPrimorial 25) 2)

theorem upper_27_235 : Upper (oddPrimorial 27) 235 95 :=
  upper_step 26 103 235 95 0
    (by decide) prime_26 upper_26_235 (lower_trivial (oddPrimorial 26) 2)

theorem upper_28_235 : Upper (oddPrimorial 28) 235 95 :=
  upper_step 27 107 235 95 0
    (by decide) prime_27 upper_27_235 (lower_trivial (oddPrimorial 27) 2)

theorem upper_29_235 : Upper (oddPrimorial 29) 235 95 :=
  upper_step 28 109 235 95 0
    (by decide) prime_28 upper_28_235 (lower_trivial (oddPrimorial 28) 2)

theorem upper_30_235 : Upper (oddPrimorial 30) 235 95 :=
  upper_step 29 113 235 95 0
    (by decide) prime_29 upper_29_235 (lower_trivial (oddPrimorial 29) 2)

theorem upper_31_235 : Upper (oddPrimorial 31) 235 95 :=
  upper_step 30 127 235 95 0
    (by decide) prime_30 upper_30_235 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_235 : Upper (oddPrimorial 32) 235 95 :=
  upper_step 31 131 235 95 0
    (by decide) prime_31 upper_31_235 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_235 : Upper (oddPrimorial 33) 235 95 :=
  upper_step 32 137 235 95 0
    (by decide) prime_32 upper_32_235 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_235 : Upper (oddPrimorial 34) 235 95 :=
  upper_step 33 139 235 95 0
    (by decide) prime_33 upper_33_235 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_235 : Upper (oddPrimorial 35) 235 95 :=
  upper_step 34 149 235 95 0
    (by decide) prime_34 upper_34_235 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_235 : Upper (oddPrimorial 36) 235 95 :=
  upper_step 35 151 235 95 0
    (by decide) prime_35 upper_35_235 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_235 : Upper (oddPrimorial 37) 235 95 :=
  upper_step 36 157 235 95 0
    (by decide) prime_36 upper_36_235 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_235 : Upper (oddPrimorial 38) 235 95 :=
  upper_step 37 163 235 95 0
    (by decide) prime_37 upper_37_235 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_235 : Upper (oddPrimorial 39) 235 95 :=
  upper_step 38 167 235 95 0
    (by decide) prime_38 upper_38_235 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_235 : Upper (oddPrimorial 40) 235 95 :=
  upper_step 39 173 235 95 0
    (by decide) prime_39 upper_39_235 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_235 : Upper (oddPrimorial 41) 235 95 :=
  upper_step 40 179 235 95 0
    (by decide) prime_40 upper_40_235 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_235 : Upper (oddPrimorial 42) 235 95 :=
  upper_step 41 181 235 95 0
    (by decide) prime_41 upper_41_235 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_235 : Upper (oddPrimorial 43) 235 95 :=
  upper_step 42 191 235 95 0
    (by decide) prime_42 upper_42_235 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_235 : Upper (oddPrimorial 44) 235 95 :=
  upper_step 43 193 235 95 0
    (by decide) prime_43 upper_43_235 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_235 : Upper (oddPrimorial 45) 235 95 :=
  upper_step 44 197 235 95 0
    (by decide) prime_44 upper_44_235 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_235 : Upper (oddPrimorial 46) 235 95 :=
  upper_step 45 199 235 95 0
    (by decide) prime_45 upper_45_235 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_235 : Upper (oddPrimorial 47) 235 95 :=
  upper_step 46 211 235 95 0
    (by decide) prime_46 upper_46_235 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_235 : Upper (oddPrimorial 48) 235 95 :=
  upper_step 47 223 235 95 0
    (by decide) prime_47 upper_47_235 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_235 : Upper (oddPrimorial 49) 235 95 :=
  upper_step 48 227 235 95 0
    (by decide) prime_48 upper_48_235 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_235 : Upper (oddPrimorial 50) 235 95 :=
  upper_step 49 229 235 95 0
    (by decide) prime_49 upper_49_235 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_235 : Upper (oddPrimorial 51) 235 95 :=
  upper_step 50 233 235 95 0
    (by decide) prime_50 upper_50_235 (lower_trivial (oddPrimorial 50) 1)

theorem upper_4_241 : Upper (oddPrimorial 4) 241 112 :=
  upper_base 241 16 wheel_upper_31

theorem upper_5_241 : Upper (oddPrimorial 5) 241 104 :=
  upper_step 4 11 241 112 8
    (by decide) prime_4 upper_4_241 lower_4_21

theorem upper_6_241 : Upper (oddPrimorial 6) 241 99 :=
  upper_step 5 13 241 104 5
    (by decide) prime_5 upper_5_241 lower_5_18

theorem upper_7_241 : Upper (oddPrimorial 7) 241 98 :=
  upper_step 6 17 241 99 1
    (by decide) prime_6 upper_6_241 lower_6_14

theorem upper_8_241 : Upper (oddPrimorial 8) 241 98 :=
  upper_step 7 19 241 98 0
    (by decide) prime_7 upper_7_241 (lower_trivial (oddPrimorial 7) 12)

theorem upper_9_241 : Upper (oddPrimorial 9) 241 98 :=
  upper_step 8 23 241 98 0
    (by decide) prime_8 upper_8_241 (lower_trivial (oddPrimorial 8) 10)

theorem upper_10_241 : Upper (oddPrimorial 10) 241 98 :=
  upper_step 9 29 241 98 0
    (by decide) prime_9 upper_9_241 (lower_trivial (oddPrimorial 9) 8)

theorem upper_11_241 : Upper (oddPrimorial 11) 241 98 :=
  upper_step 10 31 241 98 0
    (by decide) prime_10 upper_10_241 (lower_trivial (oddPrimorial 10) 7)

theorem upper_12_241 : Upper (oddPrimorial 12) 241 98 :=
  upper_step 11 37 241 98 0
    (by decide) prime_11 upper_11_241 (lower_trivial (oddPrimorial 11) 6)

theorem upper_13_241 : Upper (oddPrimorial 13) 241 98 :=
  upper_step 12 41 241 98 0
    (by decide) prime_12 upper_12_241 (lower_trivial (oddPrimorial 12) 5)

theorem upper_14_241 : Upper (oddPrimorial 14) 241 98 :=
  upper_step 13 43 241 98 0
    (by decide) prime_13 upper_13_241 (lower_trivial (oddPrimorial 13) 5)

theorem upper_15_241 : Upper (oddPrimorial 15) 241 98 :=
  upper_step 14 47 241 98 0
    (by decide) prime_14 upper_14_241 (lower_trivial (oddPrimorial 14) 5)

theorem upper_16_241 : Upper (oddPrimorial 16) 241 98 :=
  upper_step 15 53 241 98 0
    (by decide) prime_15 upper_15_241 (lower_trivial (oddPrimorial 15) 4)

theorem upper_17_241 : Upper (oddPrimorial 17) 241 98 :=
  upper_step 16 59 241 98 0
    (by decide) prime_16 upper_16_241 (lower_trivial (oddPrimorial 16) 4)

theorem upper_18_241 : Upper (oddPrimorial 18) 241 98 :=
  upper_step 17 61 241 98 0
    (by decide) prime_17 upper_17_241 (lower_trivial (oddPrimorial 17) 3)

theorem upper_19_241 : Upper (oddPrimorial 19) 241 98 :=
  upper_step 18 67 241 98 0
    (by decide) prime_18 upper_18_241 (lower_trivial (oddPrimorial 18) 3)

theorem upper_20_241 : Upper (oddPrimorial 20) 241 98 :=
  upper_step 19 71 241 98 0
    (by decide) prime_19 upper_19_241 (lower_trivial (oddPrimorial 19) 3)

theorem upper_21_241 : Upper (oddPrimorial 21) 241 98 :=
  upper_step 20 73 241 98 0
    (by decide) prime_20 upper_20_241 (lower_trivial (oddPrimorial 20) 3)

theorem upper_22_241 : Upper (oddPrimorial 22) 241 98 :=
  upper_step 21 79 241 98 0
    (by decide) prime_21 upper_21_241 (lower_trivial (oddPrimorial 21) 3)

theorem upper_23_241 : Upper (oddPrimorial 23) 241 98 :=
  upper_step 22 83 241 98 0
    (by decide) prime_22 upper_22_241 (lower_trivial (oddPrimorial 22) 2)

theorem upper_24_241 : Upper (oddPrimorial 24) 241 98 :=
  upper_step 23 89 241 98 0
    (by decide) prime_23 upper_23_241 (lower_trivial (oddPrimorial 23) 2)

theorem upper_25_241 : Upper (oddPrimorial 25) 241 98 :=
  upper_step 24 97 241 98 0
    (by decide) prime_24 upper_24_241 (lower_trivial (oddPrimorial 24) 2)

theorem upper_26_241 : Upper (oddPrimorial 26) 241 98 :=
  upper_step 25 101 241 98 0
    (by decide) prime_25 upper_25_241 (lower_trivial (oddPrimorial 25) 2)

theorem upper_27_241 : Upper (oddPrimorial 27) 241 98 :=
  upper_step 26 103 241 98 0
    (by decide) prime_26 upper_26_241 (lower_trivial (oddPrimorial 26) 2)

theorem upper_28_241 : Upper (oddPrimorial 28) 241 98 :=
  upper_step 27 107 241 98 0
    (by decide) prime_27 upper_27_241 (lower_trivial (oddPrimorial 27) 2)

theorem upper_29_241 : Upper (oddPrimorial 29) 241 98 :=
  upper_step 28 109 241 98 0
    (by decide) prime_28 upper_28_241 (lower_trivial (oddPrimorial 28) 2)

theorem upper_30_241 : Upper (oddPrimorial 30) 241 98 :=
  upper_step 29 113 241 98 0
    (by decide) prime_29 upper_29_241 (lower_trivial (oddPrimorial 29) 2)

theorem upper_31_241 : Upper (oddPrimorial 31) 241 98 :=
  upper_step 30 127 241 98 0
    (by decide) prime_30 upper_30_241 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_241 : Upper (oddPrimorial 32) 241 98 :=
  upper_step 31 131 241 98 0
    (by decide) prime_31 upper_31_241 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_241 : Upper (oddPrimorial 33) 241 98 :=
  upper_step 32 137 241 98 0
    (by decide) prime_32 upper_32_241 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_241 : Upper (oddPrimorial 34) 241 98 :=
  upper_step 33 139 241 98 0
    (by decide) prime_33 upper_33_241 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_241 : Upper (oddPrimorial 35) 241 98 :=
  upper_step 34 149 241 98 0
    (by decide) prime_34 upper_34_241 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_241 : Upper (oddPrimorial 36) 241 98 :=
  upper_step 35 151 241 98 0
    (by decide) prime_35 upper_35_241 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_241 : Upper (oddPrimorial 37) 241 98 :=
  upper_step 36 157 241 98 0
    (by decide) prime_36 upper_36_241 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_241 : Upper (oddPrimorial 38) 241 98 :=
  upper_step 37 163 241 98 0
    (by decide) prime_37 upper_37_241 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_241 : Upper (oddPrimorial 39) 241 98 :=
  upper_step 38 167 241 98 0
    (by decide) prime_38 upper_38_241 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_241 : Upper (oddPrimorial 40) 241 98 :=
  upper_step 39 173 241 98 0
    (by decide) prime_39 upper_39_241 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_241 : Upper (oddPrimorial 41) 241 98 :=
  upper_step 40 179 241 98 0
    (by decide) prime_40 upper_40_241 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_241 : Upper (oddPrimorial 42) 241 98 :=
  upper_step 41 181 241 98 0
    (by decide) prime_41 upper_41_241 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_241 : Upper (oddPrimorial 43) 241 98 :=
  upper_step 42 191 241 98 0
    (by decide) prime_42 upper_42_241 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_241 : Upper (oddPrimorial 44) 241 98 :=
  upper_step 43 193 241 98 0
    (by decide) prime_43 upper_43_241 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_241 : Upper (oddPrimorial 45) 241 98 :=
  upper_step 44 197 241 98 0
    (by decide) prime_44 upper_44_241 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_241 : Upper (oddPrimorial 46) 241 98 :=
  upper_step 45 199 241 98 0
    (by decide) prime_45 upper_45_241 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_241 : Upper (oddPrimorial 47) 241 98 :=
  upper_step 46 211 241 98 0
    (by decide) prime_46 upper_46_241 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_241 : Upper (oddPrimorial 48) 241 98 :=
  upper_step 47 223 241 98 0
    (by decide) prime_47 upper_47_241 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_241 : Upper (oddPrimorial 49) 241 98 :=
  upper_step 48 227 241 98 0
    (by decide) prime_48 upper_48_241 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_241 : Upper (oddPrimorial 50) 241 98 :=
  upper_step 49 229 241 98 0
    (by decide) prime_49 upper_49_241 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_241 : Upper (oddPrimorial 51) 241 98 :=
  upper_step 50 233 241 98 0
    (by decide) prime_50 upper_50_241 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_241 : Upper (oddPrimorial 52) 241 98 :=
  upper_step 51 239 241 98 0
    (by decide) prime_51 upper_51_241 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_241 : Upper (oddPrimorial 53) 241 98 :=
  upper_step 52 241 241 98 0
    (by decide) prime_52 upper_52_241 (lower_trivial (oddPrimorial 52) 1)

theorem upper_4_936 : Upper (oddPrimorial 4) 936 430 :=
  upper_base 936 46 wheel_upper_96

theorem upper_5_936 : Upper (oddPrimorial 5) 936 393 :=
  upper_step 4 11 936 430 37
    (by decide) prime_4 upper_4_936 lower_4_85

theorem upper_6_936 : Upper (oddPrimorial 6) 936 367 :=
  upper_step 5 13 936 393 26
    (by decide) prime_5 upper_5_936 lower_5_72

theorem upper_7_936 : Upper (oddPrimorial 7) 936 352 :=
  upper_step 6 17 936 367 15
    (by decide) prime_6 upper_6_936 lower_6_55

theorem upper_8_936 : Upper (oddPrimorial 8) 936 340 :=
  upper_step 7 19 936 352 12
    (by decide) prime_7 upper_7_936 lower_7_49

theorem upper_9_936 : Upper (oddPrimorial 9) 936 333 :=
  upper_step 8 23 936 340 7
    (by decide) prime_8 upper_8_936 lower_8_40

theorem upper_10_936 : Upper (oddPrimorial 10) 936 330 :=
  upper_step 9 29 936 333 3
    (by decide) prime_9 upper_9_936 lower_9_32

theorem upper_11_936 : Upper (oddPrimorial 11) 936 330 :=
  upper_step 10 31 936 330 0
    (by decide) prime_10 upper_10_936 (lower_trivial (oddPrimorial 10) 30)

theorem upper_12_936 : Upper (oddPrimorial 12) 936 330 :=
  upper_step 11 37 936 330 0
    (by decide) prime_11 upper_11_936 (lower_trivial (oddPrimorial 11) 25)

theorem upper_13_936 : Upper (oddPrimorial 13) 936 330 :=
  upper_step 12 41 936 330 0
    (by decide) prime_12 upper_12_936 (lower_trivial (oddPrimorial 12) 22)

theorem upper_14_936 : Upper (oddPrimorial 14) 936 330 :=
  upper_step 13 43 936 330 0
    (by decide) prime_13 upper_13_936 (lower_trivial (oddPrimorial 13) 21)

theorem upper_15_936 : Upper (oddPrimorial 15) 936 330 :=
  upper_step 14 47 936 330 0
    (by decide) prime_14 upper_14_936 (lower_trivial (oddPrimorial 14) 19)

theorem upper_16_936 : Upper (oddPrimorial 16) 936 330 :=
  upper_step 15 53 936 330 0
    (by decide) prime_15 upper_15_936 (lower_trivial (oddPrimorial 15) 17)

theorem upper_17_936 : Upper (oddPrimorial 17) 936 330 :=
  upper_step 16 59 936 330 0
    (by decide) prime_16 upper_16_936 (lower_trivial (oddPrimorial 16) 15)

theorem upper_18_936 : Upper (oddPrimorial 18) 936 330 :=
  upper_step 17 61 936 330 0
    (by decide) prime_17 upper_17_936 (lower_trivial (oddPrimorial 17) 15)

theorem upper_19_936 : Upper (oddPrimorial 19) 936 330 :=
  upper_step 18 67 936 330 0
    (by decide) prime_18 upper_18_936 (lower_trivial (oddPrimorial 18) 13)

theorem upper_20_936 : Upper (oddPrimorial 20) 936 330 :=
  upper_step 19 71 936 330 0
    (by decide) prime_19 upper_19_936 (lower_trivial (oddPrimorial 19) 13)

theorem upper_21_936 : Upper (oddPrimorial 21) 936 330 :=
  upper_step 20 73 936 330 0
    (by decide) prime_20 upper_20_936 (lower_trivial (oddPrimorial 20) 12)

theorem upper_22_936 : Upper (oddPrimorial 22) 936 330 :=
  upper_step 21 79 936 330 0
    (by decide) prime_21 upper_21_936 (lower_trivial (oddPrimorial 21) 11)

theorem upper_23_936 : Upper (oddPrimorial 23) 936 330 :=
  upper_step 22 83 936 330 0
    (by decide) prime_22 upper_22_936 (lower_trivial (oddPrimorial 22) 11)

theorem upper_24_936 : Upper (oddPrimorial 24) 936 330 :=
  upper_step 23 89 936 330 0
    (by decide) prime_23 upper_23_936 (lower_trivial (oddPrimorial 23) 10)

theorem upper_25_936 : Upper (oddPrimorial 25) 936 330 :=
  upper_step 24 97 936 330 0
    (by decide) prime_24 upper_24_936 (lower_trivial (oddPrimorial 24) 9)

theorem upper_26_936 : Upper (oddPrimorial 26) 936 330 :=
  upper_step 25 101 936 330 0
    (by decide) prime_25 upper_25_936 (lower_trivial (oddPrimorial 25) 9)

theorem upper_27_936 : Upper (oddPrimorial 27) 936 330 :=
  upper_step 26 103 936 330 0
    (by decide) prime_26 upper_26_936 (lower_trivial (oddPrimorial 26) 9)

theorem upper_28_936 : Upper (oddPrimorial 28) 936 330 :=
  upper_step 27 107 936 330 0
    (by decide) prime_27 upper_27_936 (lower_trivial (oddPrimorial 27) 8)

theorem upper_29_936 : Upper (oddPrimorial 29) 936 330 :=
  upper_step 28 109 936 330 0
    (by decide) prime_28 upper_28_936 (lower_trivial (oddPrimorial 28) 8)

theorem upper_30_936 : Upper (oddPrimorial 30) 936 330 :=
  upper_step 29 113 936 330 0
    (by decide) prime_29 upper_29_936 (lower_trivial (oddPrimorial 29) 8)

theorem upper_31_936 : Upper (oddPrimorial 31) 936 330 :=
  upper_step 30 127 936 330 0
    (by decide) prime_30 upper_30_936 (lower_trivial (oddPrimorial 30) 7)

theorem upper_32_936 : Upper (oddPrimorial 32) 936 330 :=
  upper_step 31 131 936 330 0
    (by decide) prime_31 upper_31_936 (lower_trivial (oddPrimorial 31) 7)

theorem upper_33_936 : Upper (oddPrimorial 33) 936 330 :=
  upper_step 32 137 936 330 0
    (by decide) prime_32 upper_32_936 (lower_trivial (oddPrimorial 32) 6)

theorem upper_34_936 : Upper (oddPrimorial 34) 936 330 :=
  upper_step 33 139 936 330 0
    (by decide) prime_33 upper_33_936 (lower_trivial (oddPrimorial 33) 6)

theorem upper_35_936 : Upper (oddPrimorial 35) 936 330 :=
  upper_step 34 149 936 330 0
    (by decide) prime_34 upper_34_936 (lower_trivial (oddPrimorial 34) 6)

theorem upper_36_936 : Upper (oddPrimorial 36) 936 330 :=
  upper_step 35 151 936 330 0
    (by decide) prime_35 upper_35_936 (lower_trivial (oddPrimorial 35) 6)

theorem upper_37_936 : Upper (oddPrimorial 37) 936 330 :=
  upper_step 36 157 936 330 0
    (by decide) prime_36 upper_36_936 (lower_trivial (oddPrimorial 36) 5)

theorem upper_38_936 : Upper (oddPrimorial 38) 936 330 :=
  upper_step 37 163 936 330 0
    (by decide) prime_37 upper_37_936 (lower_trivial (oddPrimorial 37) 5)

theorem upper_39_936 : Upper (oddPrimorial 39) 936 330 :=
  upper_step 38 167 936 330 0
    (by decide) prime_38 upper_38_936 (lower_trivial (oddPrimorial 38) 5)

theorem upper_40_936 : Upper (oddPrimorial 40) 936 330 :=
  upper_step 39 173 936 330 0
    (by decide) prime_39 upper_39_936 (lower_trivial (oddPrimorial 39) 5)

theorem upper_41_936 : Upper (oddPrimorial 41) 936 330 :=
  upper_step 40 179 936 330 0
    (by decide) prime_40 upper_40_936 (lower_trivial (oddPrimorial 40) 5)

theorem upper_42_936 : Upper (oddPrimorial 42) 936 330 :=
  upper_step 41 181 936 330 0
    (by decide) prime_41 upper_41_936 (lower_trivial (oddPrimorial 41) 5)

theorem upper_43_936 : Upper (oddPrimorial 43) 936 330 :=
  upper_step 42 191 936 330 0
    (by decide) prime_42 upper_42_936 (lower_trivial (oddPrimorial 42) 4)

theorem upper_44_936 : Upper (oddPrimorial 44) 936 330 :=
  upper_step 43 193 936 330 0
    (by decide) prime_43 upper_43_936 (lower_trivial (oddPrimorial 43) 4)

theorem upper_45_936 : Upper (oddPrimorial 45) 936 330 :=
  upper_step 44 197 936 330 0
    (by decide) prime_44 upper_44_936 (lower_trivial (oddPrimorial 44) 4)

theorem upper_46_936 : Upper (oddPrimorial 46) 936 330 :=
  upper_step 45 199 936 330 0
    (by decide) prime_45 upper_45_936 (lower_trivial (oddPrimorial 45) 4)

theorem upper_47_936 : Upper (oddPrimorial 47) 936 330 :=
  upper_step 46 211 936 330 0
    (by decide) prime_46 upper_46_936 (lower_trivial (oddPrimorial 46) 4)

theorem upper_48_936 : Upper (oddPrimorial 48) 936 330 :=
  upper_step 47 223 936 330 0
    (by decide) prime_47 upper_47_936 (lower_trivial (oddPrimorial 47) 4)

theorem upper_49_936 : Upper (oddPrimorial 49) 936 330 :=
  upper_step 48 227 936 330 0
    (by decide) prime_48 upper_48_936 (lower_trivial (oddPrimorial 48) 4)

theorem upper_50_936 : Upper (oddPrimorial 50) 936 330 :=
  upper_step 49 229 936 330 0
    (by decide) prime_49 upper_49_936 (lower_trivial (oddPrimorial 49) 4)

theorem upper_51_936 : Upper (oddPrimorial 51) 936 330 :=
  upper_step 50 233 936 330 0
    (by decide) prime_50 upper_50_936 (lower_trivial (oddPrimorial 50) 4)

theorem upper_4_960 : Upper (oddPrimorial 4) 960 440 :=
  upper_base 960 8 wheel_upper_15

theorem upper_5_960 : Upper (oddPrimorial 5) 960 402 :=
  upper_step 4 11 960 440 38
    (by decide) prime_4 upper_4_960 lower_4_87

theorem upper_6_960 : Upper (oddPrimorial 6) 960 376 :=
  upper_step 5 13 960 402 26
    (by decide) prime_5 upper_5_960 lower_5_73

theorem upper_7_960 : Upper (oddPrimorial 7) 960 360 :=
  upper_step 6 17 960 376 16
    (by decide) prime_6 upper_6_960 lower_6_56

theorem upper_8_960 : Upper (oddPrimorial 8) 960 348 :=
  upper_step 7 19 960 360 12
    (by decide) prime_7 upper_7_960 lower_7_50

theorem upper_9_960 : Upper (oddPrimorial 9) 960 341 :=
  upper_step 8 23 960 348 7
    (by decide) prime_8 upper_8_960 lower_8_41

theorem upper_10_960 : Upper (oddPrimorial 10) 960 337 :=
  upper_step 9 29 960 341 4
    (by decide) prime_9 upper_9_960 lower_9_33

theorem upper_11_960 : Upper (oddPrimorial 11) 960 337 :=
  upper_step 10 31 960 337 0
    (by decide) prime_10 upper_10_960 (lower_trivial (oddPrimorial 10) 30)

theorem upper_12_960 : Upper (oddPrimorial 12) 960 337 :=
  upper_step 11 37 960 337 0
    (by decide) prime_11 upper_11_960 (lower_trivial (oddPrimorial 11) 25)

theorem upper_13_960 : Upper (oddPrimorial 13) 960 337 :=
  upper_step 12 41 960 337 0
    (by decide) prime_12 upper_12_960 (lower_trivial (oddPrimorial 12) 23)

theorem upper_14_960 : Upper (oddPrimorial 14) 960 337 :=
  upper_step 13 43 960 337 0
    (by decide) prime_13 upper_13_960 (lower_trivial (oddPrimorial 13) 22)

theorem upper_15_960 : Upper (oddPrimorial 15) 960 337 :=
  upper_step 14 47 960 337 0
    (by decide) prime_14 upper_14_960 (lower_trivial (oddPrimorial 14) 20)

theorem upper_16_960 : Upper (oddPrimorial 16) 960 337 :=
  upper_step 15 53 960 337 0
    (by decide) prime_15 upper_15_960 (lower_trivial (oddPrimorial 15) 18)

theorem upper_17_960 : Upper (oddPrimorial 17) 960 337 :=
  upper_step 16 59 960 337 0
    (by decide) prime_16 upper_16_960 (lower_trivial (oddPrimorial 16) 16)

theorem upper_18_960 : Upper (oddPrimorial 18) 960 337 :=
  upper_step 17 61 960 337 0
    (by decide) prime_17 upper_17_960 (lower_trivial (oddPrimorial 17) 15)

theorem upper_19_960 : Upper (oddPrimorial 19) 960 337 :=
  upper_step 18 67 960 337 0
    (by decide) prime_18 upper_18_960 (lower_trivial (oddPrimorial 18) 14)

theorem upper_20_960 : Upper (oddPrimorial 20) 960 337 :=
  upper_step 19 71 960 337 0
    (by decide) prime_19 upper_19_960 (lower_trivial (oddPrimorial 19) 13)

theorem upper_21_960 : Upper (oddPrimorial 21) 960 337 :=
  upper_step 20 73 960 337 0
    (by decide) prime_20 upper_20_960 (lower_trivial (oddPrimorial 20) 13)

theorem upper_22_960 : Upper (oddPrimorial 22) 960 337 :=
  upper_step 21 79 960 337 0
    (by decide) prime_21 upper_21_960 (lower_trivial (oddPrimorial 21) 12)

theorem upper_23_960 : Upper (oddPrimorial 23) 960 337 :=
  upper_step 22 83 960 337 0
    (by decide) prime_22 upper_22_960 (lower_trivial (oddPrimorial 22) 11)

theorem upper_24_960 : Upper (oddPrimorial 24) 960 337 :=
  upper_step 23 89 960 337 0
    (by decide) prime_23 upper_23_960 (lower_trivial (oddPrimorial 23) 10)

theorem upper_25_960 : Upper (oddPrimorial 25) 960 337 :=
  upper_step 24 97 960 337 0
    (by decide) prime_24 upper_24_960 (lower_trivial (oddPrimorial 24) 9)

theorem upper_26_960 : Upper (oddPrimorial 26) 960 337 :=
  upper_step 25 101 960 337 0
    (by decide) prime_25 upper_25_960 (lower_trivial (oddPrimorial 25) 9)

theorem upper_27_960 : Upper (oddPrimorial 27) 960 337 :=
  upper_step 26 103 960 337 0
    (by decide) prime_26 upper_26_960 (lower_trivial (oddPrimorial 26) 9)

theorem upper_28_960 : Upper (oddPrimorial 28) 960 337 :=
  upper_step 27 107 960 337 0
    (by decide) prime_27 upper_27_960 (lower_trivial (oddPrimorial 27) 8)

theorem upper_29_960 : Upper (oddPrimorial 29) 960 337 :=
  upper_step 28 109 960 337 0
    (by decide) prime_28 upper_28_960 (lower_trivial (oddPrimorial 28) 8)

theorem upper_30_960 : Upper (oddPrimorial 30) 960 337 :=
  upper_step 29 113 960 337 0
    (by decide) prime_29 upper_29_960 (lower_trivial (oddPrimorial 29) 8)

theorem upper_31_960 : Upper (oddPrimorial 31) 960 337 :=
  upper_step 30 127 960 337 0
    (by decide) prime_30 upper_30_960 (lower_trivial (oddPrimorial 30) 7)

theorem upper_32_960 : Upper (oddPrimorial 32) 960 337 :=
  upper_step 31 131 960 337 0
    (by decide) prime_31 upper_31_960 (lower_trivial (oddPrimorial 31) 7)

theorem upper_33_960 : Upper (oddPrimorial 33) 960 337 :=
  upper_step 32 137 960 337 0
    (by decide) prime_32 upper_32_960 (lower_trivial (oddPrimorial 32) 7)

theorem upper_34_960 : Upper (oddPrimorial 34) 960 337 :=
  upper_step 33 139 960 337 0
    (by decide) prime_33 upper_33_960 (lower_trivial (oddPrimorial 33) 6)

theorem upper_35_960 : Upper (oddPrimorial 35) 960 337 :=
  upper_step 34 149 960 337 0
    (by decide) prime_34 upper_34_960 (lower_trivial (oddPrimorial 34) 6)

theorem upper_36_960 : Upper (oddPrimorial 36) 960 337 :=
  upper_step 35 151 960 337 0
    (by decide) prime_35 upper_35_960 (lower_trivial (oddPrimorial 35) 6)

theorem upper_37_960 : Upper (oddPrimorial 37) 960 337 :=
  upper_step 36 157 960 337 0
    (by decide) prime_36 upper_36_960 (lower_trivial (oddPrimorial 36) 6)

theorem upper_38_960 : Upper (oddPrimorial 38) 960 337 :=
  upper_step 37 163 960 337 0
    (by decide) prime_37 upper_37_960 (lower_trivial (oddPrimorial 37) 5)

theorem upper_39_960 : Upper (oddPrimorial 39) 960 337 :=
  upper_step 38 167 960 337 0
    (by decide) prime_38 upper_38_960 (lower_trivial (oddPrimorial 38) 5)

theorem upper_40_960 : Upper (oddPrimorial 40) 960 337 :=
  upper_step 39 173 960 337 0
    (by decide) prime_39 upper_39_960 (lower_trivial (oddPrimorial 39) 5)

theorem upper_41_960 : Upper (oddPrimorial 41) 960 337 :=
  upper_step 40 179 960 337 0
    (by decide) prime_40 upper_40_960 (lower_trivial (oddPrimorial 40) 5)

theorem upper_42_960 : Upper (oddPrimorial 42) 960 337 :=
  upper_step 41 181 960 337 0
    (by decide) prime_41 upper_41_960 (lower_trivial (oddPrimorial 41) 5)

theorem upper_43_960 : Upper (oddPrimorial 43) 960 337 :=
  upper_step 42 191 960 337 0
    (by decide) prime_42 upper_42_960 (lower_trivial (oddPrimorial 42) 5)

theorem upper_44_960 : Upper (oddPrimorial 44) 960 337 :=
  upper_step 43 193 960 337 0
    (by decide) prime_43 upper_43_960 (lower_trivial (oddPrimorial 43) 4)

theorem upper_45_960 : Upper (oddPrimorial 45) 960 337 :=
  upper_step 44 197 960 337 0
    (by decide) prime_44 upper_44_960 (lower_trivial (oddPrimorial 44) 4)

theorem upper_46_960 : Upper (oddPrimorial 46) 960 337 :=
  upper_step 45 199 960 337 0
    (by decide) prime_45 upper_45_960 (lower_trivial (oddPrimorial 45) 4)

theorem upper_47_960 : Upper (oddPrimorial 47) 960 337 :=
  upper_step 46 211 960 337 0
    (by decide) prime_46 upper_46_960 (lower_trivial (oddPrimorial 46) 4)

theorem upper_48_960 : Upper (oddPrimorial 48) 960 337 :=
  upper_step 47 223 960 337 0
    (by decide) prime_47 upper_47_960 (lower_trivial (oddPrimorial 47) 4)

theorem upper_49_960 : Upper (oddPrimorial 49) 960 337 :=
  upper_step 48 227 960 337 0
    (by decide) prime_48 upper_48_960 (lower_trivial (oddPrimorial 48) 4)

theorem upper_50_960 : Upper (oddPrimorial 50) 960 337 :=
  upper_step 49 229 960 337 0
    (by decide) prime_49 upper_49_960 (lower_trivial (oddPrimorial 49) 4)

theorem upper_4_229 : Upper (oddPrimorial 4) 229 107 :=
  upper_base 229 11 wheel_upper_19

theorem upper_5_229 : Upper (oddPrimorial 5) 229 99 :=
  upper_step 4 11 229 107 8
    (by decide) prime_4 upper_4_229 lower_4_20

theorem upper_6_229 : Upper (oddPrimorial 6) 229 95 :=
  upper_step 5 13 229 99 4
    (by decide) prime_5 upper_5_229 lower_5_17

theorem upper_7_229 : Upper (oddPrimorial 7) 229 94 :=
  upper_step 6 17 229 95 1
    (by decide) prime_6 upper_6_229 lower_6_13

theorem upper_8_229 : Upper (oddPrimorial 8) 229 94 :=
  upper_step 7 19 229 94 0
    (by decide) prime_7 upper_7_229 (lower_trivial (oddPrimorial 7) 12)

theorem upper_9_229 : Upper (oddPrimorial 9) 229 94 :=
  upper_step 8 23 229 94 0
    (by decide) prime_8 upper_8_229 (lower_trivial (oddPrimorial 8) 9)

theorem upper_10_229 : Upper (oddPrimorial 10) 229 94 :=
  upper_step 9 29 229 94 0
    (by decide) prime_9 upper_9_229 (lower_trivial (oddPrimorial 9) 7)

theorem upper_11_229 : Upper (oddPrimorial 11) 229 94 :=
  upper_step 10 31 229 94 0
    (by decide) prime_10 upper_10_229 (lower_trivial (oddPrimorial 10) 7)

theorem upper_12_229 : Upper (oddPrimorial 12) 229 94 :=
  upper_step 11 37 229 94 0
    (by decide) prime_11 upper_11_229 (lower_trivial (oddPrimorial 11) 6)

theorem upper_13_229 : Upper (oddPrimorial 13) 229 94 :=
  upper_step 12 41 229 94 0
    (by decide) prime_12 upper_12_229 (lower_trivial (oddPrimorial 12) 5)

theorem upper_14_229 : Upper (oddPrimorial 14) 229 94 :=
  upper_step 13 43 229 94 0
    (by decide) prime_13 upper_13_229 (lower_trivial (oddPrimorial 13) 5)

theorem upper_15_229 : Upper (oddPrimorial 15) 229 94 :=
  upper_step 14 47 229 94 0
    (by decide) prime_14 upper_14_229 (lower_trivial (oddPrimorial 14) 4)

theorem upper_16_229 : Upper (oddPrimorial 16) 229 94 :=
  upper_step 15 53 229 94 0
    (by decide) prime_15 upper_15_229 (lower_trivial (oddPrimorial 15) 4)

theorem upper_17_229 : Upper (oddPrimorial 17) 229 94 :=
  upper_step 16 59 229 94 0
    (by decide) prime_16 upper_16_229 (lower_trivial (oddPrimorial 16) 3)

theorem upper_18_229 : Upper (oddPrimorial 18) 229 94 :=
  upper_step 17 61 229 94 0
    (by decide) prime_17 upper_17_229 (lower_trivial (oddPrimorial 17) 3)

theorem upper_19_229 : Upper (oddPrimorial 19) 229 94 :=
  upper_step 18 67 229 94 0
    (by decide) prime_18 upper_18_229 (lower_trivial (oddPrimorial 18) 3)

theorem upper_20_229 : Upper (oddPrimorial 20) 229 94 :=
  upper_step 19 71 229 94 0
    (by decide) prime_19 upper_19_229 (lower_trivial (oddPrimorial 19) 3)

theorem upper_21_229 : Upper (oddPrimorial 21) 229 94 :=
  upper_step 20 73 229 94 0
    (by decide) prime_20 upper_20_229 (lower_trivial (oddPrimorial 20) 3)

theorem upper_22_229 : Upper (oddPrimorial 22) 229 94 :=
  upper_step 21 79 229 94 0
    (by decide) prime_21 upper_21_229 (lower_trivial (oddPrimorial 21) 2)

theorem upper_23_229 : Upper (oddPrimorial 23) 229 94 :=
  upper_step 22 83 229 94 0
    (by decide) prime_22 upper_22_229 (lower_trivial (oddPrimorial 22) 2)

theorem upper_24_229 : Upper (oddPrimorial 24) 229 94 :=
  upper_step 23 89 229 94 0
    (by decide) prime_23 upper_23_229 (lower_trivial (oddPrimorial 23) 2)

theorem upper_25_229 : Upper (oddPrimorial 25) 229 94 :=
  upper_step 24 97 229 94 0
    (by decide) prime_24 upper_24_229 (lower_trivial (oddPrimorial 24) 2)

theorem upper_26_229 : Upper (oddPrimorial 26) 229 94 :=
  upper_step 25 101 229 94 0
    (by decide) prime_25 upper_25_229 (lower_trivial (oddPrimorial 25) 2)

theorem upper_27_229 : Upper (oddPrimorial 27) 229 94 :=
  upper_step 26 103 229 94 0
    (by decide) prime_26 upper_26_229 (lower_trivial (oddPrimorial 26) 2)

theorem upper_28_229 : Upper (oddPrimorial 28) 229 94 :=
  upper_step 27 107 229 94 0
    (by decide) prime_27 upper_27_229 (lower_trivial (oddPrimorial 27) 2)

theorem upper_29_229 : Upper (oddPrimorial 29) 229 94 :=
  upper_step 28 109 229 94 0
    (by decide) prime_28 upper_28_229 (lower_trivial (oddPrimorial 28) 2)

theorem upper_30_229 : Upper (oddPrimorial 30) 229 94 :=
  upper_step 29 113 229 94 0
    (by decide) prime_29 upper_29_229 (lower_trivial (oddPrimorial 29) 2)

theorem upper_31_229 : Upper (oddPrimorial 31) 229 94 :=
  upper_step 30 127 229 94 0
    (by decide) prime_30 upper_30_229 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_229 : Upper (oddPrimorial 32) 229 94 :=
  upper_step 31 131 229 94 0
    (by decide) prime_31 upper_31_229 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_229 : Upper (oddPrimorial 33) 229 94 :=
  upper_step 32 137 229 94 0
    (by decide) prime_32 upper_32_229 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_229 : Upper (oddPrimorial 34) 229 94 :=
  upper_step 33 139 229 94 0
    (by decide) prime_33 upper_33_229 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_229 : Upper (oddPrimorial 35) 229 94 :=
  upper_step 34 149 229 94 0
    (by decide) prime_34 upper_34_229 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_229 : Upper (oddPrimorial 36) 229 94 :=
  upper_step 35 151 229 94 0
    (by decide) prime_35 upper_35_229 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_229 : Upper (oddPrimorial 37) 229 94 :=
  upper_step 36 157 229 94 0
    (by decide) prime_36 upper_36_229 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_229 : Upper (oddPrimorial 38) 229 94 :=
  upper_step 37 163 229 94 0
    (by decide) prime_37 upper_37_229 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_229 : Upper (oddPrimorial 39) 229 94 :=
  upper_step 38 167 229 94 0
    (by decide) prime_38 upper_38_229 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_229 : Upper (oddPrimorial 40) 229 94 :=
  upper_step 39 173 229 94 0
    (by decide) prime_39 upper_39_229 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_229 : Upper (oddPrimorial 41) 229 94 :=
  upper_step 40 179 229 94 0
    (by decide) prime_40 upper_40_229 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_229 : Upper (oddPrimorial 42) 229 94 :=
  upper_step 41 181 229 94 0
    (by decide) prime_41 upper_41_229 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_229 : Upper (oddPrimorial 43) 229 94 :=
  upper_step 42 191 229 94 0
    (by decide) prime_42 upper_42_229 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_229 : Upper (oddPrimorial 44) 229 94 :=
  upper_step 43 193 229 94 0
    (by decide) prime_43 upper_43_229 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_229 : Upper (oddPrimorial 45) 229 94 :=
  upper_step 44 197 229 94 0
    (by decide) prime_44 upper_44_229 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_229 : Upper (oddPrimorial 46) 229 94 :=
  upper_step 45 199 229 94 0
    (by decide) prime_45 upper_45_229 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_229 : Upper (oddPrimorial 47) 229 94 :=
  upper_step 46 211 229 94 0
    (by decide) prime_46 upper_46_229 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_229 : Upper (oddPrimorial 48) 229 94 :=
  upper_step 47 223 229 94 0
    (by decide) prime_47 upper_47_229 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_229 : Upper (oddPrimorial 49) 229 94 :=
  upper_step 48 227 229 94 0
    (by decide) prime_48 upper_48_229 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_229 : Upper (oddPrimorial 50) 229 94 :=
  upper_step 49 229 229 94 0
    (by decide) prime_49 upper_49_229 (lower_trivial (oddPrimorial 49) 1)

theorem upper_4_225 : Upper (oddPrimorial 4) 225 104 :=
  upper_base 225 8 wheel_upper_15

theorem upper_5_225 : Upper (oddPrimorial 5) 225 96 :=
  upper_step 4 11 225 104 8
    (by decide) prime_4 upper_4_225 lower_4_20

theorem upper_6_225 : Upper (oddPrimorial 6) 225 92 :=
  upper_step 5 13 225 96 4
    (by decide) prime_5 upper_5_225 lower_5_17

theorem upper_7_225 : Upper (oddPrimorial 7) 225 91 :=
  upper_step 6 17 225 92 1
    (by decide) prime_6 upper_6_225 lower_6_13

theorem upper_8_225 : Upper (oddPrimorial 8) 225 91 :=
  upper_step 7 19 225 91 0
    (by decide) prime_7 upper_7_225 (lower_trivial (oddPrimorial 7) 11)

theorem upper_9_225 : Upper (oddPrimorial 9) 225 91 :=
  upper_step 8 23 225 91 0
    (by decide) prime_8 upper_8_225 (lower_trivial (oddPrimorial 8) 9)

theorem upper_10_225 : Upper (oddPrimorial 10) 225 91 :=
  upper_step 9 29 225 91 0
    (by decide) prime_9 upper_9_225 (lower_trivial (oddPrimorial 9) 7)

theorem upper_11_225 : Upper (oddPrimorial 11) 225 91 :=
  upper_step 10 31 225 91 0
    (by decide) prime_10 upper_10_225 (lower_trivial (oddPrimorial 10) 7)

theorem upper_12_225 : Upper (oddPrimorial 12) 225 91 :=
  upper_step 11 37 225 91 0
    (by decide) prime_11 upper_11_225 (lower_trivial (oddPrimorial 11) 6)

theorem upper_13_225 : Upper (oddPrimorial 13) 225 91 :=
  upper_step 12 41 225 91 0
    (by decide) prime_12 upper_12_225 (lower_trivial (oddPrimorial 12) 5)

theorem upper_14_225 : Upper (oddPrimorial 14) 225 91 :=
  upper_step 13 43 225 91 0
    (by decide) prime_13 upper_13_225 (lower_trivial (oddPrimorial 13) 5)

theorem upper_15_225 : Upper (oddPrimorial 15) 225 91 :=
  upper_step 14 47 225 91 0
    (by decide) prime_14 upper_14_225 (lower_trivial (oddPrimorial 14) 4)

theorem upper_16_225 : Upper (oddPrimorial 16) 225 91 :=
  upper_step 15 53 225 91 0
    (by decide) prime_15 upper_15_225 (lower_trivial (oddPrimorial 15) 4)

theorem upper_17_225 : Upper (oddPrimorial 17) 225 91 :=
  upper_step 16 59 225 91 0
    (by decide) prime_16 upper_16_225 (lower_trivial (oddPrimorial 16) 3)

theorem upper_18_225 : Upper (oddPrimorial 18) 225 91 :=
  upper_step 17 61 225 91 0
    (by decide) prime_17 upper_17_225 (lower_trivial (oddPrimorial 17) 3)

theorem upper_19_225 : Upper (oddPrimorial 19) 225 91 :=
  upper_step 18 67 225 91 0
    (by decide) prime_18 upper_18_225 (lower_trivial (oddPrimorial 18) 3)

theorem upper_20_225 : Upper (oddPrimorial 20) 225 91 :=
  upper_step 19 71 225 91 0
    (by decide) prime_19 upper_19_225 (lower_trivial (oddPrimorial 19) 3)

theorem upper_21_225 : Upper (oddPrimorial 21) 225 91 :=
  upper_step 20 73 225 91 0
    (by decide) prime_20 upper_20_225 (lower_trivial (oddPrimorial 20) 3)

theorem upper_22_225 : Upper (oddPrimorial 22) 225 91 :=
  upper_step 21 79 225 91 0
    (by decide) prime_21 upper_21_225 (lower_trivial (oddPrimorial 21) 2)

theorem upper_23_225 : Upper (oddPrimorial 23) 225 91 :=
  upper_step 22 83 225 91 0
    (by decide) prime_22 upper_22_225 (lower_trivial (oddPrimorial 22) 2)

theorem upper_24_225 : Upper (oddPrimorial 24) 225 91 :=
  upper_step 23 89 225 91 0
    (by decide) prime_23 upper_23_225 (lower_trivial (oddPrimorial 23) 2)

theorem upper_25_225 : Upper (oddPrimorial 25) 225 91 :=
  upper_step 24 97 225 91 0
    (by decide) prime_24 upper_24_225 (lower_trivial (oddPrimorial 24) 2)

theorem upper_26_225 : Upper (oddPrimorial 26) 225 91 :=
  upper_step 25 101 225 91 0
    (by decide) prime_25 upper_25_225 (lower_trivial (oddPrimorial 25) 2)

theorem upper_27_225 : Upper (oddPrimorial 27) 225 91 :=
  upper_step 26 103 225 91 0
    (by decide) prime_26 upper_26_225 (lower_trivial (oddPrimorial 26) 2)

theorem upper_28_225 : Upper (oddPrimorial 28) 225 91 :=
  upper_step 27 107 225 91 0
    (by decide) prime_27 upper_27_225 (lower_trivial (oddPrimorial 27) 2)

theorem upper_29_225 : Upper (oddPrimorial 29) 225 91 :=
  upper_step 28 109 225 91 0
    (by decide) prime_28 upper_28_225 (lower_trivial (oddPrimorial 28) 2)

theorem upper_30_225 : Upper (oddPrimorial 30) 225 91 :=
  upper_step 29 113 225 91 0
    (by decide) prime_29 upper_29_225 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_225 : Upper (oddPrimorial 31) 225 91 :=
  upper_step 30 127 225 91 0
    (by decide) prime_30 upper_30_225 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_225 : Upper (oddPrimorial 32) 225 91 :=
  upper_step 31 131 225 91 0
    (by decide) prime_31 upper_31_225 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_225 : Upper (oddPrimorial 33) 225 91 :=
  upper_step 32 137 225 91 0
    (by decide) prime_32 upper_32_225 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_225 : Upper (oddPrimorial 34) 225 91 :=
  upper_step 33 139 225 91 0
    (by decide) prime_33 upper_33_225 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_225 : Upper (oddPrimorial 35) 225 91 :=
  upper_step 34 149 225 91 0
    (by decide) prime_34 upper_34_225 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_225 : Upper (oddPrimorial 36) 225 91 :=
  upper_step 35 151 225 91 0
    (by decide) prime_35 upper_35_225 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_225 : Upper (oddPrimorial 37) 225 91 :=
  upper_step 36 157 225 91 0
    (by decide) prime_36 upper_36_225 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_225 : Upper (oddPrimorial 38) 225 91 :=
  upper_step 37 163 225 91 0
    (by decide) prime_37 upper_37_225 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_225 : Upper (oddPrimorial 39) 225 91 :=
  upper_step 38 167 225 91 0
    (by decide) prime_38 upper_38_225 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_225 : Upper (oddPrimorial 40) 225 91 :=
  upper_step 39 173 225 91 0
    (by decide) prime_39 upper_39_225 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_225 : Upper (oddPrimorial 41) 225 91 :=
  upper_step 40 179 225 91 0
    (by decide) prime_40 upper_40_225 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_225 : Upper (oddPrimorial 42) 225 91 :=
  upper_step 41 181 225 91 0
    (by decide) prime_41 upper_41_225 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_225 : Upper (oddPrimorial 43) 225 91 :=
  upper_step 42 191 225 91 0
    (by decide) prime_42 upper_42_225 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_225 : Upper (oddPrimorial 44) 225 91 :=
  upper_step 43 193 225 91 0
    (by decide) prime_43 upper_43_225 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_225 : Upper (oddPrimorial 45) 225 91 :=
  upper_step 44 197 225 91 0
    (by decide) prime_44 upper_44_225 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_225 : Upper (oddPrimorial 46) 225 91 :=
  upper_step 45 199 225 91 0
    (by decide) prime_45 upper_45_225 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_225 : Upper (oddPrimorial 47) 225 91 :=
  upper_step 46 211 225 91 0
    (by decide) prime_46 upper_46_225 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_225 : Upper (oddPrimorial 48) 225 91 :=
  upper_step 47 223 225 91 0
    (by decide) prime_47 upper_47_225 (lower_trivial (oddPrimorial 47) 1)

theorem lower_4_201 : Lower (oddPrimorial 4) 201 90 :=
  lower_base 201 42 wheel_lower_96

theorem upper_4_201 : Upper (oddPrimorial 4) 201 94 :=
  upper_base 201 46 wheel_upper_96

theorem upper_5_201 : Upper (oddPrimorial 5) 201 87 :=
  upper_step 4 11 201 94 7
    (by decide) prime_4 upper_4_201 lower_4_18

theorem upper_6_201 : Upper (oddPrimorial 6) 201 83 :=
  upper_step 5 13 201 87 4
    (by decide) prime_5 upper_5_201 lower_5_15

theorem upper_7_201 : Upper (oddPrimorial 7) 201 82 :=
  upper_step 6 17 201 83 1
    (by decide) prime_6 upper_6_201 lower_6_11

theorem upper_8_201 : Upper (oddPrimorial 8) 201 82 :=
  upper_step 7 19 201 82 0
    (by decide) prime_7 upper_7_201 (lower_trivial (oddPrimorial 7) 10)

theorem upper_9_201 : Upper (oddPrimorial 9) 201 82 :=
  upper_step 8 23 201 82 0
    (by decide) prime_8 upper_8_201 (lower_trivial (oddPrimorial 8) 8)

theorem upper_10_201 : Upper (oddPrimorial 10) 201 82 :=
  upper_step 9 29 201 82 0
    (by decide) prime_9 upper_9_201 (lower_trivial (oddPrimorial 9) 6)

theorem upper_11_201 : Upper (oddPrimorial 11) 201 82 :=
  upper_step 10 31 201 82 0
    (by decide) prime_10 upper_10_201 (lower_trivial (oddPrimorial 10) 6)

theorem upper_12_201 : Upper (oddPrimorial 12) 201 82 :=
  upper_step 11 37 201 82 0
    (by decide) prime_11 upper_11_201 (lower_trivial (oddPrimorial 11) 5)

theorem upper_13_201 : Upper (oddPrimorial 13) 201 82 :=
  upper_step 12 41 201 82 0
    (by decide) prime_12 upper_12_201 (lower_trivial (oddPrimorial 12) 4)

theorem upper_14_201 : Upper (oddPrimorial 14) 201 82 :=
  upper_step 13 43 201 82 0
    (by decide) prime_13 upper_13_201 (lower_trivial (oddPrimorial 13) 4)

theorem upper_15_201 : Upper (oddPrimorial 15) 201 82 :=
  upper_step 14 47 201 82 0
    (by decide) prime_14 upper_14_201 (lower_trivial (oddPrimorial 14) 4)

theorem upper_16_201 : Upper (oddPrimorial 16) 201 82 :=
  upper_step 15 53 201 82 0
    (by decide) prime_15 upper_15_201 (lower_trivial (oddPrimorial 15) 3)

theorem upper_17_201 : Upper (oddPrimorial 17) 201 82 :=
  upper_step 16 59 201 82 0
    (by decide) prime_16 upper_16_201 (lower_trivial (oddPrimorial 16) 3)

theorem upper_18_201 : Upper (oddPrimorial 18) 201 82 :=
  upper_step 17 61 201 82 0
    (by decide) prime_17 upper_17_201 (lower_trivial (oddPrimorial 17) 3)

theorem upper_19_201 : Upper (oddPrimorial 19) 201 82 :=
  upper_step 18 67 201 82 0
    (by decide) prime_18 upper_18_201 (lower_trivial (oddPrimorial 18) 3)

theorem upper_20_201 : Upper (oddPrimorial 20) 201 82 :=
  upper_step 19 71 201 82 0
    (by decide) prime_19 upper_19_201 (lower_trivial (oddPrimorial 19) 2)

theorem upper_21_201 : Upper (oddPrimorial 21) 201 82 :=
  upper_step 20 73 201 82 0
    (by decide) prime_20 upper_20_201 (lower_trivial (oddPrimorial 20) 2)

theorem upper_22_201 : Upper (oddPrimorial 22) 201 82 :=
  upper_step 21 79 201 82 0
    (by decide) prime_21 upper_21_201 (lower_trivial (oddPrimorial 21) 2)

theorem upper_23_201 : Upper (oddPrimorial 23) 201 82 :=
  upper_step 22 83 201 82 0
    (by decide) prime_22 upper_22_201 (lower_trivial (oddPrimorial 22) 2)

theorem upper_24_201 : Upper (oddPrimorial 24) 201 82 :=
  upper_step 23 89 201 82 0
    (by decide) prime_23 upper_23_201 (lower_trivial (oddPrimorial 23) 2)

theorem upper_25_201 : Upper (oddPrimorial 25) 201 82 :=
  upper_step 24 97 201 82 0
    (by decide) prime_24 upper_24_201 (lower_trivial (oddPrimorial 24) 2)

theorem upper_26_201 : Upper (oddPrimorial 26) 201 82 :=
  upper_step 25 101 201 82 0
    (by decide) prime_25 upper_25_201 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_201 : Upper (oddPrimorial 27) 201 82 :=
  upper_step 26 103 201 82 0
    (by decide) prime_26 upper_26_201 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_201 : Upper (oddPrimorial 28) 201 82 :=
  upper_step 27 107 201 82 0
    (by decide) prime_27 upper_27_201 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_201 : Upper (oddPrimorial 29) 201 82 :=
  upper_step 28 109 201 82 0
    (by decide) prime_28 upper_28_201 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_201 : Upper (oddPrimorial 30) 201 82 :=
  upper_step 29 113 201 82 0
    (by decide) prime_29 upper_29_201 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_201 : Upper (oddPrimorial 31) 201 82 :=
  upper_step 30 127 201 82 0
    (by decide) prime_30 upper_30_201 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_201 : Upper (oddPrimorial 32) 201 82 :=
  upper_step 31 131 201 82 0
    (by decide) prime_31 upper_31_201 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_201 : Upper (oddPrimorial 33) 201 82 :=
  upper_step 32 137 201 82 0
    (by decide) prime_32 upper_32_201 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_201 : Upper (oddPrimorial 34) 201 82 :=
  upper_step 33 139 201 82 0
    (by decide) prime_33 upper_33_201 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_201 : Upper (oddPrimorial 35) 201 82 :=
  upper_step 34 149 201 82 0
    (by decide) prime_34 upper_34_201 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_201 : Upper (oddPrimorial 36) 201 82 :=
  upper_step 35 151 201 82 0
    (by decide) prime_35 upper_35_201 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_201 : Upper (oddPrimorial 37) 201 82 :=
  upper_step 36 157 201 82 0
    (by decide) prime_36 upper_36_201 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_201 : Upper (oddPrimorial 38) 201 82 :=
  upper_step 37 163 201 82 0
    (by decide) prime_37 upper_37_201 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_201 : Upper (oddPrimorial 39) 201 82 :=
  upper_step 38 167 201 82 0
    (by decide) prime_38 upper_38_201 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_201 : Upper (oddPrimorial 40) 201 82 :=
  upper_step 39 173 201 82 0
    (by decide) prime_39 upper_39_201 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_201 : Upper (oddPrimorial 41) 201 82 :=
  upper_step 40 179 201 82 0
    (by decide) prime_40 upper_40_201 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_201 : Upper (oddPrimorial 42) 201 82 :=
  upper_step 41 181 201 82 0
    (by decide) prime_41 upper_41_201 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_201 : Upper (oddPrimorial 43) 201 82 :=
  upper_step 42 191 201 82 0
    (by decide) prime_42 upper_42_201 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_201 : Upper (oddPrimorial 44) 201 82 :=
  upper_step 43 193 201 82 0
    (by decide) prime_43 upper_43_201 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_201 : Upper (oddPrimorial 45) 201 82 :=
  upper_step 44 197 201 82 0
    (by decide) prime_44 upper_44_201 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_201 : Upper (oddPrimorial 46) 201 82 :=
  upper_step 45 199 201 82 0
    (by decide) prime_45 upper_45_201 (lower_trivial (oddPrimorial 45) 1)

theorem upper_4_219 : Upper (oddPrimorial 4) 219 102 :=
  upper_base 219 6 wheel_upper_9

theorem upper_5_219 : Upper (oddPrimorial 5) 219 95 :=
  upper_step 4 11 219 102 7
    (by decide) prime_4 upper_4_219 lower_4_19

theorem upper_6_219 : Upper (oddPrimorial 6) 219 91 :=
  upper_step 5 13 219 95 4
    (by decide) prime_5 upper_5_219 lower_5_16

theorem upper_7_219 : Upper (oddPrimorial 7) 219 90 :=
  upper_step 6 17 219 91 1
    (by decide) prime_6 upper_6_219 lower_6_12

theorem upper_8_219 : Upper (oddPrimorial 8) 219 90 :=
  upper_step 7 19 219 90 0
    (by decide) prime_7 upper_7_219 (lower_trivial (oddPrimorial 7) 11)

theorem upper_9_219 : Upper (oddPrimorial 9) 219 90 :=
  upper_step 8 23 219 90 0
    (by decide) prime_8 upper_8_219 (lower_trivial (oddPrimorial 8) 9)

theorem upper_10_219 : Upper (oddPrimorial 10) 219 90 :=
  upper_step 9 29 219 90 0
    (by decide) prime_9 upper_9_219 (lower_trivial (oddPrimorial 9) 7)

theorem upper_11_219 : Upper (oddPrimorial 11) 219 90 :=
  upper_step 10 31 219 90 0
    (by decide) prime_10 upper_10_219 (lower_trivial (oddPrimorial 10) 7)

theorem upper_12_219 : Upper (oddPrimorial 12) 219 90 :=
  upper_step 11 37 219 90 0
    (by decide) prime_11 upper_11_219 (lower_trivial (oddPrimorial 11) 5)

theorem upper_13_219 : Upper (oddPrimorial 13) 219 90 :=
  upper_step 12 41 219 90 0
    (by decide) prime_12 upper_12_219 (lower_trivial (oddPrimorial 12) 5)

theorem upper_14_219 : Upper (oddPrimorial 14) 219 90 :=
  upper_step 13 43 219 90 0
    (by decide) prime_13 upper_13_219 (lower_trivial (oddPrimorial 13) 5)

theorem upper_15_219 : Upper (oddPrimorial 15) 219 90 :=
  upper_step 14 47 219 90 0
    (by decide) prime_14 upper_14_219 (lower_trivial (oddPrimorial 14) 4)

theorem upper_16_219 : Upper (oddPrimorial 16) 219 90 :=
  upper_step 15 53 219 90 0
    (by decide) prime_15 upper_15_219 (lower_trivial (oddPrimorial 15) 4)

theorem upper_17_219 : Upper (oddPrimorial 17) 219 90 :=
  upper_step 16 59 219 90 0
    (by decide) prime_16 upper_16_219 (lower_trivial (oddPrimorial 16) 3)

theorem upper_18_219 : Upper (oddPrimorial 18) 219 90 :=
  upper_step 17 61 219 90 0
    (by decide) prime_17 upper_17_219 (lower_trivial (oddPrimorial 17) 3)

theorem upper_19_219 : Upper (oddPrimorial 19) 219 90 :=
  upper_step 18 67 219 90 0
    (by decide) prime_18 upper_18_219 (lower_trivial (oddPrimorial 18) 3)

theorem upper_20_219 : Upper (oddPrimorial 20) 219 90 :=
  upper_step 19 71 219 90 0
    (by decide) prime_19 upper_19_219 (lower_trivial (oddPrimorial 19) 3)

theorem upper_21_219 : Upper (oddPrimorial 21) 219 90 :=
  upper_step 20 73 219 90 0
    (by decide) prime_20 upper_20_219 (lower_trivial (oddPrimorial 20) 3)

theorem upper_22_219 : Upper (oddPrimorial 22) 219 90 :=
  upper_step 21 79 219 90 0
    (by decide) prime_21 upper_21_219 (lower_trivial (oddPrimorial 21) 2)

theorem upper_23_219 : Upper (oddPrimorial 23) 219 90 :=
  upper_step 22 83 219 90 0
    (by decide) prime_22 upper_22_219 (lower_trivial (oddPrimorial 22) 2)

theorem upper_24_219 : Upper (oddPrimorial 24) 219 90 :=
  upper_step 23 89 219 90 0
    (by decide) prime_23 upper_23_219 (lower_trivial (oddPrimorial 23) 2)

theorem upper_25_219 : Upper (oddPrimorial 25) 219 90 :=
  upper_step 24 97 219 90 0
    (by decide) prime_24 upper_24_219 (lower_trivial (oddPrimorial 24) 2)

theorem upper_26_219 : Upper (oddPrimorial 26) 219 90 :=
  upper_step 25 101 219 90 0
    (by decide) prime_25 upper_25_219 (lower_trivial (oddPrimorial 25) 2)

theorem upper_27_219 : Upper (oddPrimorial 27) 219 90 :=
  upper_step 26 103 219 90 0
    (by decide) prime_26 upper_26_219 (lower_trivial (oddPrimorial 26) 2)

theorem upper_28_219 : Upper (oddPrimorial 28) 219 90 :=
  upper_step 27 107 219 90 0
    (by decide) prime_27 upper_27_219 (lower_trivial (oddPrimorial 27) 2)

theorem upper_29_219 : Upper (oddPrimorial 29) 219 90 :=
  upper_step 28 109 219 90 0
    (by decide) prime_28 upper_28_219 (lower_trivial (oddPrimorial 28) 2)

theorem upper_30_219 : Upper (oddPrimorial 30) 219 90 :=
  upper_step 29 113 219 90 0
    (by decide) prime_29 upper_29_219 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_219 : Upper (oddPrimorial 31) 219 90 :=
  upper_step 30 127 219 90 0
    (by decide) prime_30 upper_30_219 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_219 : Upper (oddPrimorial 32) 219 90 :=
  upper_step 31 131 219 90 0
    (by decide) prime_31 upper_31_219 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_219 : Upper (oddPrimorial 33) 219 90 :=
  upper_step 32 137 219 90 0
    (by decide) prime_32 upper_32_219 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_219 : Upper (oddPrimorial 34) 219 90 :=
  upper_step 33 139 219 90 0
    (by decide) prime_33 upper_33_219 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_219 : Upper (oddPrimorial 35) 219 90 :=
  upper_step 34 149 219 90 0
    (by decide) prime_34 upper_34_219 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_219 : Upper (oddPrimorial 36) 219 90 :=
  upper_step 35 151 219 90 0
    (by decide) prime_35 upper_35_219 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_219 : Upper (oddPrimorial 37) 219 90 :=
  upper_step 36 157 219 90 0
    (by decide) prime_36 upper_36_219 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_219 : Upper (oddPrimorial 38) 219 90 :=
  upper_step 37 163 219 90 0
    (by decide) prime_37 upper_37_219 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_219 : Upper (oddPrimorial 39) 219 90 :=
  upper_step 38 167 219 90 0
    (by decide) prime_38 upper_38_219 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_219 : Upper (oddPrimorial 40) 219 90 :=
  upper_step 39 173 219 90 0
    (by decide) prime_39 upper_39_219 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_219 : Upper (oddPrimorial 41) 219 90 :=
  upper_step 40 179 219 90 0
    (by decide) prime_40 upper_40_219 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_219 : Upper (oddPrimorial 42) 219 90 :=
  upper_step 41 181 219 90 0
    (by decide) prime_41 upper_41_219 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_219 : Upper (oddPrimorial 43) 219 90 :=
  upper_step 42 191 219 90 0
    (by decide) prime_42 upper_42_219 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_219 : Upper (oddPrimorial 44) 219 90 :=
  upper_step 43 193 219 90 0
    (by decide) prime_43 upper_43_219 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_219 : Upper (oddPrimorial 45) 219 90 :=
  upper_step 44 197 219 90 0
    (by decide) prime_44 upper_44_219 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_219 : Upper (oddPrimorial 46) 219 90 :=
  upper_step 45 199 219 90 0
    (by decide) prime_45 upper_45_219 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_219 : Upper (oddPrimorial 47) 219 90 :=
  upper_step 46 211 219 90 0
    (by decide) prime_46 upper_46_219 (lower_trivial (oddPrimorial 46) 1)

theorem upper_4_211 : Upper (oddPrimorial 4) 211 97 :=
  upper_base 211 1 wheel_upper_1

theorem upper_5_211 : Upper (oddPrimorial 5) 211 90 :=
  upper_step 4 11 211 97 7
    (by decide) prime_4 upper_4_211 lower_4_19

theorem upper_6_211 : Upper (oddPrimorial 6) 211 86 :=
  upper_step 5 13 211 90 4
    (by decide) prime_5 upper_5_211 lower_5_16

theorem upper_7_211 : Upper (oddPrimorial 7) 211 85 :=
  upper_step 6 17 211 86 1
    (by decide) prime_6 upper_6_211 lower_6_12

theorem upper_8_211 : Upper (oddPrimorial 8) 211 85 :=
  upper_step 7 19 211 85 0
    (by decide) prime_7 upper_7_211 (lower_trivial (oddPrimorial 7) 11)

theorem upper_9_211 : Upper (oddPrimorial 9) 211 85 :=
  upper_step 8 23 211 85 0
    (by decide) prime_8 upper_8_211 (lower_trivial (oddPrimorial 8) 9)

theorem upper_10_211 : Upper (oddPrimorial 10) 211 85 :=
  upper_step 9 29 211 85 0
    (by decide) prime_9 upper_9_211 (lower_trivial (oddPrimorial 9) 7)

theorem upper_11_211 : Upper (oddPrimorial 11) 211 85 :=
  upper_step 10 31 211 85 0
    (by decide) prime_10 upper_10_211 (lower_trivial (oddPrimorial 10) 6)

theorem upper_12_211 : Upper (oddPrimorial 12) 211 85 :=
  upper_step 11 37 211 85 0
    (by decide) prime_11 upper_11_211 (lower_trivial (oddPrimorial 11) 5)

theorem upper_13_211 : Upper (oddPrimorial 13) 211 85 :=
  upper_step 12 41 211 85 0
    (by decide) prime_12 upper_12_211 (lower_trivial (oddPrimorial 12) 5)

theorem upper_14_211 : Upper (oddPrimorial 14) 211 85 :=
  upper_step 13 43 211 85 0
    (by decide) prime_13 upper_13_211 (lower_trivial (oddPrimorial 13) 4)

theorem upper_15_211 : Upper (oddPrimorial 15) 211 85 :=
  upper_step 14 47 211 85 0
    (by decide) prime_14 upper_14_211 (lower_trivial (oddPrimorial 14) 4)

theorem upper_16_211 : Upper (oddPrimorial 16) 211 85 :=
  upper_step 15 53 211 85 0
    (by decide) prime_15 upper_15_211 (lower_trivial (oddPrimorial 15) 3)

theorem upper_17_211 : Upper (oddPrimorial 17) 211 85 :=
  upper_step 16 59 211 85 0
    (by decide) prime_16 upper_16_211 (lower_trivial (oddPrimorial 16) 3)

theorem upper_18_211 : Upper (oddPrimorial 18) 211 85 :=
  upper_step 17 61 211 85 0
    (by decide) prime_17 upper_17_211 (lower_trivial (oddPrimorial 17) 3)

theorem upper_19_211 : Upper (oddPrimorial 19) 211 85 :=
  upper_step 18 67 211 85 0
    (by decide) prime_18 upper_18_211 (lower_trivial (oddPrimorial 18) 3)

theorem upper_20_211 : Upper (oddPrimorial 20) 211 85 :=
  upper_step 19 71 211 85 0
    (by decide) prime_19 upper_19_211 (lower_trivial (oddPrimorial 19) 2)

theorem upper_21_211 : Upper (oddPrimorial 21) 211 85 :=
  upper_step 20 73 211 85 0
    (by decide) prime_20 upper_20_211 (lower_trivial (oddPrimorial 20) 2)

theorem upper_22_211 : Upper (oddPrimorial 22) 211 85 :=
  upper_step 21 79 211 85 0
    (by decide) prime_21 upper_21_211 (lower_trivial (oddPrimorial 21) 2)

theorem upper_23_211 : Upper (oddPrimorial 23) 211 85 :=
  upper_step 22 83 211 85 0
    (by decide) prime_22 upper_22_211 (lower_trivial (oddPrimorial 22) 2)

theorem upper_24_211 : Upper (oddPrimorial 24) 211 85 :=
  upper_step 23 89 211 85 0
    (by decide) prime_23 upper_23_211 (lower_trivial (oddPrimorial 23) 2)

theorem upper_25_211 : Upper (oddPrimorial 25) 211 85 :=
  upper_step 24 97 211 85 0
    (by decide) prime_24 upper_24_211 (lower_trivial (oddPrimorial 24) 2)

theorem upper_26_211 : Upper (oddPrimorial 26) 211 85 :=
  upper_step 25 101 211 85 0
    (by decide) prime_25 upper_25_211 (lower_trivial (oddPrimorial 25) 2)

theorem upper_27_211 : Upper (oddPrimorial 27) 211 85 :=
  upper_step 26 103 211 85 0
    (by decide) prime_26 upper_26_211 (lower_trivial (oddPrimorial 26) 2)

theorem upper_28_211 : Upper (oddPrimorial 28) 211 85 :=
  upper_step 27 107 211 85 0
    (by decide) prime_27 upper_27_211 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_211 : Upper (oddPrimorial 29) 211 85 :=
  upper_step 28 109 211 85 0
    (by decide) prime_28 upper_28_211 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_211 : Upper (oddPrimorial 30) 211 85 :=
  upper_step 29 113 211 85 0
    (by decide) prime_29 upper_29_211 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_211 : Upper (oddPrimorial 31) 211 85 :=
  upper_step 30 127 211 85 0
    (by decide) prime_30 upper_30_211 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_211 : Upper (oddPrimorial 32) 211 85 :=
  upper_step 31 131 211 85 0
    (by decide) prime_31 upper_31_211 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_211 : Upper (oddPrimorial 33) 211 85 :=
  upper_step 32 137 211 85 0
    (by decide) prime_32 upper_32_211 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_211 : Upper (oddPrimorial 34) 211 85 :=
  upper_step 33 139 211 85 0
    (by decide) prime_33 upper_33_211 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_211 : Upper (oddPrimorial 35) 211 85 :=
  upper_step 34 149 211 85 0
    (by decide) prime_34 upper_34_211 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_211 : Upper (oddPrimorial 36) 211 85 :=
  upper_step 35 151 211 85 0
    (by decide) prime_35 upper_35_211 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_211 : Upper (oddPrimorial 37) 211 85 :=
  upper_step 36 157 211 85 0
    (by decide) prime_36 upper_36_211 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_211 : Upper (oddPrimorial 38) 211 85 :=
  upper_step 37 163 211 85 0
    (by decide) prime_37 upper_37_211 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_211 : Upper (oddPrimorial 39) 211 85 :=
  upper_step 38 167 211 85 0
    (by decide) prime_38 upper_38_211 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_211 : Upper (oddPrimorial 40) 211 85 :=
  upper_step 39 173 211 85 0
    (by decide) prime_39 upper_39_211 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_211 : Upper (oddPrimorial 41) 211 85 :=
  upper_step 40 179 211 85 0
    (by decide) prime_40 upper_40_211 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_211 : Upper (oddPrimorial 42) 211 85 :=
  upper_step 41 181 211 85 0
    (by decide) prime_41 upper_41_211 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_211 : Upper (oddPrimorial 43) 211 85 :=
  upper_step 42 191 211 85 0
    (by decide) prime_42 upper_42_211 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_211 : Upper (oddPrimorial 44) 211 85 :=
  upper_step 43 193 211 85 0
    (by decide) prime_43 upper_43_211 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_211 : Upper (oddPrimorial 45) 211 85 :=
  upper_step 44 197 211 85 0
    (by decide) prime_44 upper_44_211 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_211 : Upper (oddPrimorial 46) 211 85 :=
  upper_step 45 199 211 85 0
    (by decide) prime_45 upper_45_211 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_211 : Upper (oddPrimorial 47) 211 85 :=
  upper_step 46 211 211 85 0
    (by decide) prime_46 upper_46_211 (lower_trivial (oddPrimorial 46) 1)

theorem upper_4_204 : Upper (oddPrimorial 4) 204 95 :=
  upper_base 204 47 wheel_upper_99

theorem upper_5_204 : Upper (oddPrimorial 5) 204 88 :=
  upper_step 4 11 204 95 7
    (by decide) prime_4 upper_4_204 lower_4_18

theorem upper_6_204 : Upper (oddPrimorial 6) 204 84 :=
  upper_step 5 13 204 88 4
    (by decide) prime_5 upper_5_204 lower_5_15

theorem upper_7_204 : Upper (oddPrimorial 7) 204 83 :=
  upper_step 6 17 204 84 1
    (by decide) prime_6 upper_6_204 lower_6_12

theorem upper_8_204 : Upper (oddPrimorial 8) 204 83 :=
  upper_step 7 19 204 83 0
    (by decide) prime_7 upper_7_204 (lower_trivial (oddPrimorial 7) 10)

theorem upper_9_204 : Upper (oddPrimorial 9) 204 83 :=
  upper_step 8 23 204 83 0
    (by decide) prime_8 upper_8_204 (lower_trivial (oddPrimorial 8) 8)

theorem upper_10_204 : Upper (oddPrimorial 10) 204 83 :=
  upper_step 9 29 204 83 0
    (by decide) prime_9 upper_9_204 (lower_trivial (oddPrimorial 9) 7)

theorem upper_11_204 : Upper (oddPrimorial 11) 204 83 :=
  upper_step 10 31 204 83 0
    (by decide) prime_10 upper_10_204 (lower_trivial (oddPrimorial 10) 6)

theorem upper_12_204 : Upper (oddPrimorial 12) 204 83 :=
  upper_step 11 37 204 83 0
    (by decide) prime_11 upper_11_204 (lower_trivial (oddPrimorial 11) 5)

theorem upper_13_204 : Upper (oddPrimorial 13) 204 83 :=
  upper_step 12 41 204 83 0
    (by decide) prime_12 upper_12_204 (lower_trivial (oddPrimorial 12) 4)

theorem upper_14_204 : Upper (oddPrimorial 14) 204 83 :=
  upper_step 13 43 204 83 0
    (by decide) prime_13 upper_13_204 (lower_trivial (oddPrimorial 13) 4)

theorem upper_15_204 : Upper (oddPrimorial 15) 204 83 :=
  upper_step 14 47 204 83 0
    (by decide) prime_14 upper_14_204 (lower_trivial (oddPrimorial 14) 4)

theorem upper_16_204 : Upper (oddPrimorial 16) 204 83 :=
  upper_step 15 53 204 83 0
    (by decide) prime_15 upper_15_204 (lower_trivial (oddPrimorial 15) 3)

theorem upper_17_204 : Upper (oddPrimorial 17) 204 83 :=
  upper_step 16 59 204 83 0
    (by decide) prime_16 upper_16_204 (lower_trivial (oddPrimorial 16) 3)

theorem upper_18_204 : Upper (oddPrimorial 18) 204 83 :=
  upper_step 17 61 204 83 0
    (by decide) prime_17 upper_17_204 (lower_trivial (oddPrimorial 17) 3)

theorem upper_19_204 : Upper (oddPrimorial 19) 204 83 :=
  upper_step 18 67 204 83 0
    (by decide) prime_18 upper_18_204 (lower_trivial (oddPrimorial 18) 3)

theorem upper_20_204 : Upper (oddPrimorial 20) 204 83 :=
  upper_step 19 71 204 83 0
    (by decide) prime_19 upper_19_204 (lower_trivial (oddPrimorial 19) 2)

theorem upper_21_204 : Upper (oddPrimorial 21) 204 83 :=
  upper_step 20 73 204 83 0
    (by decide) prime_20 upper_20_204 (lower_trivial (oddPrimorial 20) 2)

theorem upper_22_204 : Upper (oddPrimorial 22) 204 83 :=
  upper_step 21 79 204 83 0
    (by decide) prime_21 upper_21_204 (lower_trivial (oddPrimorial 21) 2)

theorem upper_23_204 : Upper (oddPrimorial 23) 204 83 :=
  upper_step 22 83 204 83 0
    (by decide) prime_22 upper_22_204 (lower_trivial (oddPrimorial 22) 2)

theorem upper_24_204 : Upper (oddPrimorial 24) 204 83 :=
  upper_step 23 89 204 83 0
    (by decide) prime_23 upper_23_204 (lower_trivial (oddPrimorial 23) 2)

theorem upper_25_204 : Upper (oddPrimorial 25) 204 83 :=
  upper_step 24 97 204 83 0
    (by decide) prime_24 upper_24_204 (lower_trivial (oddPrimorial 24) 2)

theorem upper_26_204 : Upper (oddPrimorial 26) 204 83 :=
  upper_step 25 101 204 83 0
    (by decide) prime_25 upper_25_204 (lower_trivial (oddPrimorial 25) 2)

theorem upper_27_204 : Upper (oddPrimorial 27) 204 83 :=
  upper_step 26 103 204 83 0
    (by decide) prime_26 upper_26_204 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_204 : Upper (oddPrimorial 28) 204 83 :=
  upper_step 27 107 204 83 0
    (by decide) prime_27 upper_27_204 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_204 : Upper (oddPrimorial 29) 204 83 :=
  upper_step 28 109 204 83 0
    (by decide) prime_28 upper_28_204 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_204 : Upper (oddPrimorial 30) 204 83 :=
  upper_step 29 113 204 83 0
    (by decide) prime_29 upper_29_204 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_204 : Upper (oddPrimorial 31) 204 83 :=
  upper_step 30 127 204 83 0
    (by decide) prime_30 upper_30_204 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_204 : Upper (oddPrimorial 32) 204 83 :=
  upper_step 31 131 204 83 0
    (by decide) prime_31 upper_31_204 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_204 : Upper (oddPrimorial 33) 204 83 :=
  upper_step 32 137 204 83 0
    (by decide) prime_32 upper_32_204 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_204 : Upper (oddPrimorial 34) 204 83 :=
  upper_step 33 139 204 83 0
    (by decide) prime_33 upper_33_204 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_204 : Upper (oddPrimorial 35) 204 83 :=
  upper_step 34 149 204 83 0
    (by decide) prime_34 upper_34_204 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_204 : Upper (oddPrimorial 36) 204 83 :=
  upper_step 35 151 204 83 0
    (by decide) prime_35 upper_35_204 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_204 : Upper (oddPrimorial 37) 204 83 :=
  upper_step 36 157 204 83 0
    (by decide) prime_36 upper_36_204 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_204 : Upper (oddPrimorial 38) 204 83 :=
  upper_step 37 163 204 83 0
    (by decide) prime_37 upper_37_204 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_204 : Upper (oddPrimorial 39) 204 83 :=
  upper_step 38 167 204 83 0
    (by decide) prime_38 upper_38_204 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_204 : Upper (oddPrimorial 40) 204 83 :=
  upper_step 39 173 204 83 0
    (by decide) prime_39 upper_39_204 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_204 : Upper (oddPrimorial 41) 204 83 :=
  upper_step 40 179 204 83 0
    (by decide) prime_40 upper_40_204 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_204 : Upper (oddPrimorial 42) 204 83 :=
  upper_step 41 181 204 83 0
    (by decide) prime_41 upper_41_204 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_204 : Upper (oddPrimorial 43) 204 83 :=
  upper_step 42 191 204 83 0
    (by decide) prime_42 upper_42_204 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_204 : Upper (oddPrimorial 44) 204 83 :=
  upper_step 43 193 204 83 0
    (by decide) prime_43 upper_43_204 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_204 : Upper (oddPrimorial 45) 204 83 :=
  upper_step 44 197 204 83 0
    (by decide) prime_44 upper_44_204 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_204 : Upper (oddPrimorial 46) 204 83 :=
  upper_step 45 199 204 83 0
    (by decide) prime_45 upper_45_204 (lower_trivial (oddPrimorial 45) 1)

theorem lower_4_185 : Lower (oddPrimorial 4) 185 83 :=
  lower_base 185 35 wheel_lower_80

theorem lower_5_185 : Lower (oddPrimorial 5) 185 73 :=
  lower_step 4 11 185 83 10
    (by decide) prime_4 lower_4_185 upper_4_17

theorem lower_6_185 : Lower (oddPrimorial 6) 185 65 :=
  lower_step 5 13 185 73 8
    (by decide) prime_5 lower_5_185 upper_5_15

theorem upper_4_185 : Upper (oddPrimorial 4) 185 86 :=
  upper_base 185 38 wheel_upper_80

theorem upper_5_185 : Upper (oddPrimorial 5) 185 80 :=
  upper_step 4 11 185 86 6
    (by decide) prime_4 upper_4_185 lower_4_16

theorem upper_6_185 : Upper (oddPrimorial 6) 185 77 :=
  upper_step 5 13 185 80 3
    (by decide) prime_5 upper_5_185 lower_5_14

theorem upper_7_185 : Upper (oddPrimorial 7) 185 77 :=
  upper_step 6 17 185 77 0
    (by decide) prime_6 upper_6_185 (lower_trivial (oddPrimorial 6) 10)

theorem upper_8_185 : Upper (oddPrimorial 8) 185 77 :=
  upper_step 7 19 185 77 0
    (by decide) prime_7 upper_7_185 (lower_trivial (oddPrimorial 7) 9)

theorem upper_9_185 : Upper (oddPrimorial 9) 185 77 :=
  upper_step 8 23 185 77 0
    (by decide) prime_8 upper_8_185 (lower_trivial (oddPrimorial 8) 8)

theorem upper_10_185 : Upper (oddPrimorial 10) 185 77 :=
  upper_step 9 29 185 77 0
    (by decide) prime_9 upper_9_185 (lower_trivial (oddPrimorial 9) 6)

theorem upper_11_185 : Upper (oddPrimorial 11) 185 77 :=
  upper_step 10 31 185 77 0
    (by decide) prime_10 upper_10_185 (lower_trivial (oddPrimorial 10) 5)

theorem upper_12_185 : Upper (oddPrimorial 12) 185 77 :=
  upper_step 11 37 185 77 0
    (by decide) prime_11 upper_11_185 (lower_trivial (oddPrimorial 11) 5)

theorem upper_13_185 : Upper (oddPrimorial 13) 185 77 :=
  upper_step 12 41 185 77 0
    (by decide) prime_12 upper_12_185 (lower_trivial (oddPrimorial 12) 4)

theorem upper_14_185 : Upper (oddPrimorial 14) 185 77 :=
  upper_step 13 43 185 77 0
    (by decide) prime_13 upper_13_185 (lower_trivial (oddPrimorial 13) 4)

theorem upper_15_185 : Upper (oddPrimorial 15) 185 77 :=
  upper_step 14 47 185 77 0
    (by decide) prime_14 upper_14_185 (lower_trivial (oddPrimorial 14) 3)

theorem upper_16_185 : Upper (oddPrimorial 16) 185 77 :=
  upper_step 15 53 185 77 0
    (by decide) prime_15 upper_15_185 (lower_trivial (oddPrimorial 15) 3)

theorem upper_17_185 : Upper (oddPrimorial 17) 185 77 :=
  upper_step 16 59 185 77 0
    (by decide) prime_16 upper_16_185 (lower_trivial (oddPrimorial 16) 3)

theorem upper_18_185 : Upper (oddPrimorial 18) 185 77 :=
  upper_step 17 61 185 77 0
    (by decide) prime_17 upper_17_185 (lower_trivial (oddPrimorial 17) 3)

theorem upper_19_185 : Upper (oddPrimorial 19) 185 77 :=
  upper_step 18 67 185 77 0
    (by decide) prime_18 upper_18_185 (lower_trivial (oddPrimorial 18) 2)

theorem upper_20_185 : Upper (oddPrimorial 20) 185 77 :=
  upper_step 19 71 185 77 0
    (by decide) prime_19 upper_19_185 (lower_trivial (oddPrimorial 19) 2)

theorem upper_21_185 : Upper (oddPrimorial 21) 185 77 :=
  upper_step 20 73 185 77 0
    (by decide) prime_20 upper_20_185 (lower_trivial (oddPrimorial 20) 2)

theorem upper_22_185 : Upper (oddPrimorial 22) 185 77 :=
  upper_step 21 79 185 77 0
    (by decide) prime_21 upper_21_185 (lower_trivial (oddPrimorial 21) 2)

theorem upper_23_185 : Upper (oddPrimorial 23) 185 77 :=
  upper_step 22 83 185 77 0
    (by decide) prime_22 upper_22_185 (lower_trivial (oddPrimorial 22) 2)

theorem upper_24_185 : Upper (oddPrimorial 24) 185 77 :=
  upper_step 23 89 185 77 0
    (by decide) prime_23 upper_23_185 (lower_trivial (oddPrimorial 23) 2)

theorem upper_25_185 : Upper (oddPrimorial 25) 185 77 :=
  upper_step 24 97 185 77 0
    (by decide) prime_24 upper_24_185 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_185 : Upper (oddPrimorial 26) 185 77 :=
  upper_step 25 101 185 77 0
    (by decide) prime_25 upper_25_185 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_185 : Upper (oddPrimorial 27) 185 77 :=
  upper_step 26 103 185 77 0
    (by decide) prime_26 upper_26_185 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_185 : Upper (oddPrimorial 28) 185 77 :=
  upper_step 27 107 185 77 0
    (by decide) prime_27 upper_27_185 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_185 : Upper (oddPrimorial 29) 185 77 :=
  upper_step 28 109 185 77 0
    (by decide) prime_28 upper_28_185 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_185 : Upper (oddPrimorial 30) 185 77 :=
  upper_step 29 113 185 77 0
    (by decide) prime_29 upper_29_185 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_185 : Upper (oddPrimorial 31) 185 77 :=
  upper_step 30 127 185 77 0
    (by decide) prime_30 upper_30_185 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_185 : Upper (oddPrimorial 32) 185 77 :=
  upper_step 31 131 185 77 0
    (by decide) prime_31 upper_31_185 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_185 : Upper (oddPrimorial 33) 185 77 :=
  upper_step 32 137 185 77 0
    (by decide) prime_32 upper_32_185 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_185 : Upper (oddPrimorial 34) 185 77 :=
  upper_step 33 139 185 77 0
    (by decide) prime_33 upper_33_185 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_185 : Upper (oddPrimorial 35) 185 77 :=
  upper_step 34 149 185 77 0
    (by decide) prime_34 upper_34_185 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_185 : Upper (oddPrimorial 36) 185 77 :=
  upper_step 35 151 185 77 0
    (by decide) prime_35 upper_35_185 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_185 : Upper (oddPrimorial 37) 185 77 :=
  upper_step 36 157 185 77 0
    (by decide) prime_36 upper_36_185 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_185 : Upper (oddPrimorial 38) 185 77 :=
  upper_step 37 163 185 77 0
    (by decide) prime_37 upper_37_185 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_185 : Upper (oddPrimorial 39) 185 77 :=
  upper_step 38 167 185 77 0
    (by decide) prime_38 upper_38_185 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_185 : Upper (oddPrimorial 40) 185 77 :=
  upper_step 39 173 185 77 0
    (by decide) prime_39 upper_39_185 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_185 : Upper (oddPrimorial 41) 185 77 :=
  upper_step 40 179 185 77 0
    (by decide) prime_40 upper_40_185 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_185 : Upper (oddPrimorial 42) 185 77 :=
  upper_step 41 181 185 77 0
    (by decide) prime_41 upper_41_185 (lower_trivial (oddPrimorial 41) 1)

theorem upper_4_1124 : Upper (oddPrimorial 4) 1124 516 :=
  upper_base 1124 36 wheel_upper_74

theorem upper_5_1124 : Upper (oddPrimorial 5) 1124 470 :=
  upper_step 4 11 1124 516 46
    (by decide) prime_4 upper_4_1124 lower_4_102

theorem upper_6_1124 : Upper (oddPrimorial 6) 1124 438 :=
  upper_step 5 13 1124 470 32
    (by decide) prime_5 upper_5_1124 lower_5_86

theorem upper_7_1124 : Upper (oddPrimorial 7) 1124 417 :=
  upper_step 6 17 1124 438 21
    (by decide) prime_6 upper_6_1124 lower_6_66

theorem upper_8_1124 : Upper (oddPrimorial 8) 1124 403 :=
  upper_step 7 19 1124 417 14
    (by decide) prime_7 upper_7_1124 lower_7_59

theorem upper_9_1124 : Upper (oddPrimorial 9) 1124 393 :=
  upper_step 8 23 1124 403 10
    (by decide) prime_8 upper_8_1124 lower_8_48

theorem upper_10_1124 : Upper (oddPrimorial 10) 1124 388 :=
  upper_step 9 29 1124 393 5
    (by decide) prime_9 upper_9_1124 lower_9_38

theorem upper_11_1124 : Upper (oddPrimorial 11) 1124 386 :=
  upper_step 10 31 1124 388 2
    (by decide) prime_10 upper_10_1124 lower_10_36

theorem upper_12_1124 : Upper (oddPrimorial 12) 1124 386 :=
  upper_step 11 37 1124 386 0
    (by decide) prime_11 upper_11_1124 (lower_trivial (oddPrimorial 11) 30)

theorem upper_13_1124 : Upper (oddPrimorial 13) 1124 386 :=
  upper_step 12 41 1124 386 0
    (by decide) prime_12 upper_12_1124 (lower_trivial (oddPrimorial 12) 27)

theorem upper_14_1124 : Upper (oddPrimorial 14) 1124 386 :=
  upper_step 13 43 1124 386 0
    (by decide) prime_13 upper_13_1124 (lower_trivial (oddPrimorial 13) 26)

theorem upper_15_1124 : Upper (oddPrimorial 15) 1124 386 :=
  upper_step 14 47 1124 386 0
    (by decide) prime_14 upper_14_1124 (lower_trivial (oddPrimorial 14) 23)

theorem upper_16_1124 : Upper (oddPrimorial 16) 1124 386 :=
  upper_step 15 53 1124 386 0
    (by decide) prime_15 upper_15_1124 (lower_trivial (oddPrimorial 15) 21)

theorem upper_17_1124 : Upper (oddPrimorial 17) 1124 386 :=
  upper_step 16 59 1124 386 0
    (by decide) prime_16 upper_16_1124 (lower_trivial (oddPrimorial 16) 19)

theorem upper_18_1124 : Upper (oddPrimorial 18) 1124 386 :=
  upper_step 17 61 1124 386 0
    (by decide) prime_17 upper_17_1124 (lower_trivial (oddPrimorial 17) 18)

theorem upper_19_1124 : Upper (oddPrimorial 19) 1124 386 :=
  upper_step 18 67 1124 386 0
    (by decide) prime_18 upper_18_1124 (lower_trivial (oddPrimorial 18) 16)

theorem upper_20_1124 : Upper (oddPrimorial 20) 1124 386 :=
  upper_step 19 71 1124 386 0
    (by decide) prime_19 upper_19_1124 (lower_trivial (oddPrimorial 19) 15)

theorem upper_21_1124 : Upper (oddPrimorial 21) 1124 386 :=
  upper_step 20 73 1124 386 0
    (by decide) prime_20 upper_20_1124 (lower_trivial (oddPrimorial 20) 15)

theorem upper_22_1124 : Upper (oddPrimorial 22) 1124 386 :=
  upper_step 21 79 1124 386 0
    (by decide) prime_21 upper_21_1124 (lower_trivial (oddPrimorial 21) 14)

theorem upper_23_1124 : Upper (oddPrimorial 23) 1124 386 :=
  upper_step 22 83 1124 386 0
    (by decide) prime_22 upper_22_1124 (lower_trivial (oddPrimorial 22) 13)

theorem upper_24_1124 : Upper (oddPrimorial 24) 1124 386 :=
  upper_step 23 89 1124 386 0
    (by decide) prime_23 upper_23_1124 (lower_trivial (oddPrimorial 23) 12)

theorem upper_25_1124 : Upper (oddPrimorial 25) 1124 386 :=
  upper_step 24 97 1124 386 0
    (by decide) prime_24 upper_24_1124 (lower_trivial (oddPrimorial 24) 11)

theorem upper_26_1124 : Upper (oddPrimorial 26) 1124 386 :=
  upper_step 25 101 1124 386 0
    (by decide) prime_25 upper_25_1124 (lower_trivial (oddPrimorial 25) 11)

theorem upper_27_1124 : Upper (oddPrimorial 27) 1124 386 :=
  upper_step 26 103 1124 386 0
    (by decide) prime_26 upper_26_1124 (lower_trivial (oddPrimorial 26) 10)

theorem upper_28_1124 : Upper (oddPrimorial 28) 1124 386 :=
  upper_step 27 107 1124 386 0
    (by decide) prime_27 upper_27_1124 (lower_trivial (oddPrimorial 27) 10)

theorem upper_29_1124 : Upper (oddPrimorial 29) 1124 386 :=
  upper_step 28 109 1124 386 0
    (by decide) prime_28 upper_28_1124 (lower_trivial (oddPrimorial 28) 10)

theorem upper_30_1124 : Upper (oddPrimorial 30) 1124 386 :=
  upper_step 29 113 1124 386 0
    (by decide) prime_29 upper_29_1124 (lower_trivial (oddPrimorial 29) 9)

theorem upper_31_1124 : Upper (oddPrimorial 31) 1124 386 :=
  upper_step 30 127 1124 386 0
    (by decide) prime_30 upper_30_1124 (lower_trivial (oddPrimorial 30) 8)

theorem upper_32_1124 : Upper (oddPrimorial 32) 1124 386 :=
  upper_step 31 131 1124 386 0
    (by decide) prime_31 upper_31_1124 (lower_trivial (oddPrimorial 31) 8)

theorem upper_33_1124 : Upper (oddPrimorial 33) 1124 386 :=
  upper_step 32 137 1124 386 0
    (by decide) prime_32 upper_32_1124 (lower_trivial (oddPrimorial 32) 8)

theorem upper_34_1124 : Upper (oddPrimorial 34) 1124 386 :=
  upper_step 33 139 1124 386 0
    (by decide) prime_33 upper_33_1124 (lower_trivial (oddPrimorial 33) 8)

theorem upper_35_1124 : Upper (oddPrimorial 35) 1124 386 :=
  upper_step 34 149 1124 386 0
    (by decide) prime_34 upper_34_1124 (lower_trivial (oddPrimorial 34) 7)

theorem upper_36_1124 : Upper (oddPrimorial 36) 1124 386 :=
  upper_step 35 151 1124 386 0
    (by decide) prime_35 upper_35_1124 (lower_trivial (oddPrimorial 35) 7)

theorem upper_37_1124 : Upper (oddPrimorial 37) 1124 386 :=
  upper_step 36 157 1124 386 0
    (by decide) prime_36 upper_36_1124 (lower_trivial (oddPrimorial 36) 7)

theorem upper_38_1124 : Upper (oddPrimorial 38) 1124 386 :=
  upper_step 37 163 1124 386 0
    (by decide) prime_37 upper_37_1124 (lower_trivial (oddPrimorial 37) 6)

theorem upper_39_1124 : Upper (oddPrimorial 39) 1124 386 :=
  upper_step 38 167 1124 386 0
    (by decide) prime_38 upper_38_1124 (lower_trivial (oddPrimorial 38) 6)

theorem upper_40_1124 : Upper (oddPrimorial 40) 1124 386 :=
  upper_step 39 173 1124 386 0
    (by decide) prime_39 upper_39_1124 (lower_trivial (oddPrimorial 39) 6)

theorem upper_41_1124 : Upper (oddPrimorial 41) 1124 386 :=
  upper_step 40 179 1124 386 0
    (by decide) prime_40 upper_40_1124 (lower_trivial (oddPrimorial 40) 6)

theorem upper_42_1124 : Upper (oddPrimorial 42) 1124 386 :=
  upper_step 41 181 1124 386 0
    (by decide) prime_41 upper_41_1124 (lower_trivial (oddPrimorial 41) 6)

theorem upper_43_1124 : Upper (oddPrimorial 43) 1124 386 :=
  upper_step 42 191 1124 386 0
    (by decide) prime_42 upper_42_1124 (lower_trivial (oddPrimorial 42) 5)

theorem upper_44_1124 : Upper (oddPrimorial 44) 1124 386 :=
  upper_step 43 193 1124 386 0
    (by decide) prime_43 upper_43_1124 (lower_trivial (oddPrimorial 43) 5)

theorem upper_45_1124 : Upper (oddPrimorial 45) 1124 386 :=
  upper_step 44 197 1124 386 0
    (by decide) prime_44 upper_44_1124 (lower_trivial (oddPrimorial 44) 5)

theorem upper_4_191 : Upper (oddPrimorial 4) 191 89 :=
  upper_base 191 41 wheel_upper_86

theorem upper_5_191 : Upper (oddPrimorial 5) 191 83 :=
  upper_step 4 11 191 89 6
    (by decide) prime_4 upper_4_191 lower_4_17

theorem upper_6_191 : Upper (oddPrimorial 6) 191 80 :=
  upper_step 5 13 191 83 3
    (by decide) prime_5 upper_5_191 lower_5_14

theorem upper_7_191 : Upper (oddPrimorial 7) 191 79 :=
  upper_step 6 17 191 80 1
    (by decide) prime_6 upper_6_191 lower_6_11

theorem upper_8_191 : Upper (oddPrimorial 8) 191 79 :=
  upper_step 7 19 191 79 0
    (by decide) prime_7 upper_7_191 (lower_trivial (oddPrimorial 7) 10)

theorem upper_9_191 : Upper (oddPrimorial 9) 191 79 :=
  upper_step 8 23 191 79 0
    (by decide) prime_8 upper_8_191 (lower_trivial (oddPrimorial 8) 8)

theorem upper_10_191 : Upper (oddPrimorial 10) 191 79 :=
  upper_step 9 29 191 79 0
    (by decide) prime_9 upper_9_191 (lower_trivial (oddPrimorial 9) 6)

theorem upper_11_191 : Upper (oddPrimorial 11) 191 79 :=
  upper_step 10 31 191 79 0
    (by decide) prime_10 upper_10_191 (lower_trivial (oddPrimorial 10) 6)

theorem upper_12_191 : Upper (oddPrimorial 12) 191 79 :=
  upper_step 11 37 191 79 0
    (by decide) prime_11 upper_11_191 (lower_trivial (oddPrimorial 11) 5)

theorem upper_13_191 : Upper (oddPrimorial 13) 191 79 :=
  upper_step 12 41 191 79 0
    (by decide) prime_12 upper_12_191 (lower_trivial (oddPrimorial 12) 4)

theorem upper_14_191 : Upper (oddPrimorial 14) 191 79 :=
  upper_step 13 43 191 79 0
    (by decide) prime_13 upper_13_191 (lower_trivial (oddPrimorial 13) 4)

theorem upper_15_191 : Upper (oddPrimorial 15) 191 79 :=
  upper_step 14 47 191 79 0
    (by decide) prime_14 upper_14_191 (lower_trivial (oddPrimorial 14) 4)

theorem upper_16_191 : Upper (oddPrimorial 16) 191 79 :=
  upper_step 15 53 191 79 0
    (by decide) prime_15 upper_15_191 (lower_trivial (oddPrimorial 15) 3)

theorem upper_17_191 : Upper (oddPrimorial 17) 191 79 :=
  upper_step 16 59 191 79 0
    (by decide) prime_16 upper_16_191 (lower_trivial (oddPrimorial 16) 3)

theorem upper_18_191 : Upper (oddPrimorial 18) 191 79 :=
  upper_step 17 61 191 79 0
    (by decide) prime_17 upper_17_191 (lower_trivial (oddPrimorial 17) 3)

theorem upper_19_191 : Upper (oddPrimorial 19) 191 79 :=
  upper_step 18 67 191 79 0
    (by decide) prime_18 upper_18_191 (lower_trivial (oddPrimorial 18) 2)

theorem upper_20_191 : Upper (oddPrimorial 20) 191 79 :=
  upper_step 19 71 191 79 0
    (by decide) prime_19 upper_19_191 (lower_trivial (oddPrimorial 19) 2)

theorem upper_21_191 : Upper (oddPrimorial 21) 191 79 :=
  upper_step 20 73 191 79 0
    (by decide) prime_20 upper_20_191 (lower_trivial (oddPrimorial 20) 2)

theorem upper_22_191 : Upper (oddPrimorial 22) 191 79 :=
  upper_step 21 79 191 79 0
    (by decide) prime_21 upper_21_191 (lower_trivial (oddPrimorial 21) 2)

theorem upper_23_191 : Upper (oddPrimorial 23) 191 79 :=
  upper_step 22 83 191 79 0
    (by decide) prime_22 upper_22_191 (lower_trivial (oddPrimorial 22) 2)

theorem upper_24_191 : Upper (oddPrimorial 24) 191 79 :=
  upper_step 23 89 191 79 0
    (by decide) prime_23 upper_23_191 (lower_trivial (oddPrimorial 23) 2)

theorem upper_25_191 : Upper (oddPrimorial 25) 191 79 :=
  upper_step 24 97 191 79 0
    (by decide) prime_24 upper_24_191 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_191 : Upper (oddPrimorial 26) 191 79 :=
  upper_step 25 101 191 79 0
    (by decide) prime_25 upper_25_191 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_191 : Upper (oddPrimorial 27) 191 79 :=
  upper_step 26 103 191 79 0
    (by decide) prime_26 upper_26_191 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_191 : Upper (oddPrimorial 28) 191 79 :=
  upper_step 27 107 191 79 0
    (by decide) prime_27 upper_27_191 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_191 : Upper (oddPrimorial 29) 191 79 :=
  upper_step 28 109 191 79 0
    (by decide) prime_28 upper_28_191 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_191 : Upper (oddPrimorial 30) 191 79 :=
  upper_step 29 113 191 79 0
    (by decide) prime_29 upper_29_191 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_191 : Upper (oddPrimorial 31) 191 79 :=
  upper_step 30 127 191 79 0
    (by decide) prime_30 upper_30_191 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_191 : Upper (oddPrimorial 32) 191 79 :=
  upper_step 31 131 191 79 0
    (by decide) prime_31 upper_31_191 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_191 : Upper (oddPrimorial 33) 191 79 :=
  upper_step 32 137 191 79 0
    (by decide) prime_32 upper_32_191 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_191 : Upper (oddPrimorial 34) 191 79 :=
  upper_step 33 139 191 79 0
    (by decide) prime_33 upper_33_191 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_191 : Upper (oddPrimorial 35) 191 79 :=
  upper_step 34 149 191 79 0
    (by decide) prime_34 upper_34_191 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_191 : Upper (oddPrimorial 36) 191 79 :=
  upper_step 35 151 191 79 0
    (by decide) prime_35 upper_35_191 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_191 : Upper (oddPrimorial 37) 191 79 :=
  upper_step 36 157 191 79 0
    (by decide) prime_36 upper_36_191 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_191 : Upper (oddPrimorial 38) 191 79 :=
  upper_step 37 163 191 79 0
    (by decide) prime_37 upper_37_191 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_191 : Upper (oddPrimorial 39) 191 79 :=
  upper_step 38 167 191 79 0
    (by decide) prime_38 upper_38_191 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_191 : Upper (oddPrimorial 40) 191 79 :=
  upper_step 39 173 191 79 0
    (by decide) prime_39 upper_39_191 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_191 : Upper (oddPrimorial 41) 191 79 :=
  upper_step 40 179 191 79 0
    (by decide) prime_40 upper_40_191 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_191 : Upper (oddPrimorial 42) 191 79 :=
  upper_step 41 181 191 79 0
    (by decide) prime_41 upper_41_191 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_191 : Upper (oddPrimorial 43) 191 79 :=
  upper_step 42 191 191 79 0
    (by decide) prime_42 upper_42_191 (lower_trivial (oddPrimorial 42) 1)

theorem lower_4_159 : Lower (oddPrimorial 4) 159 71 :=
  lower_base 159 23 wheel_lower_54

theorem lower_5_159 : Lower (oddPrimorial 5) 159 63 :=
  lower_step 4 11 159 71 8
    (by decide) prime_4 lower_4_159 upper_4_15

theorem lower_6_159 : Lower (oddPrimorial 6) 159 56 :=
  lower_step 5 13 159 63 7
    (by decide) prime_5 lower_5_159 upper_5_13

theorem lower_7_159 : Lower (oddPrimorial 7) 159 50 :=
  lower_step 6 17 159 56 6
    (by decide) prime_6 lower_6_159 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_10)

theorem lower_8_159 : Lower (oddPrimorial 8) 159 44 :=
  lower_step 7 19 159 50 6
    (by decide) prime_7 lower_7_159 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_9)

theorem upper_4_159 : Upper (oddPrimorial 4) 159 74 :=
  upper_base 159 26 wheel_upper_54

theorem upper_5_159 : Upper (oddPrimorial 5) 159 69 :=
  upper_step 4 11 159 74 5
    (by decide) prime_4 upper_4_159 lower_4_14

theorem upper_6_159 : Upper (oddPrimorial 6) 159 67 :=
  upper_step 5 13 159 69 2
    (by decide) prime_5 upper_5_159 lower_5_12

theorem upper_7_159 : Upper (oddPrimorial 7) 159 67 :=
  upper_step 6 17 159 67 0
    (by decide) prime_6 upper_6_159 (lower_trivial (oddPrimorial 6) 9)

theorem upper_8_159 : Upper (oddPrimorial 8) 159 67 :=
  upper_step 7 19 159 67 0
    (by decide) prime_7 upper_7_159 (lower_trivial (oddPrimorial 7) 8)

theorem upper_9_159 : Upper (oddPrimorial 9) 159 67 :=
  upper_step 8 23 159 67 0
    (by decide) prime_8 upper_8_159 (lower_trivial (oddPrimorial 8) 6)

theorem upper_10_159 : Upper (oddPrimorial 10) 159 67 :=
  upper_step 9 29 159 67 0
    (by decide) prime_9 upper_9_159 (lower_trivial (oddPrimorial 9) 5)

theorem upper_11_159 : Upper (oddPrimorial 11) 159 67 :=
  upper_step 10 31 159 67 0
    (by decide) prime_10 upper_10_159 (lower_trivial (oddPrimorial 10) 5)

theorem upper_12_159 : Upper (oddPrimorial 12) 159 67 :=
  upper_step 11 37 159 67 0
    (by decide) prime_11 upper_11_159 (lower_trivial (oddPrimorial 11) 4)

theorem upper_13_159 : Upper (oddPrimorial 13) 159 67 :=
  upper_step 12 41 159 67 0
    (by decide) prime_12 upper_12_159 (lower_trivial (oddPrimorial 12) 3)

theorem upper_14_159 : Upper (oddPrimorial 14) 159 67 :=
  upper_step 13 43 159 67 0
    (by decide) prime_13 upper_13_159 (lower_trivial (oddPrimorial 13) 3)

theorem upper_15_159 : Upper (oddPrimorial 15) 159 67 :=
  upper_step 14 47 159 67 0
    (by decide) prime_14 upper_14_159 (lower_trivial (oddPrimorial 14) 3)

theorem upper_16_159 : Upper (oddPrimorial 16) 159 67 :=
  upper_step 15 53 159 67 0
    (by decide) prime_15 upper_15_159 (lower_trivial (oddPrimorial 15) 3)

theorem upper_17_159 : Upper (oddPrimorial 17) 159 67 :=
  upper_step 16 59 159 67 0
    (by decide) prime_16 upper_16_159 (lower_trivial (oddPrimorial 16) 2)

theorem upper_18_159 : Upper (oddPrimorial 18) 159 67 :=
  upper_step 17 61 159 67 0
    (by decide) prime_17 upper_17_159 (lower_trivial (oddPrimorial 17) 2)

theorem upper_19_159 : Upper (oddPrimorial 19) 159 67 :=
  upper_step 18 67 159 67 0
    (by decide) prime_18 upper_18_159 (lower_trivial (oddPrimorial 18) 2)

theorem upper_20_159 : Upper (oddPrimorial 20) 159 67 :=
  upper_step 19 71 159 67 0
    (by decide) prime_19 upper_19_159 (lower_trivial (oddPrimorial 19) 2)

theorem upper_21_159 : Upper (oddPrimorial 21) 159 67 :=
  upper_step 20 73 159 67 0
    (by decide) prime_20 upper_20_159 (lower_trivial (oddPrimorial 20) 2)

theorem upper_22_159 : Upper (oddPrimorial 22) 159 67 :=
  upper_step 21 79 159 67 0
    (by decide) prime_21 upper_21_159 (lower_trivial (oddPrimorial 21) 2)

theorem upper_23_159 : Upper (oddPrimorial 23) 159 67 :=
  upper_step 22 83 159 67 0
    (by decide) prime_22 upper_22_159 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_159 : Upper (oddPrimorial 24) 159 67 :=
  upper_step 23 89 159 67 0
    (by decide) prime_23 upper_23_159 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_159 : Upper (oddPrimorial 25) 159 67 :=
  upper_step 24 97 159 67 0
    (by decide) prime_24 upper_24_159 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_159 : Upper (oddPrimorial 26) 159 67 :=
  upper_step 25 101 159 67 0
    (by decide) prime_25 upper_25_159 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_159 : Upper (oddPrimorial 27) 159 67 :=
  upper_step 26 103 159 67 0
    (by decide) prime_26 upper_26_159 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_159 : Upper (oddPrimorial 28) 159 67 :=
  upper_step 27 107 159 67 0
    (by decide) prime_27 upper_27_159 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_159 : Upper (oddPrimorial 29) 159 67 :=
  upper_step 28 109 159 67 0
    (by decide) prime_28 upper_28_159 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_159 : Upper (oddPrimorial 30) 159 67 :=
  upper_step 29 113 159 67 0
    (by decide) prime_29 upper_29_159 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_159 : Upper (oddPrimorial 31) 159 67 :=
  upper_step 30 127 159 67 0
    (by decide) prime_30 upper_30_159 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_159 : Upper (oddPrimorial 32) 159 67 :=
  upper_step 31 131 159 67 0
    (by decide) prime_31 upper_31_159 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_159 : Upper (oddPrimorial 33) 159 67 :=
  upper_step 32 137 159 67 0
    (by decide) prime_32 upper_32_159 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_159 : Upper (oddPrimorial 34) 159 67 :=
  upper_step 33 139 159 67 0
    (by decide) prime_33 upper_33_159 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_159 : Upper (oddPrimorial 35) 159 67 :=
  upper_step 34 149 159 67 0
    (by decide) prime_34 upper_34_159 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_159 : Upper (oddPrimorial 36) 159 67 :=
  upper_step 35 151 159 67 0
    (by decide) prime_35 upper_35_159 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_159 : Upper (oddPrimorial 37) 159 67 :=
  upper_step 36 157 159 67 0
    (by decide) prime_36 upper_36_159 (lower_trivial (oddPrimorial 36) 1)

theorem upper_4_187 : Upper (oddPrimorial 4) 187 87 :=
  upper_base 187 39 wheel_upper_82

theorem upper_5_187 : Upper (oddPrimorial 5) 187 81 :=
  upper_step 4 11 187 87 6
    (by decide) prime_4 upper_4_187 lower_4_17

theorem upper_6_187 : Upper (oddPrimorial 6) 187 78 :=
  upper_step 5 13 187 81 3
    (by decide) prime_5 upper_5_187 lower_5_14

theorem upper_7_187 : Upper (oddPrimorial 7) 187 77 :=
  upper_step 6 17 187 78 1
    (by decide) prime_6 upper_6_187 lower_6_11

theorem upper_8_187 : Upper (oddPrimorial 8) 187 77 :=
  upper_step 7 19 187 77 0
    (by decide) prime_7 upper_7_187 (lower_trivial (oddPrimorial 7) 9)

theorem upper_9_187 : Upper (oddPrimorial 9) 187 77 :=
  upper_step 8 23 187 77 0
    (by decide) prime_8 upper_8_187 (lower_trivial (oddPrimorial 8) 8)

theorem upper_10_187 : Upper (oddPrimorial 10) 187 77 :=
  upper_step 9 29 187 77 0
    (by decide) prime_9 upper_9_187 (lower_trivial (oddPrimorial 9) 6)

theorem upper_11_187 : Upper (oddPrimorial 11) 187 77 :=
  upper_step 10 31 187 77 0
    (by decide) prime_10 upper_10_187 (lower_trivial (oddPrimorial 10) 6)

theorem upper_12_187 : Upper (oddPrimorial 12) 187 77 :=
  upper_step 11 37 187 77 0
    (by decide) prime_11 upper_11_187 (lower_trivial (oddPrimorial 11) 5)

theorem upper_13_187 : Upper (oddPrimorial 13) 187 77 :=
  upper_step 12 41 187 77 0
    (by decide) prime_12 upper_12_187 (lower_trivial (oddPrimorial 12) 4)

theorem upper_14_187 : Upper (oddPrimorial 14) 187 77 :=
  upper_step 13 43 187 77 0
    (by decide) prime_13 upper_13_187 (lower_trivial (oddPrimorial 13) 4)

theorem upper_15_187 : Upper (oddPrimorial 15) 187 77 :=
  upper_step 14 47 187 77 0
    (by decide) prime_14 upper_14_187 (lower_trivial (oddPrimorial 14) 3)

theorem upper_16_187 : Upper (oddPrimorial 16) 187 77 :=
  upper_step 15 53 187 77 0
    (by decide) prime_15 upper_15_187 (lower_trivial (oddPrimorial 15) 3)

theorem upper_17_187 : Upper (oddPrimorial 17) 187 77 :=
  upper_step 16 59 187 77 0
    (by decide) prime_16 upper_16_187 (lower_trivial (oddPrimorial 16) 3)

theorem upper_18_187 : Upper (oddPrimorial 18) 187 77 :=
  upper_step 17 61 187 77 0
    (by decide) prime_17 upper_17_187 (lower_trivial (oddPrimorial 17) 3)

theorem upper_19_187 : Upper (oddPrimorial 19) 187 77 :=
  upper_step 18 67 187 77 0
    (by decide) prime_18 upper_18_187 (lower_trivial (oddPrimorial 18) 2)

theorem upper_20_187 : Upper (oddPrimorial 20) 187 77 :=
  upper_step 19 71 187 77 0
    (by decide) prime_19 upper_19_187 (lower_trivial (oddPrimorial 19) 2)

theorem upper_21_187 : Upper (oddPrimorial 21) 187 77 :=
  upper_step 20 73 187 77 0
    (by decide) prime_20 upper_20_187 (lower_trivial (oddPrimorial 20) 2)

theorem upper_22_187 : Upper (oddPrimorial 22) 187 77 :=
  upper_step 21 79 187 77 0
    (by decide) prime_21 upper_21_187 (lower_trivial (oddPrimorial 21) 2)

theorem upper_23_187 : Upper (oddPrimorial 23) 187 77 :=
  upper_step 22 83 187 77 0
    (by decide) prime_22 upper_22_187 (lower_trivial (oddPrimorial 22) 2)

theorem upper_24_187 : Upper (oddPrimorial 24) 187 77 :=
  upper_step 23 89 187 77 0
    (by decide) prime_23 upper_23_187 (lower_trivial (oddPrimorial 23) 2)

theorem upper_25_187 : Upper (oddPrimorial 25) 187 77 :=
  upper_step 24 97 187 77 0
    (by decide) prime_24 upper_24_187 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_187 : Upper (oddPrimorial 26) 187 77 :=
  upper_step 25 101 187 77 0
    (by decide) prime_25 upper_25_187 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_187 : Upper (oddPrimorial 27) 187 77 :=
  upper_step 26 103 187 77 0
    (by decide) prime_26 upper_26_187 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_187 : Upper (oddPrimorial 28) 187 77 :=
  upper_step 27 107 187 77 0
    (by decide) prime_27 upper_27_187 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_187 : Upper (oddPrimorial 29) 187 77 :=
  upper_step 28 109 187 77 0
    (by decide) prime_28 upper_28_187 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_187 : Upper (oddPrimorial 30) 187 77 :=
  upper_step 29 113 187 77 0
    (by decide) prime_29 upper_29_187 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_187 : Upper (oddPrimorial 31) 187 77 :=
  upper_step 30 127 187 77 0
    (by decide) prime_30 upper_30_187 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_187 : Upper (oddPrimorial 32) 187 77 :=
  upper_step 31 131 187 77 0
    (by decide) prime_31 upper_31_187 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_187 : Upper (oddPrimorial 33) 187 77 :=
  upper_step 32 137 187 77 0
    (by decide) prime_32 upper_32_187 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_187 : Upper (oddPrimorial 34) 187 77 :=
  upper_step 33 139 187 77 0
    (by decide) prime_33 upper_33_187 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_187 : Upper (oddPrimorial 35) 187 77 :=
  upper_step 34 149 187 77 0
    (by decide) prime_34 upper_34_187 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_187 : Upper (oddPrimorial 36) 187 77 :=
  upper_step 35 151 187 77 0
    (by decide) prime_35 upper_35_187 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_187 : Upper (oddPrimorial 37) 187 77 :=
  upper_step 36 157 187 77 0
    (by decide) prime_36 upper_36_187 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_187 : Upper (oddPrimorial 38) 187 77 :=
  upper_step 37 163 187 77 0
    (by decide) prime_37 upper_37_187 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_187 : Upper (oddPrimorial 39) 187 77 :=
  upper_step 38 167 187 77 0
    (by decide) prime_38 upper_38_187 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_187 : Upper (oddPrimorial 40) 187 77 :=
  upper_step 39 173 187 77 0
    (by decide) prime_39 upper_39_187 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_187 : Upper (oddPrimorial 41) 187 77 :=
  upper_step 40 179 187 77 0
    (by decide) prime_40 upper_40_187 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_187 : Upper (oddPrimorial 42) 187 77 :=
  upper_step 41 181 187 77 0
    (by decide) prime_41 upper_41_187 (lower_trivial (oddPrimorial 41) 1)

theorem lower_4_170 : Lower (oddPrimorial 4) 170 76 :=
  lower_base 170 28 wheel_lower_65

theorem lower_5_170 : Lower (oddPrimorial 5) 170 67 :=
  lower_step 4 11 170 76 9
    (by decide) prime_4 lower_4_170 upper_4_16

theorem upper_4_170 : Upper (oddPrimorial 4) 170 79 :=
  upper_base 170 31 wheel_upper_65

theorem upper_5_170 : Upper (oddPrimorial 5) 170 73 :=
  upper_step 4 11 170 79 6
    (by decide) prime_4 upper_4_170 lower_4_15

theorem upper_6_170 : Upper (oddPrimorial 6) 170 71 :=
  upper_step 5 13 170 73 2
    (by decide) prime_5 upper_5_170 lower_5_13

theorem upper_7_170 : Upper (oddPrimorial 7) 170 71 :=
  upper_step 6 17 170 71 0
    (by decide) prime_6 upper_6_170 (lower_trivial (oddPrimorial 6) 10)

theorem upper_8_170 : Upper (oddPrimorial 8) 170 71 :=
  upper_step 7 19 170 71 0
    (by decide) prime_7 upper_7_170 (lower_trivial (oddPrimorial 7) 8)

theorem upper_9_170 : Upper (oddPrimorial 9) 170 71 :=
  upper_step 8 23 170 71 0
    (by decide) prime_8 upper_8_170 (lower_trivial (oddPrimorial 8) 7)

theorem upper_10_170 : Upper (oddPrimorial 10) 170 71 :=
  upper_step 9 29 170 71 0
    (by decide) prime_9 upper_9_170 (lower_trivial (oddPrimorial 9) 5)

theorem upper_11_170 : Upper (oddPrimorial 11) 170 71 :=
  upper_step 10 31 170 71 0
    (by decide) prime_10 upper_10_170 (lower_trivial (oddPrimorial 10) 5)

theorem upper_12_170 : Upper (oddPrimorial 12) 170 71 :=
  upper_step 11 37 170 71 0
    (by decide) prime_11 upper_11_170 (lower_trivial (oddPrimorial 11) 4)

theorem upper_13_170 : Upper (oddPrimorial 13) 170 71 :=
  upper_step 12 41 170 71 0
    (by decide) prime_12 upper_12_170 (lower_trivial (oddPrimorial 12) 4)

theorem upper_14_170 : Upper (oddPrimorial 14) 170 71 :=
  upper_step 13 43 170 71 0
    (by decide) prime_13 upper_13_170 (lower_trivial (oddPrimorial 13) 3)

theorem upper_15_170 : Upper (oddPrimorial 15) 170 71 :=
  upper_step 14 47 170 71 0
    (by decide) prime_14 upper_14_170 (lower_trivial (oddPrimorial 14) 3)

theorem upper_16_170 : Upper (oddPrimorial 16) 170 71 :=
  upper_step 15 53 170 71 0
    (by decide) prime_15 upper_15_170 (lower_trivial (oddPrimorial 15) 3)

theorem upper_17_170 : Upper (oddPrimorial 17) 170 71 :=
  upper_step 16 59 170 71 0
    (by decide) prime_16 upper_16_170 (lower_trivial (oddPrimorial 16) 2)

theorem upper_18_170 : Upper (oddPrimorial 18) 170 71 :=
  upper_step 17 61 170 71 0
    (by decide) prime_17 upper_17_170 (lower_trivial (oddPrimorial 17) 2)

theorem upper_19_170 : Upper (oddPrimorial 19) 170 71 :=
  upper_step 18 67 170 71 0
    (by decide) prime_18 upper_18_170 (lower_trivial (oddPrimorial 18) 2)

theorem upper_20_170 : Upper (oddPrimorial 20) 170 71 :=
  upper_step 19 71 170 71 0
    (by decide) prime_19 upper_19_170 (lower_trivial (oddPrimorial 19) 2)

theorem upper_21_170 : Upper (oddPrimorial 21) 170 71 :=
  upper_step 20 73 170 71 0
    (by decide) prime_20 upper_20_170 (lower_trivial (oddPrimorial 20) 2)

theorem upper_22_170 : Upper (oddPrimorial 22) 170 71 :=
  upper_step 21 79 170 71 0
    (by decide) prime_21 upper_21_170 (lower_trivial (oddPrimorial 21) 2)

theorem upper_23_170 : Upper (oddPrimorial 23) 170 71 :=
  upper_step 22 83 170 71 0
    (by decide) prime_22 upper_22_170 (lower_trivial (oddPrimorial 22) 2)

theorem upper_24_170 : Upper (oddPrimorial 24) 170 71 :=
  upper_step 23 89 170 71 0
    (by decide) prime_23 upper_23_170 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_170 : Upper (oddPrimorial 25) 170 71 :=
  upper_step 24 97 170 71 0
    (by decide) prime_24 upper_24_170 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_170 : Upper (oddPrimorial 26) 170 71 :=
  upper_step 25 101 170 71 0
    (by decide) prime_25 upper_25_170 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_170 : Upper (oddPrimorial 27) 170 71 :=
  upper_step 26 103 170 71 0
    (by decide) prime_26 upper_26_170 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_170 : Upper (oddPrimorial 28) 170 71 :=
  upper_step 27 107 170 71 0
    (by decide) prime_27 upper_27_170 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_170 : Upper (oddPrimorial 29) 170 71 :=
  upper_step 28 109 170 71 0
    (by decide) prime_28 upper_28_170 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_170 : Upper (oddPrimorial 30) 170 71 :=
  upper_step 29 113 170 71 0
    (by decide) prime_29 upper_29_170 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_170 : Upper (oddPrimorial 31) 170 71 :=
  upper_step 30 127 170 71 0
    (by decide) prime_30 upper_30_170 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_170 : Upper (oddPrimorial 32) 170 71 :=
  upper_step 31 131 170 71 0
    (by decide) prime_31 upper_31_170 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_170 : Upper (oddPrimorial 33) 170 71 :=
  upper_step 32 137 170 71 0
    (by decide) prime_32 upper_32_170 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_170 : Upper (oddPrimorial 34) 170 71 :=
  upper_step 33 139 170 71 0
    (by decide) prime_33 upper_33_170 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_170 : Upper (oddPrimorial 35) 170 71 :=
  upper_step 34 149 170 71 0
    (by decide) prime_34 upper_34_170 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_170 : Upper (oddPrimorial 36) 170 71 :=
  upper_step 35 151 170 71 0
    (by decide) prime_35 upper_35_170 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_170 : Upper (oddPrimorial 37) 170 71 :=
  upper_step 36 157 170 71 0
    (by decide) prime_36 upper_36_170 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_170 : Upper (oddPrimorial 38) 170 71 :=
  upper_step 37 163 170 71 0
    (by decide) prime_37 upper_37_170 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_170 : Upper (oddPrimorial 39) 170 71 :=
  upper_step 38 167 170 71 0
    (by decide) prime_38 upper_38_170 (lower_trivial (oddPrimorial 38) 1)

theorem lower_4_145 : Lower (oddPrimorial 4) 145 65 :=
  lower_base 145 17 wheel_lower_40

theorem lower_5_145 : Lower (oddPrimorial 5) 145 57 :=
  lower_step 4 11 145 65 8
    (by decide) prime_4 lower_4_145 upper_4_14

theorem lower_6_145 : Lower (oddPrimorial 6) 145 50 :=
  lower_step 5 13 145 57 7
    (by decide) prime_5 lower_5_145 upper_5_12

theorem lower_7_145 : Lower (oddPrimorial 7) 145 44 :=
  lower_step 6 17 145 50 6
    (by decide) prime_6 lower_6_145 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_9)

theorem lower_8_145 : Lower (oddPrimorial 8) 145 39 :=
  lower_step 7 19 145 44 5
    (by decide) prime_7 lower_7_145 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_8)

theorem lower_9_145 : Lower (oddPrimorial 9) 145 34 :=
  lower_step 8 23 145 39 5
    (by decide) prime_8 lower_8_145 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_7)

theorem upper_4_145 : Upper (oddPrimorial 4) 145 68 :=
  upper_base 145 20 wheel_upper_40

theorem upper_5_145 : Upper (oddPrimorial 5) 145 64 :=
  upper_step 4 11 145 68 4
    (by decide) prime_4 upper_4_145 lower_4_13

theorem upper_6_145 : Upper (oddPrimorial 6) 145 62 :=
  upper_step 5 13 145 64 2
    (by decide) prime_5 upper_5_145 lower_5_11

theorem upper_7_145 : Upper (oddPrimorial 7) 145 62 :=
  upper_step 6 17 145 62 0
    (by decide) prime_6 upper_6_145 (lower_trivial (oddPrimorial 6) 8)

theorem upper_8_145 : Upper (oddPrimorial 8) 145 62 :=
  upper_step 7 19 145 62 0
    (by decide) prime_7 upper_7_145 (lower_trivial (oddPrimorial 7) 7)

theorem upper_9_145 : Upper (oddPrimorial 9) 145 62 :=
  upper_step 8 23 145 62 0
    (by decide) prime_8 upper_8_145 (lower_trivial (oddPrimorial 8) 6)

theorem upper_10_145 : Upper (oddPrimorial 10) 145 62 :=
  upper_step 9 29 145 62 0
    (by decide) prime_9 upper_9_145 (lower_trivial (oddPrimorial 9) 5)

theorem upper_11_145 : Upper (oddPrimorial 11) 145 62 :=
  upper_step 10 31 145 62 0
    (by decide) prime_10 upper_10_145 (lower_trivial (oddPrimorial 10) 4)

theorem upper_12_145 : Upper (oddPrimorial 12) 145 62 :=
  upper_step 11 37 145 62 0
    (by decide) prime_11 upper_11_145 (lower_trivial (oddPrimorial 11) 3)

theorem upper_13_145 : Upper (oddPrimorial 13) 145 62 :=
  upper_step 12 41 145 62 0
    (by decide) prime_12 upper_12_145 (lower_trivial (oddPrimorial 12) 3)

theorem upper_14_145 : Upper (oddPrimorial 14) 145 62 :=
  upper_step 13 43 145 62 0
    (by decide) prime_13 upper_13_145 (lower_trivial (oddPrimorial 13) 3)

theorem upper_15_145 : Upper (oddPrimorial 15) 145 62 :=
  upper_step 14 47 145 62 0
    (by decide) prime_14 upper_14_145 (lower_trivial (oddPrimorial 14) 3)

theorem upper_16_145 : Upper (oddPrimorial 16) 145 62 :=
  upper_step 15 53 145 62 0
    (by decide) prime_15 upper_15_145 (lower_trivial (oddPrimorial 15) 2)

theorem upper_17_145 : Upper (oddPrimorial 17) 145 62 :=
  upper_step 16 59 145 62 0
    (by decide) prime_16 upper_16_145 (lower_trivial (oddPrimorial 16) 2)

theorem upper_18_145 : Upper (oddPrimorial 18) 145 62 :=
  upper_step 17 61 145 62 0
    (by decide) prime_17 upper_17_145 (lower_trivial (oddPrimorial 17) 2)

theorem upper_19_145 : Upper (oddPrimorial 19) 145 62 :=
  upper_step 18 67 145 62 0
    (by decide) prime_18 upper_18_145 (lower_trivial (oddPrimorial 18) 2)

theorem upper_20_145 : Upper (oddPrimorial 20) 145 62 :=
  upper_step 19 71 145 62 0
    (by decide) prime_19 upper_19_145 (lower_trivial (oddPrimorial 19) 2)

theorem upper_21_145 : Upper (oddPrimorial 21) 145 62 :=
  upper_step 20 73 145 62 0
    (by decide) prime_20 upper_20_145 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_145 : Upper (oddPrimorial 22) 145 62 :=
  upper_step 21 79 145 62 0
    (by decide) prime_21 upper_21_145 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_145 : Upper (oddPrimorial 23) 145 62 :=
  upper_step 22 83 145 62 0
    (by decide) prime_22 upper_22_145 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_145 : Upper (oddPrimorial 24) 145 62 :=
  upper_step 23 89 145 62 0
    (by decide) prime_23 upper_23_145 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_145 : Upper (oddPrimorial 25) 145 62 :=
  upper_step 24 97 145 62 0
    (by decide) prime_24 upper_24_145 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_145 : Upper (oddPrimorial 26) 145 62 :=
  upper_step 25 101 145 62 0
    (by decide) prime_25 upper_25_145 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_145 : Upper (oddPrimorial 27) 145 62 :=
  upper_step 26 103 145 62 0
    (by decide) prime_26 upper_26_145 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_145 : Upper (oddPrimorial 28) 145 62 :=
  upper_step 27 107 145 62 0
    (by decide) prime_27 upper_27_145 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_145 : Upper (oddPrimorial 29) 145 62 :=
  upper_step 28 109 145 62 0
    (by decide) prime_28 upper_28_145 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_145 : Upper (oddPrimorial 30) 145 62 :=
  upper_step 29 113 145 62 0
    (by decide) prime_29 upper_29_145 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_145 : Upper (oddPrimorial 31) 145 62 :=
  upper_step 30 127 145 62 0
    (by decide) prime_30 upper_30_145 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_145 : Upper (oddPrimorial 32) 145 62 :=
  upper_step 31 131 145 62 0
    (by decide) prime_31 upper_31_145 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_145 : Upper (oddPrimorial 33) 145 62 :=
  upper_step 32 137 145 62 0
    (by decide) prime_32 upper_32_145 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_145 : Upper (oddPrimorial 34) 145 62 :=
  upper_step 33 139 145 62 0
    (by decide) prime_33 upper_33_145 (lower_trivial (oddPrimorial 33) 1)

theorem upper_4_176 : Upper (oddPrimorial 4) 176 82 :=
  upper_base 176 34 wheel_upper_71

theorem upper_5_176 : Upper (oddPrimorial 5) 176 76 :=
  upper_step 4 11 176 82 6
    (by decide) prime_4 upper_4_176 lower_4_16

theorem upper_6_176 : Upper (oddPrimorial 6) 176 74 :=
  upper_step 5 13 176 76 2
    (by decide) prime_5 upper_5_176 lower_5_13

theorem upper_7_176 : Upper (oddPrimorial 7) 176 74 :=
  upper_step 6 17 176 74 0
    (by decide) prime_6 upper_6_176 (lower_trivial (oddPrimorial 6) 10)

theorem upper_8_176 : Upper (oddPrimorial 8) 176 74 :=
  upper_step 7 19 176 74 0
    (by decide) prime_7 upper_7_176 (lower_trivial (oddPrimorial 7) 9)

theorem upper_9_176 : Upper (oddPrimorial 9) 176 74 :=
  upper_step 8 23 176 74 0
    (by decide) prime_8 upper_8_176 (lower_trivial (oddPrimorial 8) 7)

theorem upper_10_176 : Upper (oddPrimorial 10) 176 74 :=
  upper_step 9 29 176 74 0
    (by decide) prime_9 upper_9_176 (lower_trivial (oddPrimorial 9) 6)

theorem upper_11_176 : Upper (oddPrimorial 11) 176 74 :=
  upper_step 10 31 176 74 0
    (by decide) prime_10 upper_10_176 (lower_trivial (oddPrimorial 10) 5)

theorem upper_12_176 : Upper (oddPrimorial 12) 176 74 :=
  upper_step 11 37 176 74 0
    (by decide) prime_11 upper_11_176 (lower_trivial (oddPrimorial 11) 4)

theorem upper_13_176 : Upper (oddPrimorial 13) 176 74 :=
  upper_step 12 41 176 74 0
    (by decide) prime_12 upper_12_176 (lower_trivial (oddPrimorial 12) 4)

theorem upper_14_176 : Upper (oddPrimorial 14) 176 74 :=
  upper_step 13 43 176 74 0
    (by decide) prime_13 upper_13_176 (lower_trivial (oddPrimorial 13) 4)

theorem upper_15_176 : Upper (oddPrimorial 15) 176 74 :=
  upper_step 14 47 176 74 0
    (by decide) prime_14 upper_14_176 (lower_trivial (oddPrimorial 14) 3)

theorem upper_16_176 : Upper (oddPrimorial 16) 176 74 :=
  upper_step 15 53 176 74 0
    (by decide) prime_15 upper_15_176 (lower_trivial (oddPrimorial 15) 3)

theorem upper_17_176 : Upper (oddPrimorial 17) 176 74 :=
  upper_step 16 59 176 74 0
    (by decide) prime_16 upper_16_176 (lower_trivial (oddPrimorial 16) 2)

theorem upper_18_176 : Upper (oddPrimorial 18) 176 74 :=
  upper_step 17 61 176 74 0
    (by decide) prime_17 upper_17_176 (lower_trivial (oddPrimorial 17) 2)

theorem upper_19_176 : Upper (oddPrimorial 19) 176 74 :=
  upper_step 18 67 176 74 0
    (by decide) prime_18 upper_18_176 (lower_trivial (oddPrimorial 18) 2)

theorem upper_20_176 : Upper (oddPrimorial 20) 176 74 :=
  upper_step 19 71 176 74 0
    (by decide) prime_19 upper_19_176 (lower_trivial (oddPrimorial 19) 2)

theorem upper_21_176 : Upper (oddPrimorial 21) 176 74 :=
  upper_step 20 73 176 74 0
    (by decide) prime_20 upper_20_176 (lower_trivial (oddPrimorial 20) 2)

theorem upper_22_176 : Upper (oddPrimorial 22) 176 74 :=
  upper_step 21 79 176 74 0
    (by decide) prime_21 upper_21_176 (lower_trivial (oddPrimorial 21) 2)

theorem upper_23_176 : Upper (oddPrimorial 23) 176 74 :=
  upper_step 22 83 176 74 0
    (by decide) prime_22 upper_22_176 (lower_trivial (oddPrimorial 22) 2)

theorem upper_24_176 : Upper (oddPrimorial 24) 176 74 :=
  upper_step 23 89 176 74 0
    (by decide) prime_23 upper_23_176 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_176 : Upper (oddPrimorial 25) 176 74 :=
  upper_step 24 97 176 74 0
    (by decide) prime_24 upper_24_176 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_176 : Upper (oddPrimorial 26) 176 74 :=
  upper_step 25 101 176 74 0
    (by decide) prime_25 upper_25_176 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_176 : Upper (oddPrimorial 27) 176 74 :=
  upper_step 26 103 176 74 0
    (by decide) prime_26 upper_26_176 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_176 : Upper (oddPrimorial 28) 176 74 :=
  upper_step 27 107 176 74 0
    (by decide) prime_27 upper_27_176 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_176 : Upper (oddPrimorial 29) 176 74 :=
  upper_step 28 109 176 74 0
    (by decide) prime_28 upper_28_176 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_176 : Upper (oddPrimorial 30) 176 74 :=
  upper_step 29 113 176 74 0
    (by decide) prime_29 upper_29_176 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_176 : Upper (oddPrimorial 31) 176 74 :=
  upper_step 30 127 176 74 0
    (by decide) prime_30 upper_30_176 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_176 : Upper (oddPrimorial 32) 176 74 :=
  upper_step 31 131 176 74 0
    (by decide) prime_31 upper_31_176 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_176 : Upper (oddPrimorial 33) 176 74 :=
  upper_step 32 137 176 74 0
    (by decide) prime_32 upper_32_176 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_176 : Upper (oddPrimorial 34) 176 74 :=
  upper_step 33 139 176 74 0
    (by decide) prime_33 upper_33_176 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_176 : Upper (oddPrimorial 35) 176 74 :=
  upper_step 34 149 176 74 0
    (by decide) prime_34 upper_34_176 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_176 : Upper (oddPrimorial 36) 176 74 :=
  upper_step 35 151 176 74 0
    (by decide) prime_35 upper_35_176 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_176 : Upper (oddPrimorial 37) 176 74 :=
  upper_step 36 157 176 74 0
    (by decide) prime_36 upper_36_176 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_176 : Upper (oddPrimorial 38) 176 74 :=
  upper_step 37 163 176 74 0
    (by decide) prime_37 upper_37_176 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_176 : Upper (oddPrimorial 39) 176 74 :=
  upper_step 38 167 176 74 0
    (by decide) prime_38 upper_38_176 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_176 : Upper (oddPrimorial 40) 176 74 :=
  upper_step 39 173 176 74 0
    (by decide) prime_39 upper_39_176 (lower_trivial (oddPrimorial 39) 1)

theorem lower_4_160 : Lower (oddPrimorial 4) 160 71 :=
  lower_base 160 23 wheel_lower_55

theorem lower_5_160 : Lower (oddPrimorial 5) 160 63 :=
  lower_step 4 11 160 71 8
    (by decide) prime_4 lower_4_160 upper_4_15

theorem upper_4_160 : Upper (oddPrimorial 4) 160 75 :=
  upper_base 160 27 wheel_upper_55

theorem upper_5_160 : Upper (oddPrimorial 5) 160 70 :=
  upper_step 4 11 160 75 5
    (by decide) prime_4 upper_4_160 lower_4_14

theorem upper_6_160 : Upper (oddPrimorial 6) 160 68 :=
  upper_step 5 13 160 70 2
    (by decide) prime_5 upper_5_160 lower_5_12

theorem upper_7_160 : Upper (oddPrimorial 7) 160 68 :=
  upper_step 6 17 160 68 0
    (by decide) prime_6 upper_6_160 (lower_trivial (oddPrimorial 6) 9)

theorem upper_8_160 : Upper (oddPrimorial 8) 160 68 :=
  upper_step 7 19 160 68 0
    (by decide) prime_7 upper_7_160 (lower_trivial (oddPrimorial 7) 8)

theorem upper_9_160 : Upper (oddPrimorial 9) 160 68 :=
  upper_step 8 23 160 68 0
    (by decide) prime_8 upper_8_160 (lower_trivial (oddPrimorial 8) 6)

theorem upper_10_160 : Upper (oddPrimorial 10) 160 68 :=
  upper_step 9 29 160 68 0
    (by decide) prime_9 upper_9_160 (lower_trivial (oddPrimorial 9) 5)

theorem upper_11_160 : Upper (oddPrimorial 11) 160 68 :=
  upper_step 10 31 160 68 0
    (by decide) prime_10 upper_10_160 (lower_trivial (oddPrimorial 10) 5)

theorem upper_12_160 : Upper (oddPrimorial 12) 160 68 :=
  upper_step 11 37 160 68 0
    (by decide) prime_11 upper_11_160 (lower_trivial (oddPrimorial 11) 4)

theorem upper_13_160 : Upper (oddPrimorial 13) 160 68 :=
  upper_step 12 41 160 68 0
    (by decide) prime_12 upper_12_160 (lower_trivial (oddPrimorial 12) 3)

theorem upper_14_160 : Upper (oddPrimorial 14) 160 68 :=
  upper_step 13 43 160 68 0
    (by decide) prime_13 upper_13_160 (lower_trivial (oddPrimorial 13) 3)

theorem upper_15_160 : Upper (oddPrimorial 15) 160 68 :=
  upper_step 14 47 160 68 0
    (by decide) prime_14 upper_14_160 (lower_trivial (oddPrimorial 14) 3)

theorem upper_16_160 : Upper (oddPrimorial 16) 160 68 :=
  upper_step 15 53 160 68 0
    (by decide) prime_15 upper_15_160 (lower_trivial (oddPrimorial 15) 3)

theorem upper_17_160 : Upper (oddPrimorial 17) 160 68 :=
  upper_step 16 59 160 68 0
    (by decide) prime_16 upper_16_160 (lower_trivial (oddPrimorial 16) 2)

theorem upper_18_160 : Upper (oddPrimorial 18) 160 68 :=
  upper_step 17 61 160 68 0
    (by decide) prime_17 upper_17_160 (lower_trivial (oddPrimorial 17) 2)

theorem upper_19_160 : Upper (oddPrimorial 19) 160 68 :=
  upper_step 18 67 160 68 0
    (by decide) prime_18 upper_18_160 (lower_trivial (oddPrimorial 18) 2)

theorem upper_20_160 : Upper (oddPrimorial 20) 160 68 :=
  upper_step 19 71 160 68 0
    (by decide) prime_19 upper_19_160 (lower_trivial (oddPrimorial 19) 2)

theorem upper_21_160 : Upper (oddPrimorial 21) 160 68 :=
  upper_step 20 73 160 68 0
    (by decide) prime_20 upper_20_160 (lower_trivial (oddPrimorial 20) 2)

theorem upper_22_160 : Upper (oddPrimorial 22) 160 68 :=
  upper_step 21 79 160 68 0
    (by decide) prime_21 upper_21_160 (lower_trivial (oddPrimorial 21) 2)

theorem upper_23_160 : Upper (oddPrimorial 23) 160 68 :=
  upper_step 22 83 160 68 0
    (by decide) prime_22 upper_22_160 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_160 : Upper (oddPrimorial 24) 160 68 :=
  upper_step 23 89 160 68 0
    (by decide) prime_23 upper_23_160 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_160 : Upper (oddPrimorial 25) 160 68 :=
  upper_step 24 97 160 68 0
    (by decide) prime_24 upper_24_160 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_160 : Upper (oddPrimorial 26) 160 68 :=
  upper_step 25 101 160 68 0
    (by decide) prime_25 upper_25_160 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_160 : Upper (oddPrimorial 27) 160 68 :=
  upper_step 26 103 160 68 0
    (by decide) prime_26 upper_26_160 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_160 : Upper (oddPrimorial 28) 160 68 :=
  upper_step 27 107 160 68 0
    (by decide) prime_27 upper_27_160 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_160 : Upper (oddPrimorial 29) 160 68 :=
  upper_step 28 109 160 68 0
    (by decide) prime_28 upper_28_160 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_160 : Upper (oddPrimorial 30) 160 68 :=
  upper_step 29 113 160 68 0
    (by decide) prime_29 upper_29_160 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_160 : Upper (oddPrimorial 31) 160 68 :=
  upper_step 30 127 160 68 0
    (by decide) prime_30 upper_30_160 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_160 : Upper (oddPrimorial 32) 160 68 :=
  upper_step 31 131 160 68 0
    (by decide) prime_31 upper_31_160 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_160 : Upper (oddPrimorial 33) 160 68 :=
  upper_step 32 137 160 68 0
    (by decide) prime_32 upper_32_160 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_160 : Upper (oddPrimorial 34) 160 68 :=
  upper_step 33 139 160 68 0
    (by decide) prime_33 upper_33_160 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_160 : Upper (oddPrimorial 35) 160 68 :=
  upper_step 34 149 160 68 0
    (by decide) prime_34 upper_34_160 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_160 : Upper (oddPrimorial 36) 160 68 :=
  upper_step 35 151 160 68 0
    (by decide) prime_35 upper_35_160 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_160 : Upper (oddPrimorial 37) 160 68 :=
  upper_step 36 157 160 68 0
    (by decide) prime_36 upper_36_160 (lower_trivial (oddPrimorial 36) 1)

theorem upper_4_169 : Upper (oddPrimorial 4) 169 79 :=
  upper_base 169 31 wheel_upper_64

theorem upper_5_169 : Upper (oddPrimorial 5) 169 73 :=
  upper_step 4 11 169 79 6
    (by decide) prime_4 upper_4_169 lower_4_15

theorem upper_6_169 : Upper (oddPrimorial 6) 169 71 :=
  upper_step 5 13 169 73 2
    (by decide) prime_5 upper_5_169 lower_5_13

theorem upper_7_169 : Upper (oddPrimorial 7) 169 71 :=
  upper_step 6 17 169 71 0
    (by decide) prime_6 upper_6_169 (lower_trivial (oddPrimorial 6) 9)

theorem upper_8_169 : Upper (oddPrimorial 8) 169 71 :=
  upper_step 7 19 169 71 0
    (by decide) prime_7 upper_7_169 (lower_trivial (oddPrimorial 7) 8)

theorem upper_9_169 : Upper (oddPrimorial 9) 169 71 :=
  upper_step 8 23 169 71 0
    (by decide) prime_8 upper_8_169 (lower_trivial (oddPrimorial 8) 7)

theorem upper_10_169 : Upper (oddPrimorial 10) 169 71 :=
  upper_step 9 29 169 71 0
    (by decide) prime_9 upper_9_169 (lower_trivial (oddPrimorial 9) 5)

theorem upper_11_169 : Upper (oddPrimorial 11) 169 71 :=
  upper_step 10 31 169 71 0
    (by decide) prime_10 upper_10_169 (lower_trivial (oddPrimorial 10) 5)

theorem upper_12_169 : Upper (oddPrimorial 12) 169 71 :=
  upper_step 11 37 169 71 0
    (by decide) prime_11 upper_11_169 (lower_trivial (oddPrimorial 11) 4)

theorem upper_13_169 : Upper (oddPrimorial 13) 169 71 :=
  upper_step 12 41 169 71 0
    (by decide) prime_12 upper_12_169 (lower_trivial (oddPrimorial 12) 4)

theorem upper_14_169 : Upper (oddPrimorial 14) 169 71 :=
  upper_step 13 43 169 71 0
    (by decide) prime_13 upper_13_169 (lower_trivial (oddPrimorial 13) 3)

theorem upper_15_169 : Upper (oddPrimorial 15) 169 71 :=
  upper_step 14 47 169 71 0
    (by decide) prime_14 upper_14_169 (lower_trivial (oddPrimorial 14) 3)

theorem upper_16_169 : Upper (oddPrimorial 16) 169 71 :=
  upper_step 15 53 169 71 0
    (by decide) prime_15 upper_15_169 (lower_trivial (oddPrimorial 15) 3)

theorem upper_17_169 : Upper (oddPrimorial 17) 169 71 :=
  upper_step 16 59 169 71 0
    (by decide) prime_16 upper_16_169 (lower_trivial (oddPrimorial 16) 2)

theorem upper_18_169 : Upper (oddPrimorial 18) 169 71 :=
  upper_step 17 61 169 71 0
    (by decide) prime_17 upper_17_169 (lower_trivial (oddPrimorial 17) 2)

theorem upper_19_169 : Upper (oddPrimorial 19) 169 71 :=
  upper_step 18 67 169 71 0
    (by decide) prime_18 upper_18_169 (lower_trivial (oddPrimorial 18) 2)

theorem upper_20_169 : Upper (oddPrimorial 20) 169 71 :=
  upper_step 19 71 169 71 0
    (by decide) prime_19 upper_19_169 (lower_trivial (oddPrimorial 19) 2)

theorem upper_21_169 : Upper (oddPrimorial 21) 169 71 :=
  upper_step 20 73 169 71 0
    (by decide) prime_20 upper_20_169 (lower_trivial (oddPrimorial 20) 2)

theorem upper_22_169 : Upper (oddPrimorial 22) 169 71 :=
  upper_step 21 79 169 71 0
    (by decide) prime_21 upper_21_169 (lower_trivial (oddPrimorial 21) 2)

theorem upper_23_169 : Upper (oddPrimorial 23) 169 71 :=
  upper_step 22 83 169 71 0
    (by decide) prime_22 upper_22_169 (lower_trivial (oddPrimorial 22) 2)

theorem upper_24_169 : Upper (oddPrimorial 24) 169 71 :=
  upper_step 23 89 169 71 0
    (by decide) prime_23 upper_23_169 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_169 : Upper (oddPrimorial 25) 169 71 :=
  upper_step 24 97 169 71 0
    (by decide) prime_24 upper_24_169 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_169 : Upper (oddPrimorial 26) 169 71 :=
  upper_step 25 101 169 71 0
    (by decide) prime_25 upper_25_169 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_169 : Upper (oddPrimorial 27) 169 71 :=
  upper_step 26 103 169 71 0
    (by decide) prime_26 upper_26_169 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_169 : Upper (oddPrimorial 28) 169 71 :=
  upper_step 27 107 169 71 0
    (by decide) prime_27 upper_27_169 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_169 : Upper (oddPrimorial 29) 169 71 :=
  upper_step 28 109 169 71 0
    (by decide) prime_28 upper_28_169 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_169 : Upper (oddPrimorial 30) 169 71 :=
  upper_step 29 113 169 71 0
    (by decide) prime_29 upper_29_169 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_169 : Upper (oddPrimorial 31) 169 71 :=
  upper_step 30 127 169 71 0
    (by decide) prime_30 upper_30_169 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_169 : Upper (oddPrimorial 32) 169 71 :=
  upper_step 31 131 169 71 0
    (by decide) prime_31 upper_31_169 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_169 : Upper (oddPrimorial 33) 169 71 :=
  upper_step 32 137 169 71 0
    (by decide) prime_32 upper_32_169 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_169 : Upper (oddPrimorial 34) 169 71 :=
  upper_step 33 139 169 71 0
    (by decide) prime_33 upper_33_169 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_169 : Upper (oddPrimorial 35) 169 71 :=
  upper_step 34 149 169 71 0
    (by decide) prime_34 upper_34_169 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_169 : Upper (oddPrimorial 36) 169 71 :=
  upper_step 35 151 169 71 0
    (by decide) prime_35 upper_35_169 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_169 : Upper (oddPrimorial 37) 169 71 :=
  upper_step 36 157 169 71 0
    (by decide) prime_36 upper_36_169 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_169 : Upper (oddPrimorial 38) 169 71 :=
  upper_step 37 163 169 71 0
    (by decide) prime_37 upper_37_169 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_169 : Upper (oddPrimorial 39) 169 71 :=
  upper_step 38 167 169 71 0
    (by decide) prime_38 upper_38_169 (lower_trivial (oddPrimorial 38) 1)

theorem lower_4_133 : Lower (oddPrimorial 4) 133 59 :=
  lower_base 133 11 wheel_lower_28

theorem lower_5_133 : Lower (oddPrimorial 5) 133 52 :=
  lower_step 4 11 133 59 7
    (by decide) prime_4 lower_4_133 upper_4_13

theorem lower_6_133 : Lower (oddPrimorial 6) 133 45 :=
  lower_step 5 13 133 52 7
    (by decide) prime_5 lower_5_133 upper_5_11

theorem lower_7_133 : Lower (oddPrimorial 7) 133 40 :=
  lower_step 6 17 133 45 5
    (by decide) prime_6 lower_6_133 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_8)

theorem lower_8_133 : Lower (oddPrimorial 8) 133 35 :=
  lower_step 7 19 133 40 5
    (by decide) prime_7 lower_7_133 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_7)

theorem upper_4_133 : Upper (oddPrimorial 4) 133 62 :=
  upper_base 133 14 wheel_upper_28

theorem upper_5_133 : Upper (oddPrimorial 5) 133 58 :=
  upper_step 4 11 133 62 4
    (by decide) prime_4 upper_4_133 lower_4_12

theorem upper_6_133 : Upper (oddPrimorial 6) 133 57 :=
  upper_step 5 13 133 58 1
    (by decide) prime_5 upper_5_133 lower_5_10

theorem upper_7_133 : Upper (oddPrimorial 7) 133 57 :=
  upper_step 6 17 133 57 0
    (by decide) prime_6 upper_6_133 (lower_trivial (oddPrimorial 6) 7)

theorem upper_8_133 : Upper (oddPrimorial 8) 133 57 :=
  upper_step 7 19 133 57 0
    (by decide) prime_7 upper_7_133 (lower_trivial (oddPrimorial 7) 7)

theorem upper_9_133 : Upper (oddPrimorial 9) 133 57 :=
  upper_step 8 23 133 57 0
    (by decide) prime_8 upper_8_133 (lower_trivial (oddPrimorial 8) 5)

theorem upper_10_133 : Upper (oddPrimorial 10) 133 57 :=
  upper_step 9 29 133 57 0
    (by decide) prime_9 upper_9_133 (lower_trivial (oddPrimorial 9) 4)

theorem upper_11_133 : Upper (oddPrimorial 11) 133 57 :=
  upper_step 10 31 133 57 0
    (by decide) prime_10 upper_10_133 (lower_trivial (oddPrimorial 10) 4)

theorem upper_12_133 : Upper (oddPrimorial 12) 133 57 :=
  upper_step 11 37 133 57 0
    (by decide) prime_11 upper_11_133 (lower_trivial (oddPrimorial 11) 3)

theorem upper_13_133 : Upper (oddPrimorial 13) 133 57 :=
  upper_step 12 41 133 57 0
    (by decide) prime_12 upper_12_133 (lower_trivial (oddPrimorial 12) 3)

theorem upper_14_133 : Upper (oddPrimorial 14) 133 57 :=
  upper_step 13 43 133 57 0
    (by decide) prime_13 upper_13_133 (lower_trivial (oddPrimorial 13) 3)

theorem upper_15_133 : Upper (oddPrimorial 15) 133 57 :=
  upper_step 14 47 133 57 0
    (by decide) prime_14 upper_14_133 (lower_trivial (oddPrimorial 14) 2)

theorem upper_16_133 : Upper (oddPrimorial 16) 133 57 :=
  upper_step 15 53 133 57 0
    (by decide) prime_15 upper_15_133 (lower_trivial (oddPrimorial 15) 2)

theorem upper_17_133 : Upper (oddPrimorial 17) 133 57 :=
  upper_step 16 59 133 57 0
    (by decide) prime_16 upper_16_133 (lower_trivial (oddPrimorial 16) 2)

theorem upper_18_133 : Upper (oddPrimorial 18) 133 57 :=
  upper_step 17 61 133 57 0
    (by decide) prime_17 upper_17_133 (lower_trivial (oddPrimorial 17) 2)

theorem upper_19_133 : Upper (oddPrimorial 19) 133 57 :=
  upper_step 18 67 133 57 0
    (by decide) prime_18 upper_18_133 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_133 : Upper (oddPrimorial 20) 133 57 :=
  upper_step 19 71 133 57 0
    (by decide) prime_19 upper_19_133 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_133 : Upper (oddPrimorial 21) 133 57 :=
  upper_step 20 73 133 57 0
    (by decide) prime_20 upper_20_133 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_133 : Upper (oddPrimorial 22) 133 57 :=
  upper_step 21 79 133 57 0
    (by decide) prime_21 upper_21_133 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_133 : Upper (oddPrimorial 23) 133 57 :=
  upper_step 22 83 133 57 0
    (by decide) prime_22 upper_22_133 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_133 : Upper (oddPrimorial 24) 133 57 :=
  upper_step 23 89 133 57 0
    (by decide) prime_23 upper_23_133 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_133 : Upper (oddPrimorial 25) 133 57 :=
  upper_step 24 97 133 57 0
    (by decide) prime_24 upper_24_133 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_133 : Upper (oddPrimorial 26) 133 57 :=
  upper_step 25 101 133 57 0
    (by decide) prime_25 upper_25_133 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_133 : Upper (oddPrimorial 27) 133 57 :=
  upper_step 26 103 133 57 0
    (by decide) prime_26 upper_26_133 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_133 : Upper (oddPrimorial 28) 133 57 :=
  upper_step 27 107 133 57 0
    (by decide) prime_27 upper_27_133 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_133 : Upper (oddPrimorial 29) 133 57 :=
  upper_step 28 109 133 57 0
    (by decide) prime_28 upper_28_133 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_133 : Upper (oddPrimorial 30) 133 57 :=
  upper_step 29 113 133 57 0
    (by decide) prime_29 upper_29_133 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_133 : Upper (oddPrimorial 31) 133 57 :=
  upper_step 30 127 133 57 0
    (by decide) prime_30 upper_30_133 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_133 : Upper (oddPrimorial 32) 133 57 :=
  upper_step 31 131 133 57 0
    (by decide) prime_31 upper_31_133 (lower_trivial (oddPrimorial 31) 1)

theorem lower_4_132 : Lower (oddPrimorial 4) 132 59 :=
  lower_base 132 11 wheel_lower_27

theorem lower_5_132 : Lower (oddPrimorial 5) 132 52 :=
  lower_step 4 11 132 59 7
    (by decide) prime_4 lower_4_132 upper_4_12

theorem lower_6_132 : Lower (oddPrimorial 6) 132 45 :=
  lower_step 5 13 132 52 7
    (by decide) prime_5 lower_5_132 upper_5_11

theorem lower_7_132 : Lower (oddPrimorial 7) 132 40 :=
  lower_step 6 17 132 45 5
    (by decide) prime_6 lower_6_132 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_8)

theorem upper_4_132 : Upper (oddPrimorial 4) 132 62 :=
  upper_base 132 14 wheel_upper_27

theorem upper_5_132 : Upper (oddPrimorial 5) 132 58 :=
  upper_step 4 11 132 62 4
    (by decide) prime_4 upper_4_132 lower_4_12

theorem upper_6_132 : Upper (oddPrimorial 6) 132 57 :=
  upper_step 5 13 132 58 1
    (by decide) prime_5 upper_5_132 lower_5_10

theorem upper_7_132 : Upper (oddPrimorial 7) 132 57 :=
  upper_step 6 17 132 57 0
    (by decide) prime_6 upper_6_132 (lower_trivial (oddPrimorial 6) 7)

theorem upper_8_132 : Upper (oddPrimorial 8) 132 57 :=
  upper_step 7 19 132 57 0
    (by decide) prime_7 upper_7_132 (lower_trivial (oddPrimorial 7) 6)

theorem upper_9_132 : Upper (oddPrimorial 9) 132 57 :=
  upper_step 8 23 132 57 0
    (by decide) prime_8 upper_8_132 (lower_trivial (oddPrimorial 8) 5)

theorem upper_10_132 : Upper (oddPrimorial 10) 132 57 :=
  upper_step 9 29 132 57 0
    (by decide) prime_9 upper_9_132 (lower_trivial (oddPrimorial 9) 4)

theorem upper_11_132 : Upper (oddPrimorial 11) 132 57 :=
  upper_step 10 31 132 57 0
    (by decide) prime_10 upper_10_132 (lower_trivial (oddPrimorial 10) 4)

theorem upper_12_132 : Upper (oddPrimorial 12) 132 57 :=
  upper_step 11 37 132 57 0
    (by decide) prime_11 upper_11_132 (lower_trivial (oddPrimorial 11) 3)

theorem upper_13_132 : Upper (oddPrimorial 13) 132 57 :=
  upper_step 12 41 132 57 0
    (by decide) prime_12 upper_12_132 (lower_trivial (oddPrimorial 12) 3)

theorem upper_14_132 : Upper (oddPrimorial 14) 132 57 :=
  upper_step 13 43 132 57 0
    (by decide) prime_13 upper_13_132 (lower_trivial (oddPrimorial 13) 3)

theorem upper_15_132 : Upper (oddPrimorial 15) 132 57 :=
  upper_step 14 47 132 57 0
    (by decide) prime_14 upper_14_132 (lower_trivial (oddPrimorial 14) 2)

theorem upper_16_132 : Upper (oddPrimorial 16) 132 57 :=
  upper_step 15 53 132 57 0
    (by decide) prime_15 upper_15_132 (lower_trivial (oddPrimorial 15) 2)

theorem upper_17_132 : Upper (oddPrimorial 17) 132 57 :=
  upper_step 16 59 132 57 0
    (by decide) prime_16 upper_16_132 (lower_trivial (oddPrimorial 16) 2)

theorem upper_18_132 : Upper (oddPrimorial 18) 132 57 :=
  upper_step 17 61 132 57 0
    (by decide) prime_17 upper_17_132 (lower_trivial (oddPrimorial 17) 2)

theorem upper_19_132 : Upper (oddPrimorial 19) 132 57 :=
  upper_step 18 67 132 57 0
    (by decide) prime_18 upper_18_132 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_132 : Upper (oddPrimorial 20) 132 57 :=
  upper_step 19 71 132 57 0
    (by decide) prime_19 upper_19_132 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_132 : Upper (oddPrimorial 21) 132 57 :=
  upper_step 20 73 132 57 0
    (by decide) prime_20 upper_20_132 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_132 : Upper (oddPrimorial 22) 132 57 :=
  upper_step 21 79 132 57 0
    (by decide) prime_21 upper_21_132 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_132 : Upper (oddPrimorial 23) 132 57 :=
  upper_step 22 83 132 57 0
    (by decide) prime_22 upper_22_132 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_132 : Upper (oddPrimorial 24) 132 57 :=
  upper_step 23 89 132 57 0
    (by decide) prime_23 upper_23_132 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_132 : Upper (oddPrimorial 25) 132 57 :=
  upper_step 24 97 132 57 0
    (by decide) prime_24 upper_24_132 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_132 : Upper (oddPrimorial 26) 132 57 :=
  upper_step 25 101 132 57 0
    (by decide) prime_25 upper_25_132 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_132 : Upper (oddPrimorial 27) 132 57 :=
  upper_step 26 103 132 57 0
    (by decide) prime_26 upper_26_132 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_132 : Upper (oddPrimorial 28) 132 57 :=
  upper_step 27 107 132 57 0
    (by decide) prime_27 upper_27_132 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_132 : Upper (oddPrimorial 29) 132 57 :=
  upper_step 28 109 132 57 0
    (by decide) prime_28 upper_28_132 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_132 : Upper (oddPrimorial 30) 132 57 :=
  upper_step 29 113 132 57 0
    (by decide) prime_29 upper_29_132 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_132 : Upper (oddPrimorial 31) 132 57 :=
  upper_step 30 127 132 57 0
    (by decide) prime_30 upper_30_132 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_132 : Upper (oddPrimorial 32) 132 57 :=
  upper_step 31 131 132 57 0
    (by decide) prime_31 upper_31_132 (lower_trivial (oddPrimorial 31) 1)

theorem upper_4_154 : Upper (oddPrimorial 4) 154 72 :=
  upper_base 154 24 wheel_upper_49

theorem upper_5_154 : Upper (oddPrimorial 5) 154 67 :=
  upper_step 4 11 154 72 5
    (by decide) prime_4 upper_4_154 lower_4_14

theorem upper_6_154 : Upper (oddPrimorial 6) 154 65 :=
  upper_step 5 13 154 67 2
    (by decide) prime_5 upper_5_154 lower_5_11

theorem upper_7_154 : Upper (oddPrimorial 7) 154 65 :=
  upper_step 6 17 154 65 0
    (by decide) prime_6 upper_6_154 (lower_trivial (oddPrimorial 6) 9)

theorem upper_8_154 : Upper (oddPrimorial 8) 154 65 :=
  upper_step 7 19 154 65 0
    (by decide) prime_7 upper_7_154 (lower_trivial (oddPrimorial 7) 8)

theorem upper_9_154 : Upper (oddPrimorial 9) 154 65 :=
  upper_step 8 23 154 65 0
    (by decide) prime_8 upper_8_154 (lower_trivial (oddPrimorial 8) 6)

theorem upper_10_154 : Upper (oddPrimorial 10) 154 65 :=
  upper_step 9 29 154 65 0
    (by decide) prime_9 upper_9_154 (lower_trivial (oddPrimorial 9) 5)

theorem upper_11_154 : Upper (oddPrimorial 11) 154 65 :=
  upper_step 10 31 154 65 0
    (by decide) prime_10 upper_10_154 (lower_trivial (oddPrimorial 10) 4)

theorem upper_12_154 : Upper (oddPrimorial 12) 154 65 :=
  upper_step 11 37 154 65 0
    (by decide) prime_11 upper_11_154 (lower_trivial (oddPrimorial 11) 4)

theorem upper_13_154 : Upper (oddPrimorial 13) 154 65 :=
  upper_step 12 41 154 65 0
    (by decide) prime_12 upper_12_154 (lower_trivial (oddPrimorial 12) 3)

theorem upper_14_154 : Upper (oddPrimorial 14) 154 65 :=
  upper_step 13 43 154 65 0
    (by decide) prime_13 upper_13_154 (lower_trivial (oddPrimorial 13) 3)

theorem upper_15_154 : Upper (oddPrimorial 15) 154 65 :=
  upper_step 14 47 154 65 0
    (by decide) prime_14 upper_14_154 (lower_trivial (oddPrimorial 14) 3)

theorem upper_16_154 : Upper (oddPrimorial 16) 154 65 :=
  upper_step 15 53 154 65 0
    (by decide) prime_15 upper_15_154 (lower_trivial (oddPrimorial 15) 2)

theorem upper_17_154 : Upper (oddPrimorial 17) 154 65 :=
  upper_step 16 59 154 65 0
    (by decide) prime_16 upper_16_154 (lower_trivial (oddPrimorial 16) 2)

theorem upper_18_154 : Upper (oddPrimorial 18) 154 65 :=
  upper_step 17 61 154 65 0
    (by decide) prime_17 upper_17_154 (lower_trivial (oddPrimorial 17) 2)

theorem upper_19_154 : Upper (oddPrimorial 19) 154 65 :=
  upper_step 18 67 154 65 0
    (by decide) prime_18 upper_18_154 (lower_trivial (oddPrimorial 18) 2)

theorem upper_20_154 : Upper (oddPrimorial 20) 154 65 :=
  upper_step 19 71 154 65 0
    (by decide) prime_19 upper_19_154 (lower_trivial (oddPrimorial 19) 2)

theorem upper_21_154 : Upper (oddPrimorial 21) 154 65 :=
  upper_step 20 73 154 65 0
    (by decide) prime_20 upper_20_154 (lower_trivial (oddPrimorial 20) 2)

theorem upper_22_154 : Upper (oddPrimorial 22) 154 65 :=
  upper_step 21 79 154 65 0
    (by decide) prime_21 upper_21_154 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_154 : Upper (oddPrimorial 23) 154 65 :=
  upper_step 22 83 154 65 0
    (by decide) prime_22 upper_22_154 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_154 : Upper (oddPrimorial 24) 154 65 :=
  upper_step 23 89 154 65 0
    (by decide) prime_23 upper_23_154 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_154 : Upper (oddPrimorial 25) 154 65 :=
  upper_step 24 97 154 65 0
    (by decide) prime_24 upper_24_154 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_154 : Upper (oddPrimorial 26) 154 65 :=
  upper_step 25 101 154 65 0
    (by decide) prime_25 upper_25_154 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_154 : Upper (oddPrimorial 27) 154 65 :=
  upper_step 26 103 154 65 0
    (by decide) prime_26 upper_26_154 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_154 : Upper (oddPrimorial 28) 154 65 :=
  upper_step 27 107 154 65 0
    (by decide) prime_27 upper_27_154 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_154 : Upper (oddPrimorial 29) 154 65 :=
  upper_step 28 109 154 65 0
    (by decide) prime_28 upper_28_154 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_154 : Upper (oddPrimorial 30) 154 65 :=
  upper_step 29 113 154 65 0
    (by decide) prime_29 upper_29_154 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_154 : Upper (oddPrimorial 31) 154 65 :=
  upper_step 30 127 154 65 0
    (by decide) prime_30 upper_30_154 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_154 : Upper (oddPrimorial 32) 154 65 :=
  upper_step 31 131 154 65 0
    (by decide) prime_31 upper_31_154 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_154 : Upper (oddPrimorial 33) 154 65 :=
  upper_step 32 137 154 65 0
    (by decide) prime_32 upper_32_154 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_154 : Upper (oddPrimorial 34) 154 65 :=
  upper_step 33 139 154 65 0
    (by decide) prime_33 upper_33_154 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_154 : Upper (oddPrimorial 35) 154 65 :=
  upper_step 34 149 154 65 0
    (by decide) prime_34 upper_34_154 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_154 : Upper (oddPrimorial 36) 154 65 :=
  upper_step 35 151 154 65 0
    (by decide) prime_35 upper_35_154 (lower_trivial (oddPrimorial 35) 1)

theorem lower_4_131 : Lower (oddPrimorial 4) 131 58 :=
  lower_base 131 10 wheel_lower_26

theorem lower_5_131 : Lower (oddPrimorial 5) 131 51 :=
  lower_step 4 11 131 58 7
    (by decide) prime_4 lower_4_131 upper_4_12

theorem upper_4_131 : Upper (oddPrimorial 4) 131 62 :=
  upper_base 131 14 wheel_upper_26

theorem upper_5_131 : Upper (oddPrimorial 5) 131 59 :=
  upper_step 4 11 131 62 3
    (by decide) prime_4 upper_4_131 lower_4_11

theorem upper_6_131 : Upper (oddPrimorial 6) 131 58 :=
  upper_step 5 13 131 59 1
    (by decide) prime_5 upper_5_131 lower_5_10

theorem upper_7_131 : Upper (oddPrimorial 7) 131 58 :=
  upper_step 6 17 131 58 0
    (by decide) prime_6 upper_6_131 (lower_trivial (oddPrimorial 6) 7)

theorem upper_8_131 : Upper (oddPrimorial 8) 131 58 :=
  upper_step 7 19 131 58 0
    (by decide) prime_7 upper_7_131 (lower_trivial (oddPrimorial 7) 6)

theorem upper_9_131 : Upper (oddPrimorial 9) 131 58 :=
  upper_step 8 23 131 58 0
    (by decide) prime_8 upper_8_131 (lower_trivial (oddPrimorial 8) 5)

theorem upper_10_131 : Upper (oddPrimorial 10) 131 58 :=
  upper_step 9 29 131 58 0
    (by decide) prime_9 upper_9_131 (lower_trivial (oddPrimorial 9) 4)

theorem upper_11_131 : Upper (oddPrimorial 11) 131 58 :=
  upper_step 10 31 131 58 0
    (by decide) prime_10 upper_10_131 (lower_trivial (oddPrimorial 10) 4)

theorem upper_12_131 : Upper (oddPrimorial 12) 131 58 :=
  upper_step 11 37 131 58 0
    (by decide) prime_11 upper_11_131 (lower_trivial (oddPrimorial 11) 3)

theorem upper_13_131 : Upper (oddPrimorial 13) 131 58 :=
  upper_step 12 41 131 58 0
    (by decide) prime_12 upper_12_131 (lower_trivial (oddPrimorial 12) 3)

theorem upper_14_131 : Upper (oddPrimorial 14) 131 58 :=
  upper_step 13 43 131 58 0
    (by decide) prime_13 upper_13_131 (lower_trivial (oddPrimorial 13) 3)

theorem upper_15_131 : Upper (oddPrimorial 15) 131 58 :=
  upper_step 14 47 131 58 0
    (by decide) prime_14 upper_14_131 (lower_trivial (oddPrimorial 14) 2)

theorem upper_16_131 : Upper (oddPrimorial 16) 131 58 :=
  upper_step 15 53 131 58 0
    (by decide) prime_15 upper_15_131 (lower_trivial (oddPrimorial 15) 2)

theorem upper_17_131 : Upper (oddPrimorial 17) 131 58 :=
  upper_step 16 59 131 58 0
    (by decide) prime_16 upper_16_131 (lower_trivial (oddPrimorial 16) 2)

theorem upper_18_131 : Upper (oddPrimorial 18) 131 58 :=
  upper_step 17 61 131 58 0
    (by decide) prime_17 upper_17_131 (lower_trivial (oddPrimorial 17) 2)

theorem upper_19_131 : Upper (oddPrimorial 19) 131 58 :=
  upper_step 18 67 131 58 0
    (by decide) prime_18 upper_18_131 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_131 : Upper (oddPrimorial 20) 131 58 :=
  upper_step 19 71 131 58 0
    (by decide) prime_19 upper_19_131 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_131 : Upper (oddPrimorial 21) 131 58 :=
  upper_step 20 73 131 58 0
    (by decide) prime_20 upper_20_131 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_131 : Upper (oddPrimorial 22) 131 58 :=
  upper_step 21 79 131 58 0
    (by decide) prime_21 upper_21_131 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_131 : Upper (oddPrimorial 23) 131 58 :=
  upper_step 22 83 131 58 0
    (by decide) prime_22 upper_22_131 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_131 : Upper (oddPrimorial 24) 131 58 :=
  upper_step 23 89 131 58 0
    (by decide) prime_23 upper_23_131 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_131 : Upper (oddPrimorial 25) 131 58 :=
  upper_step 24 97 131 58 0
    (by decide) prime_24 upper_24_131 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_131 : Upper (oddPrimorial 26) 131 58 :=
  upper_step 25 101 131 58 0
    (by decide) prime_25 upper_25_131 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_131 : Upper (oddPrimorial 27) 131 58 :=
  upper_step 26 103 131 58 0
    (by decide) prime_26 upper_26_131 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_131 : Upper (oddPrimorial 28) 131 58 :=
  upper_step 27 107 131 58 0
    (by decide) prime_27 upper_27_131 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_131 : Upper (oddPrimorial 29) 131 58 :=
  upper_step 28 109 131 58 0
    (by decide) prime_28 upper_28_131 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_131 : Upper (oddPrimorial 30) 131 58 :=
  upper_step 29 113 131 58 0
    (by decide) prime_29 upper_29_131 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_131 : Upper (oddPrimorial 31) 131 58 :=
  upper_step 30 127 131 58 0
    (by decide) prime_30 upper_30_131 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_131 : Upper (oddPrimorial 32) 131 58 :=
  upper_step 31 131 131 58 0
    (by decide) prime_31 upper_31_131 (lower_trivial (oddPrimorial 31) 1)

theorem upper_4_143 : Upper (oddPrimorial 4) 143 67 :=
  upper_base 143 19 wheel_upper_38

theorem upper_5_143 : Upper (oddPrimorial 5) 143 63 :=
  upper_step 4 11 143 67 4
    (by decide) prime_4 upper_4_143 lower_4_13

theorem upper_6_143 : Upper (oddPrimorial 6) 143 61 :=
  upper_step 5 13 143 63 2
    (by decide) prime_5 upper_5_143 lower_5_11

theorem upper_7_143 : Upper (oddPrimorial 7) 143 61 :=
  upper_step 6 17 143 61 0
    (by decide) prime_6 upper_6_143 (lower_trivial (oddPrimorial 6) 8)

theorem upper_8_143 : Upper (oddPrimorial 8) 143 61 :=
  upper_step 7 19 143 61 0
    (by decide) prime_7 upper_7_143 (lower_trivial (oddPrimorial 7) 7)

theorem upper_9_143 : Upper (oddPrimorial 9) 143 61 :=
  upper_step 8 23 143 61 0
    (by decide) prime_8 upper_8_143 (lower_trivial (oddPrimorial 8) 6)

theorem upper_10_143 : Upper (oddPrimorial 10) 143 61 :=
  upper_step 9 29 143 61 0
    (by decide) prime_9 upper_9_143 (lower_trivial (oddPrimorial 9) 4)

theorem upper_11_143 : Upper (oddPrimorial 11) 143 61 :=
  upper_step 10 31 143 61 0
    (by decide) prime_10 upper_10_143 (lower_trivial (oddPrimorial 10) 4)

theorem upper_12_143 : Upper (oddPrimorial 12) 143 61 :=
  upper_step 11 37 143 61 0
    (by decide) prime_11 upper_11_143 (lower_trivial (oddPrimorial 11) 3)

theorem upper_13_143 : Upper (oddPrimorial 13) 143 61 :=
  upper_step 12 41 143 61 0
    (by decide) prime_12 upper_12_143 (lower_trivial (oddPrimorial 12) 3)

theorem upper_14_143 : Upper (oddPrimorial 14) 143 61 :=
  upper_step 13 43 143 61 0
    (by decide) prime_13 upper_13_143 (lower_trivial (oddPrimorial 13) 3)

theorem upper_15_143 : Upper (oddPrimorial 15) 143 61 :=
  upper_step 14 47 143 61 0
    (by decide) prime_14 upper_14_143 (lower_trivial (oddPrimorial 14) 3)

theorem upper_16_143 : Upper (oddPrimorial 16) 143 61 :=
  upper_step 15 53 143 61 0
    (by decide) prime_15 upper_15_143 (lower_trivial (oddPrimorial 15) 2)

theorem upper_17_143 : Upper (oddPrimorial 17) 143 61 :=
  upper_step 16 59 143 61 0
    (by decide) prime_16 upper_16_143 (lower_trivial (oddPrimorial 16) 2)

theorem upper_18_143 : Upper (oddPrimorial 18) 143 61 :=
  upper_step 17 61 143 61 0
    (by decide) prime_17 upper_17_143 (lower_trivial (oddPrimorial 17) 2)

theorem upper_19_143 : Upper (oddPrimorial 19) 143 61 :=
  upper_step 18 67 143 61 0
    (by decide) prime_18 upper_18_143 (lower_trivial (oddPrimorial 18) 2)

theorem upper_20_143 : Upper (oddPrimorial 20) 143 61 :=
  upper_step 19 71 143 61 0
    (by decide) prime_19 upper_19_143 (lower_trivial (oddPrimorial 19) 2)

theorem upper_21_143 : Upper (oddPrimorial 21) 143 61 :=
  upper_step 20 73 143 61 0
    (by decide) prime_20 upper_20_143 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_143 : Upper (oddPrimorial 22) 143 61 :=
  upper_step 21 79 143 61 0
    (by decide) prime_21 upper_21_143 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_143 : Upper (oddPrimorial 23) 143 61 :=
  upper_step 22 83 143 61 0
    (by decide) prime_22 upper_22_143 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_143 : Upper (oddPrimorial 24) 143 61 :=
  upper_step 23 89 143 61 0
    (by decide) prime_23 upper_23_143 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_143 : Upper (oddPrimorial 25) 143 61 :=
  upper_step 24 97 143 61 0
    (by decide) prime_24 upper_24_143 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_143 : Upper (oddPrimorial 26) 143 61 :=
  upper_step 25 101 143 61 0
    (by decide) prime_25 upper_25_143 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_143 : Upper (oddPrimorial 27) 143 61 :=
  upper_step 26 103 143 61 0
    (by decide) prime_26 upper_26_143 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_143 : Upper (oddPrimorial 28) 143 61 :=
  upper_step 27 107 143 61 0
    (by decide) prime_27 upper_27_143 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_143 : Upper (oddPrimorial 29) 143 61 :=
  upper_step 28 109 143 61 0
    (by decide) prime_28 upper_28_143 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_143 : Upper (oddPrimorial 30) 143 61 :=
  upper_step 29 113 143 61 0
    (by decide) prime_29 upper_29_143 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_143 : Upper (oddPrimorial 31) 143 61 :=
  upper_step 30 127 143 61 0
    (by decide) prime_30 upper_30_143 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_143 : Upper (oddPrimorial 32) 143 61 :=
  upper_step 31 131 143 61 0
    (by decide) prime_31 upper_31_143 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_143 : Upper (oddPrimorial 33) 143 61 :=
  upper_step 32 137 143 61 0
    (by decide) prime_32 upper_32_143 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_143 : Upper (oddPrimorial 34) 143 61 :=
  upper_step 33 139 143 61 0
    (by decide) prime_33 upper_33_143 (lower_trivial (oddPrimorial 33) 1)

theorem upper_4_137 : Upper (oddPrimorial 4) 137 65 :=
  upper_base 137 17 wheel_upper_32

theorem upper_5_137 : Upper (oddPrimorial 5) 137 61 :=
  upper_step 4 11 137 65 4
    (by decide) prime_4 upper_4_137 lower_4_12

theorem upper_6_137 : Upper (oddPrimorial 6) 137 60 :=
  upper_step 5 13 137 61 1
    (by decide) prime_5 upper_5_137 lower_5_10

theorem upper_7_137 : Upper (oddPrimorial 7) 137 60 :=
  upper_step 6 17 137 60 0
    (by decide) prime_6 upper_6_137 (lower_trivial (oddPrimorial 6) 8)

theorem upper_8_137 : Upper (oddPrimorial 8) 137 60 :=
  upper_step 7 19 137 60 0
    (by decide) prime_7 upper_7_137 (lower_trivial (oddPrimorial 7) 7)

theorem upper_9_137 : Upper (oddPrimorial 9) 137 60 :=
  upper_step 8 23 137 60 0
    (by decide) prime_8 upper_8_137 (lower_trivial (oddPrimorial 8) 5)

theorem upper_10_137 : Upper (oddPrimorial 10) 137 60 :=
  upper_step 9 29 137 60 0
    (by decide) prime_9 upper_9_137 (lower_trivial (oddPrimorial 9) 4)

theorem upper_11_137 : Upper (oddPrimorial 11) 137 60 :=
  upper_step 10 31 137 60 0
    (by decide) prime_10 upper_10_137 (lower_trivial (oddPrimorial 10) 4)

theorem upper_12_137 : Upper (oddPrimorial 12) 137 60 :=
  upper_step 11 37 137 60 0
    (by decide) prime_11 upper_11_137 (lower_trivial (oddPrimorial 11) 3)

theorem upper_13_137 : Upper (oddPrimorial 13) 137 60 :=
  upper_step 12 41 137 60 0
    (by decide) prime_12 upper_12_137 (lower_trivial (oddPrimorial 12) 3)

theorem upper_14_137 : Upper (oddPrimorial 14) 137 60 :=
  upper_step 13 43 137 60 0
    (by decide) prime_13 upper_13_137 (lower_trivial (oddPrimorial 13) 3)

theorem upper_15_137 : Upper (oddPrimorial 15) 137 60 :=
  upper_step 14 47 137 60 0
    (by decide) prime_14 upper_14_137 (lower_trivial (oddPrimorial 14) 2)

theorem upper_16_137 : Upper (oddPrimorial 16) 137 60 :=
  upper_step 15 53 137 60 0
    (by decide) prime_15 upper_15_137 (lower_trivial (oddPrimorial 15) 2)

theorem upper_17_137 : Upper (oddPrimorial 17) 137 60 :=
  upper_step 16 59 137 60 0
    (by decide) prime_16 upper_16_137 (lower_trivial (oddPrimorial 16) 2)

theorem upper_18_137 : Upper (oddPrimorial 18) 137 60 :=
  upper_step 17 61 137 60 0
    (by decide) prime_17 upper_17_137 (lower_trivial (oddPrimorial 17) 2)

theorem upper_19_137 : Upper (oddPrimorial 19) 137 60 :=
  upper_step 18 67 137 60 0
    (by decide) prime_18 upper_18_137 (lower_trivial (oddPrimorial 18) 2)

theorem upper_20_137 : Upper (oddPrimorial 20) 137 60 :=
  upper_step 19 71 137 60 0
    (by decide) prime_19 upper_19_137 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_137 : Upper (oddPrimorial 21) 137 60 :=
  upper_step 20 73 137 60 0
    (by decide) prime_20 upper_20_137 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_137 : Upper (oddPrimorial 22) 137 60 :=
  upper_step 21 79 137 60 0
    (by decide) prime_21 upper_21_137 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_137 : Upper (oddPrimorial 23) 137 60 :=
  upper_step 22 83 137 60 0
    (by decide) prime_22 upper_22_137 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_137 : Upper (oddPrimorial 24) 137 60 :=
  upper_step 23 89 137 60 0
    (by decide) prime_23 upper_23_137 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_137 : Upper (oddPrimorial 25) 137 60 :=
  upper_step 24 97 137 60 0
    (by decide) prime_24 upper_24_137 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_137 : Upper (oddPrimorial 26) 137 60 :=
  upper_step 25 101 137 60 0
    (by decide) prime_25 upper_25_137 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_137 : Upper (oddPrimorial 27) 137 60 :=
  upper_step 26 103 137 60 0
    (by decide) prime_26 upper_26_137 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_137 : Upper (oddPrimorial 28) 137 60 :=
  upper_step 27 107 137 60 0
    (by decide) prime_27 upper_27_137 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_137 : Upper (oddPrimorial 29) 137 60 :=
  upper_step 28 109 137 60 0
    (by decide) prime_28 upper_28_137 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_137 : Upper (oddPrimorial 30) 137 60 :=
  upper_step 29 113 137 60 0
    (by decide) prime_29 upper_29_137 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_137 : Upper (oddPrimorial 31) 137 60 :=
  upper_step 30 127 137 60 0
    (by decide) prime_30 upper_30_137 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_137 : Upper (oddPrimorial 32) 137 60 :=
  upper_step 31 131 137 60 0
    (by decide) prime_31 upper_31_137 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_137 : Upper (oddPrimorial 33) 137 60 :=
  upper_step 32 137 137 60 0
    (by decide) prime_32 upper_32_137 (lower_trivial (oddPrimorial 32) 1)

theorem lower_4_136 : Lower (oddPrimorial 4) 136 60 :=
  lower_base 136 12 wheel_lower_31

theorem lower_5_136 : Lower (oddPrimorial 5) 136 53 :=
  lower_step 4 11 136 60 7
    (by decide) prime_4 lower_4_136 upper_4_13

theorem lower_6_136 : Lower (oddPrimorial 6) 136 46 :=
  lower_step 5 13 136 53 7
    (by decide) prime_5 lower_5_136 upper_5_11

theorem lower_7_136 : Lower (oddPrimorial 7) 136 41 :=
  lower_step 6 17 136 46 5
    (by decide) prime_6 lower_6_136 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_8)

theorem lower_8_136 : Lower (oddPrimorial 8) 136 36 :=
  lower_step 7 19 136 41 5
    (by decide) prime_7 lower_7_136 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_8)

theorem lower_9_136 : Lower (oddPrimorial 9) 136 32 :=
  lower_step 8 23 136 36 4
    (by decide) prime_8 lower_8_136 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_6)

theorem lower_10_136 : Lower (oddPrimorial 10) 136 28 :=
  lower_step 9 29 136 32 4
    (by decide) prime_9 lower_9_136 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_5)

theorem lower_4_179 : Lower (oddPrimorial 4) 179 80 :=
  lower_base 179 32 wheel_lower_74

theorem lower_5_179 : Lower (oddPrimorial 5) 179 70 :=
  lower_step 4 11 179 80 10
    (by decide) prime_4 lower_4_179 upper_4_17

theorem lower_6_179 : Lower (oddPrimorial 6) 179 62 :=
  lower_step 5 13 179 70 8
    (by decide) prime_5 lower_5_179 upper_5_14

theorem lower_7_179 : Lower (oddPrimorial 7) 179 55 :=
  lower_step 6 17 179 62 7
    (by decide) prime_6 lower_6_179 (upper_divisor_mono (oddPrimorial_dvd (show 5 ≤ 6 by decide)) upper_5_11)

theorem lower_8_179 : Lower (oddPrimorial 8) 179 49 :=
  lower_step 7 19 179 55 6
    (by decide) prime_7 lower_7_179 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_10)

theorem lower_9_179 : Lower (oddPrimorial 9) 179 44 :=
  lower_step 8 23 179 49 5
    (by decide) prime_8 lower_8_179 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_8)

theorem lower_4_262 : Lower (oddPrimorial 4) 262 118 :=
  lower_base 262 22 wheel_lower_52

theorem lower_5_262 : Lower (oddPrimorial 5) 262 106 :=
  lower_step 4 11 262 118 12
    (by decide) prime_4 lower_4_262 upper_4_24

theorem lower_6_262 : Lower (oddPrimorial 6) 262 95 :=
  lower_step 5 13 262 106 11
    (by decide) prime_5 lower_5_262 upper_5_21

theorem lower_7_262 : Lower (oddPrimorial 7) 262 86 :=
  lower_step 6 17 262 95 9
    (by decide) prime_6 lower_6_262 upper_6_16

theorem lower_8_262 : Lower (oddPrimorial 8) 262 78 :=
  lower_step 7 19 262 86 8
    (by decide) prime_7 lower_7_262 (upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 7 by decide)) upper_6_14)

theorem lower_4_379 : Lower (oddPrimorial 4) 379 172 :=
  lower_base 379 28 wheel_lower_64

theorem lower_5_379 : Lower (oddPrimorial 5) 379 154 :=
  lower_step 4 11 379 172 18
    (by decide) prime_4 lower_4_379 upper_4_35

theorem lower_6_379 : Lower (oddPrimorial 6) 379 139 :=
  lower_step 5 13 379 154 15
    (by decide) prime_5 lower_5_379 upper_5_30

theorem lower_7_379 : Lower (oddPrimorial 7) 379 127 :=
  lower_step 6 17 379 139 12
    (by decide) prime_6 lower_6_379 upper_6_23

theorem lower_4_250 : Lower (oddPrimorial 4) 250 113 :=
  lower_base 250 17 wheel_lower_40

theorem lower_5_250 : Lower (oddPrimorial 5) 250 101 :=
  lower_step 4 11 250 113 12
    (by decide) prime_4 lower_4_250 upper_4_23

theorem lower_6_250 : Lower (oddPrimorial 6) 250 90 :=
  lower_step 5 13 250 101 11
    (by decide) prime_5 lower_5_250 upper_5_20

theorem lower_7_250 : Lower (oddPrimorial 7) 250 82 :=
  lower_step 6 17 250 90 8
    (by decide) prime_6 lower_6_250 upper_6_15

theorem lower_4_149 : Lower (oddPrimorial 4) 149 66 :=
  lower_base 149 18 wheel_lower_44

theorem lower_5_149 : Lower (oddPrimorial 5) 149 58 :=
  lower_step 4 11 149 66 8
    (by decide) prime_4 lower_4_149 upper_4_14

theorem lower_6_149 : Lower (oddPrimorial 6) 149 51 :=
  lower_step 5 13 149 58 7
    (by decide) prime_5 lower_5_149 upper_5_12

theorem lower_7_149 : Lower (oddPrimorial 7) 149 45 :=
  lower_step 6 17 149 51 6
    (by decide) prime_6 lower_6_149 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_9)

theorem lower_4_424 : Lower (oddPrimorial 4) 424 192 :=
  lower_base 424 0 wheel_lower_4

theorem lower_5_424 : Lower (oddPrimorial 5) 424 173 :=
  lower_step 4 11 424 192 19
    (by decide) prime_4 lower_4_424 upper_4_39

theorem lower_6_424 : Lower (oddPrimorial 6) 424 156 :=
  lower_step 5 13 424 173 17
    (by decide) prime_5 lower_5_424 upper_5_33

theorem lower_4_215 : Lower (oddPrimorial 4) 215 97 :=
  lower_base 215 1 wheel_lower_5

theorem lower_5_215 : Lower (oddPrimorial 5) 215 86 :=
  lower_step 4 11 215 97 11
    (by decide) prime_4 lower_4_215 upper_4_20

theorem lower_6_215 : Lower (oddPrimorial 6) 215 76 :=
  lower_step 5 13 215 86 10
    (by decide) prime_5 lower_5_215 upper_5_17

theorem lower_4_1011 : Lower (oddPrimorial 4) 1011 461 :=
  lower_base 1011 29 wheel_lower_66

theorem lower_5_1011 : Lower (oddPrimorial 5) 1011 417 :=
  lower_step 4 11 1011 461 44
    (by decide) prime_4 lower_4_1011 upper_4_92

theorem lower_4_747 : Lower (oddPrimorial 4) 747 340 :=
  lower_base 747 4 wheel_lower_12

theorem lower_5_747 : Lower (oddPrimorial 5) 747 307 :=
  lower_step 4 11 747 340 33
    (by decide) prime_4 lower_4_747 upper_4_68

theorem lower_4_419 : Lower (oddPrimorial 4) 419 191 :=
  lower_base 419 47 wheel_lower_104

theorem lower_5_419 : Lower (oddPrimorial 5) 419 172 :=
  lower_step 4 11 419 191 19
    (by decide) prime_4 lower_4_419 upper_4_39

theorem lower_4_256 : Lower (oddPrimorial 4) 256 115 :=
  lower_base 256 19 wheel_lower_46

theorem lower_5_256 : Lower (oddPrimorial 5) 256 103 :=
  lower_step 4 11 256 115 12
    (by decide) prime_4 lower_4_256 upper_4_24

theorem lower_4_1195 : Lower (oddPrimorial 4) 1195 545 :=
  lower_base 1195 17 wheel_lower_40

theorem lower_4_655 : Lower (oddPrimorial 4) 655 298 :=
  lower_base 655 10 wheel_lower_25

theorem lower_4_432 : Lower (oddPrimorial 4) 432 196 :=
  lower_base 432 4 wheel_lower_12

theorem lower_4_278 : Lower (oddPrimorial 4) 278 125 :=
  lower_base 278 29 wheel_lower_68

theorem lower_4_186 : Lower (oddPrimorial 4) 186 84 :=
  lower_base 186 36 wheel_lower_81

end JacobsthalH612
