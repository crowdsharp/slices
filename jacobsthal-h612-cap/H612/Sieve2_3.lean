import H612.Sieve1_0
import H612.Sieve1_1
import H612.Sieve1_2
import H612.Sieve1_3


namespace JacobsthalH612
open JacobsthalFormal

theorem upper_4_485 : Upper (oddPrimorial 4) 485 223 :=
  upper_base 485 31 wheel_upper_65

theorem upper_5_485 : Upper (oddPrimorial 5) 485 205 :=
  upper_step 4 11 485 223 18
    (by decide) prime_4 upper_4_485 lower_4_44

theorem upper_6_485 : Upper (oddPrimorial 6) 485 193 :=
  upper_step 5 13 485 205 12
    (by decide) prime_5 upper_5_485 lower_5_37

theorem upper_7_485 : Upper (oddPrimorial 7) 485 186 :=
  upper_step 6 17 485 193 7
    (by decide) prime_6 upper_6_485 lower_6_28

theorem upper_8_485 : Upper (oddPrimorial 8) 485 182 :=
  upper_step 7 19 485 186 4
    (by decide) prime_7 upper_7_485 lower_7_25

theorem upper_9_485 : Upper (oddPrimorial 9) 485 182 :=
  upper_step 8 23 485 182 0
    (by decide) prime_8 upper_8_485 (lower_trivial (oddPrimorial 8) 21)

theorem upper_10_485 : Upper (oddPrimorial 10) 485 182 :=
  upper_step 9 29 485 182 0
    (by decide) prime_9 upper_9_485 (lower_trivial (oddPrimorial 9) 16)

theorem upper_11_485 : Upper (oddPrimorial 11) 485 182 :=
  upper_step 10 31 485 182 0
    (by decide) prime_10 upper_10_485 (lower_trivial (oddPrimorial 10) 15)

theorem upper_12_485 : Upper (oddPrimorial 12) 485 182 :=
  upper_step 11 37 485 182 0
    (by decide) prime_11 upper_11_485 (lower_trivial (oddPrimorial 11) 13)

theorem upper_13_485 : Upper (oddPrimorial 13) 485 182 :=
  upper_step 12 41 485 182 0
    (by decide) prime_12 upper_12_485 (lower_trivial (oddPrimorial 12) 11)

theorem upper_14_485 : Upper (oddPrimorial 14) 485 182 :=
  upper_step 13 43 485 182 0
    (by decide) prime_13 upper_13_485 (lower_trivial (oddPrimorial 13) 11)

theorem upper_15_485 : Upper (oddPrimorial 15) 485 182 :=
  upper_step 14 47 485 182 0
    (by decide) prime_14 upper_14_485 (lower_trivial (oddPrimorial 14) 10)

theorem upper_16_485 : Upper (oddPrimorial 16) 485 182 :=
  upper_step 15 53 485 182 0
    (by decide) prime_15 upper_15_485 (lower_trivial (oddPrimorial 15) 9)

theorem upper_17_485 : Upper (oddPrimorial 17) 485 182 :=
  upper_step 16 59 485 182 0
    (by decide) prime_16 upper_16_485 (lower_trivial (oddPrimorial 16) 8)

theorem upper_18_485 : Upper (oddPrimorial 18) 485 182 :=
  upper_step 17 61 485 182 0
    (by decide) prime_17 upper_17_485 (lower_trivial (oddPrimorial 17) 7)

theorem upper_19_485 : Upper (oddPrimorial 19) 485 182 :=
  upper_step 18 67 485 182 0
    (by decide) prime_18 upper_18_485 (lower_trivial (oddPrimorial 18) 7)

theorem upper_20_485 : Upper (oddPrimorial 20) 485 182 :=
  upper_step 19 71 485 182 0
    (by decide) prime_19 upper_19_485 (lower_trivial (oddPrimorial 19) 6)

theorem upper_21_485 : Upper (oddPrimorial 21) 485 182 :=
  upper_step 20 73 485 182 0
    (by decide) prime_20 upper_20_485 (lower_trivial (oddPrimorial 20) 6)

theorem upper_22_485 : Upper (oddPrimorial 22) 485 182 :=
  upper_step 21 79 485 182 0
    (by decide) prime_21 upper_21_485 (lower_trivial (oddPrimorial 21) 6)

theorem upper_23_485 : Upper (oddPrimorial 23) 485 182 :=
  upper_step 22 83 485 182 0
    (by decide) prime_22 upper_22_485 (lower_trivial (oddPrimorial 22) 5)

theorem upper_24_485 : Upper (oddPrimorial 24) 485 182 :=
  upper_step 23 89 485 182 0
    (by decide) prime_23 upper_23_485 (lower_trivial (oddPrimorial 23) 5)

theorem upper_25_485 : Upper (oddPrimorial 25) 485 182 :=
  upper_step 24 97 485 182 0
    (by decide) prime_24 upper_24_485 (lower_trivial (oddPrimorial 24) 5)

theorem upper_26_485 : Upper (oddPrimorial 26) 485 182 :=
  upper_step 25 101 485 182 0
    (by decide) prime_25 upper_25_485 (lower_trivial (oddPrimorial 25) 4)

theorem upper_27_485 : Upper (oddPrimorial 27) 485 182 :=
  upper_step 26 103 485 182 0
    (by decide) prime_26 upper_26_485 (lower_trivial (oddPrimorial 26) 4)

theorem upper_28_485 : Upper (oddPrimorial 28) 485 182 :=
  upper_step 27 107 485 182 0
    (by decide) prime_27 upper_27_485 (lower_trivial (oddPrimorial 27) 4)

theorem upper_29_485 : Upper (oddPrimorial 29) 485 182 :=
  upper_step 28 109 485 182 0
    (by decide) prime_28 upper_28_485 (lower_trivial (oddPrimorial 28) 4)

theorem upper_30_485 : Upper (oddPrimorial 30) 485 182 :=
  upper_step 29 113 485 182 0
    (by decide) prime_29 upper_29_485 (lower_trivial (oddPrimorial 29) 4)

theorem upper_31_485 : Upper (oddPrimorial 31) 485 182 :=
  upper_step 30 127 485 182 0
    (by decide) prime_30 upper_30_485 (lower_trivial (oddPrimorial 30) 3)

theorem upper_32_485 : Upper (oddPrimorial 32) 485 182 :=
  upper_step 31 131 485 182 0
    (by decide) prime_31 upper_31_485 (lower_trivial (oddPrimorial 31) 3)

theorem upper_33_485 : Upper (oddPrimorial 33) 485 182 :=
  upper_step 32 137 485 182 0
    (by decide) prime_32 upper_32_485 (lower_trivial (oddPrimorial 32) 3)

theorem upper_34_485 : Upper (oddPrimorial 34) 485 182 :=
  upper_step 33 139 485 182 0
    (by decide) prime_33 upper_33_485 (lower_trivial (oddPrimorial 33) 3)

theorem upper_35_485 : Upper (oddPrimorial 35) 485 182 :=
  upper_step 34 149 485 182 0
    (by decide) prime_34 upper_34_485 (lower_trivial (oddPrimorial 34) 3)

theorem upper_36_485 : Upper (oddPrimorial 36) 485 182 :=
  upper_step 35 151 485 182 0
    (by decide) prime_35 upper_35_485 (lower_trivial (oddPrimorial 35) 3)

theorem upper_37_485 : Upper (oddPrimorial 37) 485 182 :=
  upper_step 36 157 485 182 0
    (by decide) prime_36 upper_36_485 (lower_trivial (oddPrimorial 36) 3)

theorem upper_38_485 : Upper (oddPrimorial 38) 485 182 :=
  upper_step 37 163 485 182 0
    (by decide) prime_37 upper_37_485 (lower_trivial (oddPrimorial 37) 2)

theorem upper_39_485 : Upper (oddPrimorial 39) 485 182 :=
  upper_step 38 167 485 182 0
    (by decide) prime_38 upper_38_485 (lower_trivial (oddPrimorial 38) 2)

theorem upper_40_485 : Upper (oddPrimorial 40) 485 182 :=
  upper_step 39 173 485 182 0
    (by decide) prime_39 upper_39_485 (lower_trivial (oddPrimorial 39) 2)

theorem upper_41_485 : Upper (oddPrimorial 41) 485 182 :=
  upper_step 40 179 485 182 0
    (by decide) prime_40 upper_40_485 (lower_trivial (oddPrimorial 40) 2)

theorem upper_42_485 : Upper (oddPrimorial 42) 485 182 :=
  upper_step 41 181 485 182 0
    (by decide) prime_41 upper_41_485 (lower_trivial (oddPrimorial 41) 2)

theorem upper_43_485 : Upper (oddPrimorial 43) 485 182 :=
  upper_step 42 191 485 182 0
    (by decide) prime_42 upper_42_485 (lower_trivial (oddPrimorial 42) 2)

theorem upper_44_485 : Upper (oddPrimorial 44) 485 182 :=
  upper_step 43 193 485 182 0
    (by decide) prime_43 upper_43_485 (lower_trivial (oddPrimorial 43) 2)

theorem upper_45_485 : Upper (oddPrimorial 45) 485 182 :=
  upper_step 44 197 485 182 0
    (by decide) prime_44 upper_44_485 (lower_trivial (oddPrimorial 44) 2)

theorem upper_46_485 : Upper (oddPrimorial 46) 485 182 :=
  upper_step 45 199 485 182 0
    (by decide) prime_45 upper_45_485 (lower_trivial (oddPrimorial 45) 2)

theorem upper_47_485 : Upper (oddPrimorial 47) 485 182 :=
  upper_step 46 211 485 182 0
    (by decide) prime_46 upper_46_485 (lower_trivial (oddPrimorial 46) 2)

theorem upper_48_485 : Upper (oddPrimorial 48) 485 182 :=
  upper_step 47 223 485 182 0
    (by decide) prime_47 upper_47_485 (lower_trivial (oddPrimorial 47) 2)

theorem upper_49_485 : Upper (oddPrimorial 49) 485 182 :=
  upper_step 48 227 485 182 0
    (by decide) prime_48 upper_48_485 (lower_trivial (oddPrimorial 48) 2)

theorem upper_50_485 : Upper (oddPrimorial 50) 485 182 :=
  upper_step 49 229 485 182 0
    (by decide) prime_49 upper_49_485 (lower_trivial (oddPrimorial 49) 2)

theorem upper_51_485 : Upper (oddPrimorial 51) 485 182 :=
  upper_step 50 233 485 182 0
    (by decide) prime_50 upper_50_485 (lower_trivial (oddPrimorial 50) 2)

theorem upper_52_485 : Upper (oddPrimorial 52) 485 182 :=
  upper_step 51 239 485 182 0
    (by decide) prime_51 upper_51_485 (lower_trivial (oddPrimorial 51) 2)

theorem upper_53_485 : Upper (oddPrimorial 53) 485 182 :=
  upper_step 52 241 485 182 0
    (by decide) prime_52 upper_52_485 (lower_trivial (oddPrimorial 52) 2)

theorem upper_54_485 : Upper (oddPrimorial 54) 485 182 :=
  upper_step 53 251 485 182 0
    (by decide) prime_53 upper_53_485 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_485 : Upper (oddPrimorial 55) 485 182 :=
  upper_step 54 257 485 182 0
    (by decide) prime_54 upper_54_485 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_485 : Upper (oddPrimorial 56) 485 182 :=
  upper_step 55 263 485 182 0
    (by decide) prime_55 upper_55_485 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_485 : Upper (oddPrimorial 57) 485 182 :=
  upper_step 56 269 485 182 0
    (by decide) prime_56 upper_56_485 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_485 : Upper (oddPrimorial 58) 485 182 :=
  upper_step 57 271 485 182 0
    (by decide) prime_57 upper_57_485 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_485 : Upper (oddPrimorial 59) 485 182 :=
  upper_step 58 277 485 182 0
    (by decide) prime_58 upper_58_485 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_485 : Upper (oddPrimorial 60) 485 182 :=
  upper_step 59 281 485 182 0
    (by decide) prime_59 upper_59_485 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_485 : Upper (oddPrimorial 61) 485 182 :=
  upper_step 60 283 485 182 0
    (by decide) prime_60 upper_60_485 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_485 : Upper (oddPrimorial 62) 485 182 :=
  upper_step 61 293 485 182 0
    (by decide) prime_61 upper_61_485 (lower_trivial (oddPrimorial 61) 1)

theorem upper_63_485 : Upper (oddPrimorial 63) 485 182 :=
  upper_step 62 307 485 182 0
    (by decide) prime_62 upper_62_485 (lower_trivial (oddPrimorial 62) 1)

theorem upper_64_485 : Upper (oddPrimorial 64) 485 182 :=
  upper_step 63 311 485 182 0
    (by decide) prime_63 upper_63_485 (lower_trivial (oddPrimorial 63) 1)

theorem upper_65_485 : Upper (oddPrimorial 65) 485 182 :=
  upper_step 64 313 485 182 0
    (by decide) prime_64 upper_64_485 (lower_trivial (oddPrimorial 64) 1)

theorem upper_66_485 : Upper (oddPrimorial 66) 485 182 :=
  upper_step 65 317 485 182 0
    (by decide) prime_65 upper_65_485 (lower_trivial (oddPrimorial 65) 1)

theorem upper_67_485 : Upper (oddPrimorial 67) 485 182 :=
  upper_step 66 331 485 182 0
    (by decide) prime_66 upper_66_485 (lower_trivial (oddPrimorial 66) 1)

theorem upper_68_485 : Upper (oddPrimorial 68) 485 182 :=
  upper_step 67 337 485 182 0
    (by decide) prime_67 upper_67_485 (lower_trivial (oddPrimorial 67) 1)

theorem upper_69_485 : Upper (oddPrimorial 69) 485 182 :=
  upper_step 68 347 485 182 0
    (by decide) prime_68 upper_68_485 (lower_trivial (oddPrimorial 68) 1)

theorem upper_70_485 : Upper (oddPrimorial 70) 485 182 :=
  upper_step 69 349 485 182 0
    (by decide) prime_69 upper_69_485 (lower_trivial (oddPrimorial 69) 1)

theorem upper_71_485 : Upper (oddPrimorial 71) 485 182 :=
  upper_step 70 353 485 182 0
    (by decide) prime_70 upper_70_485 (lower_trivial (oddPrimorial 70) 1)

theorem upper_72_485 : Upper (oddPrimorial 72) 485 182 :=
  upper_step 71 359 485 182 0
    (by decide) prime_71 upper_71_485 (lower_trivial (oddPrimorial 71) 1)

theorem upper_73_485 : Upper (oddPrimorial 73) 485 182 :=
  upper_step 72 367 485 182 0
    (by decide) prime_72 upper_72_485 (lower_trivial (oddPrimorial 72) 1)

theorem upper_74_485 : Upper (oddPrimorial 74) 485 182 :=
  upper_step 73 373 485 182 0
    (by decide) prime_73 upper_73_485 (lower_trivial (oddPrimorial 73) 1)

theorem upper_75_485 : Upper (oddPrimorial 75) 485 182 :=
  upper_step 74 379 485 182 0
    (by decide) prime_74 upper_74_485 (lower_trivial (oddPrimorial 74) 1)

theorem upper_76_485 : Upper (oddPrimorial 76) 485 182 :=
  upper_step 75 383 485 182 0
    (by decide) prime_75 upper_75_485 (lower_trivial (oddPrimorial 75) 1)

theorem upper_77_485 : Upper (oddPrimorial 77) 485 182 :=
  upper_step 76 389 485 182 0
    (by decide) prime_76 upper_76_485 (lower_trivial (oddPrimorial 76) 1)

theorem upper_78_485 : Upper (oddPrimorial 78) 485 182 :=
  upper_step 77 397 485 182 0
    (by decide) prime_77 upper_77_485 (lower_trivial (oddPrimorial 77) 1)

theorem upper_79_485 : Upper (oddPrimorial 79) 485 182 :=
  upper_step 78 401 485 182 0
    (by decide) prime_78 upper_78_485 (lower_trivial (oddPrimorial 78) 1)

theorem upper_80_485 : Upper (oddPrimorial 80) 485 182 :=
  upper_step 79 409 485 182 0
    (by decide) prime_79 upper_79_485 (lower_trivial (oddPrimorial 79) 1)

theorem upper_81_485 : Upper (oddPrimorial 81) 485 182 :=
  upper_step 80 419 485 182 0
    (by decide) prime_80 upper_80_485 (lower_trivial (oddPrimorial 80) 1)

theorem upper_82_485 : Upper (oddPrimorial 82) 485 182 :=
  upper_step 81 421 485 182 0
    (by decide) prime_81 upper_81_485 (lower_trivial (oddPrimorial 81) 1)

theorem upper_83_485 : Upper (oddPrimorial 83) 485 182 :=
  upper_step 82 431 485 182 0
    (by decide) prime_82 upper_82_485 (lower_trivial (oddPrimorial 82) 1)

theorem upper_84_485 : Upper (oddPrimorial 84) 485 182 :=
  upper_step 83 433 485 182 0
    (by decide) prime_83 upper_83_485 (lower_trivial (oddPrimorial 83) 1)

theorem upper_85_485 : Upper (oddPrimorial 85) 485 182 :=
  upper_step 84 439 485 182 0
    (by decide) prime_84 upper_84_485 (lower_trivial (oddPrimorial 84) 1)

theorem upper_86_485 : Upper (oddPrimorial 86) 485 182 :=
  upper_step 85 443 485 182 0
    (by decide) prime_85 upper_85_485 (lower_trivial (oddPrimorial 85) 1)

theorem upper_87_485 : Upper (oddPrimorial 87) 485 182 :=
  upper_step 86 449 485 182 0
    (by decide) prime_86 upper_86_485 (lower_trivial (oddPrimorial 86) 1)

theorem upper_88_485 : Upper (oddPrimorial 88) 485 182 :=
  upper_step 87 457 485 182 0
    (by decide) prime_87 upper_87_485 (lower_trivial (oddPrimorial 87) 1)

theorem upper_4_460 : Upper (oddPrimorial 4) 460 212 :=
  upper_base 460 20 wheel_upper_40

theorem upper_5_460 : Upper (oddPrimorial 5) 460 195 :=
  upper_step 4 11 460 212 17
    (by decide) prime_4 upper_4_460 lower_4_41

theorem upper_6_460 : Upper (oddPrimorial 6) 460 183 :=
  upper_step 5 13 460 195 12
    (by decide) prime_5 upper_5_460 lower_5_35

theorem upper_7_460 : Upper (oddPrimorial 7) 460 176 :=
  upper_step 6 17 460 183 7
    (by decide) prime_6 upper_6_460 lower_6_27

theorem upper_8_460 : Upper (oddPrimorial 8) 460 173 :=
  upper_step 7 19 460 176 3
    (by decide) prime_7 upper_7_460 lower_7_24

theorem upper_9_460 : Upper (oddPrimorial 9) 460 173 :=
  upper_step 8 23 460 173 0
    (by decide) prime_8 upper_8_460 (lower_trivial (oddPrimorial 8) 20)

theorem upper_10_460 : Upper (oddPrimorial 10) 460 173 :=
  upper_step 9 29 460 173 0
    (by decide) prime_9 upper_9_460 (lower_trivial (oddPrimorial 9) 15)

theorem upper_11_460 : Upper (oddPrimorial 11) 460 173 :=
  upper_step 10 31 460 173 0
    (by decide) prime_10 upper_10_460 (lower_trivial (oddPrimorial 10) 14)

theorem upper_12_460 : Upper (oddPrimorial 12) 460 173 :=
  upper_step 11 37 460 173 0
    (by decide) prime_11 upper_11_460 (lower_trivial (oddPrimorial 11) 12)

theorem upper_13_460 : Upper (oddPrimorial 13) 460 173 :=
  upper_step 12 41 460 173 0
    (by decide) prime_12 upper_12_460 (lower_trivial (oddPrimorial 12) 11)

theorem upper_14_460 : Upper (oddPrimorial 14) 460 173 :=
  upper_step 13 43 460 173 0
    (by decide) prime_13 upper_13_460 (lower_trivial (oddPrimorial 13) 10)

theorem upper_15_460 : Upper (oddPrimorial 15) 460 173 :=
  upper_step 14 47 460 173 0
    (by decide) prime_14 upper_14_460 (lower_trivial (oddPrimorial 14) 9)

theorem upper_16_460 : Upper (oddPrimorial 16) 460 173 :=
  upper_step 15 53 460 173 0
    (by decide) prime_15 upper_15_460 (lower_trivial (oddPrimorial 15) 8)

theorem upper_17_460 : Upper (oddPrimorial 17) 460 173 :=
  upper_step 16 59 460 173 0
    (by decide) prime_16 upper_16_460 (lower_trivial (oddPrimorial 16) 7)

theorem upper_18_460 : Upper (oddPrimorial 18) 460 173 :=
  upper_step 17 61 460 173 0
    (by decide) prime_17 upper_17_460 (lower_trivial (oddPrimorial 17) 7)

theorem upper_19_460 : Upper (oddPrimorial 19) 460 173 :=
  upper_step 18 67 460 173 0
    (by decide) prime_18 upper_18_460 (lower_trivial (oddPrimorial 18) 6)

theorem upper_20_460 : Upper (oddPrimorial 20) 460 173 :=
  upper_step 19 71 460 173 0
    (by decide) prime_19 upper_19_460 (lower_trivial (oddPrimorial 19) 6)

theorem upper_21_460 : Upper (oddPrimorial 21) 460 173 :=
  upper_step 20 73 460 173 0
    (by decide) prime_20 upper_20_460 (lower_trivial (oddPrimorial 20) 6)

theorem upper_22_460 : Upper (oddPrimorial 22) 460 173 :=
  upper_step 21 79 460 173 0
    (by decide) prime_21 upper_21_460 (lower_trivial (oddPrimorial 21) 5)

theorem upper_23_460 : Upper (oddPrimorial 23) 460 173 :=
  upper_step 22 83 460 173 0
    (by decide) prime_22 upper_22_460 (lower_trivial (oddPrimorial 22) 5)

theorem upper_24_460 : Upper (oddPrimorial 24) 460 173 :=
  upper_step 23 89 460 173 0
    (by decide) prime_23 upper_23_460 (lower_trivial (oddPrimorial 23) 5)

theorem upper_25_460 : Upper (oddPrimorial 25) 460 173 :=
  upper_step 24 97 460 173 0
    (by decide) prime_24 upper_24_460 (lower_trivial (oddPrimorial 24) 4)

theorem upper_26_460 : Upper (oddPrimorial 26) 460 173 :=
  upper_step 25 101 460 173 0
    (by decide) prime_25 upper_25_460 (lower_trivial (oddPrimorial 25) 4)

theorem upper_27_460 : Upper (oddPrimorial 27) 460 173 :=
  upper_step 26 103 460 173 0
    (by decide) prime_26 upper_26_460 (lower_trivial (oddPrimorial 26) 4)

theorem upper_28_460 : Upper (oddPrimorial 28) 460 173 :=
  upper_step 27 107 460 173 0
    (by decide) prime_27 upper_27_460 (lower_trivial (oddPrimorial 27) 4)

theorem upper_29_460 : Upper (oddPrimorial 29) 460 173 :=
  upper_step 28 109 460 173 0
    (by decide) prime_28 upper_28_460 (lower_trivial (oddPrimorial 28) 4)

theorem upper_30_460 : Upper (oddPrimorial 30) 460 173 :=
  upper_step 29 113 460 173 0
    (by decide) prime_29 upper_29_460 (lower_trivial (oddPrimorial 29) 4)

theorem upper_31_460 : Upper (oddPrimorial 31) 460 173 :=
  upper_step 30 127 460 173 0
    (by decide) prime_30 upper_30_460 (lower_trivial (oddPrimorial 30) 3)

theorem upper_32_460 : Upper (oddPrimorial 32) 460 173 :=
  upper_step 31 131 460 173 0
    (by decide) prime_31 upper_31_460 (lower_trivial (oddPrimorial 31) 3)

theorem upper_33_460 : Upper (oddPrimorial 33) 460 173 :=
  upper_step 32 137 460 173 0
    (by decide) prime_32 upper_32_460 (lower_trivial (oddPrimorial 32) 3)

theorem upper_34_460 : Upper (oddPrimorial 34) 460 173 :=
  upper_step 33 139 460 173 0
    (by decide) prime_33 upper_33_460 (lower_trivial (oddPrimorial 33) 3)

theorem upper_35_460 : Upper (oddPrimorial 35) 460 173 :=
  upper_step 34 149 460 173 0
    (by decide) prime_34 upper_34_460 (lower_trivial (oddPrimorial 34) 3)

theorem upper_36_460 : Upper (oddPrimorial 36) 460 173 :=
  upper_step 35 151 460 173 0
    (by decide) prime_35 upper_35_460 (lower_trivial (oddPrimorial 35) 3)

theorem upper_37_460 : Upper (oddPrimorial 37) 460 173 :=
  upper_step 36 157 460 173 0
    (by decide) prime_36 upper_36_460 (lower_trivial (oddPrimorial 36) 2)

theorem upper_38_460 : Upper (oddPrimorial 38) 460 173 :=
  upper_step 37 163 460 173 0
    (by decide) prime_37 upper_37_460 (lower_trivial (oddPrimorial 37) 2)

theorem upper_39_460 : Upper (oddPrimorial 39) 460 173 :=
  upper_step 38 167 460 173 0
    (by decide) prime_38 upper_38_460 (lower_trivial (oddPrimorial 38) 2)

theorem upper_40_460 : Upper (oddPrimorial 40) 460 173 :=
  upper_step 39 173 460 173 0
    (by decide) prime_39 upper_39_460 (lower_trivial (oddPrimorial 39) 2)

theorem upper_41_460 : Upper (oddPrimorial 41) 460 173 :=
  upper_step 40 179 460 173 0
    (by decide) prime_40 upper_40_460 (lower_trivial (oddPrimorial 40) 2)

theorem upper_42_460 : Upper (oddPrimorial 42) 460 173 :=
  upper_step 41 181 460 173 0
    (by decide) prime_41 upper_41_460 (lower_trivial (oddPrimorial 41) 2)

theorem upper_43_460 : Upper (oddPrimorial 43) 460 173 :=
  upper_step 42 191 460 173 0
    (by decide) prime_42 upper_42_460 (lower_trivial (oddPrimorial 42) 2)

theorem upper_44_460 : Upper (oddPrimorial 44) 460 173 :=
  upper_step 43 193 460 173 0
    (by decide) prime_43 upper_43_460 (lower_trivial (oddPrimorial 43) 2)

theorem upper_45_460 : Upper (oddPrimorial 45) 460 173 :=
  upper_step 44 197 460 173 0
    (by decide) prime_44 upper_44_460 (lower_trivial (oddPrimorial 44) 2)

theorem upper_46_460 : Upper (oddPrimorial 46) 460 173 :=
  upper_step 45 199 460 173 0
    (by decide) prime_45 upper_45_460 (lower_trivial (oddPrimorial 45) 2)

theorem upper_47_460 : Upper (oddPrimorial 47) 460 173 :=
  upper_step 46 211 460 173 0
    (by decide) prime_46 upper_46_460 (lower_trivial (oddPrimorial 46) 2)

theorem upper_48_460 : Upper (oddPrimorial 48) 460 173 :=
  upper_step 47 223 460 173 0
    (by decide) prime_47 upper_47_460 (lower_trivial (oddPrimorial 47) 2)

theorem upper_49_460 : Upper (oddPrimorial 49) 460 173 :=
  upper_step 48 227 460 173 0
    (by decide) prime_48 upper_48_460 (lower_trivial (oddPrimorial 48) 2)

theorem upper_50_460 : Upper (oddPrimorial 50) 460 173 :=
  upper_step 49 229 460 173 0
    (by decide) prime_49 upper_49_460 (lower_trivial (oddPrimorial 49) 2)

theorem upper_51_460 : Upper (oddPrimorial 51) 460 173 :=
  upper_step 50 233 460 173 0
    (by decide) prime_50 upper_50_460 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_460 : Upper (oddPrimorial 52) 460 173 :=
  upper_step 51 239 460 173 0
    (by decide) prime_51 upper_51_460 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_460 : Upper (oddPrimorial 53) 460 173 :=
  upper_step 52 241 460 173 0
    (by decide) prime_52 upper_52_460 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_460 : Upper (oddPrimorial 54) 460 173 :=
  upper_step 53 251 460 173 0
    (by decide) prime_53 upper_53_460 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_460 : Upper (oddPrimorial 55) 460 173 :=
  upper_step 54 257 460 173 0
    (by decide) prime_54 upper_54_460 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_460 : Upper (oddPrimorial 56) 460 173 :=
  upper_step 55 263 460 173 0
    (by decide) prime_55 upper_55_460 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_460 : Upper (oddPrimorial 57) 460 173 :=
  upper_step 56 269 460 173 0
    (by decide) prime_56 upper_56_460 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_460 : Upper (oddPrimorial 58) 460 173 :=
  upper_step 57 271 460 173 0
    (by decide) prime_57 upper_57_460 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_460 : Upper (oddPrimorial 59) 460 173 :=
  upper_step 58 277 460 173 0
    (by decide) prime_58 upper_58_460 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_460 : Upper (oddPrimorial 60) 460 173 :=
  upper_step 59 281 460 173 0
    (by decide) prime_59 upper_59_460 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_460 : Upper (oddPrimorial 61) 460 173 :=
  upper_step 60 283 460 173 0
    (by decide) prime_60 upper_60_460 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_460 : Upper (oddPrimorial 62) 460 173 :=
  upper_step 61 293 460 173 0
    (by decide) prime_61 upper_61_460 (lower_trivial (oddPrimorial 61) 1)

theorem upper_63_460 : Upper (oddPrimorial 63) 460 173 :=
  upper_step 62 307 460 173 0
    (by decide) prime_62 upper_62_460 (lower_trivial (oddPrimorial 62) 1)

theorem upper_64_460 : Upper (oddPrimorial 64) 460 173 :=
  upper_step 63 311 460 173 0
    (by decide) prime_63 upper_63_460 (lower_trivial (oddPrimorial 63) 1)

theorem upper_65_460 : Upper (oddPrimorial 65) 460 173 :=
  upper_step 64 313 460 173 0
    (by decide) prime_64 upper_64_460 (lower_trivial (oddPrimorial 64) 1)

theorem upper_66_460 : Upper (oddPrimorial 66) 460 173 :=
  upper_step 65 317 460 173 0
    (by decide) prime_65 upper_65_460 (lower_trivial (oddPrimorial 65) 1)

theorem upper_67_460 : Upper (oddPrimorial 67) 460 173 :=
  upper_step 66 331 460 173 0
    (by decide) prime_66 upper_66_460 (lower_trivial (oddPrimorial 66) 1)

theorem upper_68_460 : Upper (oddPrimorial 68) 460 173 :=
  upper_step 67 337 460 173 0
    (by decide) prime_67 upper_67_460 (lower_trivial (oddPrimorial 67) 1)

theorem upper_69_460 : Upper (oddPrimorial 69) 460 173 :=
  upper_step 68 347 460 173 0
    (by decide) prime_68 upper_68_460 (lower_trivial (oddPrimorial 68) 1)

theorem upper_70_460 : Upper (oddPrimorial 70) 460 173 :=
  upper_step 69 349 460 173 0
    (by decide) prime_69 upper_69_460 (lower_trivial (oddPrimorial 69) 1)

theorem upper_71_460 : Upper (oddPrimorial 71) 460 173 :=
  upper_step 70 353 460 173 0
    (by decide) prime_70 upper_70_460 (lower_trivial (oddPrimorial 70) 1)

theorem upper_72_460 : Upper (oddPrimorial 72) 460 173 :=
  upper_step 71 359 460 173 0
    (by decide) prime_71 upper_71_460 (lower_trivial (oddPrimorial 71) 1)

theorem upper_73_460 : Upper (oddPrimorial 73) 460 173 :=
  upper_step 72 367 460 173 0
    (by decide) prime_72 upper_72_460 (lower_trivial (oddPrimorial 72) 1)

theorem upper_74_460 : Upper (oddPrimorial 74) 460 173 :=
  upper_step 73 373 460 173 0
    (by decide) prime_73 upper_73_460 (lower_trivial (oddPrimorial 73) 1)

theorem upper_75_460 : Upper (oddPrimorial 75) 460 173 :=
  upper_step 74 379 460 173 0
    (by decide) prime_74 upper_74_460 (lower_trivial (oddPrimorial 74) 1)

theorem upper_76_460 : Upper (oddPrimorial 76) 460 173 :=
  upper_step 75 383 460 173 0
    (by decide) prime_75 upper_75_460 (lower_trivial (oddPrimorial 75) 1)

theorem upper_77_460 : Upper (oddPrimorial 77) 460 173 :=
  upper_step 76 389 460 173 0
    (by decide) prime_76 upper_76_460 (lower_trivial (oddPrimorial 76) 1)

theorem upper_78_460 : Upper (oddPrimorial 78) 460 173 :=
  upper_step 77 397 460 173 0
    (by decide) prime_77 upper_77_460 (lower_trivial (oddPrimorial 77) 1)

theorem upper_79_460 : Upper (oddPrimorial 79) 460 173 :=
  upper_step 78 401 460 173 0
    (by decide) prime_78 upper_78_460 (lower_trivial (oddPrimorial 78) 1)

theorem upper_80_460 : Upper (oddPrimorial 80) 460 173 :=
  upper_step 79 409 460 173 0
    (by decide) prime_79 upper_79_460 (lower_trivial (oddPrimorial 79) 1)

theorem upper_81_460 : Upper (oddPrimorial 81) 460 173 :=
  upper_step 80 419 460 173 0
    (by decide) prime_80 upper_80_460 (lower_trivial (oddPrimorial 80) 1)

theorem upper_82_460 : Upper (oddPrimorial 82) 460 173 :=
  upper_step 81 421 460 173 0
    (by decide) prime_81 upper_81_460 (lower_trivial (oddPrimorial 81) 1)

theorem upper_83_460 : Upper (oddPrimorial 83) 460 173 :=
  upper_step 82 431 460 173 0
    (by decide) prime_82 upper_82_460 (lower_trivial (oddPrimorial 82) 1)

theorem upper_84_460 : Upper (oddPrimorial 84) 460 173 :=
  upper_step 83 433 460 173 0
    (by decide) prime_83 upper_83_460 (lower_trivial (oddPrimorial 83) 1)

theorem upper_85_460 : Upper (oddPrimorial 85) 460 173 :=
  upper_step 84 439 460 173 0
    (by decide) prime_84 upper_84_460 (lower_trivial (oddPrimorial 84) 1)

theorem upper_86_460 : Upper (oddPrimorial 86) 460 173 :=
  upper_step 85 443 460 173 0
    (by decide) prime_85 upper_85_460 (lower_trivial (oddPrimorial 85) 1)

theorem upper_87_460 : Upper (oddPrimorial 87) 460 173 :=
  upper_step 86 449 460 173 0
    (by decide) prime_86 upper_86_460 (lower_trivial (oddPrimorial 86) 1)

theorem upper_88_460 : Upper (oddPrimorial 88) 460 173 :=
  upper_step 87 457 460 173 0
    (by decide) prime_87 upper_87_460 (lower_trivial (oddPrimorial 87) 1)

theorem upper_4_445 : Upper (oddPrimorial 4) 445 205 :=
  upper_base 445 13 wheel_upper_25

theorem upper_5_445 : Upper (oddPrimorial 5) 445 188 :=
  upper_step 4 11 445 205 17
    (by decide) prime_4 upper_4_445 lower_4_40

theorem upper_6_445 : Upper (oddPrimorial 6) 445 177 :=
  upper_step 5 13 445 188 11
    (by decide) prime_5 upper_5_445 lower_5_34

theorem upper_7_445 : Upper (oddPrimorial 7) 445 171 :=
  upper_step 6 17 445 177 6
    (by decide) prime_6 upper_6_445 lower_6_26

theorem upper_8_445 : Upper (oddPrimorial 8) 445 168 :=
  upper_step 7 19 445 171 3
    (by decide) prime_7 upper_7_445 lower_7_23

theorem upper_9_445 : Upper (oddPrimorial 9) 445 168 :=
  upper_step 8 23 445 168 0
    (by decide) prime_8 upper_8_445 (lower_trivial (oddPrimorial 8) 19)

theorem upper_10_445 : Upper (oddPrimorial 10) 445 168 :=
  upper_step 9 29 445 168 0
    (by decide) prime_9 upper_9_445 (lower_trivial (oddPrimorial 9) 15)

theorem upper_11_445 : Upper (oddPrimorial 11) 445 168 :=
  upper_step 10 31 445 168 0
    (by decide) prime_10 upper_10_445 (lower_trivial (oddPrimorial 10) 14)

theorem upper_12_445 : Upper (oddPrimorial 12) 445 168 :=
  upper_step 11 37 445 168 0
    (by decide) prime_11 upper_11_445 (lower_trivial (oddPrimorial 11) 12)

theorem upper_13_445 : Upper (oddPrimorial 13) 445 168 :=
  upper_step 12 41 445 168 0
    (by decide) prime_12 upper_12_445 (lower_trivial (oddPrimorial 12) 10)

theorem upper_14_445 : Upper (oddPrimorial 14) 445 168 :=
  upper_step 13 43 445 168 0
    (by decide) prime_13 upper_13_445 (lower_trivial (oddPrimorial 13) 10)

theorem upper_15_445 : Upper (oddPrimorial 15) 445 168 :=
  upper_step 14 47 445 168 0
    (by decide) prime_14 upper_14_445 (lower_trivial (oddPrimorial 14) 9)

theorem upper_16_445 : Upper (oddPrimorial 16) 445 168 :=
  upper_step 15 53 445 168 0
    (by decide) prime_15 upper_15_445 (lower_trivial (oddPrimorial 15) 8)

theorem upper_17_445 : Upper (oddPrimorial 17) 445 168 :=
  upper_step 16 59 445 168 0
    (by decide) prime_16 upper_16_445 (lower_trivial (oddPrimorial 16) 7)

theorem upper_18_445 : Upper (oddPrimorial 18) 445 168 :=
  upper_step 17 61 445 168 0
    (by decide) prime_17 upper_17_445 (lower_trivial (oddPrimorial 17) 7)

theorem upper_19_445 : Upper (oddPrimorial 19) 445 168 :=
  upper_step 18 67 445 168 0
    (by decide) prime_18 upper_18_445 (lower_trivial (oddPrimorial 18) 6)

theorem upper_20_445 : Upper (oddPrimorial 20) 445 168 :=
  upper_step 19 71 445 168 0
    (by decide) prime_19 upper_19_445 (lower_trivial (oddPrimorial 19) 6)

theorem upper_21_445 : Upper (oddPrimorial 21) 445 168 :=
  upper_step 20 73 445 168 0
    (by decide) prime_20 upper_20_445 (lower_trivial (oddPrimorial 20) 6)

theorem upper_22_445 : Upper (oddPrimorial 22) 445 168 :=
  upper_step 21 79 445 168 0
    (by decide) prime_21 upper_21_445 (lower_trivial (oddPrimorial 21) 5)

theorem upper_23_445 : Upper (oddPrimorial 23) 445 168 :=
  upper_step 22 83 445 168 0
    (by decide) prime_22 upper_22_445 (lower_trivial (oddPrimorial 22) 5)

theorem upper_24_445 : Upper (oddPrimorial 24) 445 168 :=
  upper_step 23 89 445 168 0
    (by decide) prime_23 upper_23_445 (lower_trivial (oddPrimorial 23) 5)

theorem upper_25_445 : Upper (oddPrimorial 25) 445 168 :=
  upper_step 24 97 445 168 0
    (by decide) prime_24 upper_24_445 (lower_trivial (oddPrimorial 24) 4)

theorem upper_26_445 : Upper (oddPrimorial 26) 445 168 :=
  upper_step 25 101 445 168 0
    (by decide) prime_25 upper_25_445 (lower_trivial (oddPrimorial 25) 4)

theorem upper_27_445 : Upper (oddPrimorial 27) 445 168 :=
  upper_step 26 103 445 168 0
    (by decide) prime_26 upper_26_445 (lower_trivial (oddPrimorial 26) 4)

theorem upper_28_445 : Upper (oddPrimorial 28) 445 168 :=
  upper_step 27 107 445 168 0
    (by decide) prime_27 upper_27_445 (lower_trivial (oddPrimorial 27) 4)

theorem upper_29_445 : Upper (oddPrimorial 29) 445 168 :=
  upper_step 28 109 445 168 0
    (by decide) prime_28 upper_28_445 (lower_trivial (oddPrimorial 28) 4)

theorem upper_30_445 : Upper (oddPrimorial 30) 445 168 :=
  upper_step 29 113 445 168 0
    (by decide) prime_29 upper_29_445 (lower_trivial (oddPrimorial 29) 3)

theorem upper_31_445 : Upper (oddPrimorial 31) 445 168 :=
  upper_step 30 127 445 168 0
    (by decide) prime_30 upper_30_445 (lower_trivial (oddPrimorial 30) 3)

theorem upper_32_445 : Upper (oddPrimorial 32) 445 168 :=
  upper_step 31 131 445 168 0
    (by decide) prime_31 upper_31_445 (lower_trivial (oddPrimorial 31) 3)

theorem upper_33_445 : Upper (oddPrimorial 33) 445 168 :=
  upper_step 32 137 445 168 0
    (by decide) prime_32 upper_32_445 (lower_trivial (oddPrimorial 32) 3)

theorem upper_34_445 : Upper (oddPrimorial 34) 445 168 :=
  upper_step 33 139 445 168 0
    (by decide) prime_33 upper_33_445 (lower_trivial (oddPrimorial 33) 3)

theorem upper_35_445 : Upper (oddPrimorial 35) 445 168 :=
  upper_step 34 149 445 168 0
    (by decide) prime_34 upper_34_445 (lower_trivial (oddPrimorial 34) 2)

theorem upper_36_445 : Upper (oddPrimorial 36) 445 168 :=
  upper_step 35 151 445 168 0
    (by decide) prime_35 upper_35_445 (lower_trivial (oddPrimorial 35) 2)

theorem upper_37_445 : Upper (oddPrimorial 37) 445 168 :=
  upper_step 36 157 445 168 0
    (by decide) prime_36 upper_36_445 (lower_trivial (oddPrimorial 36) 2)

theorem upper_38_445 : Upper (oddPrimorial 38) 445 168 :=
  upper_step 37 163 445 168 0
    (by decide) prime_37 upper_37_445 (lower_trivial (oddPrimorial 37) 2)

theorem upper_39_445 : Upper (oddPrimorial 39) 445 168 :=
  upper_step 38 167 445 168 0
    (by decide) prime_38 upper_38_445 (lower_trivial (oddPrimorial 38) 2)

theorem upper_40_445 : Upper (oddPrimorial 40) 445 168 :=
  upper_step 39 173 445 168 0
    (by decide) prime_39 upper_39_445 (lower_trivial (oddPrimorial 39) 2)

theorem upper_41_445 : Upper (oddPrimorial 41) 445 168 :=
  upper_step 40 179 445 168 0
    (by decide) prime_40 upper_40_445 (lower_trivial (oddPrimorial 40) 2)

theorem upper_42_445 : Upper (oddPrimorial 42) 445 168 :=
  upper_step 41 181 445 168 0
    (by decide) prime_41 upper_41_445 (lower_trivial (oddPrimorial 41) 2)

theorem upper_43_445 : Upper (oddPrimorial 43) 445 168 :=
  upper_step 42 191 445 168 0
    (by decide) prime_42 upper_42_445 (lower_trivial (oddPrimorial 42) 2)

theorem upper_44_445 : Upper (oddPrimorial 44) 445 168 :=
  upper_step 43 193 445 168 0
    (by decide) prime_43 upper_43_445 (lower_trivial (oddPrimorial 43) 2)

theorem upper_45_445 : Upper (oddPrimorial 45) 445 168 :=
  upper_step 44 197 445 168 0
    (by decide) prime_44 upper_44_445 (lower_trivial (oddPrimorial 44) 2)

theorem upper_46_445 : Upper (oddPrimorial 46) 445 168 :=
  upper_step 45 199 445 168 0
    (by decide) prime_45 upper_45_445 (lower_trivial (oddPrimorial 45) 2)

theorem upper_47_445 : Upper (oddPrimorial 47) 445 168 :=
  upper_step 46 211 445 168 0
    (by decide) prime_46 upper_46_445 (lower_trivial (oddPrimorial 46) 2)

theorem upper_48_445 : Upper (oddPrimorial 48) 445 168 :=
  upper_step 47 223 445 168 0
    (by decide) prime_47 upper_47_445 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_445 : Upper (oddPrimorial 49) 445 168 :=
  upper_step 48 227 445 168 0
    (by decide) prime_48 upper_48_445 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_445 : Upper (oddPrimorial 50) 445 168 :=
  upper_step 49 229 445 168 0
    (by decide) prime_49 upper_49_445 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_445 : Upper (oddPrimorial 51) 445 168 :=
  upper_step 50 233 445 168 0
    (by decide) prime_50 upper_50_445 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_445 : Upper (oddPrimorial 52) 445 168 :=
  upper_step 51 239 445 168 0
    (by decide) prime_51 upper_51_445 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_445 : Upper (oddPrimorial 53) 445 168 :=
  upper_step 52 241 445 168 0
    (by decide) prime_52 upper_52_445 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_445 : Upper (oddPrimorial 54) 445 168 :=
  upper_step 53 251 445 168 0
    (by decide) prime_53 upper_53_445 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_445 : Upper (oddPrimorial 55) 445 168 :=
  upper_step 54 257 445 168 0
    (by decide) prime_54 upper_54_445 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_445 : Upper (oddPrimorial 56) 445 168 :=
  upper_step 55 263 445 168 0
    (by decide) prime_55 upper_55_445 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_445 : Upper (oddPrimorial 57) 445 168 :=
  upper_step 56 269 445 168 0
    (by decide) prime_56 upper_56_445 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_445 : Upper (oddPrimorial 58) 445 168 :=
  upper_step 57 271 445 168 0
    (by decide) prime_57 upper_57_445 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_445 : Upper (oddPrimorial 59) 445 168 :=
  upper_step 58 277 445 168 0
    (by decide) prime_58 upper_58_445 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_445 : Upper (oddPrimorial 60) 445 168 :=
  upper_step 59 281 445 168 0
    (by decide) prime_59 upper_59_445 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_445 : Upper (oddPrimorial 61) 445 168 :=
  upper_step 60 283 445 168 0
    (by decide) prime_60 upper_60_445 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_445 : Upper (oddPrimorial 62) 445 168 :=
  upper_step 61 293 445 168 0
    (by decide) prime_61 upper_61_445 (lower_trivial (oddPrimorial 61) 1)

theorem upper_63_445 : Upper (oddPrimorial 63) 445 168 :=
  upper_step 62 307 445 168 0
    (by decide) prime_62 upper_62_445 (lower_trivial (oddPrimorial 62) 1)

theorem upper_64_445 : Upper (oddPrimorial 64) 445 168 :=
  upper_step 63 311 445 168 0
    (by decide) prime_63 upper_63_445 (lower_trivial (oddPrimorial 63) 1)

theorem upper_65_445 : Upper (oddPrimorial 65) 445 168 :=
  upper_step 64 313 445 168 0
    (by decide) prime_64 upper_64_445 (lower_trivial (oddPrimorial 64) 1)

theorem upper_66_445 : Upper (oddPrimorial 66) 445 168 :=
  upper_step 65 317 445 168 0
    (by decide) prime_65 upper_65_445 (lower_trivial (oddPrimorial 65) 1)

theorem upper_67_445 : Upper (oddPrimorial 67) 445 168 :=
  upper_step 66 331 445 168 0
    (by decide) prime_66 upper_66_445 (lower_trivial (oddPrimorial 66) 1)

theorem upper_68_445 : Upper (oddPrimorial 68) 445 168 :=
  upper_step 67 337 445 168 0
    (by decide) prime_67 upper_67_445 (lower_trivial (oddPrimorial 67) 1)

theorem upper_69_445 : Upper (oddPrimorial 69) 445 168 :=
  upper_step 68 347 445 168 0
    (by decide) prime_68 upper_68_445 (lower_trivial (oddPrimorial 68) 1)

theorem upper_70_445 : Upper (oddPrimorial 70) 445 168 :=
  upper_step 69 349 445 168 0
    (by decide) prime_69 upper_69_445 (lower_trivial (oddPrimorial 69) 1)

theorem upper_71_445 : Upper (oddPrimorial 71) 445 168 :=
  upper_step 70 353 445 168 0
    (by decide) prime_70 upper_70_445 (lower_trivial (oddPrimorial 70) 1)

theorem upper_72_445 : Upper (oddPrimorial 72) 445 168 :=
  upper_step 71 359 445 168 0
    (by decide) prime_71 upper_71_445 (lower_trivial (oddPrimorial 71) 1)

theorem upper_73_445 : Upper (oddPrimorial 73) 445 168 :=
  upper_step 72 367 445 168 0
    (by decide) prime_72 upper_72_445 (lower_trivial (oddPrimorial 72) 1)

theorem upper_74_445 : Upper (oddPrimorial 74) 445 168 :=
  upper_step 73 373 445 168 0
    (by decide) prime_73 upper_73_445 (lower_trivial (oddPrimorial 73) 1)

theorem upper_75_445 : Upper (oddPrimorial 75) 445 168 :=
  upper_step 74 379 445 168 0
    (by decide) prime_74 upper_74_445 (lower_trivial (oddPrimorial 74) 1)

theorem upper_76_445 : Upper (oddPrimorial 76) 445 168 :=
  upper_step 75 383 445 168 0
    (by decide) prime_75 upper_75_445 (lower_trivial (oddPrimorial 75) 1)

theorem upper_77_445 : Upper (oddPrimorial 77) 445 168 :=
  upper_step 76 389 445 168 0
    (by decide) prime_76 upper_76_445 (lower_trivial (oddPrimorial 76) 1)

theorem upper_78_445 : Upper (oddPrimorial 78) 445 168 :=
  upper_step 77 397 445 168 0
    (by decide) prime_77 upper_77_445 (lower_trivial (oddPrimorial 77) 1)

theorem upper_79_445 : Upper (oddPrimorial 79) 445 168 :=
  upper_step 78 401 445 168 0
    (by decide) prime_78 upper_78_445 (lower_trivial (oddPrimorial 78) 1)

theorem upper_80_445 : Upper (oddPrimorial 80) 445 168 :=
  upper_step 79 409 445 168 0
    (by decide) prime_79 upper_79_445 (lower_trivial (oddPrimorial 79) 1)

theorem upper_81_445 : Upper (oddPrimorial 81) 445 168 :=
  upper_step 80 419 445 168 0
    (by decide) prime_80 upper_80_445 (lower_trivial (oddPrimorial 80) 1)

theorem upper_82_445 : Upper (oddPrimorial 82) 445 168 :=
  upper_step 81 421 445 168 0
    (by decide) prime_81 upper_81_445 (lower_trivial (oddPrimorial 81) 1)

theorem upper_83_445 : Upper (oddPrimorial 83) 445 168 :=
  upper_step 82 431 445 168 0
    (by decide) prime_82 upper_82_445 (lower_trivial (oddPrimorial 82) 1)

theorem upper_84_445 : Upper (oddPrimorial 84) 445 168 :=
  upper_step 83 433 445 168 0
    (by decide) prime_83 upper_83_445 (lower_trivial (oddPrimorial 83) 1)

theorem upper_85_445 : Upper (oddPrimorial 85) 445 168 :=
  upper_step 84 439 445 168 0
    (by decide) prime_84 upper_84_445 (lower_trivial (oddPrimorial 84) 1)

theorem upper_86_445 : Upper (oddPrimorial 86) 445 168 :=
  upper_step 85 443 445 168 0
    (by decide) prime_85 upper_85_445 (lower_trivial (oddPrimorial 85) 1)

theorem upper_4_519 : Upper (oddPrimorial 4) 519 239 :=
  upper_base 519 47 wheel_upper_99

theorem upper_5_519 : Upper (oddPrimorial 5) 519 219 :=
  upper_step 4 11 519 239 20
    (by decide) prime_4 upper_4_519 lower_4_47

theorem upper_6_519 : Upper (oddPrimorial 6) 519 206 :=
  upper_step 5 13 519 219 13
    (by decide) prime_5 upper_5_519 lower_5_39

theorem upper_7_519 : Upper (oddPrimorial 7) 519 198 :=
  upper_step 6 17 519 206 8
    (by decide) prime_6 upper_6_519 lower_6_30

theorem upper_8_519 : Upper (oddPrimorial 8) 519 193 :=
  upper_step 7 19 519 198 5
    (by decide) prime_7 upper_7_519 lower_7_27

theorem upper_9_519 : Upper (oddPrimorial 9) 519 192 :=
  upper_step 8 23 519 193 1
    (by decide) prime_8 upper_8_519 lower_8_22

theorem upper_10_519 : Upper (oddPrimorial 10) 519 192 :=
  upper_step 9 29 519 192 0
    (by decide) prime_9 upper_9_519 (lower_trivial (oddPrimorial 9) 17)

theorem upper_11_519 : Upper (oddPrimorial 11) 519 192 :=
  upper_step 10 31 519 192 0
    (by decide) prime_10 upper_10_519 (lower_trivial (oddPrimorial 10) 16)

theorem upper_12_519 : Upper (oddPrimorial 12) 519 192 :=
  upper_step 11 37 519 192 0
    (by decide) prime_11 upper_11_519 (lower_trivial (oddPrimorial 11) 14)

theorem upper_13_519 : Upper (oddPrimorial 13) 519 192 :=
  upper_step 12 41 519 192 0
    (by decide) prime_12 upper_12_519 (lower_trivial (oddPrimorial 12) 12)

theorem upper_14_519 : Upper (oddPrimorial 14) 519 192 :=
  upper_step 13 43 519 192 0
    (by decide) prime_13 upper_13_519 (lower_trivial (oddPrimorial 13) 12)

theorem upper_15_519 : Upper (oddPrimorial 15) 519 192 :=
  upper_step 14 47 519 192 0
    (by decide) prime_14 upper_14_519 (lower_trivial (oddPrimorial 14) 11)

theorem upper_16_519 : Upper (oddPrimorial 16) 519 192 :=
  upper_step 15 53 519 192 0
    (by decide) prime_15 upper_15_519 (lower_trivial (oddPrimorial 15) 9)

theorem upper_17_519 : Upper (oddPrimorial 17) 519 192 :=
  upper_step 16 59 519 192 0
    (by decide) prime_16 upper_16_519 (lower_trivial (oddPrimorial 16) 8)

theorem upper_18_519 : Upper (oddPrimorial 18) 519 192 :=
  upper_step 17 61 519 192 0
    (by decide) prime_17 upper_17_519 (lower_trivial (oddPrimorial 17) 8)

theorem upper_19_519 : Upper (oddPrimorial 19) 519 192 :=
  upper_step 18 67 519 192 0
    (by decide) prime_18 upper_18_519 (lower_trivial (oddPrimorial 18) 7)

theorem upper_20_519 : Upper (oddPrimorial 20) 519 192 :=
  upper_step 19 71 519 192 0
    (by decide) prime_19 upper_19_519 (lower_trivial (oddPrimorial 19) 7)

theorem upper_21_519 : Upper (oddPrimorial 21) 519 192 :=
  upper_step 20 73 519 192 0
    (by decide) prime_20 upper_20_519 (lower_trivial (oddPrimorial 20) 7)

theorem upper_22_519 : Upper (oddPrimorial 22) 519 192 :=
  upper_step 21 79 519 192 0
    (by decide) prime_21 upper_21_519 (lower_trivial (oddPrimorial 21) 6)

theorem upper_23_519 : Upper (oddPrimorial 23) 519 192 :=
  upper_step 22 83 519 192 0
    (by decide) prime_22 upper_22_519 (lower_trivial (oddPrimorial 22) 6)

theorem upper_24_519 : Upper (oddPrimorial 24) 519 192 :=
  upper_step 23 89 519 192 0
    (by decide) prime_23 upper_23_519 (lower_trivial (oddPrimorial 23) 5)

theorem upper_25_519 : Upper (oddPrimorial 25) 519 192 :=
  upper_step 24 97 519 192 0
    (by decide) prime_24 upper_24_519 (lower_trivial (oddPrimorial 24) 5)

theorem upper_26_519 : Upper (oddPrimorial 26) 519 192 :=
  upper_step 25 101 519 192 0
    (by decide) prime_25 upper_25_519 (lower_trivial (oddPrimorial 25) 5)

theorem upper_27_519 : Upper (oddPrimorial 27) 519 192 :=
  upper_step 26 103 519 192 0
    (by decide) prime_26 upper_26_519 (lower_trivial (oddPrimorial 26) 5)

theorem upper_28_519 : Upper (oddPrimorial 28) 519 192 :=
  upper_step 27 107 519 192 0
    (by decide) prime_27 upper_27_519 (lower_trivial (oddPrimorial 27) 4)

theorem upper_29_519 : Upper (oddPrimorial 29) 519 192 :=
  upper_step 28 109 519 192 0
    (by decide) prime_28 upper_28_519 (lower_trivial (oddPrimorial 28) 4)

theorem upper_30_519 : Upper (oddPrimorial 30) 519 192 :=
  upper_step 29 113 519 192 0
    (by decide) prime_29 upper_29_519 (lower_trivial (oddPrimorial 29) 4)

theorem upper_31_519 : Upper (oddPrimorial 31) 519 192 :=
  upper_step 30 127 519 192 0
    (by decide) prime_30 upper_30_519 (lower_trivial (oddPrimorial 30) 4)

theorem upper_32_519 : Upper (oddPrimorial 32) 519 192 :=
  upper_step 31 131 519 192 0
    (by decide) prime_31 upper_31_519 (lower_trivial (oddPrimorial 31) 3)

theorem upper_33_519 : Upper (oddPrimorial 33) 519 192 :=
  upper_step 32 137 519 192 0
    (by decide) prime_32 upper_32_519 (lower_trivial (oddPrimorial 32) 3)

theorem upper_34_519 : Upper (oddPrimorial 34) 519 192 :=
  upper_step 33 139 519 192 0
    (by decide) prime_33 upper_33_519 (lower_trivial (oddPrimorial 33) 3)

theorem upper_35_519 : Upper (oddPrimorial 35) 519 192 :=
  upper_step 34 149 519 192 0
    (by decide) prime_34 upper_34_519 (lower_trivial (oddPrimorial 34) 3)

theorem upper_36_519 : Upper (oddPrimorial 36) 519 192 :=
  upper_step 35 151 519 192 0
    (by decide) prime_35 upper_35_519 (lower_trivial (oddPrimorial 35) 3)

theorem upper_37_519 : Upper (oddPrimorial 37) 519 192 :=
  upper_step 36 157 519 192 0
    (by decide) prime_36 upper_36_519 (lower_trivial (oddPrimorial 36) 3)

theorem upper_38_519 : Upper (oddPrimorial 38) 519 192 :=
  upper_step 37 163 519 192 0
    (by decide) prime_37 upper_37_519 (lower_trivial (oddPrimorial 37) 3)

theorem upper_39_519 : Upper (oddPrimorial 39) 519 192 :=
  upper_step 38 167 519 192 0
    (by decide) prime_38 upper_38_519 (lower_trivial (oddPrimorial 38) 3)

theorem upper_40_519 : Upper (oddPrimorial 40) 519 192 :=
  upper_step 39 173 519 192 0
    (by decide) prime_39 upper_39_519 (lower_trivial (oddPrimorial 39) 3)

theorem upper_41_519 : Upper (oddPrimorial 41) 519 192 :=
  upper_step 40 179 519 192 0
    (by decide) prime_40 upper_40_519 (lower_trivial (oddPrimorial 40) 2)

theorem upper_42_519 : Upper (oddPrimorial 42) 519 192 :=
  upper_step 41 181 519 192 0
    (by decide) prime_41 upper_41_519 (lower_trivial (oddPrimorial 41) 2)

theorem upper_43_519 : Upper (oddPrimorial 43) 519 192 :=
  upper_step 42 191 519 192 0
    (by decide) prime_42 upper_42_519 (lower_trivial (oddPrimorial 42) 2)

theorem upper_44_519 : Upper (oddPrimorial 44) 519 192 :=
  upper_step 43 193 519 192 0
    (by decide) prime_43 upper_43_519 (lower_trivial (oddPrimorial 43) 2)

theorem upper_45_519 : Upper (oddPrimorial 45) 519 192 :=
  upper_step 44 197 519 192 0
    (by decide) prime_44 upper_44_519 (lower_trivial (oddPrimorial 44) 2)

theorem upper_46_519 : Upper (oddPrimorial 46) 519 192 :=
  upper_step 45 199 519 192 0
    (by decide) prime_45 upper_45_519 (lower_trivial (oddPrimorial 45) 2)

theorem upper_47_519 : Upper (oddPrimorial 47) 519 192 :=
  upper_step 46 211 519 192 0
    (by decide) prime_46 upper_46_519 (lower_trivial (oddPrimorial 46) 2)

theorem upper_48_519 : Upper (oddPrimorial 48) 519 192 :=
  upper_step 47 223 519 192 0
    (by decide) prime_47 upper_47_519 (lower_trivial (oddPrimorial 47) 2)

theorem upper_49_519 : Upper (oddPrimorial 49) 519 192 :=
  upper_step 48 227 519 192 0
    (by decide) prime_48 upper_48_519 (lower_trivial (oddPrimorial 48) 2)

theorem upper_50_519 : Upper (oddPrimorial 50) 519 192 :=
  upper_step 49 229 519 192 0
    (by decide) prime_49 upper_49_519 (lower_trivial (oddPrimorial 49) 2)

theorem upper_51_519 : Upper (oddPrimorial 51) 519 192 :=
  upper_step 50 233 519 192 0
    (by decide) prime_50 upper_50_519 (lower_trivial (oddPrimorial 50) 2)

theorem upper_52_519 : Upper (oddPrimorial 52) 519 192 :=
  upper_step 51 239 519 192 0
    (by decide) prime_51 upper_51_519 (lower_trivial (oddPrimorial 51) 2)

theorem upper_53_519 : Upper (oddPrimorial 53) 519 192 :=
  upper_step 52 241 519 192 0
    (by decide) prime_52 upper_52_519 (lower_trivial (oddPrimorial 52) 2)

theorem upper_54_519 : Upper (oddPrimorial 54) 519 192 :=
  upper_step 53 251 519 192 0
    (by decide) prime_53 upper_53_519 (lower_trivial (oddPrimorial 53) 2)

theorem upper_55_519 : Upper (oddPrimorial 55) 519 192 :=
  upper_step 54 257 519 192 0
    (by decide) prime_54 upper_54_519 (lower_trivial (oddPrimorial 54) 2)

theorem upper_56_519 : Upper (oddPrimorial 56) 519 192 :=
  upper_step 55 263 519 192 0
    (by decide) prime_55 upper_55_519 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_519 : Upper (oddPrimorial 57) 519 192 :=
  upper_step 56 269 519 192 0
    (by decide) prime_56 upper_56_519 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_519 : Upper (oddPrimorial 58) 519 192 :=
  upper_step 57 271 519 192 0
    (by decide) prime_57 upper_57_519 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_519 : Upper (oddPrimorial 59) 519 192 :=
  upper_step 58 277 519 192 0
    (by decide) prime_58 upper_58_519 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_519 : Upper (oddPrimorial 60) 519 192 :=
  upper_step 59 281 519 192 0
    (by decide) prime_59 upper_59_519 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_519 : Upper (oddPrimorial 61) 519 192 :=
  upper_step 60 283 519 192 0
    (by decide) prime_60 upper_60_519 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_519 : Upper (oddPrimorial 62) 519 192 :=
  upper_step 61 293 519 192 0
    (by decide) prime_61 upper_61_519 (lower_trivial (oddPrimorial 61) 1)

theorem upper_63_519 : Upper (oddPrimorial 63) 519 192 :=
  upper_step 62 307 519 192 0
    (by decide) prime_62 upper_62_519 (lower_trivial (oddPrimorial 62) 1)

theorem upper_64_519 : Upper (oddPrimorial 64) 519 192 :=
  upper_step 63 311 519 192 0
    (by decide) prime_63 upper_63_519 (lower_trivial (oddPrimorial 63) 1)

theorem upper_65_519 : Upper (oddPrimorial 65) 519 192 :=
  upper_step 64 313 519 192 0
    (by decide) prime_64 upper_64_519 (lower_trivial (oddPrimorial 64) 1)

theorem upper_66_519 : Upper (oddPrimorial 66) 519 192 :=
  upper_step 65 317 519 192 0
    (by decide) prime_65 upper_65_519 (lower_trivial (oddPrimorial 65) 1)

theorem upper_67_519 : Upper (oddPrimorial 67) 519 192 :=
  upper_step 66 331 519 192 0
    (by decide) prime_66 upper_66_519 (lower_trivial (oddPrimorial 66) 1)

theorem upper_68_519 : Upper (oddPrimorial 68) 519 192 :=
  upper_step 67 337 519 192 0
    (by decide) prime_67 upper_67_519 (lower_trivial (oddPrimorial 67) 1)

theorem upper_69_519 : Upper (oddPrimorial 69) 519 192 :=
  upper_step 68 347 519 192 0
    (by decide) prime_68 upper_68_519 (lower_trivial (oddPrimorial 68) 1)

theorem upper_70_519 : Upper (oddPrimorial 70) 519 192 :=
  upper_step 69 349 519 192 0
    (by decide) prime_69 upper_69_519 (lower_trivial (oddPrimorial 69) 1)

theorem upper_71_519 : Upper (oddPrimorial 71) 519 192 :=
  upper_step 70 353 519 192 0
    (by decide) prime_70 upper_70_519 (lower_trivial (oddPrimorial 70) 1)

theorem upper_72_519 : Upper (oddPrimorial 72) 519 192 :=
  upper_step 71 359 519 192 0
    (by decide) prime_71 upper_71_519 (lower_trivial (oddPrimorial 71) 1)

theorem upper_73_519 : Upper (oddPrimorial 73) 519 192 :=
  upper_step 72 367 519 192 0
    (by decide) prime_72 upper_72_519 (lower_trivial (oddPrimorial 72) 1)

theorem upper_74_519 : Upper (oddPrimorial 74) 519 192 :=
  upper_step 73 373 519 192 0
    (by decide) prime_73 upper_73_519 (lower_trivial (oddPrimorial 73) 1)

theorem upper_75_519 : Upper (oddPrimorial 75) 519 192 :=
  upper_step 74 379 519 192 0
    (by decide) prime_74 upper_74_519 (lower_trivial (oddPrimorial 74) 1)

theorem upper_76_519 : Upper (oddPrimorial 76) 519 192 :=
  upper_step 75 383 519 192 0
    (by decide) prime_75 upper_75_519 (lower_trivial (oddPrimorial 75) 1)

theorem upper_77_519 : Upper (oddPrimorial 77) 519 192 :=
  upper_step 76 389 519 192 0
    (by decide) prime_76 upper_76_519 (lower_trivial (oddPrimorial 76) 1)

theorem upper_78_519 : Upper (oddPrimorial 78) 519 192 :=
  upper_step 77 397 519 192 0
    (by decide) prime_77 upper_77_519 (lower_trivial (oddPrimorial 77) 1)

theorem upper_79_519 : Upper (oddPrimorial 79) 519 192 :=
  upper_step 78 401 519 192 0
    (by decide) prime_78 upper_78_519 (lower_trivial (oddPrimorial 78) 1)

theorem upper_80_519 : Upper (oddPrimorial 80) 519 192 :=
  upper_step 79 409 519 192 0
    (by decide) prime_79 upper_79_519 (lower_trivial (oddPrimorial 79) 1)

theorem upper_81_519 : Upper (oddPrimorial 81) 519 192 :=
  upper_step 80 419 519 192 0
    (by decide) prime_80 upper_80_519 (lower_trivial (oddPrimorial 80) 1)

theorem upper_82_519 : Upper (oddPrimorial 82) 519 192 :=
  upper_step 81 421 519 192 0
    (by decide) prime_81 upper_81_519 (lower_trivial (oddPrimorial 81) 1)

theorem upper_4_428 : Upper (oddPrimorial 4) 428 197 :=
  upper_base 428 5 wheel_upper_8

theorem upper_5_428 : Upper (oddPrimorial 5) 428 181 :=
  upper_step 4 11 428 197 16
    (by decide) prime_4 upper_4_428 lower_4_38

theorem upper_6_428 : Upper (oddPrimorial 6) 428 170 :=
  upper_step 5 13 428 181 11
    (by decide) prime_5 upper_5_428 lower_5_32

theorem upper_7_428 : Upper (oddPrimorial 7) 428 164 :=
  upper_step 6 17 428 170 6
    (by decide) prime_6 upper_6_428 lower_6_25

theorem upper_8_428 : Upper (oddPrimorial 8) 428 161 :=
  upper_step 7 19 428 164 3
    (by decide) prime_7 upper_7_428 lower_7_22

theorem upper_9_428 : Upper (oddPrimorial 9) 428 161 :=
  upper_step 8 23 428 161 0
    (by decide) prime_8 upper_8_428 (lower_trivial (oddPrimorial 8) 18)

theorem upper_10_428 : Upper (oddPrimorial 10) 428 161 :=
  upper_step 9 29 428 161 0
    (by decide) prime_9 upper_9_428 (lower_trivial (oddPrimorial 9) 14)

theorem upper_11_428 : Upper (oddPrimorial 11) 428 161 :=
  upper_step 10 31 428 161 0
    (by decide) prime_10 upper_10_428 (lower_trivial (oddPrimorial 10) 13)

theorem upper_12_428 : Upper (oddPrimorial 12) 428 161 :=
  upper_step 11 37 428 161 0
    (by decide) prime_11 upper_11_428 (lower_trivial (oddPrimorial 11) 11)

theorem upper_13_428 : Upper (oddPrimorial 13) 428 161 :=
  upper_step 12 41 428 161 0
    (by decide) prime_12 upper_12_428 (lower_trivial (oddPrimorial 12) 10)

theorem upper_14_428 : Upper (oddPrimorial 14) 428 161 :=
  upper_step 13 43 428 161 0
    (by decide) prime_13 upper_13_428 (lower_trivial (oddPrimorial 13) 9)

theorem upper_15_428 : Upper (oddPrimorial 15) 428 161 :=
  upper_step 14 47 428 161 0
    (by decide) prime_14 upper_14_428 (lower_trivial (oddPrimorial 14) 9)

theorem upper_16_428 : Upper (oddPrimorial 16) 428 161 :=
  upper_step 15 53 428 161 0
    (by decide) prime_15 upper_15_428 (lower_trivial (oddPrimorial 15) 8)

theorem upper_17_428 : Upper (oddPrimorial 17) 428 161 :=
  upper_step 16 59 428 161 0
    (by decide) prime_16 upper_16_428 (lower_trivial (oddPrimorial 16) 7)

theorem upper_18_428 : Upper (oddPrimorial 18) 428 161 :=
  upper_step 17 61 428 161 0
    (by decide) prime_17 upper_17_428 (lower_trivial (oddPrimorial 17) 7)

theorem upper_19_428 : Upper (oddPrimorial 19) 428 161 :=
  upper_step 18 67 428 161 0
    (by decide) prime_18 upper_18_428 (lower_trivial (oddPrimorial 18) 6)

theorem upper_20_428 : Upper (oddPrimorial 20) 428 161 :=
  upper_step 19 71 428 161 0
    (by decide) prime_19 upper_19_428 (lower_trivial (oddPrimorial 19) 6)

theorem upper_21_428 : Upper (oddPrimorial 21) 428 161 :=
  upper_step 20 73 428 161 0
    (by decide) prime_20 upper_20_428 (lower_trivial (oddPrimorial 20) 5)

theorem upper_22_428 : Upper (oddPrimorial 22) 428 161 :=
  upper_step 21 79 428 161 0
    (by decide) prime_21 upper_21_428 (lower_trivial (oddPrimorial 21) 5)

theorem upper_23_428 : Upper (oddPrimorial 23) 428 161 :=
  upper_step 22 83 428 161 0
    (by decide) prime_22 upper_22_428 (lower_trivial (oddPrimorial 22) 5)

theorem upper_24_428 : Upper (oddPrimorial 24) 428 161 :=
  upper_step 23 89 428 161 0
    (by decide) prime_23 upper_23_428 (lower_trivial (oddPrimorial 23) 4)

theorem upper_25_428 : Upper (oddPrimorial 25) 428 161 :=
  upper_step 24 97 428 161 0
    (by decide) prime_24 upper_24_428 (lower_trivial (oddPrimorial 24) 4)

theorem upper_26_428 : Upper (oddPrimorial 26) 428 161 :=
  upper_step 25 101 428 161 0
    (by decide) prime_25 upper_25_428 (lower_trivial (oddPrimorial 25) 4)

theorem upper_27_428 : Upper (oddPrimorial 27) 428 161 :=
  upper_step 26 103 428 161 0
    (by decide) prime_26 upper_26_428 (lower_trivial (oddPrimorial 26) 4)

theorem upper_28_428 : Upper (oddPrimorial 28) 428 161 :=
  upper_step 27 107 428 161 0
    (by decide) prime_27 upper_27_428 (lower_trivial (oddPrimorial 27) 4)

theorem upper_29_428 : Upper (oddPrimorial 29) 428 161 :=
  upper_step 28 109 428 161 0
    (by decide) prime_28 upper_28_428 (lower_trivial (oddPrimorial 28) 3)

theorem upper_30_428 : Upper (oddPrimorial 30) 428 161 :=
  upper_step 29 113 428 161 0
    (by decide) prime_29 upper_29_428 (lower_trivial (oddPrimorial 29) 3)

theorem upper_31_428 : Upper (oddPrimorial 31) 428 161 :=
  upper_step 30 127 428 161 0
    (by decide) prime_30 upper_30_428 (lower_trivial (oddPrimorial 30) 3)

theorem upper_32_428 : Upper (oddPrimorial 32) 428 161 :=
  upper_step 31 131 428 161 0
    (by decide) prime_31 upper_31_428 (lower_trivial (oddPrimorial 31) 3)

theorem upper_33_428 : Upper (oddPrimorial 33) 428 161 :=
  upper_step 32 137 428 161 0
    (by decide) prime_32 upper_32_428 (lower_trivial (oddPrimorial 32) 3)

theorem upper_34_428 : Upper (oddPrimorial 34) 428 161 :=
  upper_step 33 139 428 161 0
    (by decide) prime_33 upper_33_428 (lower_trivial (oddPrimorial 33) 3)

theorem upper_35_428 : Upper (oddPrimorial 35) 428 161 :=
  upper_step 34 149 428 161 0
    (by decide) prime_34 upper_34_428 (lower_trivial (oddPrimorial 34) 2)

theorem upper_36_428 : Upper (oddPrimorial 36) 428 161 :=
  upper_step 35 151 428 161 0
    (by decide) prime_35 upper_35_428 (lower_trivial (oddPrimorial 35) 2)

theorem upper_37_428 : Upper (oddPrimorial 37) 428 161 :=
  upper_step 36 157 428 161 0
    (by decide) prime_36 upper_36_428 (lower_trivial (oddPrimorial 36) 2)

theorem upper_38_428 : Upper (oddPrimorial 38) 428 161 :=
  upper_step 37 163 428 161 0
    (by decide) prime_37 upper_37_428 (lower_trivial (oddPrimorial 37) 2)

theorem upper_39_428 : Upper (oddPrimorial 39) 428 161 :=
  upper_step 38 167 428 161 0
    (by decide) prime_38 upper_38_428 (lower_trivial (oddPrimorial 38) 2)

theorem upper_40_428 : Upper (oddPrimorial 40) 428 161 :=
  upper_step 39 173 428 161 0
    (by decide) prime_39 upper_39_428 (lower_trivial (oddPrimorial 39) 2)

theorem upper_41_428 : Upper (oddPrimorial 41) 428 161 :=
  upper_step 40 179 428 161 0
    (by decide) prime_40 upper_40_428 (lower_trivial (oddPrimorial 40) 2)

theorem upper_42_428 : Upper (oddPrimorial 42) 428 161 :=
  upper_step 41 181 428 161 0
    (by decide) prime_41 upper_41_428 (lower_trivial (oddPrimorial 41) 2)

theorem upper_43_428 : Upper (oddPrimorial 43) 428 161 :=
  upper_step 42 191 428 161 0
    (by decide) prime_42 upper_42_428 (lower_trivial (oddPrimorial 42) 2)

theorem upper_44_428 : Upper (oddPrimorial 44) 428 161 :=
  upper_step 43 193 428 161 0
    (by decide) prime_43 upper_43_428 (lower_trivial (oddPrimorial 43) 2)

theorem upper_45_428 : Upper (oddPrimorial 45) 428 161 :=
  upper_step 44 197 428 161 0
    (by decide) prime_44 upper_44_428 (lower_trivial (oddPrimorial 44) 2)

theorem upper_46_428 : Upper (oddPrimorial 46) 428 161 :=
  upper_step 45 199 428 161 0
    (by decide) prime_45 upper_45_428 (lower_trivial (oddPrimorial 45) 2)

theorem upper_47_428 : Upper (oddPrimorial 47) 428 161 :=
  upper_step 46 211 428 161 0
    (by decide) prime_46 upper_46_428 (lower_trivial (oddPrimorial 46) 2)

theorem upper_48_428 : Upper (oddPrimorial 48) 428 161 :=
  upper_step 47 223 428 161 0
    (by decide) prime_47 upper_47_428 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_428 : Upper (oddPrimorial 49) 428 161 :=
  upper_step 48 227 428 161 0
    (by decide) prime_48 upper_48_428 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_428 : Upper (oddPrimorial 50) 428 161 :=
  upper_step 49 229 428 161 0
    (by decide) prime_49 upper_49_428 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_428 : Upper (oddPrimorial 51) 428 161 :=
  upper_step 50 233 428 161 0
    (by decide) prime_50 upper_50_428 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_428 : Upper (oddPrimorial 52) 428 161 :=
  upper_step 51 239 428 161 0
    (by decide) prime_51 upper_51_428 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_428 : Upper (oddPrimorial 53) 428 161 :=
  upper_step 52 241 428 161 0
    (by decide) prime_52 upper_52_428 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_428 : Upper (oddPrimorial 54) 428 161 :=
  upper_step 53 251 428 161 0
    (by decide) prime_53 upper_53_428 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_428 : Upper (oddPrimorial 55) 428 161 :=
  upper_step 54 257 428 161 0
    (by decide) prime_54 upper_54_428 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_428 : Upper (oddPrimorial 56) 428 161 :=
  upper_step 55 263 428 161 0
    (by decide) prime_55 upper_55_428 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_428 : Upper (oddPrimorial 57) 428 161 :=
  upper_step 56 269 428 161 0
    (by decide) prime_56 upper_56_428 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_428 : Upper (oddPrimorial 58) 428 161 :=
  upper_step 57 271 428 161 0
    (by decide) prime_57 upper_57_428 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_428 : Upper (oddPrimorial 59) 428 161 :=
  upper_step 58 277 428 161 0
    (by decide) prime_58 upper_58_428 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_428 : Upper (oddPrimorial 60) 428 161 :=
  upper_step 59 281 428 161 0
    (by decide) prime_59 upper_59_428 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_428 : Upper (oddPrimorial 61) 428 161 :=
  upper_step 60 283 428 161 0
    (by decide) prime_60 upper_60_428 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_428 : Upper (oddPrimorial 62) 428 161 :=
  upper_step 61 293 428 161 0
    (by decide) prime_61 upper_61_428 (lower_trivial (oddPrimorial 61) 1)

theorem upper_63_428 : Upper (oddPrimorial 63) 428 161 :=
  upper_step 62 307 428 161 0
    (by decide) prime_62 upper_62_428 (lower_trivial (oddPrimorial 62) 1)

theorem upper_64_428 : Upper (oddPrimorial 64) 428 161 :=
  upper_step 63 311 428 161 0
    (by decide) prime_63 upper_63_428 (lower_trivial (oddPrimorial 63) 1)

theorem upper_65_428 : Upper (oddPrimorial 65) 428 161 :=
  upper_step 64 313 428 161 0
    (by decide) prime_64 upper_64_428 (lower_trivial (oddPrimorial 64) 1)

theorem upper_66_428 : Upper (oddPrimorial 66) 428 161 :=
  upper_step 65 317 428 161 0
    (by decide) prime_65 upper_65_428 (lower_trivial (oddPrimorial 65) 1)

theorem upper_67_428 : Upper (oddPrimorial 67) 428 161 :=
  upper_step 66 331 428 161 0
    (by decide) prime_66 upper_66_428 (lower_trivial (oddPrimorial 66) 1)

theorem upper_68_428 : Upper (oddPrimorial 68) 428 161 :=
  upper_step 67 337 428 161 0
    (by decide) prime_67 upper_67_428 (lower_trivial (oddPrimorial 67) 1)

theorem upper_69_428 : Upper (oddPrimorial 69) 428 161 :=
  upper_step 68 347 428 161 0
    (by decide) prime_68 upper_68_428 (lower_trivial (oddPrimorial 68) 1)

theorem upper_70_428 : Upper (oddPrimorial 70) 428 161 :=
  upper_step 69 349 428 161 0
    (by decide) prime_69 upper_69_428 (lower_trivial (oddPrimorial 69) 1)

theorem upper_71_428 : Upper (oddPrimorial 71) 428 161 :=
  upper_step 70 353 428 161 0
    (by decide) prime_70 upper_70_428 (lower_trivial (oddPrimorial 70) 1)

theorem upper_72_428 : Upper (oddPrimorial 72) 428 161 :=
  upper_step 71 359 428 161 0
    (by decide) prime_71 upper_71_428 (lower_trivial (oddPrimorial 71) 1)

theorem upper_73_428 : Upper (oddPrimorial 73) 428 161 :=
  upper_step 72 367 428 161 0
    (by decide) prime_72 upper_72_428 (lower_trivial (oddPrimorial 72) 1)

theorem upper_74_428 : Upper (oddPrimorial 74) 428 161 :=
  upper_step 73 373 428 161 0
    (by decide) prime_73 upper_73_428 (lower_trivial (oddPrimorial 73) 1)

theorem upper_75_428 : Upper (oddPrimorial 75) 428 161 :=
  upper_step 74 379 428 161 0
    (by decide) prime_74 upper_74_428 (lower_trivial (oddPrimorial 74) 1)

theorem upper_76_428 : Upper (oddPrimorial 76) 428 161 :=
  upper_step 75 383 428 161 0
    (by decide) prime_75 upper_75_428 (lower_trivial (oddPrimorial 75) 1)

theorem upper_77_428 : Upper (oddPrimorial 77) 428 161 :=
  upper_step 76 389 428 161 0
    (by decide) prime_76 upper_76_428 (lower_trivial (oddPrimorial 76) 1)

theorem upper_78_428 : Upper (oddPrimorial 78) 428 161 :=
  upper_step 77 397 428 161 0
    (by decide) prime_77 upper_77_428 (lower_trivial (oddPrimorial 77) 1)

theorem upper_79_428 : Upper (oddPrimorial 79) 428 161 :=
  upper_step 78 401 428 161 0
    (by decide) prime_78 upper_78_428 (lower_trivial (oddPrimorial 78) 1)

theorem upper_80_428 : Upper (oddPrimorial 80) 428 161 :=
  upper_step 79 409 428 161 0
    (by decide) prime_79 upper_79_428 (lower_trivial (oddPrimorial 79) 1)

theorem upper_81_428 : Upper (oddPrimorial 81) 428 161 :=
  upper_step 80 419 428 161 0
    (by decide) prime_80 upper_80_428 (lower_trivial (oddPrimorial 80) 1)

theorem upper_82_428 : Upper (oddPrimorial 82) 428 161 :=
  upper_step 81 421 428 161 0
    (by decide) prime_81 upper_81_428 (lower_trivial (oddPrimorial 81) 1)

theorem upper_4_558 : Upper (oddPrimorial 4) 558 257 :=
  upper_base 558 17 wheel_upper_33

theorem upper_5_558 : Upper (oddPrimorial 5) 558 236 :=
  upper_step 4 11 558 257 21
    (by decide) prime_4 upper_4_558 lower_4_50

theorem upper_6_558 : Upper (oddPrimorial 6) 558 221 :=
  upper_step 5 13 558 236 15
    (by decide) prime_5 upper_5_558 lower_5_42

theorem upper_7_558 : Upper (oddPrimorial 7) 558 212 :=
  upper_step 6 17 558 221 9
    (by decide) prime_6 upper_6_558 lower_6_32

theorem upper_8_558 : Upper (oddPrimorial 8) 558 206 :=
  upper_step 7 19 558 212 6
    (by decide) prime_7 upper_7_558 lower_7_29

theorem upper_9_558 : Upper (oddPrimorial 9) 558 205 :=
  upper_step 8 23 558 206 1
    (by decide) prime_8 upper_8_558 lower_8_24

theorem upper_10_558 : Upper (oddPrimorial 10) 558 205 :=
  upper_step 9 29 558 205 0
    (by decide) prime_9 upper_9_558 (lower_trivial (oddPrimorial 9) 19)

theorem upper_11_558 : Upper (oddPrimorial 11) 558 205 :=
  upper_step 10 31 558 205 0
    (by decide) prime_10 upper_10_558 (lower_trivial (oddPrimorial 10) 18)

theorem upper_12_558 : Upper (oddPrimorial 12) 558 205 :=
  upper_step 11 37 558 205 0
    (by decide) prime_11 upper_11_558 (lower_trivial (oddPrimorial 11) 15)

theorem upper_13_558 : Upper (oddPrimorial 13) 558 205 :=
  upper_step 12 41 558 205 0
    (by decide) prime_12 upper_12_558 (lower_trivial (oddPrimorial 12) 13)

theorem upper_14_558 : Upper (oddPrimorial 14) 558 205 :=
  upper_step 13 43 558 205 0
    (by decide) prime_13 upper_13_558 (lower_trivial (oddPrimorial 13) 12)

theorem upper_15_558 : Upper (oddPrimorial 15) 558 205 :=
  upper_step 14 47 558 205 0
    (by decide) prime_14 upper_14_558 (lower_trivial (oddPrimorial 14) 11)

theorem upper_16_558 : Upper (oddPrimorial 16) 558 205 :=
  upper_step 15 53 558 205 0
    (by decide) prime_15 upper_15_558 (lower_trivial (oddPrimorial 15) 10)

theorem upper_17_558 : Upper (oddPrimorial 17) 558 205 :=
  upper_step 16 59 558 205 0
    (by decide) prime_16 upper_16_558 (lower_trivial (oddPrimorial 16) 9)

theorem upper_18_558 : Upper (oddPrimorial 18) 558 205 :=
  upper_step 17 61 558 205 0
    (by decide) prime_17 upper_17_558 (lower_trivial (oddPrimorial 17) 9)

theorem upper_19_558 : Upper (oddPrimorial 19) 558 205 :=
  upper_step 18 67 558 205 0
    (by decide) prime_18 upper_18_558 (lower_trivial (oddPrimorial 18) 8)

theorem upper_20_558 : Upper (oddPrimorial 20) 558 205 :=
  upper_step 19 71 558 205 0
    (by decide) prime_19 upper_19_558 (lower_trivial (oddPrimorial 19) 7)

theorem upper_21_558 : Upper (oddPrimorial 21) 558 205 :=
  upper_step 20 73 558 205 0
    (by decide) prime_20 upper_20_558 (lower_trivial (oddPrimorial 20) 7)

theorem upper_22_558 : Upper (oddPrimorial 22) 558 205 :=
  upper_step 21 79 558 205 0
    (by decide) prime_21 upper_21_558 (lower_trivial (oddPrimorial 21) 7)

theorem upper_23_558 : Upper (oddPrimorial 23) 558 205 :=
  upper_step 22 83 558 205 0
    (by decide) prime_22 upper_22_558 (lower_trivial (oddPrimorial 22) 6)

theorem upper_24_558 : Upper (oddPrimorial 24) 558 205 :=
  upper_step 23 89 558 205 0
    (by decide) prime_23 upper_23_558 (lower_trivial (oddPrimorial 23) 6)

theorem upper_25_558 : Upper (oddPrimorial 25) 558 205 :=
  upper_step 24 97 558 205 0
    (by decide) prime_24 upper_24_558 (lower_trivial (oddPrimorial 24) 5)

theorem upper_26_558 : Upper (oddPrimorial 26) 558 205 :=
  upper_step 25 101 558 205 0
    (by decide) prime_25 upper_25_558 (lower_trivial (oddPrimorial 25) 5)

theorem upper_27_558 : Upper (oddPrimorial 27) 558 205 :=
  upper_step 26 103 558 205 0
    (by decide) prime_26 upper_26_558 (lower_trivial (oddPrimorial 26) 5)

theorem upper_28_558 : Upper (oddPrimorial 28) 558 205 :=
  upper_step 27 107 558 205 0
    (by decide) prime_27 upper_27_558 (lower_trivial (oddPrimorial 27) 5)

theorem upper_29_558 : Upper (oddPrimorial 29) 558 205 :=
  upper_step 28 109 558 205 0
    (by decide) prime_28 upper_28_558 (lower_trivial (oddPrimorial 28) 5)

theorem upper_30_558 : Upper (oddPrimorial 30) 558 205 :=
  upper_step 29 113 558 205 0
    (by decide) prime_29 upper_29_558 (lower_trivial (oddPrimorial 29) 4)

theorem upper_31_558 : Upper (oddPrimorial 31) 558 205 :=
  upper_step 30 127 558 205 0
    (by decide) prime_30 upper_30_558 (lower_trivial (oddPrimorial 30) 4)

theorem upper_32_558 : Upper (oddPrimorial 32) 558 205 :=
  upper_step 31 131 558 205 0
    (by decide) prime_31 upper_31_558 (lower_trivial (oddPrimorial 31) 4)

theorem upper_33_558 : Upper (oddPrimorial 33) 558 205 :=
  upper_step 32 137 558 205 0
    (by decide) prime_32 upper_32_558 (lower_trivial (oddPrimorial 32) 4)

theorem upper_34_558 : Upper (oddPrimorial 34) 558 205 :=
  upper_step 33 139 558 205 0
    (by decide) prime_33 upper_33_558 (lower_trivial (oddPrimorial 33) 4)

theorem upper_35_558 : Upper (oddPrimorial 35) 558 205 :=
  upper_step 34 149 558 205 0
    (by decide) prime_34 upper_34_558 (lower_trivial (oddPrimorial 34) 3)

theorem upper_36_558 : Upper (oddPrimorial 36) 558 205 :=
  upper_step 35 151 558 205 0
    (by decide) prime_35 upper_35_558 (lower_trivial (oddPrimorial 35) 3)

theorem upper_37_558 : Upper (oddPrimorial 37) 558 205 :=
  upper_step 36 157 558 205 0
    (by decide) prime_36 upper_36_558 (lower_trivial (oddPrimorial 36) 3)

theorem upper_38_558 : Upper (oddPrimorial 38) 558 205 :=
  upper_step 37 163 558 205 0
    (by decide) prime_37 upper_37_558 (lower_trivial (oddPrimorial 37) 3)

theorem upper_39_558 : Upper (oddPrimorial 39) 558 205 :=
  upper_step 38 167 558 205 0
    (by decide) prime_38 upper_38_558 (lower_trivial (oddPrimorial 38) 3)

theorem upper_40_558 : Upper (oddPrimorial 40) 558 205 :=
  upper_step 39 173 558 205 0
    (by decide) prime_39 upper_39_558 (lower_trivial (oddPrimorial 39) 3)

theorem upper_41_558 : Upper (oddPrimorial 41) 558 205 :=
  upper_step 40 179 558 205 0
    (by decide) prime_40 upper_40_558 (lower_trivial (oddPrimorial 40) 3)

theorem upper_42_558 : Upper (oddPrimorial 42) 558 205 :=
  upper_step 41 181 558 205 0
    (by decide) prime_41 upper_41_558 (lower_trivial (oddPrimorial 41) 3)

theorem upper_43_558 : Upper (oddPrimorial 43) 558 205 :=
  upper_step 42 191 558 205 0
    (by decide) prime_42 upper_42_558 (lower_trivial (oddPrimorial 42) 2)

theorem upper_44_558 : Upper (oddPrimorial 44) 558 205 :=
  upper_step 43 193 558 205 0
    (by decide) prime_43 upper_43_558 (lower_trivial (oddPrimorial 43) 2)

theorem upper_45_558 : Upper (oddPrimorial 45) 558 205 :=
  upper_step 44 197 558 205 0
    (by decide) prime_44 upper_44_558 (lower_trivial (oddPrimorial 44) 2)

theorem upper_46_558 : Upper (oddPrimorial 46) 558 205 :=
  upper_step 45 199 558 205 0
    (by decide) prime_45 upper_45_558 (lower_trivial (oddPrimorial 45) 2)

theorem upper_47_558 : Upper (oddPrimorial 47) 558 205 :=
  upper_step 46 211 558 205 0
    (by decide) prime_46 upper_46_558 (lower_trivial (oddPrimorial 46) 2)

theorem upper_48_558 : Upper (oddPrimorial 48) 558 205 :=
  upper_step 47 223 558 205 0
    (by decide) prime_47 upper_47_558 (lower_trivial (oddPrimorial 47) 2)

theorem upper_49_558 : Upper (oddPrimorial 49) 558 205 :=
  upper_step 48 227 558 205 0
    (by decide) prime_48 upper_48_558 (lower_trivial (oddPrimorial 48) 2)

theorem upper_50_558 : Upper (oddPrimorial 50) 558 205 :=
  upper_step 49 229 558 205 0
    (by decide) prime_49 upper_49_558 (lower_trivial (oddPrimorial 49) 2)

theorem upper_51_558 : Upper (oddPrimorial 51) 558 205 :=
  upper_step 50 233 558 205 0
    (by decide) prime_50 upper_50_558 (lower_trivial (oddPrimorial 50) 2)

theorem upper_52_558 : Upper (oddPrimorial 52) 558 205 :=
  upper_step 51 239 558 205 0
    (by decide) prime_51 upper_51_558 (lower_trivial (oddPrimorial 51) 2)

theorem upper_53_558 : Upper (oddPrimorial 53) 558 205 :=
  upper_step 52 241 558 205 0
    (by decide) prime_52 upper_52_558 (lower_trivial (oddPrimorial 52) 2)

theorem upper_54_558 : Upper (oddPrimorial 54) 558 205 :=
  upper_step 53 251 558 205 0
    (by decide) prime_53 upper_53_558 (lower_trivial (oddPrimorial 53) 2)

theorem upper_55_558 : Upper (oddPrimorial 55) 558 205 :=
  upper_step 54 257 558 205 0
    (by decide) prime_54 upper_54_558 (lower_trivial (oddPrimorial 54) 2)

theorem upper_56_558 : Upper (oddPrimorial 56) 558 205 :=
  upper_step 55 263 558 205 0
    (by decide) prime_55 upper_55_558 (lower_trivial (oddPrimorial 55) 2)

theorem upper_57_558 : Upper (oddPrimorial 57) 558 205 :=
  upper_step 56 269 558 205 0
    (by decide) prime_56 upper_56_558 (lower_trivial (oddPrimorial 56) 2)

theorem upper_58_558 : Upper (oddPrimorial 58) 558 205 :=
  upper_step 57 271 558 205 0
    (by decide) prime_57 upper_57_558 (lower_trivial (oddPrimorial 57) 2)

theorem upper_59_558 : Upper (oddPrimorial 59) 558 205 :=
  upper_step 58 277 558 205 0
    (by decide) prime_58 upper_58_558 (lower_trivial (oddPrimorial 58) 2)

theorem upper_60_558 : Upper (oddPrimorial 60) 558 205 :=
  upper_step 59 281 558 205 0
    (by decide) prime_59 upper_59_558 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_558 : Upper (oddPrimorial 61) 558 205 :=
  upper_step 60 283 558 205 0
    (by decide) prime_60 upper_60_558 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_558 : Upper (oddPrimorial 62) 558 205 :=
  upper_step 61 293 558 205 0
    (by decide) prime_61 upper_61_558 (lower_trivial (oddPrimorial 61) 1)

theorem upper_63_558 : Upper (oddPrimorial 63) 558 205 :=
  upper_step 62 307 558 205 0
    (by decide) prime_62 upper_62_558 (lower_trivial (oddPrimorial 62) 1)

theorem upper_64_558 : Upper (oddPrimorial 64) 558 205 :=
  upper_step 63 311 558 205 0
    (by decide) prime_63 upper_63_558 (lower_trivial (oddPrimorial 63) 1)

theorem upper_65_558 : Upper (oddPrimorial 65) 558 205 :=
  upper_step 64 313 558 205 0
    (by decide) prime_64 upper_64_558 (lower_trivial (oddPrimorial 64) 1)

theorem upper_66_558 : Upper (oddPrimorial 66) 558 205 :=
  upper_step 65 317 558 205 0
    (by decide) prime_65 upper_65_558 (lower_trivial (oddPrimorial 65) 1)

theorem upper_67_558 : Upper (oddPrimorial 67) 558 205 :=
  upper_step 66 331 558 205 0
    (by decide) prime_66 upper_66_558 (lower_trivial (oddPrimorial 66) 1)

theorem upper_68_558 : Upper (oddPrimorial 68) 558 205 :=
  upper_step 67 337 558 205 0
    (by decide) prime_67 upper_67_558 (lower_trivial (oddPrimorial 67) 1)

theorem upper_69_558 : Upper (oddPrimorial 69) 558 205 :=
  upper_step 68 347 558 205 0
    (by decide) prime_68 upper_68_558 (lower_trivial (oddPrimorial 68) 1)

theorem upper_70_558 : Upper (oddPrimorial 70) 558 205 :=
  upper_step 69 349 558 205 0
    (by decide) prime_69 upper_69_558 (lower_trivial (oddPrimorial 69) 1)

theorem upper_71_558 : Upper (oddPrimorial 71) 558 205 :=
  upper_step 70 353 558 205 0
    (by decide) prime_70 upper_70_558 (lower_trivial (oddPrimorial 70) 1)

theorem upper_72_558 : Upper (oddPrimorial 72) 558 205 :=
  upper_step 71 359 558 205 0
    (by decide) prime_71 upper_71_558 (lower_trivial (oddPrimorial 71) 1)

theorem upper_73_558 : Upper (oddPrimorial 73) 558 205 :=
  upper_step 72 367 558 205 0
    (by decide) prime_72 upper_72_558 (lower_trivial (oddPrimorial 72) 1)

theorem upper_74_558 : Upper (oddPrimorial 74) 558 205 :=
  upper_step 73 373 558 205 0
    (by decide) prime_73 upper_73_558 (lower_trivial (oddPrimorial 73) 1)

theorem upper_75_558 : Upper (oddPrimorial 75) 558 205 :=
  upper_step 74 379 558 205 0
    (by decide) prime_74 upper_74_558 (lower_trivial (oddPrimorial 74) 1)

theorem upper_76_558 : Upper (oddPrimorial 76) 558 205 :=
  upper_step 75 383 558 205 0
    (by decide) prime_75 upper_75_558 (lower_trivial (oddPrimorial 75) 1)

theorem upper_77_558 : Upper (oddPrimorial 77) 558 205 :=
  upper_step 76 389 558 205 0
    (by decide) prime_76 upper_76_558 (lower_trivial (oddPrimorial 76) 1)

theorem upper_78_558 : Upper (oddPrimorial 78) 558 205 :=
  upper_step 77 397 558 205 0
    (by decide) prime_77 upper_77_558 (lower_trivial (oddPrimorial 77) 1)

theorem upper_4_398 : Upper (oddPrimorial 4) 398 183 :=
  upper_base 398 39 wheel_upper_83

theorem upper_5_398 : Upper (oddPrimorial 5) 398 168 :=
  upper_step 4 11 398 183 15
    (by decide) prime_4 upper_4_398 lower_4_36

theorem upper_6_398 : Upper (oddPrimorial 6) 398 158 :=
  upper_step 5 13 398 168 10
    (by decide) prime_5 upper_5_398 lower_5_30

theorem upper_7_398 : Upper (oddPrimorial 7) 398 153 :=
  upper_step 6 17 398 158 5
    (by decide) prime_6 upper_6_398 lower_6_23

theorem upper_8_398 : Upper (oddPrimorial 8) 398 151 :=
  upper_step 7 19 398 153 2
    (by decide) prime_7 upper_7_398 lower_7_20

theorem upper_9_398 : Upper (oddPrimorial 9) 398 151 :=
  upper_step 8 23 398 151 0
    (by decide) prime_8 upper_8_398 (lower_trivial (oddPrimorial 8) 17)

theorem upper_10_398 : Upper (oddPrimorial 10) 398 151 :=
  upper_step 9 29 398 151 0
    (by decide) prime_9 upper_9_398 (lower_trivial (oddPrimorial 9) 13)

theorem upper_11_398 : Upper (oddPrimorial 11) 398 151 :=
  upper_step 10 31 398 151 0
    (by decide) prime_10 upper_10_398 (lower_trivial (oddPrimorial 10) 12)

theorem upper_12_398 : Upper (oddPrimorial 12) 398 151 :=
  upper_step 11 37 398 151 0
    (by decide) prime_11 upper_11_398 (lower_trivial (oddPrimorial 11) 10)

theorem upper_13_398 : Upper (oddPrimorial 13) 398 151 :=
  upper_step 12 41 398 151 0
    (by decide) prime_12 upper_12_398 (lower_trivial (oddPrimorial 12) 9)

theorem upper_14_398 : Upper (oddPrimorial 14) 398 151 :=
  upper_step 13 43 398 151 0
    (by decide) prime_13 upper_13_398 (lower_trivial (oddPrimorial 13) 9)

theorem upper_15_398 : Upper (oddPrimorial 15) 398 151 :=
  upper_step 14 47 398 151 0
    (by decide) prime_14 upper_14_398 (lower_trivial (oddPrimorial 14) 8)

theorem upper_16_398 : Upper (oddPrimorial 16) 398 151 :=
  upper_step 15 53 398 151 0
    (by decide) prime_15 upper_15_398 (lower_trivial (oddPrimorial 15) 7)

theorem upper_17_398 : Upper (oddPrimorial 17) 398 151 :=
  upper_step 16 59 398 151 0
    (by decide) prime_16 upper_16_398 (lower_trivial (oddPrimorial 16) 6)

theorem upper_18_398 : Upper (oddPrimorial 18) 398 151 :=
  upper_step 17 61 398 151 0
    (by decide) prime_17 upper_17_398 (lower_trivial (oddPrimorial 17) 6)

theorem upper_19_398 : Upper (oddPrimorial 19) 398 151 :=
  upper_step 18 67 398 151 0
    (by decide) prime_18 upper_18_398 (lower_trivial (oddPrimorial 18) 5)

theorem upper_20_398 : Upper (oddPrimorial 20) 398 151 :=
  upper_step 19 71 398 151 0
    (by decide) prime_19 upper_19_398 (lower_trivial (oddPrimorial 19) 5)

theorem upper_21_398 : Upper (oddPrimorial 21) 398 151 :=
  upper_step 20 73 398 151 0
    (by decide) prime_20 upper_20_398 (lower_trivial (oddPrimorial 20) 5)

theorem upper_22_398 : Upper (oddPrimorial 22) 398 151 :=
  upper_step 21 79 398 151 0
    (by decide) prime_21 upper_21_398 (lower_trivial (oddPrimorial 21) 5)

theorem upper_23_398 : Upper (oddPrimorial 23) 398 151 :=
  upper_step 22 83 398 151 0
    (by decide) prime_22 upper_22_398 (lower_trivial (oddPrimorial 22) 4)

theorem upper_24_398 : Upper (oddPrimorial 24) 398 151 :=
  upper_step 23 89 398 151 0
    (by decide) prime_23 upper_23_398 (lower_trivial (oddPrimorial 23) 4)

theorem upper_25_398 : Upper (oddPrimorial 25) 398 151 :=
  upper_step 24 97 398 151 0
    (by decide) prime_24 upper_24_398 (lower_trivial (oddPrimorial 24) 4)

theorem upper_26_398 : Upper (oddPrimorial 26) 398 151 :=
  upper_step 25 101 398 151 0
    (by decide) prime_25 upper_25_398 (lower_trivial (oddPrimorial 25) 3)

theorem upper_27_398 : Upper (oddPrimorial 27) 398 151 :=
  upper_step 26 103 398 151 0
    (by decide) prime_26 upper_26_398 (lower_trivial (oddPrimorial 26) 3)

theorem upper_28_398 : Upper (oddPrimorial 28) 398 151 :=
  upper_step 27 107 398 151 0
    (by decide) prime_27 upper_27_398 (lower_trivial (oddPrimorial 27) 3)

theorem upper_29_398 : Upper (oddPrimorial 29) 398 151 :=
  upper_step 28 109 398 151 0
    (by decide) prime_28 upper_28_398 (lower_trivial (oddPrimorial 28) 3)

theorem upper_30_398 : Upper (oddPrimorial 30) 398 151 :=
  upper_step 29 113 398 151 0
    (by decide) prime_29 upper_29_398 (lower_trivial (oddPrimorial 29) 3)

theorem upper_31_398 : Upper (oddPrimorial 31) 398 151 :=
  upper_step 30 127 398 151 0
    (by decide) prime_30 upper_30_398 (lower_trivial (oddPrimorial 30) 3)

theorem upper_32_398 : Upper (oddPrimorial 32) 398 151 :=
  upper_step 31 131 398 151 0
    (by decide) prime_31 upper_31_398 (lower_trivial (oddPrimorial 31) 3)

theorem upper_33_398 : Upper (oddPrimorial 33) 398 151 :=
  upper_step 32 137 398 151 0
    (by decide) prime_32 upper_32_398 (lower_trivial (oddPrimorial 32) 2)

theorem upper_34_398 : Upper (oddPrimorial 34) 398 151 :=
  upper_step 33 139 398 151 0
    (by decide) prime_33 upper_33_398 (lower_trivial (oddPrimorial 33) 2)

theorem upper_35_398 : Upper (oddPrimorial 35) 398 151 :=
  upper_step 34 149 398 151 0
    (by decide) prime_34 upper_34_398 (lower_trivial (oddPrimorial 34) 2)

theorem upper_36_398 : Upper (oddPrimorial 36) 398 151 :=
  upper_step 35 151 398 151 0
    (by decide) prime_35 upper_35_398 (lower_trivial (oddPrimorial 35) 2)

theorem upper_37_398 : Upper (oddPrimorial 37) 398 151 :=
  upper_step 36 157 398 151 0
    (by decide) prime_36 upper_36_398 (lower_trivial (oddPrimorial 36) 2)

theorem upper_38_398 : Upper (oddPrimorial 38) 398 151 :=
  upper_step 37 163 398 151 0
    (by decide) prime_37 upper_37_398 (lower_trivial (oddPrimorial 37) 2)

theorem upper_39_398 : Upper (oddPrimorial 39) 398 151 :=
  upper_step 38 167 398 151 0
    (by decide) prime_38 upper_38_398 (lower_trivial (oddPrimorial 38) 2)

theorem upper_40_398 : Upper (oddPrimorial 40) 398 151 :=
  upper_step 39 173 398 151 0
    (by decide) prime_39 upper_39_398 (lower_trivial (oddPrimorial 39) 2)

theorem upper_41_398 : Upper (oddPrimorial 41) 398 151 :=
  upper_step 40 179 398 151 0
    (by decide) prime_40 upper_40_398 (lower_trivial (oddPrimorial 40) 2)

theorem upper_42_398 : Upper (oddPrimorial 42) 398 151 :=
  upper_step 41 181 398 151 0
    (by decide) prime_41 upper_41_398 (lower_trivial (oddPrimorial 41) 2)

theorem upper_43_398 : Upper (oddPrimorial 43) 398 151 :=
  upper_step 42 191 398 151 0
    (by decide) prime_42 upper_42_398 (lower_trivial (oddPrimorial 42) 2)

theorem upper_44_398 : Upper (oddPrimorial 44) 398 151 :=
  upper_step 43 193 398 151 0
    (by decide) prime_43 upper_43_398 (lower_trivial (oddPrimorial 43) 2)

theorem upper_45_398 : Upper (oddPrimorial 45) 398 151 :=
  upper_step 44 197 398 151 0
    (by decide) prime_44 upper_44_398 (lower_trivial (oddPrimorial 44) 2)

theorem upper_46_398 : Upper (oddPrimorial 46) 398 151 :=
  upper_step 45 199 398 151 0
    (by decide) prime_45 upper_45_398 (lower_trivial (oddPrimorial 45) 2)

theorem upper_47_398 : Upper (oddPrimorial 47) 398 151 :=
  upper_step 46 211 398 151 0
    (by decide) prime_46 upper_46_398 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_398 : Upper (oddPrimorial 48) 398 151 :=
  upper_step 47 223 398 151 0
    (by decide) prime_47 upper_47_398 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_398 : Upper (oddPrimorial 49) 398 151 :=
  upper_step 48 227 398 151 0
    (by decide) prime_48 upper_48_398 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_398 : Upper (oddPrimorial 50) 398 151 :=
  upper_step 49 229 398 151 0
    (by decide) prime_49 upper_49_398 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_398 : Upper (oddPrimorial 51) 398 151 :=
  upper_step 50 233 398 151 0
    (by decide) prime_50 upper_50_398 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_398 : Upper (oddPrimorial 52) 398 151 :=
  upper_step 51 239 398 151 0
    (by decide) prime_51 upper_51_398 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_398 : Upper (oddPrimorial 53) 398 151 :=
  upper_step 52 241 398 151 0
    (by decide) prime_52 upper_52_398 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_398 : Upper (oddPrimorial 54) 398 151 :=
  upper_step 53 251 398 151 0
    (by decide) prime_53 upper_53_398 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_398 : Upper (oddPrimorial 55) 398 151 :=
  upper_step 54 257 398 151 0
    (by decide) prime_54 upper_54_398 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_398 : Upper (oddPrimorial 56) 398 151 :=
  upper_step 55 263 398 151 0
    (by decide) prime_55 upper_55_398 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_398 : Upper (oddPrimorial 57) 398 151 :=
  upper_step 56 269 398 151 0
    (by decide) prime_56 upper_56_398 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_398 : Upper (oddPrimorial 58) 398 151 :=
  upper_step 57 271 398 151 0
    (by decide) prime_57 upper_57_398 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_398 : Upper (oddPrimorial 59) 398 151 :=
  upper_step 58 277 398 151 0
    (by decide) prime_58 upper_58_398 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_398 : Upper (oddPrimorial 60) 398 151 :=
  upper_step 59 281 398 151 0
    (by decide) prime_59 upper_59_398 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_398 : Upper (oddPrimorial 61) 398 151 :=
  upper_step 60 283 398 151 0
    (by decide) prime_60 upper_60_398 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_398 : Upper (oddPrimorial 62) 398 151 :=
  upper_step 61 293 398 151 0
    (by decide) prime_61 upper_61_398 (lower_trivial (oddPrimorial 61) 1)

theorem upper_63_398 : Upper (oddPrimorial 63) 398 151 :=
  upper_step 62 307 398 151 0
    (by decide) prime_62 upper_62_398 (lower_trivial (oddPrimorial 62) 1)

theorem upper_64_398 : Upper (oddPrimorial 64) 398 151 :=
  upper_step 63 311 398 151 0
    (by decide) prime_63 upper_63_398 (lower_trivial (oddPrimorial 63) 1)

theorem upper_65_398 : Upper (oddPrimorial 65) 398 151 :=
  upper_step 64 313 398 151 0
    (by decide) prime_64 upper_64_398 (lower_trivial (oddPrimorial 64) 1)

theorem upper_66_398 : Upper (oddPrimorial 66) 398 151 :=
  upper_step 65 317 398 151 0
    (by decide) prime_65 upper_65_398 (lower_trivial (oddPrimorial 65) 1)

theorem upper_67_398 : Upper (oddPrimorial 67) 398 151 :=
  upper_step 66 331 398 151 0
    (by decide) prime_66 upper_66_398 (lower_trivial (oddPrimorial 66) 1)

theorem upper_68_398 : Upper (oddPrimorial 68) 398 151 :=
  upper_step 67 337 398 151 0
    (by decide) prime_67 upper_67_398 (lower_trivial (oddPrimorial 67) 1)

theorem upper_69_398 : Upper (oddPrimorial 69) 398 151 :=
  upper_step 68 347 398 151 0
    (by decide) prime_68 upper_68_398 (lower_trivial (oddPrimorial 68) 1)

theorem upper_70_398 : Upper (oddPrimorial 70) 398 151 :=
  upper_step 69 349 398 151 0
    (by decide) prime_69 upper_69_398 (lower_trivial (oddPrimorial 69) 1)

theorem upper_71_398 : Upper (oddPrimorial 71) 398 151 :=
  upper_step 70 353 398 151 0
    (by decide) prime_70 upper_70_398 (lower_trivial (oddPrimorial 70) 1)

theorem upper_72_398 : Upper (oddPrimorial 72) 398 151 :=
  upper_step 71 359 398 151 0
    (by decide) prime_71 upper_71_398 (lower_trivial (oddPrimorial 71) 1)

theorem upper_73_398 : Upper (oddPrimorial 73) 398 151 :=
  upper_step 72 367 398 151 0
    (by decide) prime_72 upper_72_398 (lower_trivial (oddPrimorial 72) 1)

theorem upper_74_398 : Upper (oddPrimorial 74) 398 151 :=
  upper_step 73 373 398 151 0
    (by decide) prime_73 upper_73_398 (lower_trivial (oddPrimorial 73) 1)

theorem upper_75_398 : Upper (oddPrimorial 75) 398 151 :=
  upper_step 74 379 398 151 0
    (by decide) prime_74 upper_74_398 (lower_trivial (oddPrimorial 74) 1)

theorem upper_76_398 : Upper (oddPrimorial 76) 398 151 :=
  upper_step 75 383 398 151 0
    (by decide) prime_75 upper_75_398 (lower_trivial (oddPrimorial 75) 1)

theorem upper_77_398 : Upper (oddPrimorial 77) 398 151 :=
  upper_step 76 389 398 151 0
    (by decide) prime_76 upper_76_398 (lower_trivial (oddPrimorial 76) 1)

theorem upper_78_398 : Upper (oddPrimorial 78) 398 151 :=
  upper_step 77 397 398 151 0
    (by decide) prime_77 upper_77_398 (lower_trivial (oddPrimorial 77) 1)

theorem upper_4_381 : Upper (oddPrimorial 4) 381 176 :=
  upper_base 381 32 wheel_upper_66

theorem upper_5_381 : Upper (oddPrimorial 5) 381 162 :=
  upper_step 4 11 381 176 14
    (by decide) prime_4 upper_4_381 lower_4_34

theorem upper_6_381 : Upper (oddPrimorial 6) 381 152 :=
  upper_step 5 13 381 162 10
    (by decide) prime_5 upper_5_381 lower_5_29

theorem upper_7_381 : Upper (oddPrimorial 7) 381 147 :=
  upper_step 6 17 381 152 5
    (by decide) prime_6 upper_6_381 lower_6_22

theorem upper_8_381 : Upper (oddPrimorial 8) 381 145 :=
  upper_step 7 19 381 147 2
    (by decide) prime_7 upper_7_381 lower_7_20

theorem upper_9_381 : Upper (oddPrimorial 9) 381 145 :=
  upper_step 8 23 381 145 0
    (by decide) prime_8 upper_8_381 (lower_trivial (oddPrimorial 8) 16)

theorem upper_10_381 : Upper (oddPrimorial 10) 381 145 :=
  upper_step 9 29 381 145 0
    (by decide) prime_9 upper_9_381 (lower_trivial (oddPrimorial 9) 13)

theorem upper_11_381 : Upper (oddPrimorial 11) 381 145 :=
  upper_step 10 31 381 145 0
    (by decide) prime_10 upper_10_381 (lower_trivial (oddPrimorial 10) 12)

theorem upper_12_381 : Upper (oddPrimorial 12) 381 145 :=
  upper_step 11 37 381 145 0
    (by decide) prime_11 upper_11_381 (lower_trivial (oddPrimorial 11) 10)

theorem upper_13_381 : Upper (oddPrimorial 13) 381 145 :=
  upper_step 12 41 381 145 0
    (by decide) prime_12 upper_12_381 (lower_trivial (oddPrimorial 12) 9)

theorem upper_14_381 : Upper (oddPrimorial 14) 381 145 :=
  upper_step 13 43 381 145 0
    (by decide) prime_13 upper_13_381 (lower_trivial (oddPrimorial 13) 8)

theorem upper_15_381 : Upper (oddPrimorial 15) 381 145 :=
  upper_step 14 47 381 145 0
    (by decide) prime_14 upper_14_381 (lower_trivial (oddPrimorial 14) 8)

theorem upper_16_381 : Upper (oddPrimorial 16) 381 145 :=
  upper_step 15 53 381 145 0
    (by decide) prime_15 upper_15_381 (lower_trivial (oddPrimorial 15) 7)

theorem upper_17_381 : Upper (oddPrimorial 17) 381 145 :=
  upper_step 16 59 381 145 0
    (by decide) prime_16 upper_16_381 (lower_trivial (oddPrimorial 16) 6)

theorem upper_18_381 : Upper (oddPrimorial 18) 381 145 :=
  upper_step 17 61 381 145 0
    (by decide) prime_17 upper_17_381 (lower_trivial (oddPrimorial 17) 6)

theorem upper_19_381 : Upper (oddPrimorial 19) 381 145 :=
  upper_step 18 67 381 145 0
    (by decide) prime_18 upper_18_381 (lower_trivial (oddPrimorial 18) 5)

theorem upper_20_381 : Upper (oddPrimorial 20) 381 145 :=
  upper_step 19 71 381 145 0
    (by decide) prime_19 upper_19_381 (lower_trivial (oddPrimorial 19) 5)

theorem upper_21_381 : Upper (oddPrimorial 21) 381 145 :=
  upper_step 20 73 381 145 0
    (by decide) prime_20 upper_20_381 (lower_trivial (oddPrimorial 20) 5)

theorem upper_22_381 : Upper (oddPrimorial 22) 381 145 :=
  upper_step 21 79 381 145 0
    (by decide) prime_21 upper_21_381 (lower_trivial (oddPrimorial 21) 4)

theorem upper_23_381 : Upper (oddPrimorial 23) 381 145 :=
  upper_step 22 83 381 145 0
    (by decide) prime_22 upper_22_381 (lower_trivial (oddPrimorial 22) 4)

theorem upper_24_381 : Upper (oddPrimorial 24) 381 145 :=
  upper_step 23 89 381 145 0
    (by decide) prime_23 upper_23_381 (lower_trivial (oddPrimorial 23) 4)

theorem upper_25_381 : Upper (oddPrimorial 25) 381 145 :=
  upper_step 24 97 381 145 0
    (by decide) prime_24 upper_24_381 (lower_trivial (oddPrimorial 24) 3)

theorem upper_26_381 : Upper (oddPrimorial 26) 381 145 :=
  upper_step 25 101 381 145 0
    (by decide) prime_25 upper_25_381 (lower_trivial (oddPrimorial 25) 3)

theorem upper_27_381 : Upper (oddPrimorial 27) 381 145 :=
  upper_step 26 103 381 145 0
    (by decide) prime_26 upper_26_381 (lower_trivial (oddPrimorial 26) 3)

theorem upper_28_381 : Upper (oddPrimorial 28) 381 145 :=
  upper_step 27 107 381 145 0
    (by decide) prime_27 upper_27_381 (lower_trivial (oddPrimorial 27) 3)

theorem upper_29_381 : Upper (oddPrimorial 29) 381 145 :=
  upper_step 28 109 381 145 0
    (by decide) prime_28 upper_28_381 (lower_trivial (oddPrimorial 28) 3)

theorem upper_30_381 : Upper (oddPrimorial 30) 381 145 :=
  upper_step 29 113 381 145 0
    (by decide) prime_29 upper_29_381 (lower_trivial (oddPrimorial 29) 3)

theorem upper_31_381 : Upper (oddPrimorial 31) 381 145 :=
  upper_step 30 127 381 145 0
    (by decide) prime_30 upper_30_381 (lower_trivial (oddPrimorial 30) 3)

theorem upper_32_381 : Upper (oddPrimorial 32) 381 145 :=
  upper_step 31 131 381 145 0
    (by decide) prime_31 upper_31_381 (lower_trivial (oddPrimorial 31) 2)

theorem upper_33_381 : Upper (oddPrimorial 33) 381 145 :=
  upper_step 32 137 381 145 0
    (by decide) prime_32 upper_32_381 (lower_trivial (oddPrimorial 32) 2)

theorem upper_34_381 : Upper (oddPrimorial 34) 381 145 :=
  upper_step 33 139 381 145 0
    (by decide) prime_33 upper_33_381 (lower_trivial (oddPrimorial 33) 2)

theorem upper_35_381 : Upper (oddPrimorial 35) 381 145 :=
  upper_step 34 149 381 145 0
    (by decide) prime_34 upper_34_381 (lower_trivial (oddPrimorial 34) 2)

theorem upper_36_381 : Upper (oddPrimorial 36) 381 145 :=
  upper_step 35 151 381 145 0
    (by decide) prime_35 upper_35_381 (lower_trivial (oddPrimorial 35) 2)

theorem upper_37_381 : Upper (oddPrimorial 37) 381 145 :=
  upper_step 36 157 381 145 0
    (by decide) prime_36 upper_36_381 (lower_trivial (oddPrimorial 36) 2)

theorem upper_38_381 : Upper (oddPrimorial 38) 381 145 :=
  upper_step 37 163 381 145 0
    (by decide) prime_37 upper_37_381 (lower_trivial (oddPrimorial 37) 2)

theorem upper_39_381 : Upper (oddPrimorial 39) 381 145 :=
  upper_step 38 167 381 145 0
    (by decide) prime_38 upper_38_381 (lower_trivial (oddPrimorial 38) 2)

theorem upper_40_381 : Upper (oddPrimorial 40) 381 145 :=
  upper_step 39 173 381 145 0
    (by decide) prime_39 upper_39_381 (lower_trivial (oddPrimorial 39) 2)

theorem upper_41_381 : Upper (oddPrimorial 41) 381 145 :=
  upper_step 40 179 381 145 0
    (by decide) prime_40 upper_40_381 (lower_trivial (oddPrimorial 40) 2)

theorem upper_42_381 : Upper (oddPrimorial 42) 381 145 :=
  upper_step 41 181 381 145 0
    (by decide) prime_41 upper_41_381 (lower_trivial (oddPrimorial 41) 2)

theorem upper_43_381 : Upper (oddPrimorial 43) 381 145 :=
  upper_step 42 191 381 145 0
    (by decide) prime_42 upper_42_381 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_381 : Upper (oddPrimorial 44) 381 145 :=
  upper_step 43 193 381 145 0
    (by decide) prime_43 upper_43_381 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_381 : Upper (oddPrimorial 45) 381 145 :=
  upper_step 44 197 381 145 0
    (by decide) prime_44 upper_44_381 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_381 : Upper (oddPrimorial 46) 381 145 :=
  upper_step 45 199 381 145 0
    (by decide) prime_45 upper_45_381 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_381 : Upper (oddPrimorial 47) 381 145 :=
  upper_step 46 211 381 145 0
    (by decide) prime_46 upper_46_381 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_381 : Upper (oddPrimorial 48) 381 145 :=
  upper_step 47 223 381 145 0
    (by decide) prime_47 upper_47_381 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_381 : Upper (oddPrimorial 49) 381 145 :=
  upper_step 48 227 381 145 0
    (by decide) prime_48 upper_48_381 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_381 : Upper (oddPrimorial 50) 381 145 :=
  upper_step 49 229 381 145 0
    (by decide) prime_49 upper_49_381 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_381 : Upper (oddPrimorial 51) 381 145 :=
  upper_step 50 233 381 145 0
    (by decide) prime_50 upper_50_381 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_381 : Upper (oddPrimorial 52) 381 145 :=
  upper_step 51 239 381 145 0
    (by decide) prime_51 upper_51_381 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_381 : Upper (oddPrimorial 53) 381 145 :=
  upper_step 52 241 381 145 0
    (by decide) prime_52 upper_52_381 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_381 : Upper (oddPrimorial 54) 381 145 :=
  upper_step 53 251 381 145 0
    (by decide) prime_53 upper_53_381 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_381 : Upper (oddPrimorial 55) 381 145 :=
  upper_step 54 257 381 145 0
    (by decide) prime_54 upper_54_381 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_381 : Upper (oddPrimorial 56) 381 145 :=
  upper_step 55 263 381 145 0
    (by decide) prime_55 upper_55_381 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_381 : Upper (oddPrimorial 57) 381 145 :=
  upper_step 56 269 381 145 0
    (by decide) prime_56 upper_56_381 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_381 : Upper (oddPrimorial 58) 381 145 :=
  upper_step 57 271 381 145 0
    (by decide) prime_57 upper_57_381 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_381 : Upper (oddPrimorial 59) 381 145 :=
  upper_step 58 277 381 145 0
    (by decide) prime_58 upper_58_381 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_381 : Upper (oddPrimorial 60) 381 145 :=
  upper_step 59 281 381 145 0
    (by decide) prime_59 upper_59_381 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_381 : Upper (oddPrimorial 61) 381 145 :=
  upper_step 60 283 381 145 0
    (by decide) prime_60 upper_60_381 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_381 : Upper (oddPrimorial 62) 381 145 :=
  upper_step 61 293 381 145 0
    (by decide) prime_61 upper_61_381 (lower_trivial (oddPrimorial 61) 1)

theorem upper_63_381 : Upper (oddPrimorial 63) 381 145 :=
  upper_step 62 307 381 145 0
    (by decide) prime_62 upper_62_381 (lower_trivial (oddPrimorial 62) 1)

theorem upper_64_381 : Upper (oddPrimorial 64) 381 145 :=
  upper_step 63 311 381 145 0
    (by decide) prime_63 upper_63_381 (lower_trivial (oddPrimorial 63) 1)

theorem upper_65_381 : Upper (oddPrimorial 65) 381 145 :=
  upper_step 64 313 381 145 0
    (by decide) prime_64 upper_64_381 (lower_trivial (oddPrimorial 64) 1)

theorem upper_66_381 : Upper (oddPrimorial 66) 381 145 :=
  upper_step 65 317 381 145 0
    (by decide) prime_65 upper_65_381 (lower_trivial (oddPrimorial 65) 1)

theorem upper_67_381 : Upper (oddPrimorial 67) 381 145 :=
  upper_step 66 331 381 145 0
    (by decide) prime_66 upper_66_381 (lower_trivial (oddPrimorial 66) 1)

theorem upper_68_381 : Upper (oddPrimorial 68) 381 145 :=
  upper_step 67 337 381 145 0
    (by decide) prime_67 upper_67_381 (lower_trivial (oddPrimorial 67) 1)

theorem upper_69_381 : Upper (oddPrimorial 69) 381 145 :=
  upper_step 68 347 381 145 0
    (by decide) prime_68 upper_68_381 (lower_trivial (oddPrimorial 68) 1)

theorem upper_70_381 : Upper (oddPrimorial 70) 381 145 :=
  upper_step 69 349 381 145 0
    (by decide) prime_69 upper_69_381 (lower_trivial (oddPrimorial 69) 1)

theorem upper_71_381 : Upper (oddPrimorial 71) 381 145 :=
  upper_step 70 353 381 145 0
    (by decide) prime_70 upper_70_381 (lower_trivial (oddPrimorial 70) 1)

theorem upper_72_381 : Upper (oddPrimorial 72) 381 145 :=
  upper_step 71 359 381 145 0
    (by decide) prime_71 upper_71_381 (lower_trivial (oddPrimorial 71) 1)

theorem upper_73_381 : Upper (oddPrimorial 73) 381 145 :=
  upper_step 72 367 381 145 0
    (by decide) prime_72 upper_72_381 (lower_trivial (oddPrimorial 72) 1)

theorem upper_74_381 : Upper (oddPrimorial 74) 381 145 :=
  upper_step 73 373 381 145 0
    (by decide) prime_73 upper_73_381 (lower_trivial (oddPrimorial 73) 1)

theorem upper_75_381 : Upper (oddPrimorial 75) 381 145 :=
  upper_step 74 379 381 145 0
    (by decide) prime_74 upper_74_381 (lower_trivial (oddPrimorial 74) 1)

theorem upper_4_590 : Upper (oddPrimorial 4) 590 271 :=
  upper_base 590 31 wheel_upper_65

theorem upper_5_590 : Upper (oddPrimorial 5) 590 249 :=
  upper_step 4 11 590 271 22
    (by decide) prime_4 upper_4_590 lower_4_53

theorem upper_6_590 : Upper (oddPrimorial 6) 590 234 :=
  upper_step 5 13 590 249 15
    (by decide) prime_5 upper_5_590 lower_5_45

theorem upper_7_590 : Upper (oddPrimorial 7) 590 225 :=
  upper_step 6 17 590 234 9
    (by decide) prime_6 upper_6_590 lower_6_34

theorem upper_8_590 : Upper (oddPrimorial 8) 590 219 :=
  upper_step 7 19 590 225 6
    (by decide) prime_7 upper_7_590 lower_7_31

theorem upper_9_590 : Upper (oddPrimorial 9) 590 217 :=
  upper_step 8 23 590 219 2
    (by decide) prime_8 upper_8_590 lower_8_25

theorem upper_10_590 : Upper (oddPrimorial 10) 590 217 :=
  upper_step 9 29 590 217 0
    (by decide) prime_9 upper_9_590 (lower_trivial (oddPrimorial 9) 20)

theorem upper_11_590 : Upper (oddPrimorial 11) 590 217 :=
  upper_step 10 31 590 217 0
    (by decide) prime_10 upper_10_590 (lower_trivial (oddPrimorial 10) 19)

theorem upper_12_590 : Upper (oddPrimorial 12) 590 217 :=
  upper_step 11 37 590 217 0
    (by decide) prime_11 upper_11_590 (lower_trivial (oddPrimorial 11) 15)

theorem upper_13_590 : Upper (oddPrimorial 13) 590 217 :=
  upper_step 12 41 590 217 0
    (by decide) prime_12 upper_12_590 (lower_trivial (oddPrimorial 12) 14)

theorem upper_14_590 : Upper (oddPrimorial 14) 590 217 :=
  upper_step 13 43 590 217 0
    (by decide) prime_13 upper_13_590 (lower_trivial (oddPrimorial 13) 13)

theorem upper_15_590 : Upper (oddPrimorial 15) 590 217 :=
  upper_step 14 47 590 217 0
    (by decide) prime_14 upper_14_590 (lower_trivial (oddPrimorial 14) 12)

theorem upper_16_590 : Upper (oddPrimorial 16) 590 217 :=
  upper_step 15 53 590 217 0
    (by decide) prime_15 upper_15_590 (lower_trivial (oddPrimorial 15) 11)

theorem upper_17_590 : Upper (oddPrimorial 17) 590 217 :=
  upper_step 16 59 590 217 0
    (by decide) prime_16 upper_16_590 (lower_trivial (oddPrimorial 16) 10)

theorem upper_18_590 : Upper (oddPrimorial 18) 590 217 :=
  upper_step 17 61 590 217 0
    (by decide) prime_17 upper_17_590 (lower_trivial (oddPrimorial 17) 9)

theorem upper_19_590 : Upper (oddPrimorial 19) 590 217 :=
  upper_step 18 67 590 217 0
    (by decide) prime_18 upper_18_590 (lower_trivial (oddPrimorial 18) 8)

theorem upper_20_590 : Upper (oddPrimorial 20) 590 217 :=
  upper_step 19 71 590 217 0
    (by decide) prime_19 upper_19_590 (lower_trivial (oddPrimorial 19) 8)

theorem upper_21_590 : Upper (oddPrimorial 21) 590 217 :=
  upper_step 20 73 590 217 0
    (by decide) prime_20 upper_20_590 (lower_trivial (oddPrimorial 20) 8)

theorem upper_22_590 : Upper (oddPrimorial 22) 590 217 :=
  upper_step 21 79 590 217 0
    (by decide) prime_21 upper_21_590 (lower_trivial (oddPrimorial 21) 7)

theorem upper_23_590 : Upper (oddPrimorial 23) 590 217 :=
  upper_step 22 83 590 217 0
    (by decide) prime_22 upper_22_590 (lower_trivial (oddPrimorial 22) 7)

theorem upper_24_590 : Upper (oddPrimorial 24) 590 217 :=
  upper_step 23 89 590 217 0
    (by decide) prime_23 upper_23_590 (lower_trivial (oddPrimorial 23) 6)

theorem upper_25_590 : Upper (oddPrimorial 25) 590 217 :=
  upper_step 24 97 590 217 0
    (by decide) prime_24 upper_24_590 (lower_trivial (oddPrimorial 24) 6)

theorem upper_26_590 : Upper (oddPrimorial 26) 590 217 :=
  upper_step 25 101 590 217 0
    (by decide) prime_25 upper_25_590 (lower_trivial (oddPrimorial 25) 5)

theorem upper_27_590 : Upper (oddPrimorial 27) 590 217 :=
  upper_step 26 103 590 217 0
    (by decide) prime_26 upper_26_590 (lower_trivial (oddPrimorial 26) 5)

theorem upper_28_590 : Upper (oddPrimorial 28) 590 217 :=
  upper_step 27 107 590 217 0
    (by decide) prime_27 upper_27_590 (lower_trivial (oddPrimorial 27) 5)

theorem upper_29_590 : Upper (oddPrimorial 29) 590 217 :=
  upper_step 28 109 590 217 0
    (by decide) prime_28 upper_28_590 (lower_trivial (oddPrimorial 28) 5)

theorem upper_30_590 : Upper (oddPrimorial 30) 590 217 :=
  upper_step 29 113 590 217 0
    (by decide) prime_29 upper_29_590 (lower_trivial (oddPrimorial 29) 5)

theorem upper_31_590 : Upper (oddPrimorial 31) 590 217 :=
  upper_step 30 127 590 217 0
    (by decide) prime_30 upper_30_590 (lower_trivial (oddPrimorial 30) 4)

theorem upper_32_590 : Upper (oddPrimorial 32) 590 217 :=
  upper_step 31 131 590 217 0
    (by decide) prime_31 upper_31_590 (lower_trivial (oddPrimorial 31) 4)

theorem upper_33_590 : Upper (oddPrimorial 33) 590 217 :=
  upper_step 32 137 590 217 0
    (by decide) prime_32 upper_32_590 (lower_trivial (oddPrimorial 32) 4)

theorem upper_34_590 : Upper (oddPrimorial 34) 590 217 :=
  upper_step 33 139 590 217 0
    (by decide) prime_33 upper_33_590 (lower_trivial (oddPrimorial 33) 4)

theorem upper_35_590 : Upper (oddPrimorial 35) 590 217 :=
  upper_step 34 149 590 217 0
    (by decide) prime_34 upper_34_590 (lower_trivial (oddPrimorial 34) 3)

theorem upper_36_590 : Upper (oddPrimorial 36) 590 217 :=
  upper_step 35 151 590 217 0
    (by decide) prime_35 upper_35_590 (lower_trivial (oddPrimorial 35) 3)

theorem upper_37_590 : Upper (oddPrimorial 37) 590 217 :=
  upper_step 36 157 590 217 0
    (by decide) prime_36 upper_36_590 (lower_trivial (oddPrimorial 36) 3)

theorem upper_38_590 : Upper (oddPrimorial 38) 590 217 :=
  upper_step 37 163 590 217 0
    (by decide) prime_37 upper_37_590 (lower_trivial (oddPrimorial 37) 3)

theorem upper_39_590 : Upper (oddPrimorial 39) 590 217 :=
  upper_step 38 167 590 217 0
    (by decide) prime_38 upper_38_590 (lower_trivial (oddPrimorial 38) 3)

theorem upper_40_590 : Upper (oddPrimorial 40) 590 217 :=
  upper_step 39 173 590 217 0
    (by decide) prime_39 upper_39_590 (lower_trivial (oddPrimorial 39) 3)

theorem upper_41_590 : Upper (oddPrimorial 41) 590 217 :=
  upper_step 40 179 590 217 0
    (by decide) prime_40 upper_40_590 (lower_trivial (oddPrimorial 40) 3)

theorem upper_42_590 : Upper (oddPrimorial 42) 590 217 :=
  upper_step 41 181 590 217 0
    (by decide) prime_41 upper_41_590 (lower_trivial (oddPrimorial 41) 3)

theorem upper_43_590 : Upper (oddPrimorial 43) 590 217 :=
  upper_step 42 191 590 217 0
    (by decide) prime_42 upper_42_590 (lower_trivial (oddPrimorial 42) 3)

theorem upper_44_590 : Upper (oddPrimorial 44) 590 217 :=
  upper_step 43 193 590 217 0
    (by decide) prime_43 upper_43_590 (lower_trivial (oddPrimorial 43) 3)

theorem upper_45_590 : Upper (oddPrimorial 45) 590 217 :=
  upper_step 44 197 590 217 0
    (by decide) prime_44 upper_44_590 (lower_trivial (oddPrimorial 44) 2)

theorem upper_46_590 : Upper (oddPrimorial 46) 590 217 :=
  upper_step 45 199 590 217 0
    (by decide) prime_45 upper_45_590 (lower_trivial (oddPrimorial 45) 2)

theorem upper_47_590 : Upper (oddPrimorial 47) 590 217 :=
  upper_step 46 211 590 217 0
    (by decide) prime_46 upper_46_590 (lower_trivial (oddPrimorial 46) 2)

theorem upper_48_590 : Upper (oddPrimorial 48) 590 217 :=
  upper_step 47 223 590 217 0
    (by decide) prime_47 upper_47_590 (lower_trivial (oddPrimorial 47) 2)

theorem upper_49_590 : Upper (oddPrimorial 49) 590 217 :=
  upper_step 48 227 590 217 0
    (by decide) prime_48 upper_48_590 (lower_trivial (oddPrimorial 48) 2)

theorem upper_50_590 : Upper (oddPrimorial 50) 590 217 :=
  upper_step 49 229 590 217 0
    (by decide) prime_49 upper_49_590 (lower_trivial (oddPrimorial 49) 2)

theorem upper_51_590 : Upper (oddPrimorial 51) 590 217 :=
  upper_step 50 233 590 217 0
    (by decide) prime_50 upper_50_590 (lower_trivial (oddPrimorial 50) 2)

theorem upper_52_590 : Upper (oddPrimorial 52) 590 217 :=
  upper_step 51 239 590 217 0
    (by decide) prime_51 upper_51_590 (lower_trivial (oddPrimorial 51) 2)

theorem upper_53_590 : Upper (oddPrimorial 53) 590 217 :=
  upper_step 52 241 590 217 0
    (by decide) prime_52 upper_52_590 (lower_trivial (oddPrimorial 52) 2)

theorem upper_54_590 : Upper (oddPrimorial 54) 590 217 :=
  upper_step 53 251 590 217 0
    (by decide) prime_53 upper_53_590 (lower_trivial (oddPrimorial 53) 2)

theorem upper_55_590 : Upper (oddPrimorial 55) 590 217 :=
  upper_step 54 257 590 217 0
    (by decide) prime_54 upper_54_590 (lower_trivial (oddPrimorial 54) 2)

theorem upper_56_590 : Upper (oddPrimorial 56) 590 217 :=
  upper_step 55 263 590 217 0
    (by decide) prime_55 upper_55_590 (lower_trivial (oddPrimorial 55) 2)

theorem upper_57_590 : Upper (oddPrimorial 57) 590 217 :=
  upper_step 56 269 590 217 0
    (by decide) prime_56 upper_56_590 (lower_trivial (oddPrimorial 56) 2)

theorem upper_58_590 : Upper (oddPrimorial 58) 590 217 :=
  upper_step 57 271 590 217 0
    (by decide) prime_57 upper_57_590 (lower_trivial (oddPrimorial 57) 2)

theorem upper_59_590 : Upper (oddPrimorial 59) 590 217 :=
  upper_step 58 277 590 217 0
    (by decide) prime_58 upper_58_590 (lower_trivial (oddPrimorial 58) 2)

theorem upper_60_590 : Upper (oddPrimorial 60) 590 217 :=
  upper_step 59 281 590 217 0
    (by decide) prime_59 upper_59_590 (lower_trivial (oddPrimorial 59) 2)

theorem upper_61_590 : Upper (oddPrimorial 61) 590 217 :=
  upper_step 60 283 590 217 0
    (by decide) prime_60 upper_60_590 (lower_trivial (oddPrimorial 60) 2)

theorem upper_62_590 : Upper (oddPrimorial 62) 590 217 :=
  upper_step 61 293 590 217 0
    (by decide) prime_61 upper_61_590 (lower_trivial (oddPrimorial 61) 2)

theorem upper_63_590 : Upper (oddPrimorial 63) 590 217 :=
  upper_step 62 307 590 217 0
    (by decide) prime_62 upper_62_590 (lower_trivial (oddPrimorial 62) 1)

theorem upper_64_590 : Upper (oddPrimorial 64) 590 217 :=
  upper_step 63 311 590 217 0
    (by decide) prime_63 upper_63_590 (lower_trivial (oddPrimorial 63) 1)

theorem upper_65_590 : Upper (oddPrimorial 65) 590 217 :=
  upper_step 64 313 590 217 0
    (by decide) prime_64 upper_64_590 (lower_trivial (oddPrimorial 64) 1)

theorem upper_66_590 : Upper (oddPrimorial 66) 590 217 :=
  upper_step 65 317 590 217 0
    (by decide) prime_65 upper_65_590 (lower_trivial (oddPrimorial 65) 1)

theorem upper_67_590 : Upper (oddPrimorial 67) 590 217 :=
  upper_step 66 331 590 217 0
    (by decide) prime_66 upper_66_590 (lower_trivial (oddPrimorial 66) 1)

theorem upper_68_590 : Upper (oddPrimorial 68) 590 217 :=
  upper_step 67 337 590 217 0
    (by decide) prime_67 upper_67_590 (lower_trivial (oddPrimorial 67) 1)

theorem upper_69_590 : Upper (oddPrimorial 69) 590 217 :=
  upper_step 68 347 590 217 0
    (by decide) prime_68 upper_68_590 (lower_trivial (oddPrimorial 68) 1)

theorem upper_70_590 : Upper (oddPrimorial 70) 590 217 :=
  upper_step 69 349 590 217 0
    (by decide) prime_69 upper_69_590 (lower_trivial (oddPrimorial 69) 1)

theorem upper_71_590 : Upper (oddPrimorial 71) 590 217 :=
  upper_step 70 353 590 217 0
    (by decide) prime_70 upper_70_590 (lower_trivial (oddPrimorial 70) 1)

theorem upper_72_590 : Upper (oddPrimorial 72) 590 217 :=
  upper_step 71 359 590 217 0
    (by decide) prime_71 upper_71_590 (lower_trivial (oddPrimorial 71) 1)

theorem upper_73_590 : Upper (oddPrimorial 73) 590 217 :=
  upper_step 72 367 590 217 0
    (by decide) prime_72 upper_72_590 (lower_trivial (oddPrimorial 72) 1)

theorem upper_74_590 : Upper (oddPrimorial 74) 590 217 :=
  upper_step 73 373 590 217 0
    (by decide) prime_73 upper_73_590 (lower_trivial (oddPrimorial 73) 1)

theorem upper_4_600 : Upper (oddPrimorial 4) 600 276 :=
  upper_base 600 36 wheel_upper_75

theorem upper_5_600 : Upper (oddPrimorial 5) 600 253 :=
  upper_step 4 11 600 276 23
    (by decide) prime_4 upper_4_600 lower_4_54

theorem upper_6_600 : Upper (oddPrimorial 6) 600 238 :=
  upper_step 5 13 600 253 15
    (by decide) prime_5 upper_5_600 lower_5_46

theorem upper_7_600 : Upper (oddPrimorial 7) 600 228 :=
  upper_step 6 17 600 238 10
    (by decide) prime_6 upper_6_600 lower_6_35

theorem upper_8_600 : Upper (oddPrimorial 8) 600 222 :=
  upper_step 7 19 600 228 6
    (by decide) prime_7 upper_7_600 lower_7_31

theorem upper_9_600 : Upper (oddPrimorial 9) 600 220 :=
  upper_step 8 23 600 222 2
    (by decide) prime_8 upper_8_600 lower_8_26

theorem upper_10_600 : Upper (oddPrimorial 10) 600 220 :=
  upper_step 9 29 600 220 0
    (by decide) prime_9 upper_9_600 (lower_trivial (oddPrimorial 9) 20)

theorem upper_11_600 : Upper (oddPrimorial 11) 600 220 :=
  upper_step 10 31 600 220 0
    (by decide) prime_10 upper_10_600 (lower_trivial (oddPrimorial 10) 19)

theorem upper_12_600 : Upper (oddPrimorial 12) 600 220 :=
  upper_step 11 37 600 220 0
    (by decide) prime_11 upper_11_600 (lower_trivial (oddPrimorial 11) 16)

theorem upper_13_600 : Upper (oddPrimorial 13) 600 220 :=
  upper_step 12 41 600 220 0
    (by decide) prime_12 upper_12_600 (lower_trivial (oddPrimorial 12) 14)

theorem upper_14_600 : Upper (oddPrimorial 14) 600 220 :=
  upper_step 13 43 600 220 0
    (by decide) prime_13 upper_13_600 (lower_trivial (oddPrimorial 13) 13)

theorem upper_15_600 : Upper (oddPrimorial 15) 600 220 :=
  upper_step 14 47 600 220 0
    (by decide) prime_14 upper_14_600 (lower_trivial (oddPrimorial 14) 12)

theorem upper_16_600 : Upper (oddPrimorial 16) 600 220 :=
  upper_step 15 53 600 220 0
    (by decide) prime_15 upper_15_600 (lower_trivial (oddPrimorial 15) 11)

theorem upper_17_600 : Upper (oddPrimorial 17) 600 220 :=
  upper_step 16 59 600 220 0
    (by decide) prime_16 upper_16_600 (lower_trivial (oddPrimorial 16) 10)

theorem upper_18_600 : Upper (oddPrimorial 18) 600 220 :=
  upper_step 17 61 600 220 0
    (by decide) prime_17 upper_17_600 (lower_trivial (oddPrimorial 17) 9)

theorem upper_19_600 : Upper (oddPrimorial 19) 600 220 :=
  upper_step 18 67 600 220 0
    (by decide) prime_18 upper_18_600 (lower_trivial (oddPrimorial 18) 8)

theorem upper_20_600 : Upper (oddPrimorial 20) 600 220 :=
  upper_step 19 71 600 220 0
    (by decide) prime_19 upper_19_600 (lower_trivial (oddPrimorial 19) 8)

theorem upper_21_600 : Upper (oddPrimorial 21) 600 220 :=
  upper_step 20 73 600 220 0
    (by decide) prime_20 upper_20_600 (lower_trivial (oddPrimorial 20) 8)

theorem upper_22_600 : Upper (oddPrimorial 22) 600 220 :=
  upper_step 21 79 600 220 0
    (by decide) prime_21 upper_21_600 (lower_trivial (oddPrimorial 21) 7)

theorem upper_23_600 : Upper (oddPrimorial 23) 600 220 :=
  upper_step 22 83 600 220 0
    (by decide) prime_22 upper_22_600 (lower_trivial (oddPrimorial 22) 7)

theorem upper_24_600 : Upper (oddPrimorial 24) 600 220 :=
  upper_step 23 89 600 220 0
    (by decide) prime_23 upper_23_600 (lower_trivial (oddPrimorial 23) 6)

theorem upper_25_600 : Upper (oddPrimorial 25) 600 220 :=
  upper_step 24 97 600 220 0
    (by decide) prime_24 upper_24_600 (lower_trivial (oddPrimorial 24) 6)

theorem upper_26_600 : Upper (oddPrimorial 26) 600 220 :=
  upper_step 25 101 600 220 0
    (by decide) prime_25 upper_25_600 (lower_trivial (oddPrimorial 25) 5)

theorem upper_27_600 : Upper (oddPrimorial 27) 600 220 :=
  upper_step 26 103 600 220 0
    (by decide) prime_26 upper_26_600 (lower_trivial (oddPrimorial 26) 5)

theorem upper_28_600 : Upper (oddPrimorial 28) 600 220 :=
  upper_step 27 107 600 220 0
    (by decide) prime_27 upper_27_600 (lower_trivial (oddPrimorial 27) 5)

theorem upper_29_600 : Upper (oddPrimorial 29) 600 220 :=
  upper_step 28 109 600 220 0
    (by decide) prime_28 upper_28_600 (lower_trivial (oddPrimorial 28) 5)

theorem upper_30_600 : Upper (oddPrimorial 30) 600 220 :=
  upper_step 29 113 600 220 0
    (by decide) prime_29 upper_29_600 (lower_trivial (oddPrimorial 29) 5)

theorem upper_31_600 : Upper (oddPrimorial 31) 600 220 :=
  upper_step 30 127 600 220 0
    (by decide) prime_30 upper_30_600 (lower_trivial (oddPrimorial 30) 4)

theorem upper_32_600 : Upper (oddPrimorial 32) 600 220 :=
  upper_step 31 131 600 220 0
    (by decide) prime_31 upper_31_600 (lower_trivial (oddPrimorial 31) 4)

theorem upper_33_600 : Upper (oddPrimorial 33) 600 220 :=
  upper_step 32 137 600 220 0
    (by decide) prime_32 upper_32_600 (lower_trivial (oddPrimorial 32) 4)

theorem upper_34_600 : Upper (oddPrimorial 34) 600 220 :=
  upper_step 33 139 600 220 0
    (by decide) prime_33 upper_33_600 (lower_trivial (oddPrimorial 33) 4)

theorem upper_35_600 : Upper (oddPrimorial 35) 600 220 :=
  upper_step 34 149 600 220 0
    (by decide) prime_34 upper_34_600 (lower_trivial (oddPrimorial 34) 4)

theorem upper_36_600 : Upper (oddPrimorial 36) 600 220 :=
  upper_step 35 151 600 220 0
    (by decide) prime_35 upper_35_600 (lower_trivial (oddPrimorial 35) 3)

theorem upper_37_600 : Upper (oddPrimorial 37) 600 220 :=
  upper_step 36 157 600 220 0
    (by decide) prime_36 upper_36_600 (lower_trivial (oddPrimorial 36) 3)

theorem upper_38_600 : Upper (oddPrimorial 38) 600 220 :=
  upper_step 37 163 600 220 0
    (by decide) prime_37 upper_37_600 (lower_trivial (oddPrimorial 37) 3)

theorem upper_39_600 : Upper (oddPrimorial 39) 600 220 :=
  upper_step 38 167 600 220 0
    (by decide) prime_38 upper_38_600 (lower_trivial (oddPrimorial 38) 3)

theorem upper_40_600 : Upper (oddPrimorial 40) 600 220 :=
  upper_step 39 173 600 220 0
    (by decide) prime_39 upper_39_600 (lower_trivial (oddPrimorial 39) 3)

theorem upper_41_600 : Upper (oddPrimorial 41) 600 220 :=
  upper_step 40 179 600 220 0
    (by decide) prime_40 upper_40_600 (lower_trivial (oddPrimorial 40) 3)

theorem upper_42_600 : Upper (oddPrimorial 42) 600 220 :=
  upper_step 41 181 600 220 0
    (by decide) prime_41 upper_41_600 (lower_trivial (oddPrimorial 41) 3)

theorem upper_43_600 : Upper (oddPrimorial 43) 600 220 :=
  upper_step 42 191 600 220 0
    (by decide) prime_42 upper_42_600 (lower_trivial (oddPrimorial 42) 3)

theorem upper_44_600 : Upper (oddPrimorial 44) 600 220 :=
  upper_step 43 193 600 220 0
    (by decide) prime_43 upper_43_600 (lower_trivial (oddPrimorial 43) 3)

theorem upper_45_600 : Upper (oddPrimorial 45) 600 220 :=
  upper_step 44 197 600 220 0
    (by decide) prime_44 upper_44_600 (lower_trivial (oddPrimorial 44) 3)

theorem upper_46_600 : Upper (oddPrimorial 46) 600 220 :=
  upper_step 45 199 600 220 0
    (by decide) prime_45 upper_45_600 (lower_trivial (oddPrimorial 45) 3)

theorem upper_47_600 : Upper (oddPrimorial 47) 600 220 :=
  upper_step 46 211 600 220 0
    (by decide) prime_46 upper_46_600 (lower_trivial (oddPrimorial 46) 2)

theorem upper_48_600 : Upper (oddPrimorial 48) 600 220 :=
  upper_step 47 223 600 220 0
    (by decide) prime_47 upper_47_600 (lower_trivial (oddPrimorial 47) 2)

theorem upper_49_600 : Upper (oddPrimorial 49) 600 220 :=
  upper_step 48 227 600 220 0
    (by decide) prime_48 upper_48_600 (lower_trivial (oddPrimorial 48) 2)

theorem upper_50_600 : Upper (oddPrimorial 50) 600 220 :=
  upper_step 49 229 600 220 0
    (by decide) prime_49 upper_49_600 (lower_trivial (oddPrimorial 49) 2)

theorem upper_51_600 : Upper (oddPrimorial 51) 600 220 :=
  upper_step 50 233 600 220 0
    (by decide) prime_50 upper_50_600 (lower_trivial (oddPrimorial 50) 2)

theorem upper_52_600 : Upper (oddPrimorial 52) 600 220 :=
  upper_step 51 239 600 220 0
    (by decide) prime_51 upper_51_600 (lower_trivial (oddPrimorial 51) 2)

theorem upper_53_600 : Upper (oddPrimorial 53) 600 220 :=
  upper_step 52 241 600 220 0
    (by decide) prime_52 upper_52_600 (lower_trivial (oddPrimorial 52) 2)

theorem upper_54_600 : Upper (oddPrimorial 54) 600 220 :=
  upper_step 53 251 600 220 0
    (by decide) prime_53 upper_53_600 (lower_trivial (oddPrimorial 53) 2)

theorem upper_55_600 : Upper (oddPrimorial 55) 600 220 :=
  upper_step 54 257 600 220 0
    (by decide) prime_54 upper_54_600 (lower_trivial (oddPrimorial 54) 2)

theorem upper_56_600 : Upper (oddPrimorial 56) 600 220 :=
  upper_step 55 263 600 220 0
    (by decide) prime_55 upper_55_600 (lower_trivial (oddPrimorial 55) 2)

theorem upper_57_600 : Upper (oddPrimorial 57) 600 220 :=
  upper_step 56 269 600 220 0
    (by decide) prime_56 upper_56_600 (lower_trivial (oddPrimorial 56) 2)

theorem upper_58_600 : Upper (oddPrimorial 58) 600 220 :=
  upper_step 57 271 600 220 0
    (by decide) prime_57 upper_57_600 (lower_trivial (oddPrimorial 57) 2)

theorem upper_59_600 : Upper (oddPrimorial 59) 600 220 :=
  upper_step 58 277 600 220 0
    (by decide) prime_58 upper_58_600 (lower_trivial (oddPrimorial 58) 2)

theorem upper_60_600 : Upper (oddPrimorial 60) 600 220 :=
  upper_step 59 281 600 220 0
    (by decide) prime_59 upper_59_600 (lower_trivial (oddPrimorial 59) 2)

theorem upper_61_600 : Upper (oddPrimorial 61) 600 220 :=
  upper_step 60 283 600 220 0
    (by decide) prime_60 upper_60_600 (lower_trivial (oddPrimorial 60) 2)

theorem upper_62_600 : Upper (oddPrimorial 62) 600 220 :=
  upper_step 61 293 600 220 0
    (by decide) prime_61 upper_61_600 (lower_trivial (oddPrimorial 61) 2)

theorem upper_63_600 : Upper (oddPrimorial 63) 600 220 :=
  upper_step 62 307 600 220 0
    (by decide) prime_62 upper_62_600 (lower_trivial (oddPrimorial 62) 1)

theorem upper_64_600 : Upper (oddPrimorial 64) 600 220 :=
  upper_step 63 311 600 220 0
    (by decide) prime_63 upper_63_600 (lower_trivial (oddPrimorial 63) 1)

theorem upper_65_600 : Upper (oddPrimorial 65) 600 220 :=
  upper_step 64 313 600 220 0
    (by decide) prime_64 upper_64_600 (lower_trivial (oddPrimorial 64) 1)

theorem upper_66_600 : Upper (oddPrimorial 66) 600 220 :=
  upper_step 65 317 600 220 0
    (by decide) prime_65 upper_65_600 (lower_trivial (oddPrimorial 65) 1)

theorem upper_67_600 : Upper (oddPrimorial 67) 600 220 :=
  upper_step 66 331 600 220 0
    (by decide) prime_66 upper_66_600 (lower_trivial (oddPrimorial 66) 1)

theorem upper_68_600 : Upper (oddPrimorial 68) 600 220 :=
  upper_step 67 337 600 220 0
    (by decide) prime_67 upper_67_600 (lower_trivial (oddPrimorial 67) 1)

theorem upper_69_600 : Upper (oddPrimorial 69) 600 220 :=
  upper_step 68 347 600 220 0
    (by decide) prime_68 upper_68_600 (lower_trivial (oddPrimorial 68) 1)

theorem upper_70_600 : Upper (oddPrimorial 70) 600 220 :=
  upper_step 69 349 600 220 0
    (by decide) prime_69 upper_69_600 (lower_trivial (oddPrimorial 69) 1)

theorem upper_71_600 : Upper (oddPrimorial 71) 600 220 :=
  upper_step 70 353 600 220 0
    (by decide) prime_70 upper_70_600 (lower_trivial (oddPrimorial 70) 1)

theorem upper_72_600 : Upper (oddPrimorial 72) 600 220 :=
  upper_step 71 359 600 220 0
    (by decide) prime_71 upper_71_600 (lower_trivial (oddPrimorial 71) 1)

theorem upper_73_600 : Upper (oddPrimorial 73) 600 220 :=
  upper_step 72 367 600 220 0
    (by decide) prime_72 upper_72_600 (lower_trivial (oddPrimorial 72) 1)

theorem upper_4_363 : Upper (oddPrimorial 4) 363 168 :=
  upper_base 363 24 wheel_upper_48

theorem upper_5_363 : Upper (oddPrimorial 5) 363 154 :=
  upper_step 4 11 363 168 14
    (by decide) prime_4 upper_4_363 lower_4_33

theorem upper_6_363 : Upper (oddPrimorial 6) 363 145 :=
  upper_step 5 13 363 154 9
    (by decide) prime_5 upper_5_363 lower_5_27

theorem upper_7_363 : Upper (oddPrimorial 7) 363 141 :=
  upper_step 6 17 363 145 4
    (by decide) prime_6 upper_6_363 lower_6_21

theorem upper_8_363 : Upper (oddPrimorial 8) 363 140 :=
  upper_step 7 19 363 141 1
    (by decide) prime_7 upper_7_363 lower_7_19

theorem upper_9_363 : Upper (oddPrimorial 9) 363 140 :=
  upper_step 8 23 363 140 0
    (by decide) prime_8 upper_8_363 (lower_trivial (oddPrimorial 8) 15)

theorem upper_10_363 : Upper (oddPrimorial 10) 363 140 :=
  upper_step 9 29 363 140 0
    (by decide) prime_9 upper_9_363 (lower_trivial (oddPrimorial 9) 12)

theorem upper_11_363 : Upper (oddPrimorial 11) 363 140 :=
  upper_step 10 31 363 140 0
    (by decide) prime_10 upper_10_363 (lower_trivial (oddPrimorial 10) 11)

theorem upper_12_363 : Upper (oddPrimorial 12) 363 140 :=
  upper_step 11 37 363 140 0
    (by decide) prime_11 upper_11_363 (lower_trivial (oddPrimorial 11) 9)

theorem upper_13_363 : Upper (oddPrimorial 13) 363 140 :=
  upper_step 12 41 363 140 0
    (by decide) prime_12 upper_12_363 (lower_trivial (oddPrimorial 12) 8)

theorem upper_14_363 : Upper (oddPrimorial 14) 363 140 :=
  upper_step 13 43 363 140 0
    (by decide) prime_13 upper_13_363 (lower_trivial (oddPrimorial 13) 8)

theorem upper_15_363 : Upper (oddPrimorial 15) 363 140 :=
  upper_step 14 47 363 140 0
    (by decide) prime_14 upper_14_363 (lower_trivial (oddPrimorial 14) 7)

theorem upper_16_363 : Upper (oddPrimorial 16) 363 140 :=
  upper_step 15 53 363 140 0
    (by decide) prime_15 upper_15_363 (lower_trivial (oddPrimorial 15) 6)

theorem upper_17_363 : Upper (oddPrimorial 17) 363 140 :=
  upper_step 16 59 363 140 0
    (by decide) prime_16 upper_16_363 (lower_trivial (oddPrimorial 16) 6)

theorem upper_18_363 : Upper (oddPrimorial 18) 363 140 :=
  upper_step 17 61 363 140 0
    (by decide) prime_17 upper_17_363 (lower_trivial (oddPrimorial 17) 5)

theorem upper_19_363 : Upper (oddPrimorial 19) 363 140 :=
  upper_step 18 67 363 140 0
    (by decide) prime_18 upper_18_363 (lower_trivial (oddPrimorial 18) 5)

theorem upper_20_363 : Upper (oddPrimorial 20) 363 140 :=
  upper_step 19 71 363 140 0
    (by decide) prime_19 upper_19_363 (lower_trivial (oddPrimorial 19) 5)

theorem upper_21_363 : Upper (oddPrimorial 21) 363 140 :=
  upper_step 20 73 363 140 0
    (by decide) prime_20 upper_20_363 (lower_trivial (oddPrimorial 20) 4)

theorem upper_22_363 : Upper (oddPrimorial 22) 363 140 :=
  upper_step 21 79 363 140 0
    (by decide) prime_21 upper_21_363 (lower_trivial (oddPrimorial 21) 4)

theorem upper_23_363 : Upper (oddPrimorial 23) 363 140 :=
  upper_step 22 83 363 140 0
    (by decide) prime_22 upper_22_363 (lower_trivial (oddPrimorial 22) 4)

theorem upper_24_363 : Upper (oddPrimorial 24) 363 140 :=
  upper_step 23 89 363 140 0
    (by decide) prime_23 upper_23_363 (lower_trivial (oddPrimorial 23) 4)

theorem upper_25_363 : Upper (oddPrimorial 25) 363 140 :=
  upper_step 24 97 363 140 0
    (by decide) prime_24 upper_24_363 (lower_trivial (oddPrimorial 24) 3)

theorem upper_26_363 : Upper (oddPrimorial 26) 363 140 :=
  upper_step 25 101 363 140 0
    (by decide) prime_25 upper_25_363 (lower_trivial (oddPrimorial 25) 3)

theorem upper_27_363 : Upper (oddPrimorial 27) 363 140 :=
  upper_step 26 103 363 140 0
    (by decide) prime_26 upper_26_363 (lower_trivial (oddPrimorial 26) 3)

theorem upper_28_363 : Upper (oddPrimorial 28) 363 140 :=
  upper_step 27 107 363 140 0
    (by decide) prime_27 upper_27_363 (lower_trivial (oddPrimorial 27) 3)

theorem upper_29_363 : Upper (oddPrimorial 29) 363 140 :=
  upper_step 28 109 363 140 0
    (by decide) prime_28 upper_28_363 (lower_trivial (oddPrimorial 28) 3)

theorem upper_30_363 : Upper (oddPrimorial 30) 363 140 :=
  upper_step 29 113 363 140 0
    (by decide) prime_29 upper_29_363 (lower_trivial (oddPrimorial 29) 3)

theorem upper_31_363 : Upper (oddPrimorial 31) 363 140 :=
  upper_step 30 127 363 140 0
    (by decide) prime_30 upper_30_363 (lower_trivial (oddPrimorial 30) 2)

theorem upper_32_363 : Upper (oddPrimorial 32) 363 140 :=
  upper_step 31 131 363 140 0
    (by decide) prime_31 upper_31_363 (lower_trivial (oddPrimorial 31) 2)

theorem upper_33_363 : Upper (oddPrimorial 33) 363 140 :=
  upper_step 32 137 363 140 0
    (by decide) prime_32 upper_32_363 (lower_trivial (oddPrimorial 32) 2)

theorem upper_34_363 : Upper (oddPrimorial 34) 363 140 :=
  upper_step 33 139 363 140 0
    (by decide) prime_33 upper_33_363 (lower_trivial (oddPrimorial 33) 2)

theorem upper_35_363 : Upper (oddPrimorial 35) 363 140 :=
  upper_step 34 149 363 140 0
    (by decide) prime_34 upper_34_363 (lower_trivial (oddPrimorial 34) 2)

theorem upper_36_363 : Upper (oddPrimorial 36) 363 140 :=
  upper_step 35 151 363 140 0
    (by decide) prime_35 upper_35_363 (lower_trivial (oddPrimorial 35) 2)

theorem upper_37_363 : Upper (oddPrimorial 37) 363 140 :=
  upper_step 36 157 363 140 0
    (by decide) prime_36 upper_36_363 (lower_trivial (oddPrimorial 36) 2)

theorem upper_38_363 : Upper (oddPrimorial 38) 363 140 :=
  upper_step 37 163 363 140 0
    (by decide) prime_37 upper_37_363 (lower_trivial (oddPrimorial 37) 2)

theorem upper_39_363 : Upper (oddPrimorial 39) 363 140 :=
  upper_step 38 167 363 140 0
    (by decide) prime_38 upper_38_363 (lower_trivial (oddPrimorial 38) 2)

theorem upper_40_363 : Upper (oddPrimorial 40) 363 140 :=
  upper_step 39 173 363 140 0
    (by decide) prime_39 upper_39_363 (lower_trivial (oddPrimorial 39) 2)

theorem upper_41_363 : Upper (oddPrimorial 41) 363 140 :=
  upper_step 40 179 363 140 0
    (by decide) prime_40 upper_40_363 (lower_trivial (oddPrimorial 40) 2)

theorem upper_42_363 : Upper (oddPrimorial 42) 363 140 :=
  upper_step 41 181 363 140 0
    (by decide) prime_41 upper_41_363 (lower_trivial (oddPrimorial 41) 2)

theorem upper_43_363 : Upper (oddPrimorial 43) 363 140 :=
  upper_step 42 191 363 140 0
    (by decide) prime_42 upper_42_363 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_363 : Upper (oddPrimorial 44) 363 140 :=
  upper_step 43 193 363 140 0
    (by decide) prime_43 upper_43_363 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_363 : Upper (oddPrimorial 45) 363 140 :=
  upper_step 44 197 363 140 0
    (by decide) prime_44 upper_44_363 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_363 : Upper (oddPrimorial 46) 363 140 :=
  upper_step 45 199 363 140 0
    (by decide) prime_45 upper_45_363 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_363 : Upper (oddPrimorial 47) 363 140 :=
  upper_step 46 211 363 140 0
    (by decide) prime_46 upper_46_363 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_363 : Upper (oddPrimorial 48) 363 140 :=
  upper_step 47 223 363 140 0
    (by decide) prime_47 upper_47_363 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_363 : Upper (oddPrimorial 49) 363 140 :=
  upper_step 48 227 363 140 0
    (by decide) prime_48 upper_48_363 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_363 : Upper (oddPrimorial 50) 363 140 :=
  upper_step 49 229 363 140 0
    (by decide) prime_49 upper_49_363 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_363 : Upper (oddPrimorial 51) 363 140 :=
  upper_step 50 233 363 140 0
    (by decide) prime_50 upper_50_363 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_363 : Upper (oddPrimorial 52) 363 140 :=
  upper_step 51 239 363 140 0
    (by decide) prime_51 upper_51_363 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_363 : Upper (oddPrimorial 53) 363 140 :=
  upper_step 52 241 363 140 0
    (by decide) prime_52 upper_52_363 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_363 : Upper (oddPrimorial 54) 363 140 :=
  upper_step 53 251 363 140 0
    (by decide) prime_53 upper_53_363 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_363 : Upper (oddPrimorial 55) 363 140 :=
  upper_step 54 257 363 140 0
    (by decide) prime_54 upper_54_363 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_363 : Upper (oddPrimorial 56) 363 140 :=
  upper_step 55 263 363 140 0
    (by decide) prime_55 upper_55_363 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_363 : Upper (oddPrimorial 57) 363 140 :=
  upper_step 56 269 363 140 0
    (by decide) prime_56 upper_56_363 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_363 : Upper (oddPrimorial 58) 363 140 :=
  upper_step 57 271 363 140 0
    (by decide) prime_57 upper_57_363 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_363 : Upper (oddPrimorial 59) 363 140 :=
  upper_step 58 277 363 140 0
    (by decide) prime_58 upper_58_363 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_363 : Upper (oddPrimorial 60) 363 140 :=
  upper_step 59 281 363 140 0
    (by decide) prime_59 upper_59_363 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_363 : Upper (oddPrimorial 61) 363 140 :=
  upper_step 60 283 363 140 0
    (by decide) prime_60 upper_60_363 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_363 : Upper (oddPrimorial 62) 363 140 :=
  upper_step 61 293 363 140 0
    (by decide) prime_61 upper_61_363 (lower_trivial (oddPrimorial 61) 1)

theorem upper_63_363 : Upper (oddPrimorial 63) 363 140 :=
  upper_step 62 307 363 140 0
    (by decide) prime_62 upper_62_363 (lower_trivial (oddPrimorial 62) 1)

theorem upper_64_363 : Upper (oddPrimorial 64) 363 140 :=
  upper_step 63 311 363 140 0
    (by decide) prime_63 upper_63_363 (lower_trivial (oddPrimorial 63) 1)

theorem upper_65_363 : Upper (oddPrimorial 65) 363 140 :=
  upper_step 64 313 363 140 0
    (by decide) prime_64 upper_64_363 (lower_trivial (oddPrimorial 64) 1)

theorem upper_66_363 : Upper (oddPrimorial 66) 363 140 :=
  upper_step 65 317 363 140 0
    (by decide) prime_65 upper_65_363 (lower_trivial (oddPrimorial 65) 1)

theorem upper_67_363 : Upper (oddPrimorial 67) 363 140 :=
  upper_step 66 331 363 140 0
    (by decide) prime_66 upper_66_363 (lower_trivial (oddPrimorial 66) 1)

theorem upper_68_363 : Upper (oddPrimorial 68) 363 140 :=
  upper_step 67 337 363 140 0
    (by decide) prime_67 upper_67_363 (lower_trivial (oddPrimorial 67) 1)

theorem upper_69_363 : Upper (oddPrimorial 69) 363 140 :=
  upper_step 68 347 363 140 0
    (by decide) prime_68 upper_68_363 (lower_trivial (oddPrimorial 68) 1)

theorem upper_70_363 : Upper (oddPrimorial 70) 363 140 :=
  upper_step 69 349 363 140 0
    (by decide) prime_69 upper_69_363 (lower_trivial (oddPrimorial 69) 1)

theorem upper_71_363 : Upper (oddPrimorial 71) 363 140 :=
  upper_step 70 353 363 140 0
    (by decide) prime_70 upper_70_363 (lower_trivial (oddPrimorial 70) 1)

theorem upper_72_363 : Upper (oddPrimorial 72) 363 140 :=
  upper_step 71 359 363 140 0
    (by decide) prime_71 upper_71_363 (lower_trivial (oddPrimorial 71) 1)

theorem upper_4_641 : Upper (oddPrimorial 4) 641 295 :=
  upper_base 641 7 wheel_upper_11

theorem upper_5_641 : Upper (oddPrimorial 5) 641 270 :=
  upper_step 4 11 641 295 25
    (by decide) prime_4 upper_4_641 lower_4_58

theorem upper_6_641 : Upper (oddPrimorial 6) 641 253 :=
  upper_step 5 13 641 270 17
    (by decide) prime_5 upper_5_641 lower_5_49

theorem upper_7_641 : Upper (oddPrimorial 7) 641 243 :=
  upper_step 6 17 641 253 10
    (by decide) prime_6 upper_6_641 lower_6_37

theorem upper_8_641 : Upper (oddPrimorial 8) 641 235 :=
  upper_step 7 19 641 243 8
    (by decide) prime_7 upper_7_641 lower_7_33

theorem upper_9_641 : Upper (oddPrimorial 9) 641 232 :=
  upper_step 8 23 641 235 3
    (by decide) prime_8 upper_8_641 lower_8_27

theorem upper_10_641 : Upper (oddPrimorial 10) 641 232 :=
  upper_step 9 29 641 232 0
    (by decide) prime_9 upper_9_641 (lower_trivial (oddPrimorial 9) 22)

theorem upper_11_641 : Upper (oddPrimorial 11) 641 232 :=
  upper_step 10 31 641 232 0
    (by decide) prime_10 upper_10_641 (lower_trivial (oddPrimorial 10) 20)

theorem upper_12_641 : Upper (oddPrimorial 12) 641 232 :=
  upper_step 11 37 641 232 0
    (by decide) prime_11 upper_11_641 (lower_trivial (oddPrimorial 11) 17)

theorem upper_13_641 : Upper (oddPrimorial 13) 641 232 :=
  upper_step 12 41 641 232 0
    (by decide) prime_12 upper_12_641 (lower_trivial (oddPrimorial 12) 15)

theorem upper_14_641 : Upper (oddPrimorial 14) 641 232 :=
  upper_step 13 43 641 232 0
    (by decide) prime_13 upper_13_641 (lower_trivial (oddPrimorial 13) 14)

theorem upper_15_641 : Upper (oddPrimorial 15) 641 232 :=
  upper_step 14 47 641 232 0
    (by decide) prime_14 upper_14_641 (lower_trivial (oddPrimorial 14) 13)

theorem upper_16_641 : Upper (oddPrimorial 16) 641 232 :=
  upper_step 15 53 641 232 0
    (by decide) prime_15 upper_15_641 (lower_trivial (oddPrimorial 15) 12)

theorem upper_17_641 : Upper (oddPrimorial 17) 641 232 :=
  upper_step 16 59 641 232 0
    (by decide) prime_16 upper_16_641 (lower_trivial (oddPrimorial 16) 10)

theorem upper_18_641 : Upper (oddPrimorial 18) 641 232 :=
  upper_step 17 61 641 232 0
    (by decide) prime_17 upper_17_641 (lower_trivial (oddPrimorial 17) 10)

theorem upper_19_641 : Upper (oddPrimorial 19) 641 232 :=
  upper_step 18 67 641 232 0
    (by decide) prime_18 upper_18_641 (lower_trivial (oddPrimorial 18) 9)

theorem upper_20_641 : Upper (oddPrimorial 20) 641 232 :=
  upper_step 19 71 641 232 0
    (by decide) prime_19 upper_19_641 (lower_trivial (oddPrimorial 19) 9)

theorem upper_21_641 : Upper (oddPrimorial 21) 641 232 :=
  upper_step 20 73 641 232 0
    (by decide) prime_20 upper_20_641 (lower_trivial (oddPrimorial 20) 8)

theorem upper_22_641 : Upper (oddPrimorial 22) 641 232 :=
  upper_step 21 79 641 232 0
    (by decide) prime_21 upper_21_641 (lower_trivial (oddPrimorial 21) 8)

theorem upper_23_641 : Upper (oddPrimorial 23) 641 232 :=
  upper_step 22 83 641 232 0
    (by decide) prime_22 upper_22_641 (lower_trivial (oddPrimorial 22) 7)

theorem upper_24_641 : Upper (oddPrimorial 24) 641 232 :=
  upper_step 23 89 641 232 0
    (by decide) prime_23 upper_23_641 (lower_trivial (oddPrimorial 23) 7)

theorem upper_25_641 : Upper (oddPrimorial 25) 641 232 :=
  upper_step 24 97 641 232 0
    (by decide) prime_24 upper_24_641 (lower_trivial (oddPrimorial 24) 6)

theorem upper_26_641 : Upper (oddPrimorial 26) 641 232 :=
  upper_step 25 101 641 232 0
    (by decide) prime_25 upper_25_641 (lower_trivial (oddPrimorial 25) 6)

theorem upper_27_641 : Upper (oddPrimorial 27) 641 232 :=
  upper_step 26 103 641 232 0
    (by decide) prime_26 upper_26_641 (lower_trivial (oddPrimorial 26) 6)

theorem upper_28_641 : Upper (oddPrimorial 28) 641 232 :=
  upper_step 27 107 641 232 0
    (by decide) prime_27 upper_27_641 (lower_trivial (oddPrimorial 27) 5)

theorem upper_29_641 : Upper (oddPrimorial 29) 641 232 :=
  upper_step 28 109 641 232 0
    (by decide) prime_28 upper_28_641 (lower_trivial (oddPrimorial 28) 5)

theorem upper_30_641 : Upper (oddPrimorial 30) 641 232 :=
  upper_step 29 113 641 232 0
    (by decide) prime_29 upper_29_641 (lower_trivial (oddPrimorial 29) 5)

theorem upper_31_641 : Upper (oddPrimorial 31) 641 232 :=
  upper_step 30 127 641 232 0
    (by decide) prime_30 upper_30_641 (lower_trivial (oddPrimorial 30) 5)

theorem upper_32_641 : Upper (oddPrimorial 32) 641 232 :=
  upper_step 31 131 641 232 0
    (by decide) prime_31 upper_31_641 (lower_trivial (oddPrimorial 31) 4)

theorem upper_33_641 : Upper (oddPrimorial 33) 641 232 :=
  upper_step 32 137 641 232 0
    (by decide) prime_32 upper_32_641 (lower_trivial (oddPrimorial 32) 4)

theorem upper_34_641 : Upper (oddPrimorial 34) 641 232 :=
  upper_step 33 139 641 232 0
    (by decide) prime_33 upper_33_641 (lower_trivial (oddPrimorial 33) 4)

theorem upper_35_641 : Upper (oddPrimorial 35) 641 232 :=
  upper_step 34 149 641 232 0
    (by decide) prime_34 upper_34_641 (lower_trivial (oddPrimorial 34) 4)

theorem upper_36_641 : Upper (oddPrimorial 36) 641 232 :=
  upper_step 35 151 641 232 0
    (by decide) prime_35 upper_35_641 (lower_trivial (oddPrimorial 35) 4)

theorem upper_37_641 : Upper (oddPrimorial 37) 641 232 :=
  upper_step 36 157 641 232 0
    (by decide) prime_36 upper_36_641 (lower_trivial (oddPrimorial 36) 4)

theorem upper_38_641 : Upper (oddPrimorial 38) 641 232 :=
  upper_step 37 163 641 232 0
    (by decide) prime_37 upper_37_641 (lower_trivial (oddPrimorial 37) 3)

theorem upper_39_641 : Upper (oddPrimorial 39) 641 232 :=
  upper_step 38 167 641 232 0
    (by decide) prime_38 upper_38_641 (lower_trivial (oddPrimorial 38) 3)

theorem upper_40_641 : Upper (oddPrimorial 40) 641 232 :=
  upper_step 39 173 641 232 0
    (by decide) prime_39 upper_39_641 (lower_trivial (oddPrimorial 39) 3)

theorem upper_41_641 : Upper (oddPrimorial 41) 641 232 :=
  upper_step 40 179 641 232 0
    (by decide) prime_40 upper_40_641 (lower_trivial (oddPrimorial 40) 3)

theorem upper_42_641 : Upper (oddPrimorial 42) 641 232 :=
  upper_step 41 181 641 232 0
    (by decide) prime_41 upper_41_641 (lower_trivial (oddPrimorial 41) 3)

theorem upper_43_641 : Upper (oddPrimorial 43) 641 232 :=
  upper_step 42 191 641 232 0
    (by decide) prime_42 upper_42_641 (lower_trivial (oddPrimorial 42) 3)

theorem upper_44_641 : Upper (oddPrimorial 44) 641 232 :=
  upper_step 43 193 641 232 0
    (by decide) prime_43 upper_43_641 (lower_trivial (oddPrimorial 43) 3)

theorem upper_45_641 : Upper (oddPrimorial 45) 641 232 :=
  upper_step 44 197 641 232 0
    (by decide) prime_44 upper_44_641 (lower_trivial (oddPrimorial 44) 3)

theorem upper_46_641 : Upper (oddPrimorial 46) 641 232 :=
  upper_step 45 199 641 232 0
    (by decide) prime_45 upper_45_641 (lower_trivial (oddPrimorial 45) 3)

theorem upper_47_641 : Upper (oddPrimorial 47) 641 232 :=
  upper_step 46 211 641 232 0
    (by decide) prime_46 upper_46_641 (lower_trivial (oddPrimorial 46) 3)

theorem upper_48_641 : Upper (oddPrimorial 48) 641 232 :=
  upper_step 47 223 641 232 0
    (by decide) prime_47 upper_47_641 (lower_trivial (oddPrimorial 47) 2)

theorem upper_49_641 : Upper (oddPrimorial 49) 641 232 :=
  upper_step 48 227 641 232 0
    (by decide) prime_48 upper_48_641 (lower_trivial (oddPrimorial 48) 2)

theorem upper_50_641 : Upper (oddPrimorial 50) 641 232 :=
  upper_step 49 229 641 232 0
    (by decide) prime_49 upper_49_641 (lower_trivial (oddPrimorial 49) 2)

theorem upper_51_641 : Upper (oddPrimorial 51) 641 232 :=
  upper_step 50 233 641 232 0
    (by decide) prime_50 upper_50_641 (lower_trivial (oddPrimorial 50) 2)

theorem upper_52_641 : Upper (oddPrimorial 52) 641 232 :=
  upper_step 51 239 641 232 0
    (by decide) prime_51 upper_51_641 (lower_trivial (oddPrimorial 51) 2)

theorem upper_53_641 : Upper (oddPrimorial 53) 641 232 :=
  upper_step 52 241 641 232 0
    (by decide) prime_52 upper_52_641 (lower_trivial (oddPrimorial 52) 2)

theorem upper_54_641 : Upper (oddPrimorial 54) 641 232 :=
  upper_step 53 251 641 232 0
    (by decide) prime_53 upper_53_641 (lower_trivial (oddPrimorial 53) 2)

theorem upper_55_641 : Upper (oddPrimorial 55) 641 232 :=
  upper_step 54 257 641 232 0
    (by decide) prime_54 upper_54_641 (lower_trivial (oddPrimorial 54) 2)

theorem upper_56_641 : Upper (oddPrimorial 56) 641 232 :=
  upper_step 55 263 641 232 0
    (by decide) prime_55 upper_55_641 (lower_trivial (oddPrimorial 55) 2)

theorem upper_57_641 : Upper (oddPrimorial 57) 641 232 :=
  upper_step 56 269 641 232 0
    (by decide) prime_56 upper_56_641 (lower_trivial (oddPrimorial 56) 2)

theorem upper_58_641 : Upper (oddPrimorial 58) 641 232 :=
  upper_step 57 271 641 232 0
    (by decide) prime_57 upper_57_641 (lower_trivial (oddPrimorial 57) 2)

theorem upper_59_641 : Upper (oddPrimorial 59) 641 232 :=
  upper_step 58 277 641 232 0
    (by decide) prime_58 upper_58_641 (lower_trivial (oddPrimorial 58) 2)

theorem upper_60_641 : Upper (oddPrimorial 60) 641 232 :=
  upper_step 59 281 641 232 0
    (by decide) prime_59 upper_59_641 (lower_trivial (oddPrimorial 59) 2)

theorem upper_61_641 : Upper (oddPrimorial 61) 641 232 :=
  upper_step 60 283 641 232 0
    (by decide) prime_60 upper_60_641 (lower_trivial (oddPrimorial 60) 2)

theorem upper_62_641 : Upper (oddPrimorial 62) 641 232 :=
  upper_step 61 293 641 232 0
    (by decide) prime_61 upper_61_641 (lower_trivial (oddPrimorial 61) 2)

theorem upper_63_641 : Upper (oddPrimorial 63) 641 232 :=
  upper_step 62 307 641 232 0
    (by decide) prime_62 upper_62_641 (lower_trivial (oddPrimorial 62) 2)

theorem upper_64_641 : Upper (oddPrimorial 64) 641 232 :=
  upper_step 63 311 641 232 0
    (by decide) prime_63 upper_63_641 (lower_trivial (oddPrimorial 63) 2)

theorem upper_65_641 : Upper (oddPrimorial 65) 641 232 :=
  upper_step 64 313 641 232 0
    (by decide) prime_64 upper_64_641 (lower_trivial (oddPrimorial 64) 2)

theorem upper_66_641 : Upper (oddPrimorial 66) 641 232 :=
  upper_step 65 317 641 232 0
    (by decide) prime_65 upper_65_641 (lower_trivial (oddPrimorial 65) 2)

theorem upper_67_641 : Upper (oddPrimorial 67) 641 232 :=
  upper_step 66 331 641 232 0
    (by decide) prime_66 upper_66_641 (lower_trivial (oddPrimorial 66) 1)

theorem upper_68_641 : Upper (oddPrimorial 68) 641 232 :=
  upper_step 67 337 641 232 0
    (by decide) prime_67 upper_67_641 (lower_trivial (oddPrimorial 67) 1)

theorem upper_69_641 : Upper (oddPrimorial 69) 641 232 :=
  upper_step 68 347 641 232 0
    (by decide) prime_68 upper_68_641 (lower_trivial (oddPrimorial 68) 1)

theorem lower_4_324 : Lower (oddPrimorial 4) 324 146 :=
  lower_base 324 2 wheel_lower_9

theorem lower_5_324 : Lower (oddPrimorial 5) 324 131 :=
  lower_step 4 11 324 146 15
    (by decide) prime_4 lower_4_324 upper_4_30

theorem upper_4_324 : Upper (oddPrimorial 4) 324 150 :=
  upper_base 324 6 wheel_upper_9

theorem upper_5_324 : Upper (oddPrimorial 5) 324 138 :=
  upper_step 4 11 324 150 12
    (by decide) prime_4 upper_4_324 lower_4_29

theorem upper_6_324 : Upper (oddPrimorial 6) 324 131 :=
  upper_step 5 13 324 138 7
    (by decide) prime_5 upper_5_324 lower_5_24

theorem upper_7_324 : Upper (oddPrimorial 7) 324 128 :=
  upper_step 6 17 324 131 3
    (by decide) prime_6 upper_6_324 lower_6_19

theorem upper_8_324 : Upper (oddPrimorial 8) 324 127 :=
  upper_step 7 19 324 128 1
    (by decide) prime_7 upper_7_324 lower_7_17

theorem upper_9_324 : Upper (oddPrimorial 9) 324 127 :=
  upper_step 8 23 324 127 0
    (by decide) prime_8 upper_8_324 (lower_trivial (oddPrimorial 8) 14)

theorem upper_10_324 : Upper (oddPrimorial 10) 324 127 :=
  upper_step 9 29 324 127 0
    (by decide) prime_9 upper_9_324 (lower_trivial (oddPrimorial 9) 11)

theorem upper_11_324 : Upper (oddPrimorial 11) 324 127 :=
  upper_step 10 31 324 127 0
    (by decide) prime_10 upper_10_324 (lower_trivial (oddPrimorial 10) 10)

theorem upper_12_324 : Upper (oddPrimorial 12) 324 127 :=
  upper_step 11 37 324 127 0
    (by decide) prime_11 upper_11_324 (lower_trivial (oddPrimorial 11) 8)

theorem upper_13_324 : Upper (oddPrimorial 13) 324 127 :=
  upper_step 12 41 324 127 0
    (by decide) prime_12 upper_12_324 (lower_trivial (oddPrimorial 12) 7)

theorem upper_14_324 : Upper (oddPrimorial 14) 324 127 :=
  upper_step 13 43 324 127 0
    (by decide) prime_13 upper_13_324 (lower_trivial (oddPrimorial 13) 7)

theorem upper_15_324 : Upper (oddPrimorial 15) 324 127 :=
  upper_step 14 47 324 127 0
    (by decide) prime_14 upper_14_324 (lower_trivial (oddPrimorial 14) 6)

theorem upper_16_324 : Upper (oddPrimorial 16) 324 127 :=
  upper_step 15 53 324 127 0
    (by decide) prime_15 upper_15_324 (lower_trivial (oddPrimorial 15) 6)

theorem upper_17_324 : Upper (oddPrimorial 17) 324 127 :=
  upper_step 16 59 324 127 0
    (by decide) prime_16 upper_16_324 (lower_trivial (oddPrimorial 16) 5)

theorem upper_18_324 : Upper (oddPrimorial 18) 324 127 :=
  upper_step 17 61 324 127 0
    (by decide) prime_17 upper_17_324 (lower_trivial (oddPrimorial 17) 5)

theorem upper_19_324 : Upper (oddPrimorial 19) 324 127 :=
  upper_step 18 67 324 127 0
    (by decide) prime_18 upper_18_324 (lower_trivial (oddPrimorial 18) 4)

theorem upper_20_324 : Upper (oddPrimorial 20) 324 127 :=
  upper_step 19 71 324 127 0
    (by decide) prime_19 upper_19_324 (lower_trivial (oddPrimorial 19) 4)

theorem upper_21_324 : Upper (oddPrimorial 21) 324 127 :=
  upper_step 20 73 324 127 0
    (by decide) prime_20 upper_20_324 (lower_trivial (oddPrimorial 20) 4)

theorem upper_22_324 : Upper (oddPrimorial 22) 324 127 :=
  upper_step 21 79 324 127 0
    (by decide) prime_21 upper_21_324 (lower_trivial (oddPrimorial 21) 4)

theorem upper_23_324 : Upper (oddPrimorial 23) 324 127 :=
  upper_step 22 83 324 127 0
    (by decide) prime_22 upper_22_324 (lower_trivial (oddPrimorial 22) 3)

theorem upper_24_324 : Upper (oddPrimorial 24) 324 127 :=
  upper_step 23 89 324 127 0
    (by decide) prime_23 upper_23_324 (lower_trivial (oddPrimorial 23) 3)

theorem upper_25_324 : Upper (oddPrimorial 25) 324 127 :=
  upper_step 24 97 324 127 0
    (by decide) prime_24 upper_24_324 (lower_trivial (oddPrimorial 24) 3)

theorem upper_26_324 : Upper (oddPrimorial 26) 324 127 :=
  upper_step 25 101 324 127 0
    (by decide) prime_25 upper_25_324 (lower_trivial (oddPrimorial 25) 3)

theorem upper_27_324 : Upper (oddPrimorial 27) 324 127 :=
  upper_step 26 103 324 127 0
    (by decide) prime_26 upper_26_324 (lower_trivial (oddPrimorial 26) 3)

theorem upper_28_324 : Upper (oddPrimorial 28) 324 127 :=
  upper_step 27 107 324 127 0
    (by decide) prime_27 upper_27_324 (lower_trivial (oddPrimorial 27) 3)

theorem upper_29_324 : Upper (oddPrimorial 29) 324 127 :=
  upper_step 28 109 324 127 0
    (by decide) prime_28 upper_28_324 (lower_trivial (oddPrimorial 28) 2)

theorem upper_30_324 : Upper (oddPrimorial 30) 324 127 :=
  upper_step 29 113 324 127 0
    (by decide) prime_29 upper_29_324 (lower_trivial (oddPrimorial 29) 2)

theorem upper_31_324 : Upper (oddPrimorial 31) 324 127 :=
  upper_step 30 127 324 127 0
    (by decide) prime_30 upper_30_324 (lower_trivial (oddPrimorial 30) 2)

theorem upper_32_324 : Upper (oddPrimorial 32) 324 127 :=
  upper_step 31 131 324 127 0
    (by decide) prime_31 upper_31_324 (lower_trivial (oddPrimorial 31) 2)

theorem upper_33_324 : Upper (oddPrimorial 33) 324 127 :=
  upper_step 32 137 324 127 0
    (by decide) prime_32 upper_32_324 (lower_trivial (oddPrimorial 32) 2)

theorem upper_34_324 : Upper (oddPrimorial 34) 324 127 :=
  upper_step 33 139 324 127 0
    (by decide) prime_33 upper_33_324 (lower_trivial (oddPrimorial 33) 2)

theorem upper_35_324 : Upper (oddPrimorial 35) 324 127 :=
  upper_step 34 149 324 127 0
    (by decide) prime_34 upper_34_324 (lower_trivial (oddPrimorial 34) 2)

theorem upper_36_324 : Upper (oddPrimorial 36) 324 127 :=
  upper_step 35 151 324 127 0
    (by decide) prime_35 upper_35_324 (lower_trivial (oddPrimorial 35) 2)

theorem upper_37_324 : Upper (oddPrimorial 37) 324 127 :=
  upper_step 36 157 324 127 0
    (by decide) prime_36 upper_36_324 (lower_trivial (oddPrimorial 36) 2)

theorem upper_38_324 : Upper (oddPrimorial 38) 324 127 :=
  upper_step 37 163 324 127 0
    (by decide) prime_37 upper_37_324 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_324 : Upper (oddPrimorial 39) 324 127 :=
  upper_step 38 167 324 127 0
    (by decide) prime_38 upper_38_324 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_324 : Upper (oddPrimorial 40) 324 127 :=
  upper_step 39 173 324 127 0
    (by decide) prime_39 upper_39_324 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_324 : Upper (oddPrimorial 41) 324 127 :=
  upper_step 40 179 324 127 0
    (by decide) prime_40 upper_40_324 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_324 : Upper (oddPrimorial 42) 324 127 :=
  upper_step 41 181 324 127 0
    (by decide) prime_41 upper_41_324 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_324 : Upper (oddPrimorial 43) 324 127 :=
  upper_step 42 191 324 127 0
    (by decide) prime_42 upper_42_324 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_324 : Upper (oddPrimorial 44) 324 127 :=
  upper_step 43 193 324 127 0
    (by decide) prime_43 upper_43_324 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_324 : Upper (oddPrimorial 45) 324 127 :=
  upper_step 44 197 324 127 0
    (by decide) prime_44 upper_44_324 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_324 : Upper (oddPrimorial 46) 324 127 :=
  upper_step 45 199 324 127 0
    (by decide) prime_45 upper_45_324 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_324 : Upper (oddPrimorial 47) 324 127 :=
  upper_step 46 211 324 127 0
    (by decide) prime_46 upper_46_324 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_324 : Upper (oddPrimorial 48) 324 127 :=
  upper_step 47 223 324 127 0
    (by decide) prime_47 upper_47_324 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_324 : Upper (oddPrimorial 49) 324 127 :=
  upper_step 48 227 324 127 0
    (by decide) prime_48 upper_48_324 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_324 : Upper (oddPrimorial 50) 324 127 :=
  upper_step 49 229 324 127 0
    (by decide) prime_49 upper_49_324 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_324 : Upper (oddPrimorial 51) 324 127 :=
  upper_step 50 233 324 127 0
    (by decide) prime_50 upper_50_324 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_324 : Upper (oddPrimorial 52) 324 127 :=
  upper_step 51 239 324 127 0
    (by decide) prime_51 upper_51_324 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_324 : Upper (oddPrimorial 53) 324 127 :=
  upper_step 52 241 324 127 0
    (by decide) prime_52 upper_52_324 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_324 : Upper (oddPrimorial 54) 324 127 :=
  upper_step 53 251 324 127 0
    (by decide) prime_53 upper_53_324 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_324 : Upper (oddPrimorial 55) 324 127 :=
  upper_step 54 257 324 127 0
    (by decide) prime_54 upper_54_324 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_324 : Upper (oddPrimorial 56) 324 127 :=
  upper_step 55 263 324 127 0
    (by decide) prime_55 upper_55_324 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_324 : Upper (oddPrimorial 57) 324 127 :=
  upper_step 56 269 324 127 0
    (by decide) prime_56 upper_56_324 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_324 : Upper (oddPrimorial 58) 324 127 :=
  upper_step 57 271 324 127 0
    (by decide) prime_57 upper_57_324 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_324 : Upper (oddPrimorial 59) 324 127 :=
  upper_step 58 277 324 127 0
    (by decide) prime_58 upper_58_324 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_324 : Upper (oddPrimorial 60) 324 127 :=
  upper_step 59 281 324 127 0
    (by decide) prime_59 upper_59_324 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_324 : Upper (oddPrimorial 61) 324 127 :=
  upper_step 60 283 324 127 0
    (by decide) prime_60 upper_60_324 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_324 : Upper (oddPrimorial 62) 324 127 :=
  upper_step 61 293 324 127 0
    (by decide) prime_61 upper_61_324 (lower_trivial (oddPrimorial 61) 1)

theorem upper_63_324 : Upper (oddPrimorial 63) 324 127 :=
  upper_step 62 307 324 127 0
    (by decide) prime_62 upper_62_324 (lower_trivial (oddPrimorial 62) 1)

theorem upper_64_324 : Upper (oddPrimorial 64) 324 127 :=
  upper_step 63 311 324 127 0
    (by decide) prime_63 upper_63_324 (lower_trivial (oddPrimorial 63) 1)

theorem upper_65_324 : Upper (oddPrimorial 65) 324 127 :=
  upper_step 64 313 324 127 0
    (by decide) prime_64 upper_64_324 (lower_trivial (oddPrimorial 64) 1)

theorem upper_66_324 : Upper (oddPrimorial 66) 324 127 :=
  upper_step 65 317 324 127 0
    (by decide) prime_65 upper_65_324 (lower_trivial (oddPrimorial 65) 1)

theorem upper_4_343 : Upper (oddPrimorial 4) 343 158 :=
  upper_base 343 14 wheel_upper_28

theorem upper_5_343 : Upper (oddPrimorial 5) 343 146 :=
  upper_step 4 11 343 158 12
    (by decide) prime_4 upper_4_343 lower_4_31

theorem upper_6_343 : Upper (oddPrimorial 6) 343 138 :=
  upper_step 5 13 343 146 8
    (by decide) prime_5 upper_5_343 lower_5_26

theorem upper_7_343 : Upper (oddPrimorial 7) 343 134 :=
  upper_step 6 17 343 138 4
    (by decide) prime_6 upper_6_343 lower_6_20

theorem upper_8_343 : Upper (oddPrimorial 8) 343 133 :=
  upper_step 7 19 343 134 1
    (by decide) prime_7 upper_7_343 lower_7_18

theorem upper_9_343 : Upper (oddPrimorial 9) 343 133 :=
  upper_step 8 23 343 133 0
    (by decide) prime_8 upper_8_343 (lower_trivial (oddPrimorial 8) 14)

theorem upper_10_343 : Upper (oddPrimorial 10) 343 133 :=
  upper_step 9 29 343 133 0
    (by decide) prime_9 upper_9_343 (lower_trivial (oddPrimorial 9) 11)

theorem upper_11_343 : Upper (oddPrimorial 11) 343 133 :=
  upper_step 10 31 343 133 0
    (by decide) prime_10 upper_10_343 (lower_trivial (oddPrimorial 10) 11)

theorem upper_12_343 : Upper (oddPrimorial 12) 343 133 :=
  upper_step 11 37 343 133 0
    (by decide) prime_11 upper_11_343 (lower_trivial (oddPrimorial 11) 9)

theorem upper_13_343 : Upper (oddPrimorial 13) 343 133 :=
  upper_step 12 41 343 133 0
    (by decide) prime_12 upper_12_343 (lower_trivial (oddPrimorial 12) 8)

theorem upper_14_343 : Upper (oddPrimorial 14) 343 133 :=
  upper_step 13 43 343 133 0
    (by decide) prime_13 upper_13_343 (lower_trivial (oddPrimorial 13) 7)

theorem upper_15_343 : Upper (oddPrimorial 15) 343 133 :=
  upper_step 14 47 343 133 0
    (by decide) prime_14 upper_14_343 (lower_trivial (oddPrimorial 14) 7)

theorem upper_16_343 : Upper (oddPrimorial 16) 343 133 :=
  upper_step 15 53 343 133 0
    (by decide) prime_15 upper_15_343 (lower_trivial (oddPrimorial 15) 6)

theorem upper_17_343 : Upper (oddPrimorial 17) 343 133 :=
  upper_step 16 59 343 133 0
    (by decide) prime_16 upper_16_343 (lower_trivial (oddPrimorial 16) 5)

theorem upper_18_343 : Upper (oddPrimorial 18) 343 133 :=
  upper_step 17 61 343 133 0
    (by decide) prime_17 upper_17_343 (lower_trivial (oddPrimorial 17) 5)

theorem upper_19_343 : Upper (oddPrimorial 19) 343 133 :=
  upper_step 18 67 343 133 0
    (by decide) prime_18 upper_18_343 (lower_trivial (oddPrimorial 18) 5)

theorem upper_20_343 : Upper (oddPrimorial 20) 343 133 :=
  upper_step 19 71 343 133 0
    (by decide) prime_19 upper_19_343 (lower_trivial (oddPrimorial 19) 4)

theorem upper_21_343 : Upper (oddPrimorial 21) 343 133 :=
  upper_step 20 73 343 133 0
    (by decide) prime_20 upper_20_343 (lower_trivial (oddPrimorial 20) 4)

theorem upper_22_343 : Upper (oddPrimorial 22) 343 133 :=
  upper_step 21 79 343 133 0
    (by decide) prime_21 upper_21_343 (lower_trivial (oddPrimorial 21) 4)

theorem upper_23_343 : Upper (oddPrimorial 23) 343 133 :=
  upper_step 22 83 343 133 0
    (by decide) prime_22 upper_22_343 (lower_trivial (oddPrimorial 22) 4)

theorem upper_24_343 : Upper (oddPrimorial 24) 343 133 :=
  upper_step 23 89 343 133 0
    (by decide) prime_23 upper_23_343 (lower_trivial (oddPrimorial 23) 3)

theorem upper_25_343 : Upper (oddPrimorial 25) 343 133 :=
  upper_step 24 97 343 133 0
    (by decide) prime_24 upper_24_343 (lower_trivial (oddPrimorial 24) 3)

theorem upper_26_343 : Upper (oddPrimorial 26) 343 133 :=
  upper_step 25 101 343 133 0
    (by decide) prime_25 upper_25_343 (lower_trivial (oddPrimorial 25) 3)

theorem upper_27_343 : Upper (oddPrimorial 27) 343 133 :=
  upper_step 26 103 343 133 0
    (by decide) prime_26 upper_26_343 (lower_trivial (oddPrimorial 26) 3)

theorem upper_28_343 : Upper (oddPrimorial 28) 343 133 :=
  upper_step 27 107 343 133 0
    (by decide) prime_27 upper_27_343 (lower_trivial (oddPrimorial 27) 3)

theorem upper_29_343 : Upper (oddPrimorial 29) 343 133 :=
  upper_step 28 109 343 133 0
    (by decide) prime_28 upper_28_343 (lower_trivial (oddPrimorial 28) 3)

theorem upper_30_343 : Upper (oddPrimorial 30) 343 133 :=
  upper_step 29 113 343 133 0
    (by decide) prime_29 upper_29_343 (lower_trivial (oddPrimorial 29) 3)

theorem upper_31_343 : Upper (oddPrimorial 31) 343 133 :=
  upper_step 30 127 343 133 0
    (by decide) prime_30 upper_30_343 (lower_trivial (oddPrimorial 30) 2)

theorem upper_32_343 : Upper (oddPrimorial 32) 343 133 :=
  upper_step 31 131 343 133 0
    (by decide) prime_31 upper_31_343 (lower_trivial (oddPrimorial 31) 2)

theorem upper_33_343 : Upper (oddPrimorial 33) 343 133 :=
  upper_step 32 137 343 133 0
    (by decide) prime_32 upper_32_343 (lower_trivial (oddPrimorial 32) 2)

theorem upper_34_343 : Upper (oddPrimorial 34) 343 133 :=
  upper_step 33 139 343 133 0
    (by decide) prime_33 upper_33_343 (lower_trivial (oddPrimorial 33) 2)

theorem upper_35_343 : Upper (oddPrimorial 35) 343 133 :=
  upper_step 34 149 343 133 0
    (by decide) prime_34 upper_34_343 (lower_trivial (oddPrimorial 34) 2)

theorem upper_36_343 : Upper (oddPrimorial 36) 343 133 :=
  upper_step 35 151 343 133 0
    (by decide) prime_35 upper_35_343 (lower_trivial (oddPrimorial 35) 2)

theorem upper_37_343 : Upper (oddPrimorial 37) 343 133 :=
  upper_step 36 157 343 133 0
    (by decide) prime_36 upper_36_343 (lower_trivial (oddPrimorial 36) 2)

theorem upper_38_343 : Upper (oddPrimorial 38) 343 133 :=
  upper_step 37 163 343 133 0
    (by decide) prime_37 upper_37_343 (lower_trivial (oddPrimorial 37) 2)

theorem upper_39_343 : Upper (oddPrimorial 39) 343 133 :=
  upper_step 38 167 343 133 0
    (by decide) prime_38 upper_38_343 (lower_trivial (oddPrimorial 38) 2)

theorem upper_40_343 : Upper (oddPrimorial 40) 343 133 :=
  upper_step 39 173 343 133 0
    (by decide) prime_39 upper_39_343 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_343 : Upper (oddPrimorial 41) 343 133 :=
  upper_step 40 179 343 133 0
    (by decide) prime_40 upper_40_343 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_343 : Upper (oddPrimorial 42) 343 133 :=
  upper_step 41 181 343 133 0
    (by decide) prime_41 upper_41_343 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_343 : Upper (oddPrimorial 43) 343 133 :=
  upper_step 42 191 343 133 0
    (by decide) prime_42 upper_42_343 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_343 : Upper (oddPrimorial 44) 343 133 :=
  upper_step 43 193 343 133 0
    (by decide) prime_43 upper_43_343 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_343 : Upper (oddPrimorial 45) 343 133 :=
  upper_step 44 197 343 133 0
    (by decide) prime_44 upper_44_343 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_343 : Upper (oddPrimorial 46) 343 133 :=
  upper_step 45 199 343 133 0
    (by decide) prime_45 upper_45_343 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_343 : Upper (oddPrimorial 47) 343 133 :=
  upper_step 46 211 343 133 0
    (by decide) prime_46 upper_46_343 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_343 : Upper (oddPrimorial 48) 343 133 :=
  upper_step 47 223 343 133 0
    (by decide) prime_47 upper_47_343 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_343 : Upper (oddPrimorial 49) 343 133 :=
  upper_step 48 227 343 133 0
    (by decide) prime_48 upper_48_343 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_343 : Upper (oddPrimorial 50) 343 133 :=
  upper_step 49 229 343 133 0
    (by decide) prime_49 upper_49_343 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_343 : Upper (oddPrimorial 51) 343 133 :=
  upper_step 50 233 343 133 0
    (by decide) prime_50 upper_50_343 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_343 : Upper (oddPrimorial 52) 343 133 :=
  upper_step 51 239 343 133 0
    (by decide) prime_51 upper_51_343 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_343 : Upper (oddPrimorial 53) 343 133 :=
  upper_step 52 241 343 133 0
    (by decide) prime_52 upper_52_343 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_343 : Upper (oddPrimorial 54) 343 133 :=
  upper_step 53 251 343 133 0
    (by decide) prime_53 upper_53_343 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_343 : Upper (oddPrimorial 55) 343 133 :=
  upper_step 54 257 343 133 0
    (by decide) prime_54 upper_54_343 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_343 : Upper (oddPrimorial 56) 343 133 :=
  upper_step 55 263 343 133 0
    (by decide) prime_55 upper_55_343 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_343 : Upper (oddPrimorial 57) 343 133 :=
  upper_step 56 269 343 133 0
    (by decide) prime_56 upper_56_343 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_343 : Upper (oddPrimorial 58) 343 133 :=
  upper_step 57 271 343 133 0
    (by decide) prime_57 upper_57_343 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_343 : Upper (oddPrimorial 59) 343 133 :=
  upper_step 58 277 343 133 0
    (by decide) prime_58 upper_58_343 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_343 : Upper (oddPrimorial 60) 343 133 :=
  upper_step 59 281 343 133 0
    (by decide) prime_59 upper_59_343 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_343 : Upper (oddPrimorial 61) 343 133 :=
  upper_step 60 283 343 133 0
    (by decide) prime_60 upper_60_343 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_343 : Upper (oddPrimorial 62) 343 133 :=
  upper_step 61 293 343 133 0
    (by decide) prime_61 upper_61_343 (lower_trivial (oddPrimorial 61) 1)

theorem upper_63_343 : Upper (oddPrimorial 63) 343 133 :=
  upper_step 62 307 343 133 0
    (by decide) prime_62 upper_62_343 (lower_trivial (oddPrimorial 62) 1)

theorem upper_64_343 : Upper (oddPrimorial 64) 343 133 :=
  upper_step 63 311 343 133 0
    (by decide) prime_63 upper_63_343 (lower_trivial (oddPrimorial 63) 1)

theorem upper_65_343 : Upper (oddPrimorial 65) 343 133 :=
  upper_step 64 313 343 133 0
    (by decide) prime_64 upper_64_343 (lower_trivial (oddPrimorial 64) 1)

theorem upper_66_343 : Upper (oddPrimorial 66) 343 133 :=
  upper_step 65 317 343 133 0
    (by decide) prime_65 upper_65_343 (lower_trivial (oddPrimorial 65) 1)

theorem upper_67_343 : Upper (oddPrimorial 67) 343 133 :=
  upper_step 66 331 343 133 0
    (by decide) prime_66 upper_66_343 (lower_trivial (oddPrimorial 66) 1)

theorem upper_68_343 : Upper (oddPrimorial 68) 343 133 :=
  upper_step 67 337 343 133 0
    (by decide) prime_67 upper_67_343 (lower_trivial (oddPrimorial 67) 1)

theorem upper_4_676 : Upper (oddPrimorial 4) 676 311 :=
  upper_base 676 23 wheel_upper_46

theorem upper_5_676 : Upper (oddPrimorial 5) 676 285 :=
  upper_step 4 11 676 311 26
    (by decide) prime_4 upper_4_676 lower_4_61

theorem upper_6_676 : Upper (oddPrimorial 6) 676 267 :=
  upper_step 5 13 676 285 18
    (by decide) prime_5 upper_5_676 lower_5_52

theorem upper_7_676 : Upper (oddPrimorial 7) 676 256 :=
  upper_step 6 17 676 267 11
    (by decide) prime_6 upper_6_676 lower_6_39

theorem upper_8_676 : Upper (oddPrimorial 8) 676 248 :=
  upper_step 7 19 676 256 8
    (by decide) prime_7 upper_7_676 lower_7_35

theorem upper_9_676 : Upper (oddPrimorial 9) 676 244 :=
  upper_step 8 23 676 248 4
    (by decide) prime_8 upper_8_676 lower_8_29

theorem upper_10_676 : Upper (oddPrimorial 10) 676 244 :=
  upper_step 9 29 676 244 0
    (by decide) prime_9 upper_9_676 (lower_trivial (oddPrimorial 9) 23)

theorem upper_11_676 : Upper (oddPrimorial 11) 676 244 :=
  upper_step 10 31 676 244 0
    (by decide) prime_10 upper_10_676 (lower_trivial (oddPrimorial 10) 21)

theorem upper_12_676 : Upper (oddPrimorial 12) 676 244 :=
  upper_step 11 37 676 244 0
    (by decide) prime_11 upper_11_676 (lower_trivial (oddPrimorial 11) 18)

theorem upper_13_676 : Upper (oddPrimorial 13) 676 244 :=
  upper_step 12 41 676 244 0
    (by decide) prime_12 upper_12_676 (lower_trivial (oddPrimorial 12) 16)

theorem upper_14_676 : Upper (oddPrimorial 14) 676 244 :=
  upper_step 13 43 676 244 0
    (by decide) prime_13 upper_13_676 (lower_trivial (oddPrimorial 13) 15)

theorem upper_15_676 : Upper (oddPrimorial 15) 676 244 :=
  upper_step 14 47 676 244 0
    (by decide) prime_14 upper_14_676 (lower_trivial (oddPrimorial 14) 14)

theorem upper_16_676 : Upper (oddPrimorial 16) 676 244 :=
  upper_step 15 53 676 244 0
    (by decide) prime_15 upper_15_676 (lower_trivial (oddPrimorial 15) 12)

theorem upper_17_676 : Upper (oddPrimorial 17) 676 244 :=
  upper_step 16 59 676 244 0
    (by decide) prime_16 upper_16_676 (lower_trivial (oddPrimorial 16) 11)

theorem upper_18_676 : Upper (oddPrimorial 18) 676 244 :=
  upper_step 17 61 676 244 0
    (by decide) prime_17 upper_17_676 (lower_trivial (oddPrimorial 17) 11)

theorem upper_19_676 : Upper (oddPrimorial 19) 676 244 :=
  upper_step 18 67 676 244 0
    (by decide) prime_18 upper_18_676 (lower_trivial (oddPrimorial 18) 10)

theorem upper_20_676 : Upper (oddPrimorial 20) 676 244 :=
  upper_step 19 71 676 244 0
    (by decide) prime_19 upper_19_676 (lower_trivial (oddPrimorial 19) 9)

theorem upper_21_676 : Upper (oddPrimorial 21) 676 244 :=
  upper_step 20 73 676 244 0
    (by decide) prime_20 upper_20_676 (lower_trivial (oddPrimorial 20) 9)

theorem upper_22_676 : Upper (oddPrimorial 22) 676 244 :=
  upper_step 21 79 676 244 0
    (by decide) prime_21 upper_21_676 (lower_trivial (oddPrimorial 21) 8)

theorem upper_23_676 : Upper (oddPrimorial 23) 676 244 :=
  upper_step 22 83 676 244 0
    (by decide) prime_22 upper_22_676 (lower_trivial (oddPrimorial 22) 8)

theorem upper_24_676 : Upper (oddPrimorial 24) 676 244 :=
  upper_step 23 89 676 244 0
    (by decide) prime_23 upper_23_676 (lower_trivial (oddPrimorial 23) 7)

theorem upper_25_676 : Upper (oddPrimorial 25) 676 244 :=
  upper_step 24 97 676 244 0
    (by decide) prime_24 upper_24_676 (lower_trivial (oddPrimorial 24) 6)

theorem upper_26_676 : Upper (oddPrimorial 26) 676 244 :=
  upper_step 25 101 676 244 0
    (by decide) prime_25 upper_25_676 (lower_trivial (oddPrimorial 25) 6)

theorem upper_27_676 : Upper (oddPrimorial 27) 676 244 :=
  upper_step 26 103 676 244 0
    (by decide) prime_26 upper_26_676 (lower_trivial (oddPrimorial 26) 6)

theorem upper_28_676 : Upper (oddPrimorial 28) 676 244 :=
  upper_step 27 107 676 244 0
    (by decide) prime_27 upper_27_676 (lower_trivial (oddPrimorial 27) 6)

theorem upper_29_676 : Upper (oddPrimorial 29) 676 244 :=
  upper_step 28 109 676 244 0
    (by decide) prime_28 upper_28_676 (lower_trivial (oddPrimorial 28) 6)

theorem upper_30_676 : Upper (oddPrimorial 30) 676 244 :=
  upper_step 29 113 676 244 0
    (by decide) prime_29 upper_29_676 (lower_trivial (oddPrimorial 29) 5)

theorem upper_31_676 : Upper (oddPrimorial 31) 676 244 :=
  upper_step 30 127 676 244 0
    (by decide) prime_30 upper_30_676 (lower_trivial (oddPrimorial 30) 5)

theorem upper_32_676 : Upper (oddPrimorial 32) 676 244 :=
  upper_step 31 131 676 244 0
    (by decide) prime_31 upper_31_676 (lower_trivial (oddPrimorial 31) 5)

theorem upper_33_676 : Upper (oddPrimorial 33) 676 244 :=
  upper_step 32 137 676 244 0
    (by decide) prime_32 upper_32_676 (lower_trivial (oddPrimorial 32) 4)

theorem upper_34_676 : Upper (oddPrimorial 34) 676 244 :=
  upper_step 33 139 676 244 0
    (by decide) prime_33 upper_33_676 (lower_trivial (oddPrimorial 33) 4)

theorem upper_35_676 : Upper (oddPrimorial 35) 676 244 :=
  upper_step 34 149 676 244 0
    (by decide) prime_34 upper_34_676 (lower_trivial (oddPrimorial 34) 4)

theorem upper_36_676 : Upper (oddPrimorial 36) 676 244 :=
  upper_step 35 151 676 244 0
    (by decide) prime_35 upper_35_676 (lower_trivial (oddPrimorial 35) 4)

theorem upper_37_676 : Upper (oddPrimorial 37) 676 244 :=
  upper_step 36 157 676 244 0
    (by decide) prime_36 upper_36_676 (lower_trivial (oddPrimorial 36) 4)

theorem upper_38_676 : Upper (oddPrimorial 38) 676 244 :=
  upper_step 37 163 676 244 0
    (by decide) prime_37 upper_37_676 (lower_trivial (oddPrimorial 37) 4)

theorem upper_39_676 : Upper (oddPrimorial 39) 676 244 :=
  upper_step 38 167 676 244 0
    (by decide) prime_38 upper_38_676 (lower_trivial (oddPrimorial 38) 4)

theorem upper_40_676 : Upper (oddPrimorial 40) 676 244 :=
  upper_step 39 173 676 244 0
    (by decide) prime_39 upper_39_676 (lower_trivial (oddPrimorial 39) 3)

theorem upper_41_676 : Upper (oddPrimorial 41) 676 244 :=
  upper_step 40 179 676 244 0
    (by decide) prime_40 upper_40_676 (lower_trivial (oddPrimorial 40) 3)

theorem upper_42_676 : Upper (oddPrimorial 42) 676 244 :=
  upper_step 41 181 676 244 0
    (by decide) prime_41 upper_41_676 (lower_trivial (oddPrimorial 41) 3)

theorem upper_43_676 : Upper (oddPrimorial 43) 676 244 :=
  upper_step 42 191 676 244 0
    (by decide) prime_42 upper_42_676 (lower_trivial (oddPrimorial 42) 3)

theorem upper_44_676 : Upper (oddPrimorial 44) 676 244 :=
  upper_step 43 193 676 244 0
    (by decide) prime_43 upper_43_676 (lower_trivial (oddPrimorial 43) 3)

theorem upper_45_676 : Upper (oddPrimorial 45) 676 244 :=
  upper_step 44 197 676 244 0
    (by decide) prime_44 upper_44_676 (lower_trivial (oddPrimorial 44) 3)

theorem upper_46_676 : Upper (oddPrimorial 46) 676 244 :=
  upper_step 45 199 676 244 0
    (by decide) prime_45 upper_45_676 (lower_trivial (oddPrimorial 45) 3)

theorem upper_47_676 : Upper (oddPrimorial 47) 676 244 :=
  upper_step 46 211 676 244 0
    (by decide) prime_46 upper_46_676 (lower_trivial (oddPrimorial 46) 3)

theorem upper_48_676 : Upper (oddPrimorial 48) 676 244 :=
  upper_step 47 223 676 244 0
    (by decide) prime_47 upper_47_676 (lower_trivial (oddPrimorial 47) 3)

theorem upper_49_676 : Upper (oddPrimorial 49) 676 244 :=
  upper_step 48 227 676 244 0
    (by decide) prime_48 upper_48_676 (lower_trivial (oddPrimorial 48) 2)

theorem upper_50_676 : Upper (oddPrimorial 50) 676 244 :=
  upper_step 49 229 676 244 0
    (by decide) prime_49 upper_49_676 (lower_trivial (oddPrimorial 49) 2)

theorem upper_51_676 : Upper (oddPrimorial 51) 676 244 :=
  upper_step 50 233 676 244 0
    (by decide) prime_50 upper_50_676 (lower_trivial (oddPrimorial 50) 2)

theorem upper_52_676 : Upper (oddPrimorial 52) 676 244 :=
  upper_step 51 239 676 244 0
    (by decide) prime_51 upper_51_676 (lower_trivial (oddPrimorial 51) 2)

theorem upper_53_676 : Upper (oddPrimorial 53) 676 244 :=
  upper_step 52 241 676 244 0
    (by decide) prime_52 upper_52_676 (lower_trivial (oddPrimorial 52) 2)

theorem upper_54_676 : Upper (oddPrimorial 54) 676 244 :=
  upper_step 53 251 676 244 0
    (by decide) prime_53 upper_53_676 (lower_trivial (oddPrimorial 53) 2)

theorem upper_55_676 : Upper (oddPrimorial 55) 676 244 :=
  upper_step 54 257 676 244 0
    (by decide) prime_54 upper_54_676 (lower_trivial (oddPrimorial 54) 2)

theorem upper_56_676 : Upper (oddPrimorial 56) 676 244 :=
  upper_step 55 263 676 244 0
    (by decide) prime_55 upper_55_676 (lower_trivial (oddPrimorial 55) 2)

theorem upper_57_676 : Upper (oddPrimorial 57) 676 244 :=
  upper_step 56 269 676 244 0
    (by decide) prime_56 upper_56_676 (lower_trivial (oddPrimorial 56) 2)

theorem upper_58_676 : Upper (oddPrimorial 58) 676 244 :=
  upper_step 57 271 676 244 0
    (by decide) prime_57 upper_57_676 (lower_trivial (oddPrimorial 57) 2)

theorem upper_59_676 : Upper (oddPrimorial 59) 676 244 :=
  upper_step 58 277 676 244 0
    (by decide) prime_58 upper_58_676 (lower_trivial (oddPrimorial 58) 2)

theorem upper_60_676 : Upper (oddPrimorial 60) 676 244 :=
  upper_step 59 281 676 244 0
    (by decide) prime_59 upper_59_676 (lower_trivial (oddPrimorial 59) 2)

theorem upper_61_676 : Upper (oddPrimorial 61) 676 244 :=
  upper_step 60 283 676 244 0
    (by decide) prime_60 upper_60_676 (lower_trivial (oddPrimorial 60) 2)

theorem upper_62_676 : Upper (oddPrimorial 62) 676 244 :=
  upper_step 61 293 676 244 0
    (by decide) prime_61 upper_61_676 (lower_trivial (oddPrimorial 61) 2)

theorem upper_63_676 : Upper (oddPrimorial 63) 676 244 :=
  upper_step 62 307 676 244 0
    (by decide) prime_62 upper_62_676 (lower_trivial (oddPrimorial 62) 2)

theorem upper_64_676 : Upper (oddPrimorial 64) 676 244 :=
  upper_step 63 311 676 244 0
    (by decide) prime_63 upper_63_676 (lower_trivial (oddPrimorial 63) 2)

theorem upper_65_676 : Upper (oddPrimorial 65) 676 244 :=
  upper_step 64 313 676 244 0
    (by decide) prime_64 upper_64_676 (lower_trivial (oddPrimorial 64) 2)

theorem upper_66_676 : Upper (oddPrimorial 66) 676 244 :=
  upper_step 65 317 676 244 0
    (by decide) prime_65 upper_65_676 (lower_trivial (oddPrimorial 65) 2)

theorem upper_4_706 : Upper (oddPrimorial 4) 706 324 :=
  upper_base 706 36 wheel_upper_76

theorem upper_5_706 : Upper (oddPrimorial 5) 706 296 :=
  upper_step 4 11 706 324 28
    (by decide) prime_4 upper_4_706 lower_4_64

theorem upper_6_706 : Upper (oddPrimorial 6) 706 277 :=
  upper_step 5 13 706 296 19
    (by decide) prime_5 upper_5_706 lower_5_54

theorem upper_7_706 : Upper (oddPrimorial 7) 706 266 :=
  upper_step 6 17 706 277 11
    (by decide) prime_6 upper_6_706 lower_6_41

theorem upper_8_706 : Upper (oddPrimorial 8) 706 258 :=
  upper_step 7 19 706 266 8
    (by decide) prime_7 upper_7_706 lower_7_37

theorem upper_9_706 : Upper (oddPrimorial 9) 706 254 :=
  upper_step 8 23 706 258 4
    (by decide) prime_8 upper_8_706 lower_8_30

theorem upper_10_706 : Upper (oddPrimorial 10) 706 254 :=
  upper_step 9 29 706 254 0
    (by decide) prime_9 upper_9_706 (lower_trivial (oddPrimorial 9) 24)

theorem upper_11_706 : Upper (oddPrimorial 11) 706 254 :=
  upper_step 10 31 706 254 0
    (by decide) prime_10 upper_10_706 (lower_trivial (oddPrimorial 10) 22)

theorem upper_12_706 : Upper (oddPrimorial 12) 706 254 :=
  upper_step 11 37 706 254 0
    (by decide) prime_11 upper_11_706 (lower_trivial (oddPrimorial 11) 19)

theorem upper_13_706 : Upper (oddPrimorial 13) 706 254 :=
  upper_step 12 41 706 254 0
    (by decide) prime_12 upper_12_706 (lower_trivial (oddPrimorial 12) 17)

theorem upper_14_706 : Upper (oddPrimorial 14) 706 254 :=
  upper_step 13 43 706 254 0
    (by decide) prime_13 upper_13_706 (lower_trivial (oddPrimorial 13) 16)

theorem upper_15_706 : Upper (oddPrimorial 15) 706 254 :=
  upper_step 14 47 706 254 0
    (by decide) prime_14 upper_14_706 (lower_trivial (oddPrimorial 14) 15)

theorem upper_16_706 : Upper (oddPrimorial 16) 706 254 :=
  upper_step 15 53 706 254 0
    (by decide) prime_15 upper_15_706 (lower_trivial (oddPrimorial 15) 13)

theorem upper_17_706 : Upper (oddPrimorial 17) 706 254 :=
  upper_step 16 59 706 254 0
    (by decide) prime_16 upper_16_706 (lower_trivial (oddPrimorial 16) 11)

theorem upper_18_706 : Upper (oddPrimorial 18) 706 254 :=
  upper_step 17 61 706 254 0
    (by decide) prime_17 upper_17_706 (lower_trivial (oddPrimorial 17) 11)

theorem upper_19_706 : Upper (oddPrimorial 19) 706 254 :=
  upper_step 18 67 706 254 0
    (by decide) prime_18 upper_18_706 (lower_trivial (oddPrimorial 18) 10)

theorem upper_20_706 : Upper (oddPrimorial 20) 706 254 :=
  upper_step 19 71 706 254 0
    (by decide) prime_19 upper_19_706 (lower_trivial (oddPrimorial 19) 9)

theorem upper_21_706 : Upper (oddPrimorial 21) 706 254 :=
  upper_step 20 73 706 254 0
    (by decide) prime_20 upper_20_706 (lower_trivial (oddPrimorial 20) 9)

theorem upper_22_706 : Upper (oddPrimorial 22) 706 254 :=
  upper_step 21 79 706 254 0
    (by decide) prime_21 upper_21_706 (lower_trivial (oddPrimorial 21) 8)

theorem upper_23_706 : Upper (oddPrimorial 23) 706 254 :=
  upper_step 22 83 706 254 0
    (by decide) prime_22 upper_22_706 (lower_trivial (oddPrimorial 22) 8)

theorem upper_24_706 : Upper (oddPrimorial 24) 706 254 :=
  upper_step 23 89 706 254 0
    (by decide) prime_23 upper_23_706 (lower_trivial (oddPrimorial 23) 7)

theorem upper_25_706 : Upper (oddPrimorial 25) 706 254 :=
  upper_step 24 97 706 254 0
    (by decide) prime_24 upper_24_706 (lower_trivial (oddPrimorial 24) 7)

theorem upper_26_706 : Upper (oddPrimorial 26) 706 254 :=
  upper_step 25 101 706 254 0
    (by decide) prime_25 upper_25_706 (lower_trivial (oddPrimorial 25) 6)

theorem upper_27_706 : Upper (oddPrimorial 27) 706 254 :=
  upper_step 26 103 706 254 0
    (by decide) prime_26 upper_26_706 (lower_trivial (oddPrimorial 26) 6)

theorem upper_28_706 : Upper (oddPrimorial 28) 706 254 :=
  upper_step 27 107 706 254 0
    (by decide) prime_27 upper_27_706 (lower_trivial (oddPrimorial 27) 6)

theorem upper_29_706 : Upper (oddPrimorial 29) 706 254 :=
  upper_step 28 109 706 254 0
    (by decide) prime_28 upper_28_706 (lower_trivial (oddPrimorial 28) 6)

theorem upper_30_706 : Upper (oddPrimorial 30) 706 254 :=
  upper_step 29 113 706 254 0
    (by decide) prime_29 upper_29_706 (lower_trivial (oddPrimorial 29) 6)

theorem upper_31_706 : Upper (oddPrimorial 31) 706 254 :=
  upper_step 30 127 706 254 0
    (by decide) prime_30 upper_30_706 (lower_trivial (oddPrimorial 30) 5)

theorem upper_32_706 : Upper (oddPrimorial 32) 706 254 :=
  upper_step 31 131 706 254 0
    (by decide) prime_31 upper_31_706 (lower_trivial (oddPrimorial 31) 5)

theorem upper_33_706 : Upper (oddPrimorial 33) 706 254 :=
  upper_step 32 137 706 254 0
    (by decide) prime_32 upper_32_706 (lower_trivial (oddPrimorial 32) 5)

theorem upper_34_706 : Upper (oddPrimorial 34) 706 254 :=
  upper_step 33 139 706 254 0
    (by decide) prime_33 upper_33_706 (lower_trivial (oddPrimorial 33) 5)

theorem upper_35_706 : Upper (oddPrimorial 35) 706 254 :=
  upper_step 34 149 706 254 0
    (by decide) prime_34 upper_34_706 (lower_trivial (oddPrimorial 34) 4)

theorem upper_36_706 : Upper (oddPrimorial 36) 706 254 :=
  upper_step 35 151 706 254 0
    (by decide) prime_35 upper_35_706 (lower_trivial (oddPrimorial 35) 4)

theorem upper_37_706 : Upper (oddPrimorial 37) 706 254 :=
  upper_step 36 157 706 254 0
    (by decide) prime_36 upper_36_706 (lower_trivial (oddPrimorial 36) 4)

theorem upper_38_706 : Upper (oddPrimorial 38) 706 254 :=
  upper_step 37 163 706 254 0
    (by decide) prime_37 upper_37_706 (lower_trivial (oddPrimorial 37) 4)

theorem upper_39_706 : Upper (oddPrimorial 39) 706 254 :=
  upper_step 38 167 706 254 0
    (by decide) prime_38 upper_38_706 (lower_trivial (oddPrimorial 38) 4)

theorem upper_40_706 : Upper (oddPrimorial 40) 706 254 :=
  upper_step 39 173 706 254 0
    (by decide) prime_39 upper_39_706 (lower_trivial (oddPrimorial 39) 4)

theorem upper_41_706 : Upper (oddPrimorial 41) 706 254 :=
  upper_step 40 179 706 254 0
    (by decide) prime_40 upper_40_706 (lower_trivial (oddPrimorial 40) 3)

theorem upper_42_706 : Upper (oddPrimorial 42) 706 254 :=
  upper_step 41 181 706 254 0
    (by decide) prime_41 upper_41_706 (lower_trivial (oddPrimorial 41) 3)

theorem upper_43_706 : Upper (oddPrimorial 43) 706 254 :=
  upper_step 42 191 706 254 0
    (by decide) prime_42 upper_42_706 (lower_trivial (oddPrimorial 42) 3)

theorem upper_44_706 : Upper (oddPrimorial 44) 706 254 :=
  upper_step 43 193 706 254 0
    (by decide) prime_43 upper_43_706 (lower_trivial (oddPrimorial 43) 3)

theorem upper_45_706 : Upper (oddPrimorial 45) 706 254 :=
  upper_step 44 197 706 254 0
    (by decide) prime_44 upper_44_706 (lower_trivial (oddPrimorial 44) 3)

theorem upper_46_706 : Upper (oddPrimorial 46) 706 254 :=
  upper_step 45 199 706 254 0
    (by decide) prime_45 upper_45_706 (lower_trivial (oddPrimorial 45) 3)

theorem upper_47_706 : Upper (oddPrimorial 47) 706 254 :=
  upper_step 46 211 706 254 0
    (by decide) prime_46 upper_46_706 (lower_trivial (oddPrimorial 46) 3)

theorem upper_48_706 : Upper (oddPrimorial 48) 706 254 :=
  upper_step 47 223 706 254 0
    (by decide) prime_47 upper_47_706 (lower_trivial (oddPrimorial 47) 3)

theorem upper_49_706 : Upper (oddPrimorial 49) 706 254 :=
  upper_step 48 227 706 254 0
    (by decide) prime_48 upper_48_706 (lower_trivial (oddPrimorial 48) 3)

theorem upper_50_706 : Upper (oddPrimorial 50) 706 254 :=
  upper_step 49 229 706 254 0
    (by decide) prime_49 upper_49_706 (lower_trivial (oddPrimorial 49) 3)

theorem upper_51_706 : Upper (oddPrimorial 51) 706 254 :=
  upper_step 50 233 706 254 0
    (by decide) prime_50 upper_50_706 (lower_trivial (oddPrimorial 50) 3)

theorem upper_52_706 : Upper (oddPrimorial 52) 706 254 :=
  upper_step 51 239 706 254 0
    (by decide) prime_51 upper_51_706 (lower_trivial (oddPrimorial 51) 2)

theorem upper_53_706 : Upper (oddPrimorial 53) 706 254 :=
  upper_step 52 241 706 254 0
    (by decide) prime_52 upper_52_706 (lower_trivial (oddPrimorial 52) 2)

theorem upper_54_706 : Upper (oddPrimorial 54) 706 254 :=
  upper_step 53 251 706 254 0
    (by decide) prime_53 upper_53_706 (lower_trivial (oddPrimorial 53) 2)

theorem upper_55_706 : Upper (oddPrimorial 55) 706 254 :=
  upper_step 54 257 706 254 0
    (by decide) prime_54 upper_54_706 (lower_trivial (oddPrimorial 54) 2)

theorem upper_56_706 : Upper (oddPrimorial 56) 706 254 :=
  upper_step 55 263 706 254 0
    (by decide) prime_55 upper_55_706 (lower_trivial (oddPrimorial 55) 2)

theorem upper_57_706 : Upper (oddPrimorial 57) 706 254 :=
  upper_step 56 269 706 254 0
    (by decide) prime_56 upper_56_706 (lower_trivial (oddPrimorial 56) 2)

theorem upper_58_706 : Upper (oddPrimorial 58) 706 254 :=
  upper_step 57 271 706 254 0
    (by decide) prime_57 upper_57_706 (lower_trivial (oddPrimorial 57) 2)

theorem upper_59_706 : Upper (oddPrimorial 59) 706 254 :=
  upper_step 58 277 706 254 0
    (by decide) prime_58 upper_58_706 (lower_trivial (oddPrimorial 58) 2)

theorem upper_60_706 : Upper (oddPrimorial 60) 706 254 :=
  upper_step 59 281 706 254 0
    (by decide) prime_59 upper_59_706 (lower_trivial (oddPrimorial 59) 2)

theorem upper_61_706 : Upper (oddPrimorial 61) 706 254 :=
  upper_step 60 283 706 254 0
    (by decide) prime_60 upper_60_706 (lower_trivial (oddPrimorial 60) 2)

theorem upper_62_706 : Upper (oddPrimorial 62) 706 254 :=
  upper_step 61 293 706 254 0
    (by decide) prime_61 upper_61_706 (lower_trivial (oddPrimorial 61) 2)

theorem upper_63_706 : Upper (oddPrimorial 63) 706 254 :=
  upper_step 62 307 706 254 0
    (by decide) prime_62 upper_62_706 (lower_trivial (oddPrimorial 62) 2)

theorem upper_64_706 : Upper (oddPrimorial 64) 706 254 :=
  upper_step 63 311 706 254 0
    (by decide) prime_63 upper_63_706 (lower_trivial (oddPrimorial 63) 2)

theorem upper_65_706 : Upper (oddPrimorial 65) 706 254 :=
  upper_step 64 313 706 254 0
    (by decide) prime_64 upper_64_706 (lower_trivial (oddPrimorial 64) 2)

theorem upper_4_719 : Upper (oddPrimorial 4) 719 330 :=
  upper_base 719 42 wheel_upper_89

theorem upper_5_719 : Upper (oddPrimorial 5) 719 302 :=
  upper_step 4 11 719 330 28
    (by decide) prime_4 upper_4_719 lower_4_65

theorem upper_6_719 : Upper (oddPrimorial 6) 719 283 :=
  upper_step 5 13 719 302 19
    (by decide) prime_5 upper_5_719 lower_5_55

theorem upper_7_719 : Upper (oddPrimorial 7) 719 271 :=
  upper_step 6 17 719 283 12
    (by decide) prime_6 upper_6_719 lower_6_42

theorem upper_8_719 : Upper (oddPrimorial 8) 719 263 :=
  upper_step 7 19 719 271 8
    (by decide) prime_7 upper_7_719 lower_7_37

theorem upper_9_719 : Upper (oddPrimorial 9) 719 259 :=
  upper_step 8 23 719 263 4
    (by decide) prime_8 upper_8_719 lower_8_31

theorem upper_10_719 : Upper (oddPrimorial 10) 719 259 :=
  upper_step 9 29 719 259 0
    (by decide) prime_9 upper_9_719 (lower_trivial (oddPrimorial 9) 24)

theorem upper_11_719 : Upper (oddPrimorial 11) 719 259 :=
  upper_step 10 31 719 259 0
    (by decide) prime_10 upper_10_719 (lower_trivial (oddPrimorial 10) 23)

theorem upper_12_719 : Upper (oddPrimorial 12) 719 259 :=
  upper_step 11 37 719 259 0
    (by decide) prime_11 upper_11_719 (lower_trivial (oddPrimorial 11) 19)

theorem upper_13_719 : Upper (oddPrimorial 13) 719 259 :=
  upper_step 12 41 719 259 0
    (by decide) prime_12 upper_12_719 (lower_trivial (oddPrimorial 12) 17)

theorem upper_14_719 : Upper (oddPrimorial 14) 719 259 :=
  upper_step 13 43 719 259 0
    (by decide) prime_13 upper_13_719 (lower_trivial (oddPrimorial 13) 16)

theorem upper_15_719 : Upper (oddPrimorial 15) 719 259 :=
  upper_step 14 47 719 259 0
    (by decide) prime_14 upper_14_719 (lower_trivial (oddPrimorial 14) 15)

theorem upper_16_719 : Upper (oddPrimorial 16) 719 259 :=
  upper_step 15 53 719 259 0
    (by decide) prime_15 upper_15_719 (lower_trivial (oddPrimorial 15) 13)

theorem upper_17_719 : Upper (oddPrimorial 17) 719 259 :=
  upper_step 16 59 719 259 0
    (by decide) prime_16 upper_16_719 (lower_trivial (oddPrimorial 16) 12)

theorem upper_18_719 : Upper (oddPrimorial 18) 719 259 :=
  upper_step 17 61 719 259 0
    (by decide) prime_17 upper_17_719 (lower_trivial (oddPrimorial 17) 11)

theorem upper_19_719 : Upper (oddPrimorial 19) 719 259 :=
  upper_step 18 67 719 259 0
    (by decide) prime_18 upper_18_719 (lower_trivial (oddPrimorial 18) 10)

theorem upper_20_719 : Upper (oddPrimorial 20) 719 259 :=
  upper_step 19 71 719 259 0
    (by decide) prime_19 upper_19_719 (lower_trivial (oddPrimorial 19) 10)

theorem upper_21_719 : Upper (oddPrimorial 21) 719 259 :=
  upper_step 20 73 719 259 0
    (by decide) prime_20 upper_20_719 (lower_trivial (oddPrimorial 20) 9)

theorem upper_22_719 : Upper (oddPrimorial 22) 719 259 :=
  upper_step 21 79 719 259 0
    (by decide) prime_21 upper_21_719 (lower_trivial (oddPrimorial 21) 9)

theorem upper_23_719 : Upper (oddPrimorial 23) 719 259 :=
  upper_step 22 83 719 259 0
    (by decide) prime_22 upper_22_719 (lower_trivial (oddPrimorial 22) 8)

theorem upper_24_719 : Upper (oddPrimorial 24) 719 259 :=
  upper_step 23 89 719 259 0
    (by decide) prime_23 upper_23_719 (lower_trivial (oddPrimorial 23) 8)

theorem upper_25_719 : Upper (oddPrimorial 25) 719 259 :=
  upper_step 24 97 719 259 0
    (by decide) prime_24 upper_24_719 (lower_trivial (oddPrimorial 24) 7)

theorem upper_26_719 : Upper (oddPrimorial 26) 719 259 :=
  upper_step 25 101 719 259 0
    (by decide) prime_25 upper_25_719 (lower_trivial (oddPrimorial 25) 7)

theorem upper_27_719 : Upper (oddPrimorial 27) 719 259 :=
  upper_step 26 103 719 259 0
    (by decide) prime_26 upper_26_719 (lower_trivial (oddPrimorial 26) 6)

theorem upper_28_719 : Upper (oddPrimorial 28) 719 259 :=
  upper_step 27 107 719 259 0
    (by decide) prime_27 upper_27_719 (lower_trivial (oddPrimorial 27) 6)

theorem upper_29_719 : Upper (oddPrimorial 29) 719 259 :=
  upper_step 28 109 719 259 0
    (by decide) prime_28 upper_28_719 (lower_trivial (oddPrimorial 28) 6)

theorem upper_30_719 : Upper (oddPrimorial 30) 719 259 :=
  upper_step 29 113 719 259 0
    (by decide) prime_29 upper_29_719 (lower_trivial (oddPrimorial 29) 6)

theorem upper_31_719 : Upper (oddPrimorial 31) 719 259 :=
  upper_step 30 127 719 259 0
    (by decide) prime_30 upper_30_719 (lower_trivial (oddPrimorial 30) 5)

theorem upper_32_719 : Upper (oddPrimorial 32) 719 259 :=
  upper_step 31 131 719 259 0
    (by decide) prime_31 upper_31_719 (lower_trivial (oddPrimorial 31) 5)

theorem upper_33_719 : Upper (oddPrimorial 33) 719 259 :=
  upper_step 32 137 719 259 0
    (by decide) prime_32 upper_32_719 (lower_trivial (oddPrimorial 32) 5)

theorem upper_34_719 : Upper (oddPrimorial 34) 719 259 :=
  upper_step 33 139 719 259 0
    (by decide) prime_33 upper_33_719 (lower_trivial (oddPrimorial 33) 5)

theorem upper_35_719 : Upper (oddPrimorial 35) 719 259 :=
  upper_step 34 149 719 259 0
    (by decide) prime_34 upper_34_719 (lower_trivial (oddPrimorial 34) 4)

theorem upper_36_719 : Upper (oddPrimorial 36) 719 259 :=
  upper_step 35 151 719 259 0
    (by decide) prime_35 upper_35_719 (lower_trivial (oddPrimorial 35) 4)

theorem upper_37_719 : Upper (oddPrimorial 37) 719 259 :=
  upper_step 36 157 719 259 0
    (by decide) prime_36 upper_36_719 (lower_trivial (oddPrimorial 36) 4)

theorem upper_38_719 : Upper (oddPrimorial 38) 719 259 :=
  upper_step 37 163 719 259 0
    (by decide) prime_37 upper_37_719 (lower_trivial (oddPrimorial 37) 4)

theorem upper_39_719 : Upper (oddPrimorial 39) 719 259 :=
  upper_step 38 167 719 259 0
    (by decide) prime_38 upper_38_719 (lower_trivial (oddPrimorial 38) 4)

theorem upper_40_719 : Upper (oddPrimorial 40) 719 259 :=
  upper_step 39 173 719 259 0
    (by decide) prime_39 upper_39_719 (lower_trivial (oddPrimorial 39) 4)

theorem upper_41_719 : Upper (oddPrimorial 41) 719 259 :=
  upper_step 40 179 719 259 0
    (by decide) prime_40 upper_40_719 (lower_trivial (oddPrimorial 40) 4)

theorem upper_42_719 : Upper (oddPrimorial 42) 719 259 :=
  upper_step 41 181 719 259 0
    (by decide) prime_41 upper_41_719 (lower_trivial (oddPrimorial 41) 3)

theorem upper_43_719 : Upper (oddPrimorial 43) 719 259 :=
  upper_step 42 191 719 259 0
    (by decide) prime_42 upper_42_719 (lower_trivial (oddPrimorial 42) 3)

theorem upper_44_719 : Upper (oddPrimorial 44) 719 259 :=
  upper_step 43 193 719 259 0
    (by decide) prime_43 upper_43_719 (lower_trivial (oddPrimorial 43) 3)

theorem upper_45_719 : Upper (oddPrimorial 45) 719 259 :=
  upper_step 44 197 719 259 0
    (by decide) prime_44 upper_44_719 (lower_trivial (oddPrimorial 44) 3)

theorem upper_46_719 : Upper (oddPrimorial 46) 719 259 :=
  upper_step 45 199 719 259 0
    (by decide) prime_45 upper_45_719 (lower_trivial (oddPrimorial 45) 3)

theorem upper_47_719 : Upper (oddPrimorial 47) 719 259 :=
  upper_step 46 211 719 259 0
    (by decide) prime_46 upper_46_719 (lower_trivial (oddPrimorial 46) 3)

theorem upper_48_719 : Upper (oddPrimorial 48) 719 259 :=
  upper_step 47 223 719 259 0
    (by decide) prime_47 upper_47_719 (lower_trivial (oddPrimorial 47) 3)

theorem upper_49_719 : Upper (oddPrimorial 49) 719 259 :=
  upper_step 48 227 719 259 0
    (by decide) prime_48 upper_48_719 (lower_trivial (oddPrimorial 48) 3)

theorem upper_50_719 : Upper (oddPrimorial 50) 719 259 :=
  upper_step 49 229 719 259 0
    (by decide) prime_49 upper_49_719 (lower_trivial (oddPrimorial 49) 3)

theorem upper_51_719 : Upper (oddPrimorial 51) 719 259 :=
  upper_step 50 233 719 259 0
    (by decide) prime_50 upper_50_719 (lower_trivial (oddPrimorial 50) 3)

theorem upper_52_719 : Upper (oddPrimorial 52) 719 259 :=
  upper_step 51 239 719 259 0
    (by decide) prime_51 upper_51_719 (lower_trivial (oddPrimorial 51) 3)

theorem upper_53_719 : Upper (oddPrimorial 53) 719 259 :=
  upper_step 52 241 719 259 0
    (by decide) prime_52 upper_52_719 (lower_trivial (oddPrimorial 52) 2)

theorem upper_54_719 : Upper (oddPrimorial 54) 719 259 :=
  upper_step 53 251 719 259 0
    (by decide) prime_53 upper_53_719 (lower_trivial (oddPrimorial 53) 2)

theorem upper_55_719 : Upper (oddPrimorial 55) 719 259 :=
  upper_step 54 257 719 259 0
    (by decide) prime_54 upper_54_719 (lower_trivial (oddPrimorial 54) 2)

theorem upper_56_719 : Upper (oddPrimorial 56) 719 259 :=
  upper_step 55 263 719 259 0
    (by decide) prime_55 upper_55_719 (lower_trivial (oddPrimorial 55) 2)

theorem upper_57_719 : Upper (oddPrimorial 57) 719 259 :=
  upper_step 56 269 719 259 0
    (by decide) prime_56 upper_56_719 (lower_trivial (oddPrimorial 56) 2)

theorem upper_58_719 : Upper (oddPrimorial 58) 719 259 :=
  upper_step 57 271 719 259 0
    (by decide) prime_57 upper_57_719 (lower_trivial (oddPrimorial 57) 2)

theorem upper_59_719 : Upper (oddPrimorial 59) 719 259 :=
  upper_step 58 277 719 259 0
    (by decide) prime_58 upper_58_719 (lower_trivial (oddPrimorial 58) 2)

theorem upper_60_719 : Upper (oddPrimorial 60) 719 259 :=
  upper_step 59 281 719 259 0
    (by decide) prime_59 upper_59_719 (lower_trivial (oddPrimorial 59) 2)

theorem upper_61_719 : Upper (oddPrimorial 61) 719 259 :=
  upper_step 60 283 719 259 0
    (by decide) prime_60 upper_60_719 (lower_trivial (oddPrimorial 60) 2)

theorem upper_62_719 : Upper (oddPrimorial 62) 719 259 :=
  upper_step 61 293 719 259 0
    (by decide) prime_61 upper_61_719 (lower_trivial (oddPrimorial 61) 2)

theorem upper_63_719 : Upper (oddPrimorial 63) 719 259 :=
  upper_step 62 307 719 259 0
    (by decide) prime_62 upper_62_719 (lower_trivial (oddPrimorial 62) 2)

theorem upper_4_306 : Upper (oddPrimorial 4) 306 142 :=
  upper_base 306 46 wheel_upper_96

theorem upper_5_306 : Upper (oddPrimorial 5) 306 131 :=
  upper_step 4 11 306 142 11
    (by decide) prime_4 upper_4_306 lower_4_27

theorem upper_6_306 : Upper (oddPrimorial 6) 306 124 :=
  upper_step 5 13 306 131 7
    (by decide) prime_5 upper_5_306 lower_5_23

theorem upper_7_306 : Upper (oddPrimorial 7) 306 121 :=
  upper_step 6 17 306 124 3
    (by decide) prime_6 upper_6_306 lower_6_18

theorem upper_8_306 : Upper (oddPrimorial 8) 306 120 :=
  upper_step 7 19 306 121 1
    (by decide) prime_7 upper_7_306 lower_7_16

theorem upper_9_306 : Upper (oddPrimorial 9) 306 120 :=
  upper_step 8 23 306 120 0
    (by decide) prime_8 upper_8_306 (lower_trivial (oddPrimorial 8) 13)

theorem upper_10_306 : Upper (oddPrimorial 10) 306 120 :=
  upper_step 9 29 306 120 0
    (by decide) prime_9 upper_9_306 (lower_trivial (oddPrimorial 9) 10)

theorem upper_11_306 : Upper (oddPrimorial 11) 306 120 :=
  upper_step 10 31 306 120 0
    (by decide) prime_10 upper_10_306 (lower_trivial (oddPrimorial 10) 9)

theorem upper_12_306 : Upper (oddPrimorial 12) 306 120 :=
  upper_step 11 37 306 120 0
    (by decide) prime_11 upper_11_306 (lower_trivial (oddPrimorial 11) 8)

theorem upper_13_306 : Upper (oddPrimorial 13) 306 120 :=
  upper_step 12 41 306 120 0
    (by decide) prime_12 upper_12_306 (lower_trivial (oddPrimorial 12) 7)

theorem upper_14_306 : Upper (oddPrimorial 14) 306 120 :=
  upper_step 13 43 306 120 0
    (by decide) prime_13 upper_13_306 (lower_trivial (oddPrimorial 13) 7)

theorem upper_15_306 : Upper (oddPrimorial 15) 306 120 :=
  upper_step 14 47 306 120 0
    (by decide) prime_14 upper_14_306 (lower_trivial (oddPrimorial 14) 6)

theorem upper_16_306 : Upper (oddPrimorial 16) 306 120 :=
  upper_step 15 53 306 120 0
    (by decide) prime_15 upper_15_306 (lower_trivial (oddPrimorial 15) 5)

theorem upper_17_306 : Upper (oddPrimorial 17) 306 120 :=
  upper_step 16 59 306 120 0
    (by decide) prime_16 upper_16_306 (lower_trivial (oddPrimorial 16) 5)

theorem upper_18_306 : Upper (oddPrimorial 18) 306 120 :=
  upper_step 17 61 306 120 0
    (by decide) prime_17 upper_17_306 (lower_trivial (oddPrimorial 17) 5)

theorem upper_19_306 : Upper (oddPrimorial 19) 306 120 :=
  upper_step 18 67 306 120 0
    (by decide) prime_18 upper_18_306 (lower_trivial (oddPrimorial 18) 4)

theorem upper_20_306 : Upper (oddPrimorial 20) 306 120 :=
  upper_step 19 71 306 120 0
    (by decide) prime_19 upper_19_306 (lower_trivial (oddPrimorial 19) 4)

theorem upper_21_306 : Upper (oddPrimorial 21) 306 120 :=
  upper_step 20 73 306 120 0
    (by decide) prime_20 upper_20_306 (lower_trivial (oddPrimorial 20) 4)

theorem upper_22_306 : Upper (oddPrimorial 22) 306 120 :=
  upper_step 21 79 306 120 0
    (by decide) prime_21 upper_21_306 (lower_trivial (oddPrimorial 21) 3)

theorem upper_23_306 : Upper (oddPrimorial 23) 306 120 :=
  upper_step 22 83 306 120 0
    (by decide) prime_22 upper_22_306 (lower_trivial (oddPrimorial 22) 3)

theorem upper_24_306 : Upper (oddPrimorial 24) 306 120 :=
  upper_step 23 89 306 120 0
    (by decide) prime_23 upper_23_306 (lower_trivial (oddPrimorial 23) 3)

theorem upper_25_306 : Upper (oddPrimorial 25) 306 120 :=
  upper_step 24 97 306 120 0
    (by decide) prime_24 upper_24_306 (lower_trivial (oddPrimorial 24) 3)

theorem upper_26_306 : Upper (oddPrimorial 26) 306 120 :=
  upper_step 25 101 306 120 0
    (by decide) prime_25 upper_25_306 (lower_trivial (oddPrimorial 25) 3)

theorem upper_27_306 : Upper (oddPrimorial 27) 306 120 :=
  upper_step 26 103 306 120 0
    (by decide) prime_26 upper_26_306 (lower_trivial (oddPrimorial 26) 2)

theorem upper_28_306 : Upper (oddPrimorial 28) 306 120 :=
  upper_step 27 107 306 120 0
    (by decide) prime_27 upper_27_306 (lower_trivial (oddPrimorial 27) 2)

theorem upper_29_306 : Upper (oddPrimorial 29) 306 120 :=
  upper_step 28 109 306 120 0
    (by decide) prime_28 upper_28_306 (lower_trivial (oddPrimorial 28) 2)

theorem upper_30_306 : Upper (oddPrimorial 30) 306 120 :=
  upper_step 29 113 306 120 0
    (by decide) prime_29 upper_29_306 (lower_trivial (oddPrimorial 29) 2)

theorem upper_31_306 : Upper (oddPrimorial 31) 306 120 :=
  upper_step 30 127 306 120 0
    (by decide) prime_30 upper_30_306 (lower_trivial (oddPrimorial 30) 2)

theorem upper_32_306 : Upper (oddPrimorial 32) 306 120 :=
  upper_step 31 131 306 120 0
    (by decide) prime_31 upper_31_306 (lower_trivial (oddPrimorial 31) 2)

theorem upper_33_306 : Upper (oddPrimorial 33) 306 120 :=
  upper_step 32 137 306 120 0
    (by decide) prime_32 upper_32_306 (lower_trivial (oddPrimorial 32) 2)

theorem upper_34_306 : Upper (oddPrimorial 34) 306 120 :=
  upper_step 33 139 306 120 0
    (by decide) prime_33 upper_33_306 (lower_trivial (oddPrimorial 33) 2)

theorem upper_35_306 : Upper (oddPrimorial 35) 306 120 :=
  upper_step 34 149 306 120 0
    (by decide) prime_34 upper_34_306 (lower_trivial (oddPrimorial 34) 2)

theorem upper_36_306 : Upper (oddPrimorial 36) 306 120 :=
  upper_step 35 151 306 120 0
    (by decide) prime_35 upper_35_306 (lower_trivial (oddPrimorial 35) 2)

theorem upper_37_306 : Upper (oddPrimorial 37) 306 120 :=
  upper_step 36 157 306 120 0
    (by decide) prime_36 upper_36_306 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_306 : Upper (oddPrimorial 38) 306 120 :=
  upper_step 37 163 306 120 0
    (by decide) prime_37 upper_37_306 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_306 : Upper (oddPrimorial 39) 306 120 :=
  upper_step 38 167 306 120 0
    (by decide) prime_38 upper_38_306 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_306 : Upper (oddPrimorial 40) 306 120 :=
  upper_step 39 173 306 120 0
    (by decide) prime_39 upper_39_306 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_306 : Upper (oddPrimorial 41) 306 120 :=
  upper_step 40 179 306 120 0
    (by decide) prime_40 upper_40_306 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_306 : Upper (oddPrimorial 42) 306 120 :=
  upper_step 41 181 306 120 0
    (by decide) prime_41 upper_41_306 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_306 : Upper (oddPrimorial 43) 306 120 :=
  upper_step 42 191 306 120 0
    (by decide) prime_42 upper_42_306 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_306 : Upper (oddPrimorial 44) 306 120 :=
  upper_step 43 193 306 120 0
    (by decide) prime_43 upper_43_306 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_306 : Upper (oddPrimorial 45) 306 120 :=
  upper_step 44 197 306 120 0
    (by decide) prime_44 upper_44_306 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_306 : Upper (oddPrimorial 46) 306 120 :=
  upper_step 45 199 306 120 0
    (by decide) prime_45 upper_45_306 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_306 : Upper (oddPrimorial 47) 306 120 :=
  upper_step 46 211 306 120 0
    (by decide) prime_46 upper_46_306 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_306 : Upper (oddPrimorial 48) 306 120 :=
  upper_step 47 223 306 120 0
    (by decide) prime_47 upper_47_306 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_306 : Upper (oddPrimorial 49) 306 120 :=
  upper_step 48 227 306 120 0
    (by decide) prime_48 upper_48_306 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_306 : Upper (oddPrimorial 50) 306 120 :=
  upper_step 49 229 306 120 0
    (by decide) prime_49 upper_49_306 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_306 : Upper (oddPrimorial 51) 306 120 :=
  upper_step 50 233 306 120 0
    (by decide) prime_50 upper_50_306 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_306 : Upper (oddPrimorial 52) 306 120 :=
  upper_step 51 239 306 120 0
    (by decide) prime_51 upper_51_306 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_306 : Upper (oddPrimorial 53) 306 120 :=
  upper_step 52 241 306 120 0
    (by decide) prime_52 upper_52_306 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_306 : Upper (oddPrimorial 54) 306 120 :=
  upper_step 53 251 306 120 0
    (by decide) prime_53 upper_53_306 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_306 : Upper (oddPrimorial 55) 306 120 :=
  upper_step 54 257 306 120 0
    (by decide) prime_54 upper_54_306 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_306 : Upper (oddPrimorial 56) 306 120 :=
  upper_step 55 263 306 120 0
    (by decide) prime_55 upper_55_306 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_306 : Upper (oddPrimorial 57) 306 120 :=
  upper_step 56 269 306 120 0
    (by decide) prime_56 upper_56_306 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_306 : Upper (oddPrimorial 58) 306 120 :=
  upper_step 57 271 306 120 0
    (by decide) prime_57 upper_57_306 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_306 : Upper (oddPrimorial 59) 306 120 :=
  upper_step 58 277 306 120 0
    (by decide) prime_58 upper_58_306 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_306 : Upper (oddPrimorial 60) 306 120 :=
  upper_step 59 281 306 120 0
    (by decide) prime_59 upper_59_306 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_306 : Upper (oddPrimorial 61) 306 120 :=
  upper_step 60 283 306 120 0
    (by decide) prime_60 upper_60_306 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_306 : Upper (oddPrimorial 62) 306 120 :=
  upper_step 61 293 306 120 0
    (by decide) prime_61 upper_61_306 (lower_trivial (oddPrimorial 61) 1)

theorem upper_4_294 : Upper (oddPrimorial 4) 294 136 :=
  upper_base 294 40 wheel_upper_84

theorem upper_5_294 : Upper (oddPrimorial 5) 294 126 :=
  upper_step 4 11 294 136 10
    (by decide) prime_4 upper_4_294 lower_4_26

theorem upper_6_294 : Upper (oddPrimorial 6) 294 119 :=
  upper_step 5 13 294 126 7
    (by decide) prime_5 upper_5_294 lower_5_22

theorem upper_7_294 : Upper (oddPrimorial 7) 294 117 :=
  upper_step 6 17 294 119 2
    (by decide) prime_6 upper_6_294 lower_6_17

theorem upper_8_294 : Upper (oddPrimorial 8) 294 116 :=
  upper_step 7 19 294 117 1
    (by decide) prime_7 upper_7_294 lower_7_15

theorem upper_9_294 : Upper (oddPrimorial 9) 294 116 :=
  upper_step 8 23 294 116 0
    (by decide) prime_8 upper_8_294 (lower_trivial (oddPrimorial 8) 12)

theorem upper_10_294 : Upper (oddPrimorial 10) 294 116 :=
  upper_step 9 29 294 116 0
    (by decide) prime_9 upper_9_294 (lower_trivial (oddPrimorial 9) 10)

theorem upper_11_294 : Upper (oddPrimorial 11) 294 116 :=
  upper_step 10 31 294 116 0
    (by decide) prime_10 upper_10_294 (lower_trivial (oddPrimorial 10) 9)

theorem upper_12_294 : Upper (oddPrimorial 12) 294 116 :=
  upper_step 11 37 294 116 0
    (by decide) prime_11 upper_11_294 (lower_trivial (oddPrimorial 11) 7)

theorem upper_13_294 : Upper (oddPrimorial 13) 294 116 :=
  upper_step 12 41 294 116 0
    (by decide) prime_12 upper_12_294 (lower_trivial (oddPrimorial 12) 7)

theorem upper_14_294 : Upper (oddPrimorial 14) 294 116 :=
  upper_step 13 43 294 116 0
    (by decide) prime_13 upper_13_294 (lower_trivial (oddPrimorial 13) 6)

theorem upper_15_294 : Upper (oddPrimorial 15) 294 116 :=
  upper_step 14 47 294 116 0
    (by decide) prime_14 upper_14_294 (lower_trivial (oddPrimorial 14) 6)

theorem upper_16_294 : Upper (oddPrimorial 16) 294 116 :=
  upper_step 15 53 294 116 0
    (by decide) prime_15 upper_15_294 (lower_trivial (oddPrimorial 15) 5)

theorem upper_17_294 : Upper (oddPrimorial 17) 294 116 :=
  upper_step 16 59 294 116 0
    (by decide) prime_16 upper_16_294 (lower_trivial (oddPrimorial 16) 4)

theorem upper_18_294 : Upper (oddPrimorial 18) 294 116 :=
  upper_step 17 61 294 116 0
    (by decide) prime_17 upper_17_294 (lower_trivial (oddPrimorial 17) 4)

theorem upper_19_294 : Upper (oddPrimorial 19) 294 116 :=
  upper_step 18 67 294 116 0
    (by decide) prime_18 upper_18_294 (lower_trivial (oddPrimorial 18) 4)

theorem upper_20_294 : Upper (oddPrimorial 20) 294 116 :=
  upper_step 19 71 294 116 0
    (by decide) prime_19 upper_19_294 (lower_trivial (oddPrimorial 19) 4)

theorem upper_21_294 : Upper (oddPrimorial 21) 294 116 :=
  upper_step 20 73 294 116 0
    (by decide) prime_20 upper_20_294 (lower_trivial (oddPrimorial 20) 4)

theorem upper_22_294 : Upper (oddPrimorial 22) 294 116 :=
  upper_step 21 79 294 116 0
    (by decide) prime_21 upper_21_294 (lower_trivial (oddPrimorial 21) 3)

theorem upper_23_294 : Upper (oddPrimorial 23) 294 116 :=
  upper_step 22 83 294 116 0
    (by decide) prime_22 upper_22_294 (lower_trivial (oddPrimorial 22) 3)

theorem upper_24_294 : Upper (oddPrimorial 24) 294 116 :=
  upper_step 23 89 294 116 0
    (by decide) prime_23 upper_23_294 (lower_trivial (oddPrimorial 23) 3)

theorem upper_25_294 : Upper (oddPrimorial 25) 294 116 :=
  upper_step 24 97 294 116 0
    (by decide) prime_24 upper_24_294 (lower_trivial (oddPrimorial 24) 3)

theorem upper_26_294 : Upper (oddPrimorial 26) 294 116 :=
  upper_step 25 101 294 116 0
    (by decide) prime_25 upper_25_294 (lower_trivial (oddPrimorial 25) 2)

theorem upper_27_294 : Upper (oddPrimorial 27) 294 116 :=
  upper_step 26 103 294 116 0
    (by decide) prime_26 upper_26_294 (lower_trivial (oddPrimorial 26) 2)

theorem upper_28_294 : Upper (oddPrimorial 28) 294 116 :=
  upper_step 27 107 294 116 0
    (by decide) prime_27 upper_27_294 (lower_trivial (oddPrimorial 27) 2)

theorem upper_29_294 : Upper (oddPrimorial 29) 294 116 :=
  upper_step 28 109 294 116 0
    (by decide) prime_28 upper_28_294 (lower_trivial (oddPrimorial 28) 2)

theorem upper_30_294 : Upper (oddPrimorial 30) 294 116 :=
  upper_step 29 113 294 116 0
    (by decide) prime_29 upper_29_294 (lower_trivial (oddPrimorial 29) 2)

theorem upper_31_294 : Upper (oddPrimorial 31) 294 116 :=
  upper_step 30 127 294 116 0
    (by decide) prime_30 upper_30_294 (lower_trivial (oddPrimorial 30) 2)

theorem upper_32_294 : Upper (oddPrimorial 32) 294 116 :=
  upper_step 31 131 294 116 0
    (by decide) prime_31 upper_31_294 (lower_trivial (oddPrimorial 31) 2)

theorem upper_33_294 : Upper (oddPrimorial 33) 294 116 :=
  upper_step 32 137 294 116 0
    (by decide) prime_32 upper_32_294 (lower_trivial (oddPrimorial 32) 2)

theorem upper_34_294 : Upper (oddPrimorial 34) 294 116 :=
  upper_step 33 139 294 116 0
    (by decide) prime_33 upper_33_294 (lower_trivial (oddPrimorial 33) 2)

theorem upper_35_294 : Upper (oddPrimorial 35) 294 116 :=
  upper_step 34 149 294 116 0
    (by decide) prime_34 upper_34_294 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_294 : Upper (oddPrimorial 36) 294 116 :=
  upper_step 35 151 294 116 0
    (by decide) prime_35 upper_35_294 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_294 : Upper (oddPrimorial 37) 294 116 :=
  upper_step 36 157 294 116 0
    (by decide) prime_36 upper_36_294 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_294 : Upper (oddPrimorial 38) 294 116 :=
  upper_step 37 163 294 116 0
    (by decide) prime_37 upper_37_294 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_294 : Upper (oddPrimorial 39) 294 116 :=
  upper_step 38 167 294 116 0
    (by decide) prime_38 upper_38_294 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_294 : Upper (oddPrimorial 40) 294 116 :=
  upper_step 39 173 294 116 0
    (by decide) prime_39 upper_39_294 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_294 : Upper (oddPrimorial 41) 294 116 :=
  upper_step 40 179 294 116 0
    (by decide) prime_40 upper_40_294 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_294 : Upper (oddPrimorial 42) 294 116 :=
  upper_step 41 181 294 116 0
    (by decide) prime_41 upper_41_294 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_294 : Upper (oddPrimorial 43) 294 116 :=
  upper_step 42 191 294 116 0
    (by decide) prime_42 upper_42_294 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_294 : Upper (oddPrimorial 44) 294 116 :=
  upper_step 43 193 294 116 0
    (by decide) prime_43 upper_43_294 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_294 : Upper (oddPrimorial 45) 294 116 :=
  upper_step 44 197 294 116 0
    (by decide) prime_44 upper_44_294 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_294 : Upper (oddPrimorial 46) 294 116 :=
  upper_step 45 199 294 116 0
    (by decide) prime_45 upper_45_294 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_294 : Upper (oddPrimorial 47) 294 116 :=
  upper_step 46 211 294 116 0
    (by decide) prime_46 upper_46_294 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_294 : Upper (oddPrimorial 48) 294 116 :=
  upper_step 47 223 294 116 0
    (by decide) prime_47 upper_47_294 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_294 : Upper (oddPrimorial 49) 294 116 :=
  upper_step 48 227 294 116 0
    (by decide) prime_48 upper_48_294 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_294 : Upper (oddPrimorial 50) 294 116 :=
  upper_step 49 229 294 116 0
    (by decide) prime_49 upper_49_294 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_294 : Upper (oddPrimorial 51) 294 116 :=
  upper_step 50 233 294 116 0
    (by decide) prime_50 upper_50_294 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_294 : Upper (oddPrimorial 52) 294 116 :=
  upper_step 51 239 294 116 0
    (by decide) prime_51 upper_51_294 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_294 : Upper (oddPrimorial 53) 294 116 :=
  upper_step 52 241 294 116 0
    (by decide) prime_52 upper_52_294 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_294 : Upper (oddPrimorial 54) 294 116 :=
  upper_step 53 251 294 116 0
    (by decide) prime_53 upper_53_294 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_294 : Upper (oddPrimorial 55) 294 116 :=
  upper_step 54 257 294 116 0
    (by decide) prime_54 upper_54_294 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_294 : Upper (oddPrimorial 56) 294 116 :=
  upper_step 55 263 294 116 0
    (by decide) prime_55 upper_55_294 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_294 : Upper (oddPrimorial 57) 294 116 :=
  upper_step 56 269 294 116 0
    (by decide) prime_56 upper_56_294 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_294 : Upper (oddPrimorial 58) 294 116 :=
  upper_step 57 271 294 116 0
    (by decide) prime_57 upper_57_294 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_294 : Upper (oddPrimorial 59) 294 116 :=
  upper_step 58 277 294 116 0
    (by decide) prime_58 upper_58_294 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_294 : Upper (oddPrimorial 60) 294 116 :=
  upper_step 59 281 294 116 0
    (by decide) prime_59 upper_59_294 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_294 : Upper (oddPrimorial 61) 294 116 :=
  upper_step 60 283 294 116 0
    (by decide) prime_60 upper_60_294 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_294 : Upper (oddPrimorial 62) 294 116 :=
  upper_step 61 293 294 116 0
    (by decide) prime_61 upper_61_294 (lower_trivial (oddPrimorial 61) 1)

theorem upper_4_281 : Upper (oddPrimorial 4) 281 130 :=
  upper_base 281 34 wheel_upper_71

theorem upper_5_281 : Upper (oddPrimorial 5) 281 120 :=
  upper_step 4 11 281 130 10
    (by decide) prime_4 upper_4_281 lower_4_25

theorem upper_6_281 : Upper (oddPrimorial 6) 281 114 :=
  upper_step 5 13 281 120 6
    (by decide) prime_5 upper_5_281 lower_5_21

theorem upper_7_281 : Upper (oddPrimorial 7) 281 112 :=
  upper_step 6 17 281 114 2
    (by decide) prime_6 upper_6_281 lower_6_16

theorem upper_8_281 : Upper (oddPrimorial 8) 281 112 :=
  upper_step 7 19 281 112 0
    (by decide) prime_7 upper_7_281 (lower_trivial (oddPrimorial 7) 14)

theorem upper_9_281 : Upper (oddPrimorial 9) 281 112 :=
  upper_step 8 23 281 112 0
    (by decide) prime_8 upper_8_281 (lower_trivial (oddPrimorial 8) 12)

theorem upper_10_281 : Upper (oddPrimorial 10) 281 112 :=
  upper_step 9 29 281 112 0
    (by decide) prime_9 upper_9_281 (lower_trivial (oddPrimorial 9) 9)

theorem upper_11_281 : Upper (oddPrimorial 11) 281 112 :=
  upper_step 10 31 281 112 0
    (by decide) prime_10 upper_10_281 (lower_trivial (oddPrimorial 10) 9)

theorem upper_12_281 : Upper (oddPrimorial 12) 281 112 :=
  upper_step 11 37 281 112 0
    (by decide) prime_11 upper_11_281 (lower_trivial (oddPrimorial 11) 7)

theorem upper_13_281 : Upper (oddPrimorial 13) 281 112 :=
  upper_step 12 41 281 112 0
    (by decide) prime_12 upper_12_281 (lower_trivial (oddPrimorial 12) 6)

theorem upper_14_281 : Upper (oddPrimorial 14) 281 112 :=
  upper_step 13 43 281 112 0
    (by decide) prime_13 upper_13_281 (lower_trivial (oddPrimorial 13) 6)

theorem upper_15_281 : Upper (oddPrimorial 15) 281 112 :=
  upper_step 14 47 281 112 0
    (by decide) prime_14 upper_14_281 (lower_trivial (oddPrimorial 14) 5)

theorem upper_16_281 : Upper (oddPrimorial 16) 281 112 :=
  upper_step 15 53 281 112 0
    (by decide) prime_15 upper_15_281 (lower_trivial (oddPrimorial 15) 5)

theorem upper_17_281 : Upper (oddPrimorial 17) 281 112 :=
  upper_step 16 59 281 112 0
    (by decide) prime_16 upper_16_281 (lower_trivial (oddPrimorial 16) 4)

theorem upper_18_281 : Upper (oddPrimorial 18) 281 112 :=
  upper_step 17 61 281 112 0
    (by decide) prime_17 upper_17_281 (lower_trivial (oddPrimorial 17) 4)

theorem upper_19_281 : Upper (oddPrimorial 19) 281 112 :=
  upper_step 18 67 281 112 0
    (by decide) prime_18 upper_18_281 (lower_trivial (oddPrimorial 18) 4)

theorem upper_20_281 : Upper (oddPrimorial 20) 281 112 :=
  upper_step 19 71 281 112 0
    (by decide) prime_19 upper_19_281 (lower_trivial (oddPrimorial 19) 3)

theorem upper_21_281 : Upper (oddPrimorial 21) 281 112 :=
  upper_step 20 73 281 112 0
    (by decide) prime_20 upper_20_281 (lower_trivial (oddPrimorial 20) 3)

theorem upper_22_281 : Upper (oddPrimorial 22) 281 112 :=
  upper_step 21 79 281 112 0
    (by decide) prime_21 upper_21_281 (lower_trivial (oddPrimorial 21) 3)

theorem upper_23_281 : Upper (oddPrimorial 23) 281 112 :=
  upper_step 22 83 281 112 0
    (by decide) prime_22 upper_22_281 (lower_trivial (oddPrimorial 22) 3)

theorem upper_24_281 : Upper (oddPrimorial 24) 281 112 :=
  upper_step 23 89 281 112 0
    (by decide) prime_23 upper_23_281 (lower_trivial (oddPrimorial 23) 3)

theorem upper_25_281 : Upper (oddPrimorial 25) 281 112 :=
  upper_step 24 97 281 112 0
    (by decide) prime_24 upper_24_281 (lower_trivial (oddPrimorial 24) 2)

theorem upper_26_281 : Upper (oddPrimorial 26) 281 112 :=
  upper_step 25 101 281 112 0
    (by decide) prime_25 upper_25_281 (lower_trivial (oddPrimorial 25) 2)

theorem upper_27_281 : Upper (oddPrimorial 27) 281 112 :=
  upper_step 26 103 281 112 0
    (by decide) prime_26 upper_26_281 (lower_trivial (oddPrimorial 26) 2)

theorem upper_28_281 : Upper (oddPrimorial 28) 281 112 :=
  upper_step 27 107 281 112 0
    (by decide) prime_27 upper_27_281 (lower_trivial (oddPrimorial 27) 2)

theorem upper_29_281 : Upper (oddPrimorial 29) 281 112 :=
  upper_step 28 109 281 112 0
    (by decide) prime_28 upper_28_281 (lower_trivial (oddPrimorial 28) 2)

theorem upper_30_281 : Upper (oddPrimorial 30) 281 112 :=
  upper_step 29 113 281 112 0
    (by decide) prime_29 upper_29_281 (lower_trivial (oddPrimorial 29) 2)

theorem upper_31_281 : Upper (oddPrimorial 31) 281 112 :=
  upper_step 30 127 281 112 0
    (by decide) prime_30 upper_30_281 (lower_trivial (oddPrimorial 30) 2)

theorem upper_32_281 : Upper (oddPrimorial 32) 281 112 :=
  upper_step 31 131 281 112 0
    (by decide) prime_31 upper_31_281 (lower_trivial (oddPrimorial 31) 2)

theorem upper_33_281 : Upper (oddPrimorial 33) 281 112 :=
  upper_step 32 137 281 112 0
    (by decide) prime_32 upper_32_281 (lower_trivial (oddPrimorial 32) 2)

theorem upper_34_281 : Upper (oddPrimorial 34) 281 112 :=
  upper_step 33 139 281 112 0
    (by decide) prime_33 upper_33_281 (lower_trivial (oddPrimorial 33) 2)

theorem upper_35_281 : Upper (oddPrimorial 35) 281 112 :=
  upper_step 34 149 281 112 0
    (by decide) prime_34 upper_34_281 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_281 : Upper (oddPrimorial 36) 281 112 :=
  upper_step 35 151 281 112 0
    (by decide) prime_35 upper_35_281 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_281 : Upper (oddPrimorial 37) 281 112 :=
  upper_step 36 157 281 112 0
    (by decide) prime_36 upper_36_281 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_281 : Upper (oddPrimorial 38) 281 112 :=
  upper_step 37 163 281 112 0
    (by decide) prime_37 upper_37_281 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_281 : Upper (oddPrimorial 39) 281 112 :=
  upper_step 38 167 281 112 0
    (by decide) prime_38 upper_38_281 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_281 : Upper (oddPrimorial 40) 281 112 :=
  upper_step 39 173 281 112 0
    (by decide) prime_39 upper_39_281 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_281 : Upper (oddPrimorial 41) 281 112 :=
  upper_step 40 179 281 112 0
    (by decide) prime_40 upper_40_281 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_281 : Upper (oddPrimorial 42) 281 112 :=
  upper_step 41 181 281 112 0
    (by decide) prime_41 upper_41_281 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_281 : Upper (oddPrimorial 43) 281 112 :=
  upper_step 42 191 281 112 0
    (by decide) prime_42 upper_42_281 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_281 : Upper (oddPrimorial 44) 281 112 :=
  upper_step 43 193 281 112 0
    (by decide) prime_43 upper_43_281 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_281 : Upper (oddPrimorial 45) 281 112 :=
  upper_step 44 197 281 112 0
    (by decide) prime_44 upper_44_281 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_281 : Upper (oddPrimorial 46) 281 112 :=
  upper_step 45 199 281 112 0
    (by decide) prime_45 upper_45_281 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_281 : Upper (oddPrimorial 47) 281 112 :=
  upper_step 46 211 281 112 0
    (by decide) prime_46 upper_46_281 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_281 : Upper (oddPrimorial 48) 281 112 :=
  upper_step 47 223 281 112 0
    (by decide) prime_47 upper_47_281 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_281 : Upper (oddPrimorial 49) 281 112 :=
  upper_step 48 227 281 112 0
    (by decide) prime_48 upper_48_281 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_281 : Upper (oddPrimorial 50) 281 112 :=
  upper_step 49 229 281 112 0
    (by decide) prime_49 upper_49_281 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_281 : Upper (oddPrimorial 51) 281 112 :=
  upper_step 50 233 281 112 0
    (by decide) prime_50 upper_50_281 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_281 : Upper (oddPrimorial 52) 281 112 :=
  upper_step 51 239 281 112 0
    (by decide) prime_51 upper_51_281 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_281 : Upper (oddPrimorial 53) 281 112 :=
  upper_step 52 241 281 112 0
    (by decide) prime_52 upper_52_281 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_281 : Upper (oddPrimorial 54) 281 112 :=
  upper_step 53 251 281 112 0
    (by decide) prime_53 upper_53_281 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_281 : Upper (oddPrimorial 55) 281 112 :=
  upper_step 54 257 281 112 0
    (by decide) prime_54 upper_54_281 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_281 : Upper (oddPrimorial 56) 281 112 :=
  upper_step 55 263 281 112 0
    (by decide) prime_55 upper_55_281 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_281 : Upper (oddPrimorial 57) 281 112 :=
  upper_step 56 269 281 112 0
    (by decide) prime_56 upper_56_281 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_281 : Upper (oddPrimorial 58) 281 112 :=
  upper_step 57 271 281 112 0
    (by decide) prime_57 upper_57_281 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_281 : Upper (oddPrimorial 59) 281 112 :=
  upper_step 58 277 281 112 0
    (by decide) prime_58 upper_58_281 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_281 : Upper (oddPrimorial 60) 281 112 :=
  upper_step 59 281 281 112 0
    (by decide) prime_59 upper_59_281 (lower_trivial (oddPrimorial 59) 1)

theorem upper_4_277 : Upper (oddPrimorial 4) 277 128 :=
  upper_base 277 32 wheel_upper_67

theorem upper_5_277 : Upper (oddPrimorial 5) 277 118 :=
  upper_step 4 11 277 128 10
    (by decide) prime_4 upper_4_277 lower_4_25

theorem upper_6_277 : Upper (oddPrimorial 6) 277 112 :=
  upper_step 5 13 277 118 6
    (by decide) prime_5 upper_5_277 lower_5_21

theorem upper_7_277 : Upper (oddPrimorial 7) 277 110 :=
  upper_step 6 17 277 112 2
    (by decide) prime_6 upper_6_277 lower_6_16

theorem upper_8_277 : Upper (oddPrimorial 8) 277 110 :=
  upper_step 7 19 277 110 0
    (by decide) prime_7 upper_7_277 (lower_trivial (oddPrimorial 7) 14)

theorem upper_9_277 : Upper (oddPrimorial 9) 277 110 :=
  upper_step 8 23 277 110 0
    (by decide) prime_8 upper_8_277 (lower_trivial (oddPrimorial 8) 12)

theorem upper_10_277 : Upper (oddPrimorial 10) 277 110 :=
  upper_step 9 29 277 110 0
    (by decide) prime_9 upper_9_277 (lower_trivial (oddPrimorial 9) 9)

theorem upper_11_277 : Upper (oddPrimorial 11) 277 110 :=
  upper_step 10 31 277 110 0
    (by decide) prime_10 upper_10_277 (lower_trivial (oddPrimorial 10) 8)

theorem upper_12_277 : Upper (oddPrimorial 12) 277 110 :=
  upper_step 11 37 277 110 0
    (by decide) prime_11 upper_11_277 (lower_trivial (oddPrimorial 11) 7)

theorem upper_13_277 : Upper (oddPrimorial 13) 277 110 :=
  upper_step 12 41 277 110 0
    (by decide) prime_12 upper_12_277 (lower_trivial (oddPrimorial 12) 6)

theorem upper_14_277 : Upper (oddPrimorial 14) 277 110 :=
  upper_step 13 43 277 110 0
    (by decide) prime_13 upper_13_277 (lower_trivial (oddPrimorial 13) 6)

theorem upper_15_277 : Upper (oddPrimorial 15) 277 110 :=
  upper_step 14 47 277 110 0
    (by decide) prime_14 upper_14_277 (lower_trivial (oddPrimorial 14) 5)

theorem upper_16_277 : Upper (oddPrimorial 16) 277 110 :=
  upper_step 15 53 277 110 0
    (by decide) prime_15 upper_15_277 (lower_trivial (oddPrimorial 15) 5)

theorem upper_17_277 : Upper (oddPrimorial 17) 277 110 :=
  upper_step 16 59 277 110 0
    (by decide) prime_16 upper_16_277 (lower_trivial (oddPrimorial 16) 4)

theorem upper_18_277 : Upper (oddPrimorial 18) 277 110 :=
  upper_step 17 61 277 110 0
    (by decide) prime_17 upper_17_277 (lower_trivial (oddPrimorial 17) 4)

theorem upper_19_277 : Upper (oddPrimorial 19) 277 110 :=
  upper_step 18 67 277 110 0
    (by decide) prime_18 upper_18_277 (lower_trivial (oddPrimorial 18) 4)

theorem upper_20_277 : Upper (oddPrimorial 20) 277 110 :=
  upper_step 19 71 277 110 0
    (by decide) prime_19 upper_19_277 (lower_trivial (oddPrimorial 19) 3)

theorem upper_21_277 : Upper (oddPrimorial 21) 277 110 :=
  upper_step 20 73 277 110 0
    (by decide) prime_20 upper_20_277 (lower_trivial (oddPrimorial 20) 3)

theorem upper_22_277 : Upper (oddPrimorial 22) 277 110 :=
  upper_step 21 79 277 110 0
    (by decide) prime_21 upper_21_277 (lower_trivial (oddPrimorial 21) 3)

theorem upper_23_277 : Upper (oddPrimorial 23) 277 110 :=
  upper_step 22 83 277 110 0
    (by decide) prime_22 upper_22_277 (lower_trivial (oddPrimorial 22) 3)

theorem upper_24_277 : Upper (oddPrimorial 24) 277 110 :=
  upper_step 23 89 277 110 0
    (by decide) prime_23 upper_23_277 (lower_trivial (oddPrimorial 23) 3)

theorem upper_25_277 : Upper (oddPrimorial 25) 277 110 :=
  upper_step 24 97 277 110 0
    (by decide) prime_24 upper_24_277 (lower_trivial (oddPrimorial 24) 2)

theorem upper_26_277 : Upper (oddPrimorial 26) 277 110 :=
  upper_step 25 101 277 110 0
    (by decide) prime_25 upper_25_277 (lower_trivial (oddPrimorial 25) 2)

theorem upper_27_277 : Upper (oddPrimorial 27) 277 110 :=
  upper_step 26 103 277 110 0
    (by decide) prime_26 upper_26_277 (lower_trivial (oddPrimorial 26) 2)

theorem upper_28_277 : Upper (oddPrimorial 28) 277 110 :=
  upper_step 27 107 277 110 0
    (by decide) prime_27 upper_27_277 (lower_trivial (oddPrimorial 27) 2)

theorem upper_29_277 : Upper (oddPrimorial 29) 277 110 :=
  upper_step 28 109 277 110 0
    (by decide) prime_28 upper_28_277 (lower_trivial (oddPrimorial 28) 2)

theorem upper_30_277 : Upper (oddPrimorial 30) 277 110 :=
  upper_step 29 113 277 110 0
    (by decide) prime_29 upper_29_277 (lower_trivial (oddPrimorial 29) 2)

theorem upper_31_277 : Upper (oddPrimorial 31) 277 110 :=
  upper_step 30 127 277 110 0
    (by decide) prime_30 upper_30_277 (lower_trivial (oddPrimorial 30) 2)

theorem upper_32_277 : Upper (oddPrimorial 32) 277 110 :=
  upper_step 31 131 277 110 0
    (by decide) prime_31 upper_31_277 (lower_trivial (oddPrimorial 31) 2)

theorem upper_33_277 : Upper (oddPrimorial 33) 277 110 :=
  upper_step 32 137 277 110 0
    (by decide) prime_32 upper_32_277 (lower_trivial (oddPrimorial 32) 2)

theorem upper_34_277 : Upper (oddPrimorial 34) 277 110 :=
  upper_step 33 139 277 110 0
    (by decide) prime_33 upper_33_277 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_277 : Upper (oddPrimorial 35) 277 110 :=
  upper_step 34 149 277 110 0
    (by decide) prime_34 upper_34_277 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_277 : Upper (oddPrimorial 36) 277 110 :=
  upper_step 35 151 277 110 0
    (by decide) prime_35 upper_35_277 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_277 : Upper (oddPrimorial 37) 277 110 :=
  upper_step 36 157 277 110 0
    (by decide) prime_36 upper_36_277 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_277 : Upper (oddPrimorial 38) 277 110 :=
  upper_step 37 163 277 110 0
    (by decide) prime_37 upper_37_277 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_277 : Upper (oddPrimorial 39) 277 110 :=
  upper_step 38 167 277 110 0
    (by decide) prime_38 upper_38_277 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_277 : Upper (oddPrimorial 40) 277 110 :=
  upper_step 39 173 277 110 0
    (by decide) prime_39 upper_39_277 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_277 : Upper (oddPrimorial 41) 277 110 :=
  upper_step 40 179 277 110 0
    (by decide) prime_40 upper_40_277 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_277 : Upper (oddPrimorial 42) 277 110 :=
  upper_step 41 181 277 110 0
    (by decide) prime_41 upper_41_277 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_277 : Upper (oddPrimorial 43) 277 110 :=
  upper_step 42 191 277 110 0
    (by decide) prime_42 upper_42_277 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_277 : Upper (oddPrimorial 44) 277 110 :=
  upper_step 43 193 277 110 0
    (by decide) prime_43 upper_43_277 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_277 : Upper (oddPrimorial 45) 277 110 :=
  upper_step 44 197 277 110 0
    (by decide) prime_44 upper_44_277 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_277 : Upper (oddPrimorial 46) 277 110 :=
  upper_step 45 199 277 110 0
    (by decide) prime_45 upper_45_277 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_277 : Upper (oddPrimorial 47) 277 110 :=
  upper_step 46 211 277 110 0
    (by decide) prime_46 upper_46_277 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_277 : Upper (oddPrimorial 48) 277 110 :=
  upper_step 47 223 277 110 0
    (by decide) prime_47 upper_47_277 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_277 : Upper (oddPrimorial 49) 277 110 :=
  upper_step 48 227 277 110 0
    (by decide) prime_48 upper_48_277 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_277 : Upper (oddPrimorial 50) 277 110 :=
  upper_step 49 229 277 110 0
    (by decide) prime_49 upper_49_277 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_277 : Upper (oddPrimorial 51) 277 110 :=
  upper_step 50 233 277 110 0
    (by decide) prime_50 upper_50_277 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_277 : Upper (oddPrimorial 52) 277 110 :=
  upper_step 51 239 277 110 0
    (by decide) prime_51 upper_51_277 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_277 : Upper (oddPrimorial 53) 277 110 :=
  upper_step 52 241 277 110 0
    (by decide) prime_52 upper_52_277 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_277 : Upper (oddPrimorial 54) 277 110 :=
  upper_step 53 251 277 110 0
    (by decide) prime_53 upper_53_277 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_277 : Upper (oddPrimorial 55) 277 110 :=
  upper_step 54 257 277 110 0
    (by decide) prime_54 upper_54_277 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_277 : Upper (oddPrimorial 56) 277 110 :=
  upper_step 55 263 277 110 0
    (by decide) prime_55 upper_55_277 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_277 : Upper (oddPrimorial 57) 277 110 :=
  upper_step 56 269 277 110 0
    (by decide) prime_56 upper_56_277 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_277 : Upper (oddPrimorial 58) 277 110 :=
  upper_step 57 271 277 110 0
    (by decide) prime_57 upper_57_277 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_277 : Upper (oddPrimorial 59) 277 110 :=
  upper_step 58 277 277 110 0
    (by decide) prime_58 upper_58_277 (lower_trivial (oddPrimorial 58) 1)

theorem upper_4_270 : Upper (oddPrimorial 4) 270 125 :=
  upper_base 270 29 wheel_upper_60

theorem upper_5_270 : Upper (oddPrimorial 5) 270 116 :=
  upper_step 4 11 270 125 9
    (by decide) prime_4 upper_4_270 lower_4_24

theorem upper_6_270 : Upper (oddPrimorial 6) 270 110 :=
  upper_step 5 13 270 116 6
    (by decide) prime_5 upper_5_270 lower_5_20

theorem upper_7_270 : Upper (oddPrimorial 7) 270 108 :=
  upper_step 6 17 270 110 2
    (by decide) prime_6 upper_6_270 lower_6_15

theorem upper_8_270 : Upper (oddPrimorial 8) 270 108 :=
  upper_step 7 19 270 108 0
    (by decide) prime_7 upper_7_270 (lower_trivial (oddPrimorial 7) 14)

theorem upper_9_270 : Upper (oddPrimorial 9) 270 108 :=
  upper_step 8 23 270 108 0
    (by decide) prime_8 upper_8_270 (lower_trivial (oddPrimorial 8) 11)

theorem upper_10_270 : Upper (oddPrimorial 10) 270 108 :=
  upper_step 9 29 270 108 0
    (by decide) prime_9 upper_9_270 (lower_trivial (oddPrimorial 9) 9)

theorem upper_11_270 : Upper (oddPrimorial 11) 270 108 :=
  upper_step 10 31 270 108 0
    (by decide) prime_10 upper_10_270 (lower_trivial (oddPrimorial 10) 8)

theorem upper_12_270 : Upper (oddPrimorial 12) 270 108 :=
  upper_step 11 37 270 108 0
    (by decide) prime_11 upper_11_270 (lower_trivial (oddPrimorial 11) 7)

theorem upper_13_270 : Upper (oddPrimorial 13) 270 108 :=
  upper_step 12 41 270 108 0
    (by decide) prime_12 upper_12_270 (lower_trivial (oddPrimorial 12) 6)

theorem upper_14_270 : Upper (oddPrimorial 14) 270 108 :=
  upper_step 13 43 270 108 0
    (by decide) prime_13 upper_13_270 (lower_trivial (oddPrimorial 13) 6)

theorem upper_15_270 : Upper (oddPrimorial 15) 270 108 :=
  upper_step 14 47 270 108 0
    (by decide) prime_14 upper_14_270 (lower_trivial (oddPrimorial 14) 5)

theorem upper_16_270 : Upper (oddPrimorial 16) 270 108 :=
  upper_step 15 53 270 108 0
    (by decide) prime_15 upper_15_270 (lower_trivial (oddPrimorial 15) 5)

theorem upper_17_270 : Upper (oddPrimorial 17) 270 108 :=
  upper_step 16 59 270 108 0
    (by decide) prime_16 upper_16_270 (lower_trivial (oddPrimorial 16) 4)

theorem upper_18_270 : Upper (oddPrimorial 18) 270 108 :=
  upper_step 17 61 270 108 0
    (by decide) prime_17 upper_17_270 (lower_trivial (oddPrimorial 17) 4)

theorem upper_19_270 : Upper (oddPrimorial 19) 270 108 :=
  upper_step 18 67 270 108 0
    (by decide) prime_18 upper_18_270 (lower_trivial (oddPrimorial 18) 4)

theorem upper_20_270 : Upper (oddPrimorial 20) 270 108 :=
  upper_step 19 71 270 108 0
    (by decide) prime_19 upper_19_270 (lower_trivial (oddPrimorial 19) 3)

theorem upper_21_270 : Upper (oddPrimorial 21) 270 108 :=
  upper_step 20 73 270 108 0
    (by decide) prime_20 upper_20_270 (lower_trivial (oddPrimorial 20) 3)

theorem upper_22_270 : Upper (oddPrimorial 22) 270 108 :=
  upper_step 21 79 270 108 0
    (by decide) prime_21 upper_21_270 (lower_trivial (oddPrimorial 21) 3)

theorem upper_23_270 : Upper (oddPrimorial 23) 270 108 :=
  upper_step 22 83 270 108 0
    (by decide) prime_22 upper_22_270 (lower_trivial (oddPrimorial 22) 3)

theorem upper_24_270 : Upper (oddPrimorial 24) 270 108 :=
  upper_step 23 89 270 108 0
    (by decide) prime_23 upper_23_270 (lower_trivial (oddPrimorial 23) 3)

theorem upper_25_270 : Upper (oddPrimorial 25) 270 108 :=
  upper_step 24 97 270 108 0
    (by decide) prime_24 upper_24_270 (lower_trivial (oddPrimorial 24) 2)

theorem upper_26_270 : Upper (oddPrimorial 26) 270 108 :=
  upper_step 25 101 270 108 0
    (by decide) prime_25 upper_25_270 (lower_trivial (oddPrimorial 25) 2)

theorem upper_27_270 : Upper (oddPrimorial 27) 270 108 :=
  upper_step 26 103 270 108 0
    (by decide) prime_26 upper_26_270 (lower_trivial (oddPrimorial 26) 2)

theorem upper_28_270 : Upper (oddPrimorial 28) 270 108 :=
  upper_step 27 107 270 108 0
    (by decide) prime_27 upper_27_270 (lower_trivial (oddPrimorial 27) 2)

theorem upper_29_270 : Upper (oddPrimorial 29) 270 108 :=
  upper_step 28 109 270 108 0
    (by decide) prime_28 upper_28_270 (lower_trivial (oddPrimorial 28) 2)

theorem upper_30_270 : Upper (oddPrimorial 30) 270 108 :=
  upper_step 29 113 270 108 0
    (by decide) prime_29 upper_29_270 (lower_trivial (oddPrimorial 29) 2)

theorem upper_31_270 : Upper (oddPrimorial 31) 270 108 :=
  upper_step 30 127 270 108 0
    (by decide) prime_30 upper_30_270 (lower_trivial (oddPrimorial 30) 2)

theorem upper_32_270 : Upper (oddPrimorial 32) 270 108 :=
  upper_step 31 131 270 108 0
    (by decide) prime_31 upper_31_270 (lower_trivial (oddPrimorial 31) 2)

theorem upper_33_270 : Upper (oddPrimorial 33) 270 108 :=
  upper_step 32 137 270 108 0
    (by decide) prime_32 upper_32_270 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_270 : Upper (oddPrimorial 34) 270 108 :=
  upper_step 33 139 270 108 0
    (by decide) prime_33 upper_33_270 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_270 : Upper (oddPrimorial 35) 270 108 :=
  upper_step 34 149 270 108 0
    (by decide) prime_34 upper_34_270 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_270 : Upper (oddPrimorial 36) 270 108 :=
  upper_step 35 151 270 108 0
    (by decide) prime_35 upper_35_270 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_270 : Upper (oddPrimorial 37) 270 108 :=
  upper_step 36 157 270 108 0
    (by decide) prime_36 upper_36_270 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_270 : Upper (oddPrimorial 38) 270 108 :=
  upper_step 37 163 270 108 0
    (by decide) prime_37 upper_37_270 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_270 : Upper (oddPrimorial 39) 270 108 :=
  upper_step 38 167 270 108 0
    (by decide) prime_38 upper_38_270 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_270 : Upper (oddPrimorial 40) 270 108 :=
  upper_step 39 173 270 108 0
    (by decide) prime_39 upper_39_270 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_270 : Upper (oddPrimorial 41) 270 108 :=
  upper_step 40 179 270 108 0
    (by decide) prime_40 upper_40_270 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_270 : Upper (oddPrimorial 42) 270 108 :=
  upper_step 41 181 270 108 0
    (by decide) prime_41 upper_41_270 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_270 : Upper (oddPrimorial 43) 270 108 :=
  upper_step 42 191 270 108 0
    (by decide) prime_42 upper_42_270 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_270 : Upper (oddPrimorial 44) 270 108 :=
  upper_step 43 193 270 108 0
    (by decide) prime_43 upper_43_270 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_270 : Upper (oddPrimorial 45) 270 108 :=
  upper_step 44 197 270 108 0
    (by decide) prime_44 upper_44_270 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_270 : Upper (oddPrimorial 46) 270 108 :=
  upper_step 45 199 270 108 0
    (by decide) prime_45 upper_45_270 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_270 : Upper (oddPrimorial 47) 270 108 :=
  upper_step 46 211 270 108 0
    (by decide) prime_46 upper_46_270 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_270 : Upper (oddPrimorial 48) 270 108 :=
  upper_step 47 223 270 108 0
    (by decide) prime_47 upper_47_270 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_270 : Upper (oddPrimorial 49) 270 108 :=
  upper_step 48 227 270 108 0
    (by decide) prime_48 upper_48_270 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_270 : Upper (oddPrimorial 50) 270 108 :=
  upper_step 49 229 270 108 0
    (by decide) prime_49 upper_49_270 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_270 : Upper (oddPrimorial 51) 270 108 :=
  upper_step 50 233 270 108 0
    (by decide) prime_50 upper_50_270 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_270 : Upper (oddPrimorial 52) 270 108 :=
  upper_step 51 239 270 108 0
    (by decide) prime_51 upper_51_270 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_270 : Upper (oddPrimorial 53) 270 108 :=
  upper_step 52 241 270 108 0
    (by decide) prime_52 upper_52_270 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_270 : Upper (oddPrimorial 54) 270 108 :=
  upper_step 53 251 270 108 0
    (by decide) prime_53 upper_53_270 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_270 : Upper (oddPrimorial 55) 270 108 :=
  upper_step 54 257 270 108 0
    (by decide) prime_54 upper_54_270 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_270 : Upper (oddPrimorial 56) 270 108 :=
  upper_step 55 263 270 108 0
    (by decide) prime_55 upper_55_270 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_270 : Upper (oddPrimorial 57) 270 108 :=
  upper_step 56 269 270 108 0
    (by decide) prime_56 upper_56_270 (lower_trivial (oddPrimorial 56) 1)

theorem upper_4_832 : Upper (oddPrimorial 4) 832 382 :=
  upper_base 832 46 wheel_upper_97

theorem upper_5_832 : Upper (oddPrimorial 5) 832 349 :=
  upper_step 4 11 832 382 33
    (by decide) prime_4 upper_4_832 lower_4_75

theorem upper_6_832 : Upper (oddPrimorial 6) 832 325 :=
  upper_step 5 13 832 349 24
    (by decide) prime_5 upper_5_832 lower_5_64

theorem upper_7_832 : Upper (oddPrimorial 7) 832 311 :=
  upper_step 6 17 832 325 14
    (by decide) prime_6 upper_6_832 lower_6_48

theorem upper_8_832 : Upper (oddPrimorial 8) 832 301 :=
  upper_step 7 19 832 311 10
    (by decide) prime_7 upper_7_832 lower_7_43

theorem upper_9_832 : Upper (oddPrimorial 9) 832 295 :=
  upper_step 8 23 832 301 6
    (by decide) prime_8 upper_8_832 lower_8_36

theorem upper_10_832 : Upper (oddPrimorial 10) 832 294 :=
  upper_step 9 29 832 295 1
    (by decide) prime_9 upper_9_832 lower_9_28

theorem upper_11_832 : Upper (oddPrimorial 11) 832 294 :=
  upper_step 10 31 832 294 0
    (by decide) prime_10 upper_10_832 (lower_trivial (oddPrimorial 10) 26)

theorem upper_12_832 : Upper (oddPrimorial 12) 832 294 :=
  upper_step 11 37 832 294 0
    (by decide) prime_11 upper_11_832 (lower_trivial (oddPrimorial 11) 22)

theorem upper_13_832 : Upper (oddPrimorial 13) 832 294 :=
  upper_step 12 41 832 294 0
    (by decide) prime_12 upper_12_832 (lower_trivial (oddPrimorial 12) 20)

theorem upper_14_832 : Upper (oddPrimorial 14) 832 294 :=
  upper_step 13 43 832 294 0
    (by decide) prime_13 upper_13_832 (lower_trivial (oddPrimorial 13) 19)

theorem upper_15_832 : Upper (oddPrimorial 15) 832 294 :=
  upper_step 14 47 832 294 0
    (by decide) prime_14 upper_14_832 (lower_trivial (oddPrimorial 14) 17)

theorem upper_16_832 : Upper (oddPrimorial 16) 832 294 :=
  upper_step 15 53 832 294 0
    (by decide) prime_15 upper_15_832 (lower_trivial (oddPrimorial 15) 15)

theorem upper_17_832 : Upper (oddPrimorial 17) 832 294 :=
  upper_step 16 59 832 294 0
    (by decide) prime_16 upper_16_832 (lower_trivial (oddPrimorial 16) 14)

theorem upper_18_832 : Upper (oddPrimorial 18) 832 294 :=
  upper_step 17 61 832 294 0
    (by decide) prime_17 upper_17_832 (lower_trivial (oddPrimorial 17) 13)

theorem upper_19_832 : Upper (oddPrimorial 19) 832 294 :=
  upper_step 18 67 832 294 0
    (by decide) prime_18 upper_18_832 (lower_trivial (oddPrimorial 18) 12)

theorem upper_20_832 : Upper (oddPrimorial 20) 832 294 :=
  upper_step 19 71 832 294 0
    (by decide) prime_19 upper_19_832 (lower_trivial (oddPrimorial 19) 11)

theorem upper_21_832 : Upper (oddPrimorial 21) 832 294 :=
  upper_step 20 73 832 294 0
    (by decide) prime_20 upper_20_832 (lower_trivial (oddPrimorial 20) 11)

theorem upper_22_832 : Upper (oddPrimorial 22) 832 294 :=
  upper_step 21 79 832 294 0
    (by decide) prime_21 upper_21_832 (lower_trivial (oddPrimorial 21) 10)

theorem upper_23_832 : Upper (oddPrimorial 23) 832 294 :=
  upper_step 22 83 832 294 0
    (by decide) prime_22 upper_22_832 (lower_trivial (oddPrimorial 22) 10)

theorem upper_24_832 : Upper (oddPrimorial 24) 832 294 :=
  upper_step 23 89 832 294 0
    (by decide) prime_23 upper_23_832 (lower_trivial (oddPrimorial 23) 9)

theorem upper_25_832 : Upper (oddPrimorial 25) 832 294 :=
  upper_step 24 97 832 294 0
    (by decide) prime_24 upper_24_832 (lower_trivial (oddPrimorial 24) 8)

theorem upper_26_832 : Upper (oddPrimorial 26) 832 294 :=
  upper_step 25 101 832 294 0
    (by decide) prime_25 upper_25_832 (lower_trivial (oddPrimorial 25) 8)

theorem upper_27_832 : Upper (oddPrimorial 27) 832 294 :=
  upper_step 26 103 832 294 0
    (by decide) prime_26 upper_26_832 (lower_trivial (oddPrimorial 26) 8)

theorem upper_28_832 : Upper (oddPrimorial 28) 832 294 :=
  upper_step 27 107 832 294 0
    (by decide) prime_27 upper_27_832 (lower_trivial (oddPrimorial 27) 7)

theorem upper_29_832 : Upper (oddPrimorial 29) 832 294 :=
  upper_step 28 109 832 294 0
    (by decide) prime_28 upper_28_832 (lower_trivial (oddPrimorial 28) 7)

theorem upper_30_832 : Upper (oddPrimorial 30) 832 294 :=
  upper_step 29 113 832 294 0
    (by decide) prime_29 upper_29_832 (lower_trivial (oddPrimorial 29) 7)

theorem upper_31_832 : Upper (oddPrimorial 31) 832 294 :=
  upper_step 30 127 832 294 0
    (by decide) prime_30 upper_30_832 (lower_trivial (oddPrimorial 30) 6)

theorem upper_32_832 : Upper (oddPrimorial 32) 832 294 :=
  upper_step 31 131 832 294 0
    (by decide) prime_31 upper_31_832 (lower_trivial (oddPrimorial 31) 6)

theorem upper_33_832 : Upper (oddPrimorial 33) 832 294 :=
  upper_step 32 137 832 294 0
    (by decide) prime_32 upper_32_832 (lower_trivial (oddPrimorial 32) 6)

theorem upper_34_832 : Upper (oddPrimorial 34) 832 294 :=
  upper_step 33 139 832 294 0
    (by decide) prime_33 upper_33_832 (lower_trivial (oddPrimorial 33) 5)

theorem upper_35_832 : Upper (oddPrimorial 35) 832 294 :=
  upper_step 34 149 832 294 0
    (by decide) prime_34 upper_34_832 (lower_trivial (oddPrimorial 34) 5)

theorem upper_36_832 : Upper (oddPrimorial 36) 832 294 :=
  upper_step 35 151 832 294 0
    (by decide) prime_35 upper_35_832 (lower_trivial (oddPrimorial 35) 5)

theorem upper_37_832 : Upper (oddPrimorial 37) 832 294 :=
  upper_step 36 157 832 294 0
    (by decide) prime_36 upper_36_832 (lower_trivial (oddPrimorial 36) 5)

theorem upper_38_832 : Upper (oddPrimorial 38) 832 294 :=
  upper_step 37 163 832 294 0
    (by decide) prime_37 upper_37_832 (lower_trivial (oddPrimorial 37) 5)

theorem upper_39_832 : Upper (oddPrimorial 39) 832 294 :=
  upper_step 38 167 832 294 0
    (by decide) prime_38 upper_38_832 (lower_trivial (oddPrimorial 38) 4)

theorem upper_40_832 : Upper (oddPrimorial 40) 832 294 :=
  upper_step 39 173 832 294 0
    (by decide) prime_39 upper_39_832 (lower_trivial (oddPrimorial 39) 4)

theorem upper_41_832 : Upper (oddPrimorial 41) 832 294 :=
  upper_step 40 179 832 294 0
    (by decide) prime_40 upper_40_832 (lower_trivial (oddPrimorial 40) 4)

theorem upper_42_832 : Upper (oddPrimorial 42) 832 294 :=
  upper_step 41 181 832 294 0
    (by decide) prime_41 upper_41_832 (lower_trivial (oddPrimorial 41) 4)

theorem upper_43_832 : Upper (oddPrimorial 43) 832 294 :=
  upper_step 42 191 832 294 0
    (by decide) prime_42 upper_42_832 (lower_trivial (oddPrimorial 42) 4)

theorem upper_44_832 : Upper (oddPrimorial 44) 832 294 :=
  upper_step 43 193 832 294 0
    (by decide) prime_43 upper_43_832 (lower_trivial (oddPrimorial 43) 4)

theorem upper_45_832 : Upper (oddPrimorial 45) 832 294 :=
  upper_step 44 197 832 294 0
    (by decide) prime_44 upper_44_832 (lower_trivial (oddPrimorial 44) 4)

theorem upper_46_832 : Upper (oddPrimorial 46) 832 294 :=
  upper_step 45 199 832 294 0
    (by decide) prime_45 upper_45_832 (lower_trivial (oddPrimorial 45) 4)

theorem upper_47_832 : Upper (oddPrimorial 47) 832 294 :=
  upper_step 46 211 832 294 0
    (by decide) prime_46 upper_46_832 (lower_trivial (oddPrimorial 46) 3)

theorem upper_48_832 : Upper (oddPrimorial 48) 832 294 :=
  upper_step 47 223 832 294 0
    (by decide) prime_47 upper_47_832 (lower_trivial (oddPrimorial 47) 3)

theorem upper_49_832 : Upper (oddPrimorial 49) 832 294 :=
  upper_step 48 227 832 294 0
    (by decide) prime_48 upper_48_832 (lower_trivial (oddPrimorial 48) 3)

theorem upper_50_832 : Upper (oddPrimorial 50) 832 294 :=
  upper_step 49 229 832 294 0
    (by decide) prime_49 upper_49_832 (lower_trivial (oddPrimorial 49) 3)

theorem upper_51_832 : Upper (oddPrimorial 51) 832 294 :=
  upper_step 50 233 832 294 0
    (by decide) prime_50 upper_50_832 (lower_trivial (oddPrimorial 50) 3)

theorem upper_52_832 : Upper (oddPrimorial 52) 832 294 :=
  upper_step 51 239 832 294 0
    (by decide) prime_51 upper_51_832 (lower_trivial (oddPrimorial 51) 3)

theorem upper_53_832 : Upper (oddPrimorial 53) 832 294 :=
  upper_step 52 241 832 294 0
    (by decide) prime_52 upper_52_832 (lower_trivial (oddPrimorial 52) 3)

theorem upper_54_832 : Upper (oddPrimorial 54) 832 294 :=
  upper_step 53 251 832 294 0
    (by decide) prime_53 upper_53_832 (lower_trivial (oddPrimorial 53) 3)

theorem upper_55_832 : Upper (oddPrimorial 55) 832 294 :=
  upper_step 54 257 832 294 0
    (by decide) prime_54 upper_54_832 (lower_trivial (oddPrimorial 54) 3)

theorem upper_56_832 : Upper (oddPrimorial 56) 832 294 :=
  upper_step 55 263 832 294 0
    (by decide) prime_55 upper_55_832 (lower_trivial (oddPrimorial 55) 3)

theorem upper_4_261 : Upper (oddPrimorial 4) 261 121 :=
  upper_base 261 25 wheel_upper_51

theorem upper_5_261 : Upper (oddPrimorial 5) 261 112 :=
  upper_step 4 11 261 121 9
    (by decide) prime_4 upper_4_261 lower_4_23

theorem upper_6_261 : Upper (oddPrimorial 6) 261 106 :=
  upper_step 5 13 261 112 6
    (by decide) prime_5 upper_5_261 lower_5_20

theorem upper_7_261 : Upper (oddPrimorial 7) 261 104 :=
  upper_step 6 17 261 106 2
    (by decide) prime_6 upper_6_261 lower_6_15

theorem upper_8_261 : Upper (oddPrimorial 8) 261 104 :=
  upper_step 7 19 261 104 0
    (by decide) prime_7 upper_7_261 (lower_trivial (oddPrimorial 7) 13)

theorem upper_9_261 : Upper (oddPrimorial 9) 261 104 :=
  upper_step 8 23 261 104 0
    (by decide) prime_8 upper_8_261 (lower_trivial (oddPrimorial 8) 11)

theorem upper_10_261 : Upper (oddPrimorial 10) 261 104 :=
  upper_step 9 29 261 104 0
    (by decide) prime_9 upper_9_261 (lower_trivial (oddPrimorial 9) 9)

theorem upper_11_261 : Upper (oddPrimorial 11) 261 104 :=
  upper_step 10 31 261 104 0
    (by decide) prime_10 upper_10_261 (lower_trivial (oddPrimorial 10) 8)

theorem upper_12_261 : Upper (oddPrimorial 12) 261 104 :=
  upper_step 11 37 261 104 0
    (by decide) prime_11 upper_11_261 (lower_trivial (oddPrimorial 11) 7)

theorem upper_13_261 : Upper (oddPrimorial 13) 261 104 :=
  upper_step 12 41 261 104 0
    (by decide) prime_12 upper_12_261 (lower_trivial (oddPrimorial 12) 6)

theorem upper_14_261 : Upper (oddPrimorial 14) 261 104 :=
  upper_step 13 43 261 104 0
    (by decide) prime_13 upper_13_261 (lower_trivial (oddPrimorial 13) 6)

theorem upper_15_261 : Upper (oddPrimorial 15) 261 104 :=
  upper_step 14 47 261 104 0
    (by decide) prime_14 upper_14_261 (lower_trivial (oddPrimorial 14) 5)

theorem upper_16_261 : Upper (oddPrimorial 16) 261 104 :=
  upper_step 15 53 261 104 0
    (by decide) prime_15 upper_15_261 (lower_trivial (oddPrimorial 15) 4)

theorem upper_17_261 : Upper (oddPrimorial 17) 261 104 :=
  upper_step 16 59 261 104 0
    (by decide) prime_16 upper_16_261 (lower_trivial (oddPrimorial 16) 4)

theorem upper_18_261 : Upper (oddPrimorial 18) 261 104 :=
  upper_step 17 61 261 104 0
    (by decide) prime_17 upper_17_261 (lower_trivial (oddPrimorial 17) 4)

theorem upper_19_261 : Upper (oddPrimorial 19) 261 104 :=
  upper_step 18 67 261 104 0
    (by decide) prime_18 upper_18_261 (lower_trivial (oddPrimorial 18) 3)

theorem upper_20_261 : Upper (oddPrimorial 20) 261 104 :=
  upper_step 19 71 261 104 0
    (by decide) prime_19 upper_19_261 (lower_trivial (oddPrimorial 19) 3)

theorem upper_21_261 : Upper (oddPrimorial 21) 261 104 :=
  upper_step 20 73 261 104 0
    (by decide) prime_20 upper_20_261 (lower_trivial (oddPrimorial 20) 3)

theorem upper_22_261 : Upper (oddPrimorial 22) 261 104 :=
  upper_step 21 79 261 104 0
    (by decide) prime_21 upper_21_261 (lower_trivial (oddPrimorial 21) 3)

theorem upper_23_261 : Upper (oddPrimorial 23) 261 104 :=
  upper_step 22 83 261 104 0
    (by decide) prime_22 upper_22_261 (lower_trivial (oddPrimorial 22) 3)

theorem upper_24_261 : Upper (oddPrimorial 24) 261 104 :=
  upper_step 23 89 261 104 0
    (by decide) prime_23 upper_23_261 (lower_trivial (oddPrimorial 23) 2)

theorem upper_25_261 : Upper (oddPrimorial 25) 261 104 :=
  upper_step 24 97 261 104 0
    (by decide) prime_24 upper_24_261 (lower_trivial (oddPrimorial 24) 2)

theorem upper_26_261 : Upper (oddPrimorial 26) 261 104 :=
  upper_step 25 101 261 104 0
    (by decide) prime_25 upper_25_261 (lower_trivial (oddPrimorial 25) 2)

theorem upper_27_261 : Upper (oddPrimorial 27) 261 104 :=
  upper_step 26 103 261 104 0
    (by decide) prime_26 upper_26_261 (lower_trivial (oddPrimorial 26) 2)

theorem upper_28_261 : Upper (oddPrimorial 28) 261 104 :=
  upper_step 27 107 261 104 0
    (by decide) prime_27 upper_27_261 (lower_trivial (oddPrimorial 27) 2)

theorem upper_29_261 : Upper (oddPrimorial 29) 261 104 :=
  upper_step 28 109 261 104 0
    (by decide) prime_28 upper_28_261 (lower_trivial (oddPrimorial 28) 2)

theorem upper_30_261 : Upper (oddPrimorial 30) 261 104 :=
  upper_step 29 113 261 104 0
    (by decide) prime_29 upper_29_261 (lower_trivial (oddPrimorial 29) 2)

theorem upper_31_261 : Upper (oddPrimorial 31) 261 104 :=
  upper_step 30 127 261 104 0
    (by decide) prime_30 upper_30_261 (lower_trivial (oddPrimorial 30) 2)

theorem upper_32_261 : Upper (oddPrimorial 32) 261 104 :=
  upper_step 31 131 261 104 0
    (by decide) prime_31 upper_31_261 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_261 : Upper (oddPrimorial 33) 261 104 :=
  upper_step 32 137 261 104 0
    (by decide) prime_32 upper_32_261 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_261 : Upper (oddPrimorial 34) 261 104 :=
  upper_step 33 139 261 104 0
    (by decide) prime_33 upper_33_261 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_261 : Upper (oddPrimorial 35) 261 104 :=
  upper_step 34 149 261 104 0
    (by decide) prime_34 upper_34_261 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_261 : Upper (oddPrimorial 36) 261 104 :=
  upper_step 35 151 261 104 0
    (by decide) prime_35 upper_35_261 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_261 : Upper (oddPrimorial 37) 261 104 :=
  upper_step 36 157 261 104 0
    (by decide) prime_36 upper_36_261 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_261 : Upper (oddPrimorial 38) 261 104 :=
  upper_step 37 163 261 104 0
    (by decide) prime_37 upper_37_261 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_261 : Upper (oddPrimorial 39) 261 104 :=
  upper_step 38 167 261 104 0
    (by decide) prime_38 upper_38_261 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_261 : Upper (oddPrimorial 40) 261 104 :=
  upper_step 39 173 261 104 0
    (by decide) prime_39 upper_39_261 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_261 : Upper (oddPrimorial 41) 261 104 :=
  upper_step 40 179 261 104 0
    (by decide) prime_40 upper_40_261 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_261 : Upper (oddPrimorial 42) 261 104 :=
  upper_step 41 181 261 104 0
    (by decide) prime_41 upper_41_261 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_261 : Upper (oddPrimorial 43) 261 104 :=
  upper_step 42 191 261 104 0
    (by decide) prime_42 upper_42_261 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_261 : Upper (oddPrimorial 44) 261 104 :=
  upper_step 43 193 261 104 0
    (by decide) prime_43 upper_43_261 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_261 : Upper (oddPrimorial 45) 261 104 :=
  upper_step 44 197 261 104 0
    (by decide) prime_44 upper_44_261 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_261 : Upper (oddPrimorial 46) 261 104 :=
  upper_step 45 199 261 104 0
    (by decide) prime_45 upper_45_261 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_261 : Upper (oddPrimorial 47) 261 104 :=
  upper_step 46 211 261 104 0
    (by decide) prime_46 upper_46_261 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_261 : Upper (oddPrimorial 48) 261 104 :=
  upper_step 47 223 261 104 0
    (by decide) prime_47 upper_47_261 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_261 : Upper (oddPrimorial 49) 261 104 :=
  upper_step 48 227 261 104 0
    (by decide) prime_48 upper_48_261 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_261 : Upper (oddPrimorial 50) 261 104 :=
  upper_step 49 229 261 104 0
    (by decide) prime_49 upper_49_261 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_261 : Upper (oddPrimorial 51) 261 104 :=
  upper_step 50 233 261 104 0
    (by decide) prime_50 upper_50_261 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_261 : Upper (oddPrimorial 52) 261 104 :=
  upper_step 51 239 261 104 0
    (by decide) prime_51 upper_51_261 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_261 : Upper (oddPrimorial 53) 261 104 :=
  upper_step 52 241 261 104 0
    (by decide) prime_52 upper_52_261 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_261 : Upper (oddPrimorial 54) 261 104 :=
  upper_step 53 251 261 104 0
    (by decide) prime_53 upper_53_261 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_261 : Upper (oddPrimorial 55) 261 104 :=
  upper_step 54 257 261 104 0
    (by decide) prime_54 upper_54_261 (lower_trivial (oddPrimorial 54) 1)

theorem upper_4_254 : Upper (oddPrimorial 4) 254 118 :=
  upper_base 254 22 wheel_upper_44

theorem upper_5_254 : Upper (oddPrimorial 5) 254 109 :=
  upper_step 4 11 254 118 9
    (by decide) prime_4 upper_4_254 lower_4_23

theorem upper_6_254 : Upper (oddPrimorial 6) 254 104 :=
  upper_step 5 13 254 109 5
    (by decide) prime_5 upper_5_254 lower_5_19

theorem upper_7_254 : Upper (oddPrimorial 7) 254 103 :=
  upper_step 6 17 254 104 1
    (by decide) prime_6 upper_6_254 lower_6_14

theorem upper_8_254 : Upper (oddPrimorial 8) 254 103 :=
  upper_step 7 19 254 103 0
    (by decide) prime_7 upper_7_254 (lower_trivial (oddPrimorial 7) 13)

theorem upper_9_254 : Upper (oddPrimorial 9) 254 103 :=
  upper_step 8 23 254 103 0
    (by decide) prime_8 upper_8_254 (lower_trivial (oddPrimorial 8) 11)

theorem upper_10_254 : Upper (oddPrimorial 10) 254 103 :=
  upper_step 9 29 254 103 0
    (by decide) prime_9 upper_9_254 (lower_trivial (oddPrimorial 9) 8)

theorem upper_11_254 : Upper (oddPrimorial 11) 254 103 :=
  upper_step 10 31 254 103 0
    (by decide) prime_10 upper_10_254 (lower_trivial (oddPrimorial 10) 8)

theorem upper_12_254 : Upper (oddPrimorial 12) 254 103 :=
  upper_step 11 37 254 103 0
    (by decide) prime_11 upper_11_254 (lower_trivial (oddPrimorial 11) 6)

theorem upper_13_254 : Upper (oddPrimorial 13) 254 103 :=
  upper_step 12 41 254 103 0
    (by decide) prime_12 upper_12_254 (lower_trivial (oddPrimorial 12) 6)

theorem upper_14_254 : Upper (oddPrimorial 14) 254 103 :=
  upper_step 13 43 254 103 0
    (by decide) prime_13 upper_13_254 (lower_trivial (oddPrimorial 13) 5)

theorem upper_15_254 : Upper (oddPrimorial 15) 254 103 :=
  upper_step 14 47 254 103 0
    (by decide) prime_14 upper_14_254 (lower_trivial (oddPrimorial 14) 5)

theorem upper_16_254 : Upper (oddPrimorial 16) 254 103 :=
  upper_step 15 53 254 103 0
    (by decide) prime_15 upper_15_254 (lower_trivial (oddPrimorial 15) 4)

theorem upper_17_254 : Upper (oddPrimorial 17) 254 103 :=
  upper_step 16 59 254 103 0
    (by decide) prime_16 upper_16_254 (lower_trivial (oddPrimorial 16) 4)

theorem upper_18_254 : Upper (oddPrimorial 18) 254 103 :=
  upper_step 17 61 254 103 0
    (by decide) prime_17 upper_17_254 (lower_trivial (oddPrimorial 17) 4)

theorem upper_19_254 : Upper (oddPrimorial 19) 254 103 :=
  upper_step 18 67 254 103 0
    (by decide) prime_18 upper_18_254 (lower_trivial (oddPrimorial 18) 3)

theorem upper_20_254 : Upper (oddPrimorial 20) 254 103 :=
  upper_step 19 71 254 103 0
    (by decide) prime_19 upper_19_254 (lower_trivial (oddPrimorial 19) 3)

theorem upper_21_254 : Upper (oddPrimorial 21) 254 103 :=
  upper_step 20 73 254 103 0
    (by decide) prime_20 upper_20_254 (lower_trivial (oddPrimorial 20) 3)

theorem upper_22_254 : Upper (oddPrimorial 22) 254 103 :=
  upper_step 21 79 254 103 0
    (by decide) prime_21 upper_21_254 (lower_trivial (oddPrimorial 21) 3)

theorem upper_23_254 : Upper (oddPrimorial 23) 254 103 :=
  upper_step 22 83 254 103 0
    (by decide) prime_22 upper_22_254 (lower_trivial (oddPrimorial 22) 3)

theorem upper_24_254 : Upper (oddPrimorial 24) 254 103 :=
  upper_step 23 89 254 103 0
    (by decide) prime_23 upper_23_254 (lower_trivial (oddPrimorial 23) 2)

theorem upper_25_254 : Upper (oddPrimorial 25) 254 103 :=
  upper_step 24 97 254 103 0
    (by decide) prime_24 upper_24_254 (lower_trivial (oddPrimorial 24) 2)

theorem upper_26_254 : Upper (oddPrimorial 26) 254 103 :=
  upper_step 25 101 254 103 0
    (by decide) prime_25 upper_25_254 (lower_trivial (oddPrimorial 25) 2)

theorem upper_27_254 : Upper (oddPrimorial 27) 254 103 :=
  upper_step 26 103 254 103 0
    (by decide) prime_26 upper_26_254 (lower_trivial (oddPrimorial 26) 2)

theorem upper_28_254 : Upper (oddPrimorial 28) 254 103 :=
  upper_step 27 107 254 103 0
    (by decide) prime_27 upper_27_254 (lower_trivial (oddPrimorial 27) 2)

theorem upper_29_254 : Upper (oddPrimorial 29) 254 103 :=
  upper_step 28 109 254 103 0
    (by decide) prime_28 upper_28_254 (lower_trivial (oddPrimorial 28) 2)

theorem upper_30_254 : Upper (oddPrimorial 30) 254 103 :=
  upper_step 29 113 254 103 0
    (by decide) prime_29 upper_29_254 (lower_trivial (oddPrimorial 29) 2)

theorem upper_31_254 : Upper (oddPrimorial 31) 254 103 :=
  upper_step 30 127 254 103 0
    (by decide) prime_30 upper_30_254 (lower_trivial (oddPrimorial 30) 2)

theorem upper_32_254 : Upper (oddPrimorial 32) 254 103 :=
  upper_step 31 131 254 103 0
    (by decide) prime_31 upper_31_254 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_254 : Upper (oddPrimorial 33) 254 103 :=
  upper_step 32 137 254 103 0
    (by decide) prime_32 upper_32_254 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_254 : Upper (oddPrimorial 34) 254 103 :=
  upper_step 33 139 254 103 0
    (by decide) prime_33 upper_33_254 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_254 : Upper (oddPrimorial 35) 254 103 :=
  upper_step 34 149 254 103 0
    (by decide) prime_34 upper_34_254 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_254 : Upper (oddPrimorial 36) 254 103 :=
  upper_step 35 151 254 103 0
    (by decide) prime_35 upper_35_254 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_254 : Upper (oddPrimorial 37) 254 103 :=
  upper_step 36 157 254 103 0
    (by decide) prime_36 upper_36_254 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_254 : Upper (oddPrimorial 38) 254 103 :=
  upper_step 37 163 254 103 0
    (by decide) prime_37 upper_37_254 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_254 : Upper (oddPrimorial 39) 254 103 :=
  upper_step 38 167 254 103 0
    (by decide) prime_38 upper_38_254 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_254 : Upper (oddPrimorial 40) 254 103 :=
  upper_step 39 173 254 103 0
    (by decide) prime_39 upper_39_254 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_254 : Upper (oddPrimorial 41) 254 103 :=
  upper_step 40 179 254 103 0
    (by decide) prime_40 upper_40_254 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_254 : Upper (oddPrimorial 42) 254 103 :=
  upper_step 41 181 254 103 0
    (by decide) prime_41 upper_41_254 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_254 : Upper (oddPrimorial 43) 254 103 :=
  upper_step 42 191 254 103 0
    (by decide) prime_42 upper_42_254 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_254 : Upper (oddPrimorial 44) 254 103 :=
  upper_step 43 193 254 103 0
    (by decide) prime_43 upper_43_254 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_254 : Upper (oddPrimorial 45) 254 103 :=
  upper_step 44 197 254 103 0
    (by decide) prime_44 upper_44_254 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_254 : Upper (oddPrimorial 46) 254 103 :=
  upper_step 45 199 254 103 0
    (by decide) prime_45 upper_45_254 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_254 : Upper (oddPrimorial 47) 254 103 :=
  upper_step 46 211 254 103 0
    (by decide) prime_46 upper_46_254 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_254 : Upper (oddPrimorial 48) 254 103 :=
  upper_step 47 223 254 103 0
    (by decide) prime_47 upper_47_254 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_254 : Upper (oddPrimorial 49) 254 103 :=
  upper_step 48 227 254 103 0
    (by decide) prime_48 upper_48_254 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_254 : Upper (oddPrimorial 50) 254 103 :=
  upper_step 49 229 254 103 0
    (by decide) prime_49 upper_49_254 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_254 : Upper (oddPrimorial 51) 254 103 :=
  upper_step 50 233 254 103 0
    (by decide) prime_50 upper_50_254 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_254 : Upper (oddPrimorial 52) 254 103 :=
  upper_step 51 239 254 103 0
    (by decide) prime_51 upper_51_254 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_254 : Upper (oddPrimorial 53) 254 103 :=
  upper_step 52 241 254 103 0
    (by decide) prime_52 upper_52_254 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_254 : Upper (oddPrimorial 54) 254 103 :=
  upper_step 53 251 254 103 0
    (by decide) prime_53 upper_53_254 (lower_trivial (oddPrimorial 53) 1)

theorem upper_4_891 : Upper (oddPrimorial 4) 891 409 :=
  upper_base 891 25 wheel_upper_51

theorem upper_5_891 : Upper (oddPrimorial 5) 891 373 :=
  upper_step 4 11 891 409 36
    (by decide) prime_4 upper_4_891 lower_4_81

theorem upper_6_891 : Upper (oddPrimorial 6) 891 349 :=
  upper_step 5 13 891 373 24
    (by decide) prime_5 upper_5_891 lower_5_68

theorem upper_7_891 : Upper (oddPrimorial 7) 891 334 :=
  upper_step 6 17 891 349 15
    (by decide) prime_6 upper_6_891 lower_6_52

theorem upper_8_891 : Upper (oddPrimorial 8) 891 324 :=
  upper_step 7 19 891 334 10
    (by decide) prime_7 upper_7_891 lower_7_46

theorem upper_9_891 : Upper (oddPrimorial 9) 891 317 :=
  upper_step 8 23 891 324 7
    (by decide) prime_8 upper_8_891 lower_8_38

theorem upper_10_891 : Upper (oddPrimorial 10) 891 315 :=
  upper_step 9 29 891 317 2
    (by decide) prime_9 upper_9_891 lower_9_30

theorem upper_11_891 : Upper (oddPrimorial 11) 891 315 :=
  upper_step 10 31 891 315 0
    (by decide) prime_10 upper_10_891 (lower_trivial (oddPrimorial 10) 28)

theorem upper_12_891 : Upper (oddPrimorial 12) 891 315 :=
  upper_step 11 37 891 315 0
    (by decide) prime_11 upper_11_891 (lower_trivial (oddPrimorial 11) 24)

theorem upper_13_891 : Upper (oddPrimorial 13) 891 315 :=
  upper_step 12 41 891 315 0
    (by decide) prime_12 upper_12_891 (lower_trivial (oddPrimorial 12) 21)

theorem upper_14_891 : Upper (oddPrimorial 14) 891 315 :=
  upper_step 13 43 891 315 0
    (by decide) prime_13 upper_13_891 (lower_trivial (oddPrimorial 13) 20)

theorem upper_15_891 : Upper (oddPrimorial 15) 891 315 :=
  upper_step 14 47 891 315 0
    (by decide) prime_14 upper_14_891 (lower_trivial (oddPrimorial 14) 18)

theorem upper_16_891 : Upper (oddPrimorial 16) 891 315 :=
  upper_step 15 53 891 315 0
    (by decide) prime_15 upper_15_891 (lower_trivial (oddPrimorial 15) 16)

theorem upper_17_891 : Upper (oddPrimorial 17) 891 315 :=
  upper_step 16 59 891 315 0
    (by decide) prime_16 upper_16_891 (lower_trivial (oddPrimorial 16) 15)

theorem upper_18_891 : Upper (oddPrimorial 18) 891 315 :=
  upper_step 17 61 891 315 0
    (by decide) prime_17 upper_17_891 (lower_trivial (oddPrimorial 17) 14)

theorem upper_19_891 : Upper (oddPrimorial 19) 891 315 :=
  upper_step 18 67 891 315 0
    (by decide) prime_18 upper_18_891 (lower_trivial (oddPrimorial 18) 13)

theorem upper_20_891 : Upper (oddPrimorial 20) 891 315 :=
  upper_step 19 71 891 315 0
    (by decide) prime_19 upper_19_891 (lower_trivial (oddPrimorial 19) 12)

theorem upper_21_891 : Upper (oddPrimorial 21) 891 315 :=
  upper_step 20 73 891 315 0
    (by decide) prime_20 upper_20_891 (lower_trivial (oddPrimorial 20) 12)

theorem upper_22_891 : Upper (oddPrimorial 22) 891 315 :=
  upper_step 21 79 891 315 0
    (by decide) prime_21 upper_21_891 (lower_trivial (oddPrimorial 21) 11)

theorem upper_23_891 : Upper (oddPrimorial 23) 891 315 :=
  upper_step 22 83 891 315 0
    (by decide) prime_22 upper_22_891 (lower_trivial (oddPrimorial 22) 10)

theorem upper_24_891 : Upper (oddPrimorial 24) 891 315 :=
  upper_step 23 89 891 315 0
    (by decide) prime_23 upper_23_891 (lower_trivial (oddPrimorial 23) 10)

theorem upper_25_891 : Upper (oddPrimorial 25) 891 315 :=
  upper_step 24 97 891 315 0
    (by decide) prime_24 upper_24_891 (lower_trivial (oddPrimorial 24) 9)

theorem upper_26_891 : Upper (oddPrimorial 26) 891 315 :=
  upper_step 25 101 891 315 0
    (by decide) prime_25 upper_25_891 (lower_trivial (oddPrimorial 25) 8)

theorem upper_27_891 : Upper (oddPrimorial 27) 891 315 :=
  upper_step 26 103 891 315 0
    (by decide) prime_26 upper_26_891 (lower_trivial (oddPrimorial 26) 8)

theorem upper_28_891 : Upper (oddPrimorial 28) 891 315 :=
  upper_step 27 107 891 315 0
    (by decide) prime_27 upper_27_891 (lower_trivial (oddPrimorial 27) 8)

theorem upper_29_891 : Upper (oddPrimorial 29) 891 315 :=
  upper_step 28 109 891 315 0
    (by decide) prime_28 upper_28_891 (lower_trivial (oddPrimorial 28) 8)

theorem upper_30_891 : Upper (oddPrimorial 30) 891 315 :=
  upper_step 29 113 891 315 0
    (by decide) prime_29 upper_29_891 (lower_trivial (oddPrimorial 29) 7)

theorem upper_31_891 : Upper (oddPrimorial 31) 891 315 :=
  upper_step 30 127 891 315 0
    (by decide) prime_30 upper_30_891 (lower_trivial (oddPrimorial 30) 7)

theorem upper_32_891 : Upper (oddPrimorial 32) 891 315 :=
  upper_step 31 131 891 315 0
    (by decide) prime_31 upper_31_891 (lower_trivial (oddPrimorial 31) 6)

theorem upper_33_891 : Upper (oddPrimorial 33) 891 315 :=
  upper_step 32 137 891 315 0
    (by decide) prime_32 upper_32_891 (lower_trivial (oddPrimorial 32) 6)

theorem upper_34_891 : Upper (oddPrimorial 34) 891 315 :=
  upper_step 33 139 891 315 0
    (by decide) prime_33 upper_33_891 (lower_trivial (oddPrimorial 33) 6)

theorem upper_35_891 : Upper (oddPrimorial 35) 891 315 :=
  upper_step 34 149 891 315 0
    (by decide) prime_34 upper_34_891 (lower_trivial (oddPrimorial 34) 5)

theorem upper_36_891 : Upper (oddPrimorial 36) 891 315 :=
  upper_step 35 151 891 315 0
    (by decide) prime_35 upper_35_891 (lower_trivial (oddPrimorial 35) 5)

theorem upper_37_891 : Upper (oddPrimorial 37) 891 315 :=
  upper_step 36 157 891 315 0
    (by decide) prime_36 upper_36_891 (lower_trivial (oddPrimorial 36) 5)

theorem upper_38_891 : Upper (oddPrimorial 38) 891 315 :=
  upper_step 37 163 891 315 0
    (by decide) prime_37 upper_37_891 (lower_trivial (oddPrimorial 37) 5)

theorem upper_39_891 : Upper (oddPrimorial 39) 891 315 :=
  upper_step 38 167 891 315 0
    (by decide) prime_38 upper_38_891 (lower_trivial (oddPrimorial 38) 5)

theorem upper_40_891 : Upper (oddPrimorial 40) 891 315 :=
  upper_step 39 173 891 315 0
    (by decide) prime_39 upper_39_891 (lower_trivial (oddPrimorial 39) 5)

theorem upper_41_891 : Upper (oddPrimorial 41) 891 315 :=
  upper_step 40 179 891 315 0
    (by decide) prime_40 upper_40_891 (lower_trivial (oddPrimorial 40) 4)

theorem upper_42_891 : Upper (oddPrimorial 42) 891 315 :=
  upper_step 41 181 891 315 0
    (by decide) prime_41 upper_41_891 (lower_trivial (oddPrimorial 41) 4)

theorem upper_43_891 : Upper (oddPrimorial 43) 891 315 :=
  upper_step 42 191 891 315 0
    (by decide) prime_42 upper_42_891 (lower_trivial (oddPrimorial 42) 4)

theorem upper_44_891 : Upper (oddPrimorial 44) 891 315 :=
  upper_step 43 193 891 315 0
    (by decide) prime_43 upper_43_891 (lower_trivial (oddPrimorial 43) 4)

theorem upper_45_891 : Upper (oddPrimorial 45) 891 315 :=
  upper_step 44 197 891 315 0
    (by decide) prime_44 upper_44_891 (lower_trivial (oddPrimorial 44) 4)

theorem upper_46_891 : Upper (oddPrimorial 46) 891 315 :=
  upper_step 45 199 891 315 0
    (by decide) prime_45 upper_45_891 (lower_trivial (oddPrimorial 45) 4)

theorem upper_47_891 : Upper (oddPrimorial 47) 891 315 :=
  upper_step 46 211 891 315 0
    (by decide) prime_46 upper_46_891 (lower_trivial (oddPrimorial 46) 4)

theorem upper_48_891 : Upper (oddPrimorial 48) 891 315 :=
  upper_step 47 223 891 315 0
    (by decide) prime_47 upper_47_891 (lower_trivial (oddPrimorial 47) 3)

theorem upper_49_891 : Upper (oddPrimorial 49) 891 315 :=
  upper_step 48 227 891 315 0
    (by decide) prime_48 upper_48_891 (lower_trivial (oddPrimorial 48) 3)

theorem upper_50_891 : Upper (oddPrimorial 50) 891 315 :=
  upper_step 49 229 891 315 0
    (by decide) prime_49 upper_49_891 (lower_trivial (oddPrimorial 49) 3)

theorem upper_51_891 : Upper (oddPrimorial 51) 891 315 :=
  upper_step 50 233 891 315 0
    (by decide) prime_50 upper_50_891 (lower_trivial (oddPrimorial 50) 3)

theorem upper_52_891 : Upper (oddPrimorial 52) 891 315 :=
  upper_step 51 239 891 315 0
    (by decide) prime_51 upper_51_891 (lower_trivial (oddPrimorial 51) 3)

theorem upper_53_891 : Upper (oddPrimorial 53) 891 315 :=
  upper_step 52 241 891 315 0
    (by decide) prime_52 upper_52_891 (lower_trivial (oddPrimorial 52) 3)

theorem upper_4_928 : Upper (oddPrimorial 4) 928 426 :=
  upper_base 928 42 wheel_upper_88

theorem upper_5_928 : Upper (oddPrimorial 5) 928 389 :=
  upper_step 4 11 928 426 37
    (by decide) prime_4 upper_4_928 lower_4_84

theorem upper_6_928 : Upper (oddPrimorial 6) 928 363 :=
  upper_step 5 13 928 389 26
    (by decide) prime_5 upper_5_928 lower_5_71

theorem upper_7_928 : Upper (oddPrimorial 7) 928 348 :=
  upper_step 6 17 928 363 15
    (by decide) prime_6 upper_6_928 lower_6_54

theorem upper_8_928 : Upper (oddPrimorial 8) 928 336 :=
  upper_step 7 19 928 348 12
    (by decide) prime_7 upper_7_928 lower_7_48

theorem upper_9_928 : Upper (oddPrimorial 9) 928 329 :=
  upper_step 8 23 928 336 7
    (by decide) prime_8 upper_8_928 lower_8_40

theorem upper_10_928 : Upper (oddPrimorial 10) 928 326 :=
  upper_step 9 29 928 329 3
    (by decide) prime_9 upper_9_928 lower_9_32

theorem upper_11_928 : Upper (oddPrimorial 11) 928 325 :=
  upper_step 10 31 928 326 1
    (by decide) prime_10 upper_10_928 lower_10_29

theorem upper_12_928 : Upper (oddPrimorial 12) 928 325 :=
  upper_step 11 37 928 325 0
    (by decide) prime_11 upper_11_928 (lower_trivial (oddPrimorial 11) 25)

theorem upper_13_928 : Upper (oddPrimorial 13) 928 325 :=
  upper_step 12 41 928 325 0
    (by decide) prime_12 upper_12_928 (lower_trivial (oddPrimorial 12) 22)

theorem upper_14_928 : Upper (oddPrimorial 14) 928 325 :=
  upper_step 13 43 928 325 0
    (by decide) prime_13 upper_13_928 (lower_trivial (oddPrimorial 13) 21)

theorem upper_15_928 : Upper (oddPrimorial 15) 928 325 :=
  upper_step 14 47 928 325 0
    (by decide) prime_14 upper_14_928 (lower_trivial (oddPrimorial 14) 19)

theorem upper_16_928 : Upper (oddPrimorial 16) 928 325 :=
  upper_step 15 53 928 325 0
    (by decide) prime_15 upper_15_928 (lower_trivial (oddPrimorial 15) 17)

theorem upper_17_928 : Upper (oddPrimorial 17) 928 325 :=
  upper_step 16 59 928 325 0
    (by decide) prime_16 upper_16_928 (lower_trivial (oddPrimorial 16) 15)

theorem upper_18_928 : Upper (oddPrimorial 18) 928 325 :=
  upper_step 17 61 928 325 0
    (by decide) prime_17 upper_17_928 (lower_trivial (oddPrimorial 17) 15)

theorem upper_19_928 : Upper (oddPrimorial 19) 928 325 :=
  upper_step 18 67 928 325 0
    (by decide) prime_18 upper_18_928 (lower_trivial (oddPrimorial 18) 13)

theorem upper_20_928 : Upper (oddPrimorial 20) 928 325 :=
  upper_step 19 71 928 325 0
    (by decide) prime_19 upper_19_928 (lower_trivial (oddPrimorial 19) 13)

theorem upper_21_928 : Upper (oddPrimorial 21) 928 325 :=
  upper_step 20 73 928 325 0
    (by decide) prime_20 upper_20_928 (lower_trivial (oddPrimorial 20) 12)

theorem upper_22_928 : Upper (oddPrimorial 22) 928 325 :=
  upper_step 21 79 928 325 0
    (by decide) prime_21 upper_21_928 (lower_trivial (oddPrimorial 21) 11)

theorem upper_23_928 : Upper (oddPrimorial 23) 928 325 :=
  upper_step 22 83 928 325 0
    (by decide) prime_22 upper_22_928 (lower_trivial (oddPrimorial 22) 11)

theorem upper_24_928 : Upper (oddPrimorial 24) 928 325 :=
  upper_step 23 89 928 325 0
    (by decide) prime_23 upper_23_928 (lower_trivial (oddPrimorial 23) 10)

theorem upper_25_928 : Upper (oddPrimorial 25) 928 325 :=
  upper_step 24 97 928 325 0
    (by decide) prime_24 upper_24_928 (lower_trivial (oddPrimorial 24) 9)

theorem upper_26_928 : Upper (oddPrimorial 26) 928 325 :=
  upper_step 25 101 928 325 0
    (by decide) prime_25 upper_25_928 (lower_trivial (oddPrimorial 25) 9)

theorem upper_27_928 : Upper (oddPrimorial 27) 928 325 :=
  upper_step 26 103 928 325 0
    (by decide) prime_26 upper_26_928 (lower_trivial (oddPrimorial 26) 9)

theorem upper_28_928 : Upper (oddPrimorial 28) 928 325 :=
  upper_step 27 107 928 325 0
    (by decide) prime_27 upper_27_928 (lower_trivial (oddPrimorial 27) 8)

theorem upper_29_928 : Upper (oddPrimorial 29) 928 325 :=
  upper_step 28 109 928 325 0
    (by decide) prime_28 upper_28_928 (lower_trivial (oddPrimorial 28) 8)

theorem upper_30_928 : Upper (oddPrimorial 30) 928 325 :=
  upper_step 29 113 928 325 0
    (by decide) prime_29 upper_29_928 (lower_trivial (oddPrimorial 29) 8)

theorem upper_31_928 : Upper (oddPrimorial 31) 928 325 :=
  upper_step 30 127 928 325 0
    (by decide) prime_30 upper_30_928 (lower_trivial (oddPrimorial 30) 7)

theorem upper_32_928 : Upper (oddPrimorial 32) 928 325 :=
  upper_step 31 131 928 325 0
    (by decide) prime_31 upper_31_928 (lower_trivial (oddPrimorial 31) 7)

theorem upper_33_928 : Upper (oddPrimorial 33) 928 325 :=
  upper_step 32 137 928 325 0
    (by decide) prime_32 upper_32_928 (lower_trivial (oddPrimorial 32) 6)

theorem upper_34_928 : Upper (oddPrimorial 34) 928 325 :=
  upper_step 33 139 928 325 0
    (by decide) prime_33 upper_33_928 (lower_trivial (oddPrimorial 33) 6)

theorem upper_35_928 : Upper (oddPrimorial 35) 928 325 :=
  upper_step 34 149 928 325 0
    (by decide) prime_34 upper_34_928 (lower_trivial (oddPrimorial 34) 6)

theorem upper_36_928 : Upper (oddPrimorial 36) 928 325 :=
  upper_step 35 151 928 325 0
    (by decide) prime_35 upper_35_928 (lower_trivial (oddPrimorial 35) 6)

theorem upper_37_928 : Upper (oddPrimorial 37) 928 325 :=
  upper_step 36 157 928 325 0
    (by decide) prime_36 upper_36_928 (lower_trivial (oddPrimorial 36) 5)

theorem upper_38_928 : Upper (oddPrimorial 38) 928 325 :=
  upper_step 37 163 928 325 0
    (by decide) prime_37 upper_37_928 (lower_trivial (oddPrimorial 37) 5)

theorem upper_39_928 : Upper (oddPrimorial 39) 928 325 :=
  upper_step 38 167 928 325 0
    (by decide) prime_38 upper_38_928 (lower_trivial (oddPrimorial 38) 5)

theorem upper_40_928 : Upper (oddPrimorial 40) 928 325 :=
  upper_step 39 173 928 325 0
    (by decide) prime_39 upper_39_928 (lower_trivial (oddPrimorial 39) 5)

theorem upper_41_928 : Upper (oddPrimorial 41) 928 325 :=
  upper_step 40 179 928 325 0
    (by decide) prime_40 upper_40_928 (lower_trivial (oddPrimorial 40) 5)

theorem upper_42_928 : Upper (oddPrimorial 42) 928 325 :=
  upper_step 41 181 928 325 0
    (by decide) prime_41 upper_41_928 (lower_trivial (oddPrimorial 41) 5)

theorem upper_43_928 : Upper (oddPrimorial 43) 928 325 :=
  upper_step 42 191 928 325 0
    (by decide) prime_42 upper_42_928 (lower_trivial (oddPrimorial 42) 4)

theorem upper_44_928 : Upper (oddPrimorial 44) 928 325 :=
  upper_step 43 193 928 325 0
    (by decide) prime_43 upper_43_928 (lower_trivial (oddPrimorial 43) 4)

theorem upper_45_928 : Upper (oddPrimorial 45) 928 325 :=
  upper_step 44 197 928 325 0
    (by decide) prime_44 upper_44_928 (lower_trivial (oddPrimorial 44) 4)

theorem upper_46_928 : Upper (oddPrimorial 46) 928 325 :=
  upper_step 45 199 928 325 0
    (by decide) prime_45 upper_45_928 (lower_trivial (oddPrimorial 45) 4)

theorem upper_47_928 : Upper (oddPrimorial 47) 928 325 :=
  upper_step 46 211 928 325 0
    (by decide) prime_46 upper_46_928 (lower_trivial (oddPrimorial 46) 4)

theorem upper_48_928 : Upper (oddPrimorial 48) 928 325 :=
  upper_step 47 223 928 325 0
    (by decide) prime_47 upper_47_928 (lower_trivial (oddPrimorial 47) 4)

theorem upper_49_928 : Upper (oddPrimorial 49) 928 325 :=
  upper_step 48 227 928 325 0
    (by decide) prime_48 upper_48_928 (lower_trivial (oddPrimorial 48) 4)

theorem upper_50_928 : Upper (oddPrimorial 50) 928 325 :=
  upper_step 49 229 928 325 0
    (by decide) prime_49 upper_49_928 (lower_trivial (oddPrimorial 49) 4)

theorem upper_51_928 : Upper (oddPrimorial 51) 928 325 :=
  upper_step 50 233 928 325 0
    (by decide) prime_50 upper_50_928 (lower_trivial (oddPrimorial 50) 3)

theorem upper_52_928 : Upper (oddPrimorial 52) 928 325 :=
  upper_step 51 239 928 325 0
    (by decide) prime_51 upper_51_928 (lower_trivial (oddPrimorial 51) 3)

theorem lower_4_194 : Lower (oddPrimorial 4) 194 87 :=
  lower_base 194 39 wheel_lower_89

theorem lower_5_194 : Lower (oddPrimorial 5) 194 77 :=
  lower_step 4 11 194 87 10
    (by decide) prime_4 lower_4_194 upper_4_18

theorem lower_6_194 : Lower (oddPrimorial 6) 194 69 :=
  lower_step 5 13 194 77 8
    (by decide) prime_5 lower_5_194 upper_5_15

theorem lower_7_194 : Lower (oddPrimorial 7) 194 62 :=
  lower_step 6 17 194 69 7
    (by decide) prime_6 lower_6_194 (upper_divisor_mono (oddPrimorial_dvd (show 5 ≤ 6 by decide)) upper_5_12)

theorem lower_8_194 : Lower (oddPrimorial 8) 194 55 :=
  lower_step 7 19 194 62 7
    (by decide) prime_7 lower_7_194 (upper_divisor_mono (oddPrimorial_dvd (show 5 ≤ 7 by decide)) upper_5_11)

theorem lower_9_194 : Lower (oddPrimorial 9) 194 49 :=
  lower_step 8 23 194 55 6
    (by decide) prime_8 lower_8_194 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_9)

theorem lower_10_194 : Lower (oddPrimorial 10) 194 44 :=
  lower_step 9 29 194 49 5
    (by decide) prime_9 lower_9_194 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_7)

theorem upper_4_194 : Upper (oddPrimorial 4) 194 90 :=
  upper_base 194 42 wheel_upper_89

theorem upper_5_194 : Upper (oddPrimorial 5) 194 84 :=
  upper_step 4 11 194 90 6
    (by decide) prime_4 upper_4_194 lower_4_17

theorem upper_6_194 : Upper (oddPrimorial 6) 194 81 :=
  upper_step 5 13 194 84 3
    (by decide) prime_5 upper_5_194 lower_5_14

theorem upper_7_194 : Upper (oddPrimorial 7) 194 80 :=
  upper_step 6 17 194 81 1
    (by decide) prime_6 upper_6_194 lower_6_11

theorem upper_8_194 : Upper (oddPrimorial 8) 194 80 :=
  upper_step 7 19 194 80 0
    (by decide) prime_7 upper_7_194 (lower_trivial (oddPrimorial 7) 10)

theorem upper_9_194 : Upper (oddPrimorial 9) 194 80 :=
  upper_step 8 23 194 80 0
    (by decide) prime_8 upper_8_194 (lower_trivial (oddPrimorial 8) 8)

theorem upper_10_194 : Upper (oddPrimorial 10) 194 80 :=
  upper_step 9 29 194 80 0
    (by decide) prime_9 upper_9_194 (lower_trivial (oddPrimorial 9) 6)

theorem upper_11_194 : Upper (oddPrimorial 11) 194 80 :=
  upper_step 10 31 194 80 0
    (by decide) prime_10 upper_10_194 (lower_trivial (oddPrimorial 10) 6)

theorem upper_12_194 : Upper (oddPrimorial 12) 194 80 :=
  upper_step 11 37 194 80 0
    (by decide) prime_11 upper_11_194 (lower_trivial (oddPrimorial 11) 5)

theorem upper_13_194 : Upper (oddPrimorial 13) 194 80 :=
  upper_step 12 41 194 80 0
    (by decide) prime_12 upper_12_194 (lower_trivial (oddPrimorial 12) 4)

theorem upper_14_194 : Upper (oddPrimorial 14) 194 80 :=
  upper_step 13 43 194 80 0
    (by decide) prime_13 upper_13_194 (lower_trivial (oddPrimorial 13) 4)

theorem upper_15_194 : Upper (oddPrimorial 15) 194 80 :=
  upper_step 14 47 194 80 0
    (by decide) prime_14 upper_14_194 (lower_trivial (oddPrimorial 14) 4)

theorem upper_16_194 : Upper (oddPrimorial 16) 194 80 :=
  upper_step 15 53 194 80 0
    (by decide) prime_15 upper_15_194 (lower_trivial (oddPrimorial 15) 3)

theorem upper_17_194 : Upper (oddPrimorial 17) 194 80 :=
  upper_step 16 59 194 80 0
    (by decide) prime_16 upper_16_194 (lower_trivial (oddPrimorial 16) 3)

theorem upper_18_194 : Upper (oddPrimorial 18) 194 80 :=
  upper_step 17 61 194 80 0
    (by decide) prime_17 upper_17_194 (lower_trivial (oddPrimorial 17) 3)

theorem upper_19_194 : Upper (oddPrimorial 19) 194 80 :=
  upper_step 18 67 194 80 0
    (by decide) prime_18 upper_18_194 (lower_trivial (oddPrimorial 18) 2)

theorem upper_20_194 : Upper (oddPrimorial 20) 194 80 :=
  upper_step 19 71 194 80 0
    (by decide) prime_19 upper_19_194 (lower_trivial (oddPrimorial 19) 2)

theorem upper_21_194 : Upper (oddPrimorial 21) 194 80 :=
  upper_step 20 73 194 80 0
    (by decide) prime_20 upper_20_194 (lower_trivial (oddPrimorial 20) 2)

theorem upper_22_194 : Upper (oddPrimorial 22) 194 80 :=
  upper_step 21 79 194 80 0
    (by decide) prime_21 upper_21_194 (lower_trivial (oddPrimorial 21) 2)

theorem upper_23_194 : Upper (oddPrimorial 23) 194 80 :=
  upper_step 22 83 194 80 0
    (by decide) prime_22 upper_22_194 (lower_trivial (oddPrimorial 22) 2)

theorem upper_24_194 : Upper (oddPrimorial 24) 194 80 :=
  upper_step 23 89 194 80 0
    (by decide) prime_23 upper_23_194 (lower_trivial (oddPrimorial 23) 2)

theorem upper_25_194 : Upper (oddPrimorial 25) 194 80 :=
  upper_step 24 97 194 80 0
    (by decide) prime_24 upper_24_194 (lower_trivial (oddPrimorial 24) 2)

theorem upper_26_194 : Upper (oddPrimorial 26) 194 80 :=
  upper_step 25 101 194 80 0
    (by decide) prime_25 upper_25_194 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_194 : Upper (oddPrimorial 27) 194 80 :=
  upper_step 26 103 194 80 0
    (by decide) prime_26 upper_26_194 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_194 : Upper (oddPrimorial 28) 194 80 :=
  upper_step 27 107 194 80 0
    (by decide) prime_27 upper_27_194 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_194 : Upper (oddPrimorial 29) 194 80 :=
  upper_step 28 109 194 80 0
    (by decide) prime_28 upper_28_194 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_194 : Upper (oddPrimorial 30) 194 80 :=
  upper_step 29 113 194 80 0
    (by decide) prime_29 upper_29_194 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_194 : Upper (oddPrimorial 31) 194 80 :=
  upper_step 30 127 194 80 0
    (by decide) prime_30 upper_30_194 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_194 : Upper (oddPrimorial 32) 194 80 :=
  upper_step 31 131 194 80 0
    (by decide) prime_31 upper_31_194 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_194 : Upper (oddPrimorial 33) 194 80 :=
  upper_step 32 137 194 80 0
    (by decide) prime_32 upper_32_194 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_194 : Upper (oddPrimorial 34) 194 80 :=
  upper_step 33 139 194 80 0
    (by decide) prime_33 upper_33_194 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_194 : Upper (oddPrimorial 35) 194 80 :=
  upper_step 34 149 194 80 0
    (by decide) prime_34 upper_34_194 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_194 : Upper (oddPrimorial 36) 194 80 :=
  upper_step 35 151 194 80 0
    (by decide) prime_35 upper_35_194 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_194 : Upper (oddPrimorial 37) 194 80 :=
  upper_step 36 157 194 80 0
    (by decide) prime_36 upper_36_194 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_194 : Upper (oddPrimorial 38) 194 80 :=
  upper_step 37 163 194 80 0
    (by decide) prime_37 upper_37_194 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_194 : Upper (oddPrimorial 39) 194 80 :=
  upper_step 38 167 194 80 0
    (by decide) prime_38 upper_38_194 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_194 : Upper (oddPrimorial 40) 194 80 :=
  upper_step 39 173 194 80 0
    (by decide) prime_39 upper_39_194 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_194 : Upper (oddPrimorial 41) 194 80 :=
  upper_step 40 179 194 80 0
    (by decide) prime_40 upper_40_194 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_194 : Upper (oddPrimorial 42) 194 80 :=
  upper_step 41 181 194 80 0
    (by decide) prime_41 upper_41_194 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_194 : Upper (oddPrimorial 43) 194 80 :=
  upper_step 42 191 194 80 0
    (by decide) prime_42 upper_42_194 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_194 : Upper (oddPrimorial 44) 194 80 :=
  upper_step 43 193 194 80 0
    (by decide) prime_43 upper_43_194 (lower_trivial (oddPrimorial 43) 1)

theorem upper_4_238 : Upper (oddPrimorial 4) 238 110 :=
  upper_base 238 14 wheel_upper_28

theorem upper_5_238 : Upper (oddPrimorial 5) 238 102 :=
  upper_step 4 11 238 110 8
    (by decide) prime_4 upper_4_238 lower_4_21

theorem upper_6_238 : Upper (oddPrimorial 6) 238 97 :=
  upper_step 5 13 238 102 5
    (by decide) prime_5 upper_5_238 lower_5_18

theorem upper_7_238 : Upper (oddPrimorial 7) 238 96 :=
  upper_step 6 17 238 97 1
    (by decide) prime_6 upper_6_238 lower_6_14

theorem upper_8_238 : Upper (oddPrimorial 8) 238 96 :=
  upper_step 7 19 238 96 0
    (by decide) prime_7 upper_7_238 (lower_trivial (oddPrimorial 7) 12)

theorem upper_9_238 : Upper (oddPrimorial 9) 238 96 :=
  upper_step 8 23 238 96 0
    (by decide) prime_8 upper_8_238 (lower_trivial (oddPrimorial 8) 10)

theorem upper_10_238 : Upper (oddPrimorial 10) 238 96 :=
  upper_step 9 29 238 96 0
    (by decide) prime_9 upper_9_238 (lower_trivial (oddPrimorial 9) 8)

theorem upper_11_238 : Upper (oddPrimorial 11) 238 96 :=
  upper_step 10 31 238 96 0
    (by decide) prime_10 upper_10_238 (lower_trivial (oddPrimorial 10) 7)

theorem upper_12_238 : Upper (oddPrimorial 12) 238 96 :=
  upper_step 11 37 238 96 0
    (by decide) prime_11 upper_11_238 (lower_trivial (oddPrimorial 11) 6)

theorem upper_13_238 : Upper (oddPrimorial 13) 238 96 :=
  upper_step 12 41 238 96 0
    (by decide) prime_12 upper_12_238 (lower_trivial (oddPrimorial 12) 5)

theorem upper_14_238 : Upper (oddPrimorial 14) 238 96 :=
  upper_step 13 43 238 96 0
    (by decide) prime_13 upper_13_238 (lower_trivial (oddPrimorial 13) 5)

theorem upper_15_238 : Upper (oddPrimorial 15) 238 96 :=
  upper_step 14 47 238 96 0
    (by decide) prime_14 upper_14_238 (lower_trivial (oddPrimorial 14) 5)

theorem upper_16_238 : Upper (oddPrimorial 16) 238 96 :=
  upper_step 15 53 238 96 0
    (by decide) prime_15 upper_15_238 (lower_trivial (oddPrimorial 15) 4)

theorem upper_17_238 : Upper (oddPrimorial 17) 238 96 :=
  upper_step 16 59 238 96 0
    (by decide) prime_16 upper_16_238 (lower_trivial (oddPrimorial 16) 4)

theorem upper_18_238 : Upper (oddPrimorial 18) 238 96 :=
  upper_step 17 61 238 96 0
    (by decide) prime_17 upper_17_238 (lower_trivial (oddPrimorial 17) 3)

theorem upper_19_238 : Upper (oddPrimorial 19) 238 96 :=
  upper_step 18 67 238 96 0
    (by decide) prime_18 upper_18_238 (lower_trivial (oddPrimorial 18) 3)

theorem upper_20_238 : Upper (oddPrimorial 20) 238 96 :=
  upper_step 19 71 238 96 0
    (by decide) prime_19 upper_19_238 (lower_trivial (oddPrimorial 19) 3)

theorem upper_21_238 : Upper (oddPrimorial 21) 238 96 :=
  upper_step 20 73 238 96 0
    (by decide) prime_20 upper_20_238 (lower_trivial (oddPrimorial 20) 3)

theorem upper_22_238 : Upper (oddPrimorial 22) 238 96 :=
  upper_step 21 79 238 96 0
    (by decide) prime_21 upper_21_238 (lower_trivial (oddPrimorial 21) 3)

theorem upper_23_238 : Upper (oddPrimorial 23) 238 96 :=
  upper_step 22 83 238 96 0
    (by decide) prime_22 upper_22_238 (lower_trivial (oddPrimorial 22) 2)

theorem upper_24_238 : Upper (oddPrimorial 24) 238 96 :=
  upper_step 23 89 238 96 0
    (by decide) prime_23 upper_23_238 (lower_trivial (oddPrimorial 23) 2)

theorem upper_25_238 : Upper (oddPrimorial 25) 238 96 :=
  upper_step 24 97 238 96 0
    (by decide) prime_24 upper_24_238 (lower_trivial (oddPrimorial 24) 2)

theorem upper_26_238 : Upper (oddPrimorial 26) 238 96 :=
  upper_step 25 101 238 96 0
    (by decide) prime_25 upper_25_238 (lower_trivial (oddPrimorial 25) 2)

theorem upper_27_238 : Upper (oddPrimorial 27) 238 96 :=
  upper_step 26 103 238 96 0
    (by decide) prime_26 upper_26_238 (lower_trivial (oddPrimorial 26) 2)

theorem upper_28_238 : Upper (oddPrimorial 28) 238 96 :=
  upper_step 27 107 238 96 0
    (by decide) prime_27 upper_27_238 (lower_trivial (oddPrimorial 27) 2)

theorem upper_29_238 : Upper (oddPrimorial 29) 238 96 :=
  upper_step 28 109 238 96 0
    (by decide) prime_28 upper_28_238 (lower_trivial (oddPrimorial 28) 2)

theorem upper_30_238 : Upper (oddPrimorial 30) 238 96 :=
  upper_step 29 113 238 96 0
    (by decide) prime_29 upper_29_238 (lower_trivial (oddPrimorial 29) 2)

theorem upper_31_238 : Upper (oddPrimorial 31) 238 96 :=
  upper_step 30 127 238 96 0
    (by decide) prime_30 upper_30_238 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_238 : Upper (oddPrimorial 32) 238 96 :=
  upper_step 31 131 238 96 0
    (by decide) prime_31 upper_31_238 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_238 : Upper (oddPrimorial 33) 238 96 :=
  upper_step 32 137 238 96 0
    (by decide) prime_32 upper_32_238 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_238 : Upper (oddPrimorial 34) 238 96 :=
  upper_step 33 139 238 96 0
    (by decide) prime_33 upper_33_238 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_238 : Upper (oddPrimorial 35) 238 96 :=
  upper_step 34 149 238 96 0
    (by decide) prime_34 upper_34_238 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_238 : Upper (oddPrimorial 36) 238 96 :=
  upper_step 35 151 238 96 0
    (by decide) prime_35 upper_35_238 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_238 : Upper (oddPrimorial 37) 238 96 :=
  upper_step 36 157 238 96 0
    (by decide) prime_36 upper_36_238 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_238 : Upper (oddPrimorial 38) 238 96 :=
  upper_step 37 163 238 96 0
    (by decide) prime_37 upper_37_238 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_238 : Upper (oddPrimorial 39) 238 96 :=
  upper_step 38 167 238 96 0
    (by decide) prime_38 upper_38_238 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_238 : Upper (oddPrimorial 40) 238 96 :=
  upper_step 39 173 238 96 0
    (by decide) prime_39 upper_39_238 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_238 : Upper (oddPrimorial 41) 238 96 :=
  upper_step 40 179 238 96 0
    (by decide) prime_40 upper_40_238 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_238 : Upper (oddPrimorial 42) 238 96 :=
  upper_step 41 181 238 96 0
    (by decide) prime_41 upper_41_238 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_238 : Upper (oddPrimorial 43) 238 96 :=
  upper_step 42 191 238 96 0
    (by decide) prime_42 upper_42_238 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_238 : Upper (oddPrimorial 44) 238 96 :=
  upper_step 43 193 238 96 0
    (by decide) prime_43 upper_43_238 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_238 : Upper (oddPrimorial 45) 238 96 :=
  upper_step 44 197 238 96 0
    (by decide) prime_44 upper_44_238 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_238 : Upper (oddPrimorial 46) 238 96 :=
  upper_step 45 199 238 96 0
    (by decide) prime_45 upper_45_238 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_238 : Upper (oddPrimorial 47) 238 96 :=
  upper_step 46 211 238 96 0
    (by decide) prime_46 upper_46_238 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_238 : Upper (oddPrimorial 48) 238 96 :=
  upper_step 47 223 238 96 0
    (by decide) prime_47 upper_47_238 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_238 : Upper (oddPrimorial 49) 238 96 :=
  upper_step 48 227 238 96 0
    (by decide) prime_48 upper_48_238 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_238 : Upper (oddPrimorial 50) 238 96 :=
  upper_step 49 229 238 96 0
    (by decide) prime_49 upper_49_238 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_238 : Upper (oddPrimorial 51) 238 96 :=
  upper_step 50 233 238 96 0
    (by decide) prime_50 upper_50_238 (lower_trivial (oddPrimorial 50) 1)

theorem lower_4_217 : Lower (oddPrimorial 4) 217 98 :=
  lower_base 217 2 wheel_lower_7

theorem lower_5_217 : Lower (oddPrimorial 5) 217 87 :=
  lower_step 4 11 217 98 11
    (by decide) prime_4 lower_4_217 upper_4_20

theorem upper_4_217 : Upper (oddPrimorial 4) 217 101 :=
  upper_base 217 5 wheel_upper_7

theorem upper_5_217 : Upper (oddPrimorial 5) 217 94 :=
  upper_step 4 11 217 101 7
    (by decide) prime_4 upper_4_217 lower_4_19

theorem upper_6_217 : Upper (oddPrimorial 6) 217 90 :=
  upper_step 5 13 217 94 4
    (by decide) prime_5 upper_5_217 lower_5_16

theorem upper_7_217 : Upper (oddPrimorial 7) 217 89 :=
  upper_step 6 17 217 90 1
    (by decide) prime_6 upper_6_217 lower_6_12

theorem upper_8_217 : Upper (oddPrimorial 8) 217 89 :=
  upper_step 7 19 217 89 0
    (by decide) prime_7 upper_7_217 (lower_trivial (oddPrimorial 7) 11)

theorem upper_9_217 : Upper (oddPrimorial 9) 217 89 :=
  upper_step 8 23 217 89 0
    (by decide) prime_8 upper_8_217 (lower_trivial (oddPrimorial 8) 9)

theorem upper_10_217 : Upper (oddPrimorial 10) 217 89 :=
  upper_step 9 29 217 89 0
    (by decide) prime_9 upper_9_217 (lower_trivial (oddPrimorial 9) 7)

theorem upper_11_217 : Upper (oddPrimorial 11) 217 89 :=
  upper_step 10 31 217 89 0
    (by decide) prime_10 upper_10_217 (lower_trivial (oddPrimorial 10) 7)

theorem upper_12_217 : Upper (oddPrimorial 12) 217 89 :=
  upper_step 11 37 217 89 0
    (by decide) prime_11 upper_11_217 (lower_trivial (oddPrimorial 11) 5)

theorem upper_13_217 : Upper (oddPrimorial 13) 217 89 :=
  upper_step 12 41 217 89 0
    (by decide) prime_12 upper_12_217 (lower_trivial (oddPrimorial 12) 5)

theorem upper_14_217 : Upper (oddPrimorial 14) 217 89 :=
  upper_step 13 43 217 89 0
    (by decide) prime_13 upper_13_217 (lower_trivial (oddPrimorial 13) 5)

theorem upper_15_217 : Upper (oddPrimorial 15) 217 89 :=
  upper_step 14 47 217 89 0
    (by decide) prime_14 upper_14_217 (lower_trivial (oddPrimorial 14) 4)

theorem upper_16_217 : Upper (oddPrimorial 16) 217 89 :=
  upper_step 15 53 217 89 0
    (by decide) prime_15 upper_15_217 (lower_trivial (oddPrimorial 15) 4)

theorem upper_17_217 : Upper (oddPrimorial 17) 217 89 :=
  upper_step 16 59 217 89 0
    (by decide) prime_16 upper_16_217 (lower_trivial (oddPrimorial 16) 3)

theorem upper_18_217 : Upper (oddPrimorial 18) 217 89 :=
  upper_step 17 61 217 89 0
    (by decide) prime_17 upper_17_217 (lower_trivial (oddPrimorial 17) 3)

theorem upper_19_217 : Upper (oddPrimorial 19) 217 89 :=
  upper_step 18 67 217 89 0
    (by decide) prime_18 upper_18_217 (lower_trivial (oddPrimorial 18) 3)

theorem upper_20_217 : Upper (oddPrimorial 20) 217 89 :=
  upper_step 19 71 217 89 0
    (by decide) prime_19 upper_19_217 (lower_trivial (oddPrimorial 19) 3)

theorem upper_21_217 : Upper (oddPrimorial 21) 217 89 :=
  upper_step 20 73 217 89 0
    (by decide) prime_20 upper_20_217 (lower_trivial (oddPrimorial 20) 2)

theorem upper_22_217 : Upper (oddPrimorial 22) 217 89 :=
  upper_step 21 79 217 89 0
    (by decide) prime_21 upper_21_217 (lower_trivial (oddPrimorial 21) 2)

theorem upper_23_217 : Upper (oddPrimorial 23) 217 89 :=
  upper_step 22 83 217 89 0
    (by decide) prime_22 upper_22_217 (lower_trivial (oddPrimorial 22) 2)

theorem upper_24_217 : Upper (oddPrimorial 24) 217 89 :=
  upper_step 23 89 217 89 0
    (by decide) prime_23 upper_23_217 (lower_trivial (oddPrimorial 23) 2)

theorem upper_25_217 : Upper (oddPrimorial 25) 217 89 :=
  upper_step 24 97 217 89 0
    (by decide) prime_24 upper_24_217 (lower_trivial (oddPrimorial 24) 2)

theorem upper_26_217 : Upper (oddPrimorial 26) 217 89 :=
  upper_step 25 101 217 89 0
    (by decide) prime_25 upper_25_217 (lower_trivial (oddPrimorial 25) 2)

theorem upper_27_217 : Upper (oddPrimorial 27) 217 89 :=
  upper_step 26 103 217 89 0
    (by decide) prime_26 upper_26_217 (lower_trivial (oddPrimorial 26) 2)

theorem upper_28_217 : Upper (oddPrimorial 28) 217 89 :=
  upper_step 27 107 217 89 0
    (by decide) prime_27 upper_27_217 (lower_trivial (oddPrimorial 27) 2)

theorem upper_29_217 : Upper (oddPrimorial 29) 217 89 :=
  upper_step 28 109 217 89 0
    (by decide) prime_28 upper_28_217 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_217 : Upper (oddPrimorial 30) 217 89 :=
  upper_step 29 113 217 89 0
    (by decide) prime_29 upper_29_217 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_217 : Upper (oddPrimorial 31) 217 89 :=
  upper_step 30 127 217 89 0
    (by decide) prime_30 upper_30_217 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_217 : Upper (oddPrimorial 32) 217 89 :=
  upper_step 31 131 217 89 0
    (by decide) prime_31 upper_31_217 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_217 : Upper (oddPrimorial 33) 217 89 :=
  upper_step 32 137 217 89 0
    (by decide) prime_32 upper_32_217 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_217 : Upper (oddPrimorial 34) 217 89 :=
  upper_step 33 139 217 89 0
    (by decide) prime_33 upper_33_217 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_217 : Upper (oddPrimorial 35) 217 89 :=
  upper_step 34 149 217 89 0
    (by decide) prime_34 upper_34_217 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_217 : Upper (oddPrimorial 36) 217 89 :=
  upper_step 35 151 217 89 0
    (by decide) prime_35 upper_35_217 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_217 : Upper (oddPrimorial 37) 217 89 :=
  upper_step 36 157 217 89 0
    (by decide) prime_36 upper_36_217 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_217 : Upper (oddPrimorial 38) 217 89 :=
  upper_step 37 163 217 89 0
    (by decide) prime_37 upper_37_217 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_217 : Upper (oddPrimorial 39) 217 89 :=
  upper_step 38 167 217 89 0
    (by decide) prime_38 upper_38_217 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_217 : Upper (oddPrimorial 40) 217 89 :=
  upper_step 39 173 217 89 0
    (by decide) prime_39 upper_39_217 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_217 : Upper (oddPrimorial 41) 217 89 :=
  upper_step 40 179 217 89 0
    (by decide) prime_40 upper_40_217 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_217 : Upper (oddPrimorial 42) 217 89 :=
  upper_step 41 181 217 89 0
    (by decide) prime_41 upper_41_217 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_217 : Upper (oddPrimorial 43) 217 89 :=
  upper_step 42 191 217 89 0
    (by decide) prime_42 upper_42_217 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_217 : Upper (oddPrimorial 44) 217 89 :=
  upper_step 43 193 217 89 0
    (by decide) prime_43 upper_43_217 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_217 : Upper (oddPrimorial 45) 217 89 :=
  upper_step 44 197 217 89 0
    (by decide) prime_44 upper_44_217 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_217 : Upper (oddPrimorial 46) 217 89 :=
  upper_step 45 199 217 89 0
    (by decide) prime_45 upper_45_217 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_217 : Upper (oddPrimorial 47) 217 89 :=
  upper_step 46 211 217 89 0
    (by decide) prime_46 upper_46_217 (lower_trivial (oddPrimorial 46) 1)

theorem upper_4_977 : Upper (oddPrimorial 4) 977 449 :=
  upper_base 977 17 wheel_upper_32

theorem upper_5_977 : Upper (oddPrimorial 5) 977 411 :=
  upper_step 4 11 977 449 38
    (by decide) prime_4 upper_4_977 lower_4_88

theorem upper_6_977 : Upper (oddPrimorial 6) 977 383 :=
  upper_step 5 13 977 411 28
    (by decide) prime_5 upper_5_977 lower_5_75

theorem upper_7_977 : Upper (oddPrimorial 7) 977 367 :=
  upper_step 6 17 977 383 16
    (by decide) prime_6 upper_6_977 lower_6_57

theorem upper_8_977 : Upper (oddPrimorial 8) 977 354 :=
  upper_step 7 19 977 367 13
    (by decide) prime_7 upper_7_977 lower_7_51

theorem upper_9_977 : Upper (oddPrimorial 9) 977 346 :=
  upper_step 8 23 977 354 8
    (by decide) prime_8 upper_8_977 lower_8_42

theorem upper_10_977 : Upper (oddPrimorial 10) 977 342 :=
  upper_step 9 29 977 346 4
    (by decide) prime_9 upper_9_977 lower_9_33

theorem upper_11_977 : Upper (oddPrimorial 11) 977 342 :=
  upper_step 10 31 977 342 0
    (by decide) prime_10 upper_10_977 (lower_trivial (oddPrimorial 10) 31)

theorem upper_12_977 : Upper (oddPrimorial 12) 977 342 :=
  upper_step 11 37 977 342 0
    (by decide) prime_11 upper_11_977 (lower_trivial (oddPrimorial 11) 26)

theorem upper_13_977 : Upper (oddPrimorial 13) 977 342 :=
  upper_step 12 41 977 342 0
    (by decide) prime_12 upper_12_977 (lower_trivial (oddPrimorial 12) 23)

theorem upper_14_977 : Upper (oddPrimorial 14) 977 342 :=
  upper_step 13 43 977 342 0
    (by decide) prime_13 upper_13_977 (lower_trivial (oddPrimorial 13) 22)

theorem upper_15_977 : Upper (oddPrimorial 15) 977 342 :=
  upper_step 14 47 977 342 0
    (by decide) prime_14 upper_14_977 (lower_trivial (oddPrimorial 14) 20)

theorem upper_16_977 : Upper (oddPrimorial 16) 977 342 :=
  upper_step 15 53 977 342 0
    (by decide) prime_15 upper_15_977 (lower_trivial (oddPrimorial 15) 18)

theorem upper_17_977 : Upper (oddPrimorial 17) 977 342 :=
  upper_step 16 59 977 342 0
    (by decide) prime_16 upper_16_977 (lower_trivial (oddPrimorial 16) 16)

theorem upper_18_977 : Upper (oddPrimorial 18) 977 342 :=
  upper_step 17 61 977 342 0
    (by decide) prime_17 upper_17_977 (lower_trivial (oddPrimorial 17) 16)

theorem upper_19_977 : Upper (oddPrimorial 19) 977 342 :=
  upper_step 18 67 977 342 0
    (by decide) prime_18 upper_18_977 (lower_trivial (oddPrimorial 18) 14)

theorem upper_20_977 : Upper (oddPrimorial 20) 977 342 :=
  upper_step 19 71 977 342 0
    (by decide) prime_19 upper_19_977 (lower_trivial (oddPrimorial 19) 13)

theorem upper_21_977 : Upper (oddPrimorial 21) 977 342 :=
  upper_step 20 73 977 342 0
    (by decide) prime_20 upper_20_977 (lower_trivial (oddPrimorial 20) 13)

theorem upper_22_977 : Upper (oddPrimorial 22) 977 342 :=
  upper_step 21 79 977 342 0
    (by decide) prime_21 upper_21_977 (lower_trivial (oddPrimorial 21) 12)

theorem upper_23_977 : Upper (oddPrimorial 23) 977 342 :=
  upper_step 22 83 977 342 0
    (by decide) prime_22 upper_22_977 (lower_trivial (oddPrimorial 22) 11)

theorem upper_24_977 : Upper (oddPrimorial 24) 977 342 :=
  upper_step 23 89 977 342 0
    (by decide) prime_23 upper_23_977 (lower_trivial (oddPrimorial 23) 10)

theorem upper_25_977 : Upper (oddPrimorial 25) 977 342 :=
  upper_step 24 97 977 342 0
    (by decide) prime_24 upper_24_977 (lower_trivial (oddPrimorial 24) 10)

theorem upper_26_977 : Upper (oddPrimorial 26) 977 342 :=
  upper_step 25 101 977 342 0
    (by decide) prime_25 upper_25_977 (lower_trivial (oddPrimorial 25) 9)

theorem upper_27_977 : Upper (oddPrimorial 27) 977 342 :=
  upper_step 26 103 977 342 0
    (by decide) prime_26 upper_26_977 (lower_trivial (oddPrimorial 26) 9)

theorem upper_28_977 : Upper (oddPrimorial 28) 977 342 :=
  upper_step 27 107 977 342 0
    (by decide) prime_27 upper_27_977 (lower_trivial (oddPrimorial 27) 9)

theorem upper_29_977 : Upper (oddPrimorial 29) 977 342 :=
  upper_step 28 109 977 342 0
    (by decide) prime_28 upper_28_977 (lower_trivial (oddPrimorial 28) 8)

theorem upper_30_977 : Upper (oddPrimorial 30) 977 342 :=
  upper_step 29 113 977 342 0
    (by decide) prime_29 upper_29_977 (lower_trivial (oddPrimorial 29) 8)

theorem upper_31_977 : Upper (oddPrimorial 31) 977 342 :=
  upper_step 30 127 977 342 0
    (by decide) prime_30 upper_30_977 (lower_trivial (oddPrimorial 30) 7)

theorem upper_32_977 : Upper (oddPrimorial 32) 977 342 :=
  upper_step 31 131 977 342 0
    (by decide) prime_31 upper_31_977 (lower_trivial (oddPrimorial 31) 7)

theorem upper_33_977 : Upper (oddPrimorial 33) 977 342 :=
  upper_step 32 137 977 342 0
    (by decide) prime_32 upper_32_977 (lower_trivial (oddPrimorial 32) 7)

theorem upper_34_977 : Upper (oddPrimorial 34) 977 342 :=
  upper_step 33 139 977 342 0
    (by decide) prime_33 upper_33_977 (lower_trivial (oddPrimorial 33) 7)

theorem upper_35_977 : Upper (oddPrimorial 35) 977 342 :=
  upper_step 34 149 977 342 0
    (by decide) prime_34 upper_34_977 (lower_trivial (oddPrimorial 34) 6)

theorem upper_36_977 : Upper (oddPrimorial 36) 977 342 :=
  upper_step 35 151 977 342 0
    (by decide) prime_35 upper_35_977 (lower_trivial (oddPrimorial 35) 6)

theorem upper_37_977 : Upper (oddPrimorial 37) 977 342 :=
  upper_step 36 157 977 342 0
    (by decide) prime_36 upper_36_977 (lower_trivial (oddPrimorial 36) 6)

theorem upper_38_977 : Upper (oddPrimorial 38) 977 342 :=
  upper_step 37 163 977 342 0
    (by decide) prime_37 upper_37_977 (lower_trivial (oddPrimorial 37) 5)

theorem upper_39_977 : Upper (oddPrimorial 39) 977 342 :=
  upper_step 38 167 977 342 0
    (by decide) prime_38 upper_38_977 (lower_trivial (oddPrimorial 38) 5)

theorem upper_40_977 : Upper (oddPrimorial 40) 977 342 :=
  upper_step 39 173 977 342 0
    (by decide) prime_39 upper_39_977 (lower_trivial (oddPrimorial 39) 5)

theorem upper_41_977 : Upper (oddPrimorial 41) 977 342 :=
  upper_step 40 179 977 342 0
    (by decide) prime_40 upper_40_977 (lower_trivial (oddPrimorial 40) 5)

theorem upper_42_977 : Upper (oddPrimorial 42) 977 342 :=
  upper_step 41 181 977 342 0
    (by decide) prime_41 upper_41_977 (lower_trivial (oddPrimorial 41) 5)

theorem upper_43_977 : Upper (oddPrimorial 43) 977 342 :=
  upper_step 42 191 977 342 0
    (by decide) prime_42 upper_42_977 (lower_trivial (oddPrimorial 42) 5)

theorem upper_44_977 : Upper (oddPrimorial 44) 977 342 :=
  upper_step 43 193 977 342 0
    (by decide) prime_43 upper_43_977 (lower_trivial (oddPrimorial 43) 5)

theorem upper_45_977 : Upper (oddPrimorial 45) 977 342 :=
  upper_step 44 197 977 342 0
    (by decide) prime_44 upper_44_977 (lower_trivial (oddPrimorial 44) 4)

theorem upper_46_977 : Upper (oddPrimorial 46) 977 342 :=
  upper_step 45 199 977 342 0
    (by decide) prime_45 upper_45_977 (lower_trivial (oddPrimorial 45) 4)

theorem upper_47_977 : Upper (oddPrimorial 47) 977 342 :=
  upper_step 46 211 977 342 0
    (by decide) prime_46 upper_46_977 (lower_trivial (oddPrimorial 46) 4)

theorem upper_48_977 : Upper (oddPrimorial 48) 977 342 :=
  upper_step 47 223 977 342 0
    (by decide) prime_47 upper_47_977 (lower_trivial (oddPrimorial 47) 4)

theorem upper_49_977 : Upper (oddPrimorial 49) 977 342 :=
  upper_step 48 227 977 342 0
    (by decide) prime_48 upper_48_977 (lower_trivial (oddPrimorial 48) 4)

theorem upper_4_1003 : Upper (oddPrimorial 4) 1003 460 :=
  upper_base 1003 28 wheel_upper_58

theorem upper_5_1003 : Upper (oddPrimorial 5) 1003 420 :=
  upper_step 4 11 1003 460 40
    (by decide) prime_4 upper_4_1003 lower_4_91

theorem upper_6_1003 : Upper (oddPrimorial 6) 1003 391 :=
  upper_step 5 13 1003 420 29
    (by decide) prime_5 upper_5_1003 lower_5_77

theorem upper_7_1003 : Upper (oddPrimorial 7) 1003 374 :=
  upper_step 6 17 1003 391 17
    (by decide) prime_6 upper_6_1003 lower_6_59

theorem upper_8_1003 : Upper (oddPrimorial 8) 1003 362 :=
  upper_step 7 19 1003 374 12
    (by decide) prime_7 upper_7_1003 lower_7_52

theorem upper_9_1003 : Upper (oddPrimorial 9) 1003 354 :=
  upper_step 8 23 1003 362 8
    (by decide) prime_8 upper_8_1003 lower_8_43

theorem upper_10_1003 : Upper (oddPrimorial 10) 1003 351 :=
  upper_step 9 29 1003 354 3
    (by decide) prime_9 upper_9_1003 lower_9_34

theorem upper_11_1003 : Upper (oddPrimorial 11) 1003 350 :=
  upper_step 10 31 1003 351 1
    (by decide) prime_10 upper_10_1003 lower_10_32

theorem upper_12_1003 : Upper (oddPrimorial 12) 1003 350 :=
  upper_step 11 37 1003 350 0
    (by decide) prime_11 upper_11_1003 (lower_trivial (oddPrimorial 11) 27)

theorem upper_13_1003 : Upper (oddPrimorial 13) 1003 350 :=
  upper_step 12 41 1003 350 0
    (by decide) prime_12 upper_12_1003 (lower_trivial (oddPrimorial 12) 24)

theorem upper_14_1003 : Upper (oddPrimorial 14) 1003 350 :=
  upper_step 13 43 1003 350 0
    (by decide) prime_13 upper_13_1003 (lower_trivial (oddPrimorial 13) 23)

theorem upper_15_1003 : Upper (oddPrimorial 15) 1003 350 :=
  upper_step 14 47 1003 350 0
    (by decide) prime_14 upper_14_1003 (lower_trivial (oddPrimorial 14) 21)

theorem upper_16_1003 : Upper (oddPrimorial 16) 1003 350 :=
  upper_step 15 53 1003 350 0
    (by decide) prime_15 upper_15_1003 (lower_trivial (oddPrimorial 15) 18)

theorem upper_17_1003 : Upper (oddPrimorial 17) 1003 350 :=
  upper_step 16 59 1003 350 0
    (by decide) prime_16 upper_16_1003 (lower_trivial (oddPrimorial 16) 17)

theorem upper_18_1003 : Upper (oddPrimorial 18) 1003 350 :=
  upper_step 17 61 1003 350 0
    (by decide) prime_17 upper_17_1003 (lower_trivial (oddPrimorial 17) 16)

theorem upper_19_1003 : Upper (oddPrimorial 19) 1003 350 :=
  upper_step 18 67 1003 350 0
    (by decide) prime_18 upper_18_1003 (lower_trivial (oddPrimorial 18) 14)

theorem upper_20_1003 : Upper (oddPrimorial 20) 1003 350 :=
  upper_step 19 71 1003 350 0
    (by decide) prime_19 upper_19_1003 (lower_trivial (oddPrimorial 19) 14)

theorem upper_21_1003 : Upper (oddPrimorial 21) 1003 350 :=
  upper_step 20 73 1003 350 0
    (by decide) prime_20 upper_20_1003 (lower_trivial (oddPrimorial 20) 13)

theorem upper_22_1003 : Upper (oddPrimorial 22) 1003 350 :=
  upper_step 21 79 1003 350 0
    (by decide) prime_21 upper_21_1003 (lower_trivial (oddPrimorial 21) 12)

theorem upper_23_1003 : Upper (oddPrimorial 23) 1003 350 :=
  upper_step 22 83 1003 350 0
    (by decide) prime_22 upper_22_1003 (lower_trivial (oddPrimorial 22) 12)

theorem upper_24_1003 : Upper (oddPrimorial 24) 1003 350 :=
  upper_step 23 89 1003 350 0
    (by decide) prime_23 upper_23_1003 (lower_trivial (oddPrimorial 23) 11)

theorem upper_25_1003 : Upper (oddPrimorial 25) 1003 350 :=
  upper_step 24 97 1003 350 0
    (by decide) prime_24 upper_24_1003 (lower_trivial (oddPrimorial 24) 10)

theorem upper_26_1003 : Upper (oddPrimorial 26) 1003 350 :=
  upper_step 25 101 1003 350 0
    (by decide) prime_25 upper_25_1003 (lower_trivial (oddPrimorial 25) 9)

theorem upper_27_1003 : Upper (oddPrimorial 27) 1003 350 :=
  upper_step 26 103 1003 350 0
    (by decide) prime_26 upper_26_1003 (lower_trivial (oddPrimorial 26) 9)

theorem upper_28_1003 : Upper (oddPrimorial 28) 1003 350 :=
  upper_step 27 107 1003 350 0
    (by decide) prime_27 upper_27_1003 (lower_trivial (oddPrimorial 27) 9)

theorem upper_29_1003 : Upper (oddPrimorial 29) 1003 350 :=
  upper_step 28 109 1003 350 0
    (by decide) prime_28 upper_28_1003 (lower_trivial (oddPrimorial 28) 9)

theorem upper_30_1003 : Upper (oddPrimorial 30) 1003 350 :=
  upper_step 29 113 1003 350 0
    (by decide) prime_29 upper_29_1003 (lower_trivial (oddPrimorial 29) 8)

theorem upper_31_1003 : Upper (oddPrimorial 31) 1003 350 :=
  upper_step 30 127 1003 350 0
    (by decide) prime_30 upper_30_1003 (lower_trivial (oddPrimorial 30) 7)

theorem upper_32_1003 : Upper (oddPrimorial 32) 1003 350 :=
  upper_step 31 131 1003 350 0
    (by decide) prime_31 upper_31_1003 (lower_trivial (oddPrimorial 31) 7)

theorem upper_33_1003 : Upper (oddPrimorial 33) 1003 350 :=
  upper_step 32 137 1003 350 0
    (by decide) prime_32 upper_32_1003 (lower_trivial (oddPrimorial 32) 7)

theorem upper_34_1003 : Upper (oddPrimorial 34) 1003 350 :=
  upper_step 33 139 1003 350 0
    (by decide) prime_33 upper_33_1003 (lower_trivial (oddPrimorial 33) 7)

theorem upper_35_1003 : Upper (oddPrimorial 35) 1003 350 :=
  upper_step 34 149 1003 350 0
    (by decide) prime_34 upper_34_1003 (lower_trivial (oddPrimorial 34) 6)

theorem upper_36_1003 : Upper (oddPrimorial 36) 1003 350 :=
  upper_step 35 151 1003 350 0
    (by decide) prime_35 upper_35_1003 (lower_trivial (oddPrimorial 35) 6)

theorem upper_37_1003 : Upper (oddPrimorial 37) 1003 350 :=
  upper_step 36 157 1003 350 0
    (by decide) prime_36 upper_36_1003 (lower_trivial (oddPrimorial 36) 6)

theorem upper_38_1003 : Upper (oddPrimorial 38) 1003 350 :=
  upper_step 37 163 1003 350 0
    (by decide) prime_37 upper_37_1003 (lower_trivial (oddPrimorial 37) 6)

theorem upper_39_1003 : Upper (oddPrimorial 39) 1003 350 :=
  upper_step 38 167 1003 350 0
    (by decide) prime_38 upper_38_1003 (lower_trivial (oddPrimorial 38) 6)

theorem upper_40_1003 : Upper (oddPrimorial 40) 1003 350 :=
  upper_step 39 173 1003 350 0
    (by decide) prime_39 upper_39_1003 (lower_trivial (oddPrimorial 39) 5)

theorem upper_41_1003 : Upper (oddPrimorial 41) 1003 350 :=
  upper_step 40 179 1003 350 0
    (by decide) prime_40 upper_40_1003 (lower_trivial (oddPrimorial 40) 5)

theorem upper_42_1003 : Upper (oddPrimorial 42) 1003 350 :=
  upper_step 41 181 1003 350 0
    (by decide) prime_41 upper_41_1003 (lower_trivial (oddPrimorial 41) 5)

theorem upper_43_1003 : Upper (oddPrimorial 43) 1003 350 :=
  upper_step 42 191 1003 350 0
    (by decide) prime_42 upper_42_1003 (lower_trivial (oddPrimorial 42) 5)

theorem upper_44_1003 : Upper (oddPrimorial 44) 1003 350 :=
  upper_step 43 193 1003 350 0
    (by decide) prime_43 upper_43_1003 (lower_trivial (oddPrimorial 43) 5)

theorem upper_45_1003 : Upper (oddPrimorial 45) 1003 350 :=
  upper_step 44 197 1003 350 0
    (by decide) prime_44 upper_44_1003 (lower_trivial (oddPrimorial 44) 5)

theorem upper_46_1003 : Upper (oddPrimorial 46) 1003 350 :=
  upper_step 45 199 1003 350 0
    (by decide) prime_45 upper_45_1003 (lower_trivial (oddPrimorial 45) 5)

theorem upper_47_1003 : Upper (oddPrimorial 47) 1003 350 :=
  upper_step 46 211 1003 350 0
    (by decide) prime_46 upper_46_1003 (lower_trivial (oddPrimorial 46) 4)

theorem upper_4_216 : Upper (oddPrimorial 4) 216 100 :=
  upper_base 216 4 wheel_upper_6

theorem upper_5_216 : Upper (oddPrimorial 5) 216 93 :=
  upper_step 4 11 216 100 7
    (by decide) prime_4 upper_4_216 lower_4_19

theorem upper_6_216 : Upper (oddPrimorial 6) 216 89 :=
  upper_step 5 13 216 93 4
    (by decide) prime_5 upper_5_216 lower_5_16

theorem upper_7_216 : Upper (oddPrimorial 7) 216 88 :=
  upper_step 6 17 216 89 1
    (by decide) prime_6 upper_6_216 lower_6_12

theorem upper_8_216 : Upper (oddPrimorial 8) 216 88 :=
  upper_step 7 19 216 88 0
    (by decide) prime_7 upper_7_216 (lower_trivial (oddPrimorial 7) 11)

theorem upper_9_216 : Upper (oddPrimorial 9) 216 88 :=
  upper_step 8 23 216 88 0
    (by decide) prime_8 upper_8_216 (lower_trivial (oddPrimorial 8) 9)

theorem upper_10_216 : Upper (oddPrimorial 10) 216 88 :=
  upper_step 9 29 216 88 0
    (by decide) prime_9 upper_9_216 (lower_trivial (oddPrimorial 9) 7)

theorem upper_11_216 : Upper (oddPrimorial 11) 216 88 :=
  upper_step 10 31 216 88 0
    (by decide) prime_10 upper_10_216 (lower_trivial (oddPrimorial 10) 6)

theorem upper_12_216 : Upper (oddPrimorial 12) 216 88 :=
  upper_step 11 37 216 88 0
    (by decide) prime_11 upper_11_216 (lower_trivial (oddPrimorial 11) 5)

theorem upper_13_216 : Upper (oddPrimorial 13) 216 88 :=
  upper_step 12 41 216 88 0
    (by decide) prime_12 upper_12_216 (lower_trivial (oddPrimorial 12) 5)

theorem upper_14_216 : Upper (oddPrimorial 14) 216 88 :=
  upper_step 13 43 216 88 0
    (by decide) prime_13 upper_13_216 (lower_trivial (oddPrimorial 13) 5)

theorem upper_15_216 : Upper (oddPrimorial 15) 216 88 :=
  upper_step 14 47 216 88 0
    (by decide) prime_14 upper_14_216 (lower_trivial (oddPrimorial 14) 4)

theorem upper_16_216 : Upper (oddPrimorial 16) 216 88 :=
  upper_step 15 53 216 88 0
    (by decide) prime_15 upper_15_216 (lower_trivial (oddPrimorial 15) 4)

theorem upper_17_216 : Upper (oddPrimorial 17) 216 88 :=
  upper_step 16 59 216 88 0
    (by decide) prime_16 upper_16_216 (lower_trivial (oddPrimorial 16) 3)

theorem upper_18_216 : Upper (oddPrimorial 18) 216 88 :=
  upper_step 17 61 216 88 0
    (by decide) prime_17 upper_17_216 (lower_trivial (oddPrimorial 17) 3)

theorem upper_19_216 : Upper (oddPrimorial 19) 216 88 :=
  upper_step 18 67 216 88 0
    (by decide) prime_18 upper_18_216 (lower_trivial (oddPrimorial 18) 3)

theorem upper_20_216 : Upper (oddPrimorial 20) 216 88 :=
  upper_step 19 71 216 88 0
    (by decide) prime_19 upper_19_216 (lower_trivial (oddPrimorial 19) 3)

theorem upper_21_216 : Upper (oddPrimorial 21) 216 88 :=
  upper_step 20 73 216 88 0
    (by decide) prime_20 upper_20_216 (lower_trivial (oddPrimorial 20) 2)

theorem upper_22_216 : Upper (oddPrimorial 22) 216 88 :=
  upper_step 21 79 216 88 0
    (by decide) prime_21 upper_21_216 (lower_trivial (oddPrimorial 21) 2)

theorem upper_23_216 : Upper (oddPrimorial 23) 216 88 :=
  upper_step 22 83 216 88 0
    (by decide) prime_22 upper_22_216 (lower_trivial (oddPrimorial 22) 2)

theorem upper_24_216 : Upper (oddPrimorial 24) 216 88 :=
  upper_step 23 89 216 88 0
    (by decide) prime_23 upper_23_216 (lower_trivial (oddPrimorial 23) 2)

theorem upper_25_216 : Upper (oddPrimorial 25) 216 88 :=
  upper_step 24 97 216 88 0
    (by decide) prime_24 upper_24_216 (lower_trivial (oddPrimorial 24) 2)

theorem upper_26_216 : Upper (oddPrimorial 26) 216 88 :=
  upper_step 25 101 216 88 0
    (by decide) prime_25 upper_25_216 (lower_trivial (oddPrimorial 25) 2)

theorem upper_27_216 : Upper (oddPrimorial 27) 216 88 :=
  upper_step 26 103 216 88 0
    (by decide) prime_26 upper_26_216 (lower_trivial (oddPrimorial 26) 2)

theorem upper_28_216 : Upper (oddPrimorial 28) 216 88 :=
  upper_step 27 107 216 88 0
    (by decide) prime_27 upper_27_216 (lower_trivial (oddPrimorial 27) 2)

theorem upper_29_216 : Upper (oddPrimorial 29) 216 88 :=
  upper_step 28 109 216 88 0
    (by decide) prime_28 upper_28_216 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_216 : Upper (oddPrimorial 30) 216 88 :=
  upper_step 29 113 216 88 0
    (by decide) prime_29 upper_29_216 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_216 : Upper (oddPrimorial 31) 216 88 :=
  upper_step 30 127 216 88 0
    (by decide) prime_30 upper_30_216 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_216 : Upper (oddPrimorial 32) 216 88 :=
  upper_step 31 131 216 88 0
    (by decide) prime_31 upper_31_216 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_216 : Upper (oddPrimorial 33) 216 88 :=
  upper_step 32 137 216 88 0
    (by decide) prime_32 upper_32_216 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_216 : Upper (oddPrimorial 34) 216 88 :=
  upper_step 33 139 216 88 0
    (by decide) prime_33 upper_33_216 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_216 : Upper (oddPrimorial 35) 216 88 :=
  upper_step 34 149 216 88 0
    (by decide) prime_34 upper_34_216 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_216 : Upper (oddPrimorial 36) 216 88 :=
  upper_step 35 151 216 88 0
    (by decide) prime_35 upper_35_216 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_216 : Upper (oddPrimorial 37) 216 88 :=
  upper_step 36 157 216 88 0
    (by decide) prime_36 upper_36_216 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_216 : Upper (oddPrimorial 38) 216 88 :=
  upper_step 37 163 216 88 0
    (by decide) prime_37 upper_37_216 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_216 : Upper (oddPrimorial 39) 216 88 :=
  upper_step 38 167 216 88 0
    (by decide) prime_38 upper_38_216 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_216 : Upper (oddPrimorial 40) 216 88 :=
  upper_step 39 173 216 88 0
    (by decide) prime_39 upper_39_216 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_216 : Upper (oddPrimorial 41) 216 88 :=
  upper_step 40 179 216 88 0
    (by decide) prime_40 upper_40_216 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_216 : Upper (oddPrimorial 42) 216 88 :=
  upper_step 41 181 216 88 0
    (by decide) prime_41 upper_41_216 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_216 : Upper (oddPrimorial 43) 216 88 :=
  upper_step 42 191 216 88 0
    (by decide) prime_42 upper_42_216 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_216 : Upper (oddPrimorial 44) 216 88 :=
  upper_step 43 193 216 88 0
    (by decide) prime_43 upper_43_216 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_216 : Upper (oddPrimorial 45) 216 88 :=
  upper_step 44 197 216 88 0
    (by decide) prime_44 upper_44_216 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_216 : Upper (oddPrimorial 46) 216 88 :=
  upper_step 45 199 216 88 0
    (by decide) prime_45 upper_45_216 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_216 : Upper (oddPrimorial 47) 216 88 :=
  upper_step 46 211 216 88 0
    (by decide) prime_46 upper_46_216 (lower_trivial (oddPrimorial 46) 1)

theorem lower_4_193 : Lower (oddPrimorial 4) 193 86 :=
  lower_base 193 38 wheel_lower_88

theorem lower_5_193 : Lower (oddPrimorial 5) 193 76 :=
  lower_step 4 11 193 86 10
    (by decide) prime_4 lower_4_193 upper_4_18

theorem upper_4_193 : Upper (oddPrimorial 4) 193 90 :=
  upper_base 193 42 wheel_upper_88

theorem upper_5_193 : Upper (oddPrimorial 5) 193 84 :=
  upper_step 4 11 193 90 6
    (by decide) prime_4 upper_4_193 lower_4_17

theorem upper_6_193 : Upper (oddPrimorial 6) 193 81 :=
  upper_step 5 13 193 84 3
    (by decide) prime_5 upper_5_193 lower_5_14

theorem upper_7_193 : Upper (oddPrimorial 7) 193 80 :=
  upper_step 6 17 193 81 1
    (by decide) prime_6 upper_6_193 lower_6_11

theorem upper_8_193 : Upper (oddPrimorial 8) 193 80 :=
  upper_step 7 19 193 80 0
    (by decide) prime_7 upper_7_193 (lower_trivial (oddPrimorial 7) 10)

theorem upper_9_193 : Upper (oddPrimorial 9) 193 80 :=
  upper_step 8 23 193 80 0
    (by decide) prime_8 upper_8_193 (lower_trivial (oddPrimorial 8) 8)

theorem upper_10_193 : Upper (oddPrimorial 10) 193 80 :=
  upper_step 9 29 193 80 0
    (by decide) prime_9 upper_9_193 (lower_trivial (oddPrimorial 9) 6)

theorem upper_11_193 : Upper (oddPrimorial 11) 193 80 :=
  upper_step 10 31 193 80 0
    (by decide) prime_10 upper_10_193 (lower_trivial (oddPrimorial 10) 6)

theorem upper_12_193 : Upper (oddPrimorial 12) 193 80 :=
  upper_step 11 37 193 80 0
    (by decide) prime_11 upper_11_193 (lower_trivial (oddPrimorial 11) 5)

theorem upper_13_193 : Upper (oddPrimorial 13) 193 80 :=
  upper_step 12 41 193 80 0
    (by decide) prime_12 upper_12_193 (lower_trivial (oddPrimorial 12) 4)

theorem upper_14_193 : Upper (oddPrimorial 14) 193 80 :=
  upper_step 13 43 193 80 0
    (by decide) prime_13 upper_13_193 (lower_trivial (oddPrimorial 13) 4)

theorem upper_15_193 : Upper (oddPrimorial 15) 193 80 :=
  upper_step 14 47 193 80 0
    (by decide) prime_14 upper_14_193 (lower_trivial (oddPrimorial 14) 4)

theorem upper_16_193 : Upper (oddPrimorial 16) 193 80 :=
  upper_step 15 53 193 80 0
    (by decide) prime_15 upper_15_193 (lower_trivial (oddPrimorial 15) 3)

theorem upper_17_193 : Upper (oddPrimorial 17) 193 80 :=
  upper_step 16 59 193 80 0
    (by decide) prime_16 upper_16_193 (lower_trivial (oddPrimorial 16) 3)

theorem upper_18_193 : Upper (oddPrimorial 18) 193 80 :=
  upper_step 17 61 193 80 0
    (by decide) prime_17 upper_17_193 (lower_trivial (oddPrimorial 17) 3)

theorem upper_19_193 : Upper (oddPrimorial 19) 193 80 :=
  upper_step 18 67 193 80 0
    (by decide) prime_18 upper_18_193 (lower_trivial (oddPrimorial 18) 2)

theorem upper_20_193 : Upper (oddPrimorial 20) 193 80 :=
  upper_step 19 71 193 80 0
    (by decide) prime_19 upper_19_193 (lower_trivial (oddPrimorial 19) 2)

theorem upper_21_193 : Upper (oddPrimorial 21) 193 80 :=
  upper_step 20 73 193 80 0
    (by decide) prime_20 upper_20_193 (lower_trivial (oddPrimorial 20) 2)

theorem upper_22_193 : Upper (oddPrimorial 22) 193 80 :=
  upper_step 21 79 193 80 0
    (by decide) prime_21 upper_21_193 (lower_trivial (oddPrimorial 21) 2)

theorem upper_23_193 : Upper (oddPrimorial 23) 193 80 :=
  upper_step 22 83 193 80 0
    (by decide) prime_22 upper_22_193 (lower_trivial (oddPrimorial 22) 2)

theorem upper_24_193 : Upper (oddPrimorial 24) 193 80 :=
  upper_step 23 89 193 80 0
    (by decide) prime_23 upper_23_193 (lower_trivial (oddPrimorial 23) 2)

theorem upper_25_193 : Upper (oddPrimorial 25) 193 80 :=
  upper_step 24 97 193 80 0
    (by decide) prime_24 upper_24_193 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_193 : Upper (oddPrimorial 26) 193 80 :=
  upper_step 25 101 193 80 0
    (by decide) prime_25 upper_25_193 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_193 : Upper (oddPrimorial 27) 193 80 :=
  upper_step 26 103 193 80 0
    (by decide) prime_26 upper_26_193 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_193 : Upper (oddPrimorial 28) 193 80 :=
  upper_step 27 107 193 80 0
    (by decide) prime_27 upper_27_193 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_193 : Upper (oddPrimorial 29) 193 80 :=
  upper_step 28 109 193 80 0
    (by decide) prime_28 upper_28_193 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_193 : Upper (oddPrimorial 30) 193 80 :=
  upper_step 29 113 193 80 0
    (by decide) prime_29 upper_29_193 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_193 : Upper (oddPrimorial 31) 193 80 :=
  upper_step 30 127 193 80 0
    (by decide) prime_30 upper_30_193 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_193 : Upper (oddPrimorial 32) 193 80 :=
  upper_step 31 131 193 80 0
    (by decide) prime_31 upper_31_193 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_193 : Upper (oddPrimorial 33) 193 80 :=
  upper_step 32 137 193 80 0
    (by decide) prime_32 upper_32_193 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_193 : Upper (oddPrimorial 34) 193 80 :=
  upper_step 33 139 193 80 0
    (by decide) prime_33 upper_33_193 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_193 : Upper (oddPrimorial 35) 193 80 :=
  upper_step 34 149 193 80 0
    (by decide) prime_34 upper_34_193 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_193 : Upper (oddPrimorial 36) 193 80 :=
  upper_step 35 151 193 80 0
    (by decide) prime_35 upper_35_193 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_193 : Upper (oddPrimorial 37) 193 80 :=
  upper_step 36 157 193 80 0
    (by decide) prime_36 upper_36_193 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_193 : Upper (oddPrimorial 38) 193 80 :=
  upper_step 37 163 193 80 0
    (by decide) prime_37 upper_37_193 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_193 : Upper (oddPrimorial 39) 193 80 :=
  upper_step 38 167 193 80 0
    (by decide) prime_38 upper_38_193 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_193 : Upper (oddPrimorial 40) 193 80 :=
  upper_step 39 173 193 80 0
    (by decide) prime_39 upper_39_193 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_193 : Upper (oddPrimorial 41) 193 80 :=
  upper_step 40 179 193 80 0
    (by decide) prime_40 upper_40_193 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_193 : Upper (oddPrimorial 42) 193 80 :=
  upper_step 41 181 193 80 0
    (by decide) prime_41 upper_41_193 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_193 : Upper (oddPrimorial 43) 193 80 :=
  upper_step 42 191 193 80 0
    (by decide) prime_42 upper_42_193 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_193 : Upper (oddPrimorial 44) 193 80 :=
  upper_step 43 193 193 80 0
    (by decide) prime_43 upper_43_193 (lower_trivial (oddPrimorial 43) 1)

theorem upper_4_1060 : Upper (oddPrimorial 4) 1060 486 :=
  upper_base 1060 6 wheel_upper_10

theorem upper_5_1060 : Upper (oddPrimorial 5) 1060 444 :=
  upper_step 4 11 1060 486 42
    (by decide) prime_4 upper_4_1060 lower_4_96

theorem upper_6_1060 : Upper (oddPrimorial 6) 1060 413 :=
  upper_step 5 13 1060 444 31
    (by decide) prime_5 upper_5_1060 lower_5_81

theorem upper_7_1060 : Upper (oddPrimorial 7) 1060 394 :=
  upper_step 6 17 1060 413 19
    (by decide) prime_6 upper_6_1060 lower_6_62

theorem upper_8_1060 : Upper (oddPrimorial 8) 1060 382 :=
  upper_step 7 19 1060 394 12
    (by decide) prime_7 upper_7_1060 lower_7_55

theorem upper_9_1060 : Upper (oddPrimorial 9) 1060 374 :=
  upper_step 8 23 1060 382 8
    (by decide) prime_8 upper_8_1060 lower_8_46

theorem upper_10_1060 : Upper (oddPrimorial 10) 1060 370 :=
  upper_step 9 29 1060 374 4
    (by decide) prime_9 upper_9_1060 lower_9_36

theorem upper_11_1060 : Upper (oddPrimorial 11) 1060 369 :=
  upper_step 10 31 1060 370 1
    (by decide) prime_10 upper_10_1060 lower_10_34

theorem upper_12_1060 : Upper (oddPrimorial 12) 1060 369 :=
  upper_step 11 37 1060 369 0
    (by decide) prime_11 upper_11_1060 (lower_trivial (oddPrimorial 11) 28)

theorem upper_13_1060 : Upper (oddPrimorial 13) 1060 369 :=
  upper_step 12 41 1060 369 0
    (by decide) prime_12 upper_12_1060 (lower_trivial (oddPrimorial 12) 25)

theorem upper_14_1060 : Upper (oddPrimorial 14) 1060 369 :=
  upper_step 13 43 1060 369 0
    (by decide) prime_13 upper_13_1060 (lower_trivial (oddPrimorial 13) 24)

theorem upper_15_1060 : Upper (oddPrimorial 15) 1060 369 :=
  upper_step 14 47 1060 369 0
    (by decide) prime_14 upper_14_1060 (lower_trivial (oddPrimorial 14) 22)

theorem upper_16_1060 : Upper (oddPrimorial 16) 1060 369 :=
  upper_step 15 53 1060 369 0
    (by decide) prime_15 upper_15_1060 (lower_trivial (oddPrimorial 15) 20)

theorem upper_17_1060 : Upper (oddPrimorial 17) 1060 369 :=
  upper_step 16 59 1060 369 0
    (by decide) prime_16 upper_16_1060 (lower_trivial (oddPrimorial 16) 17)

theorem upper_18_1060 : Upper (oddPrimorial 18) 1060 369 :=
  upper_step 17 61 1060 369 0
    (by decide) prime_17 upper_17_1060 (lower_trivial (oddPrimorial 17) 17)

theorem upper_19_1060 : Upper (oddPrimorial 19) 1060 369 :=
  upper_step 18 67 1060 369 0
    (by decide) prime_18 upper_18_1060 (lower_trivial (oddPrimorial 18) 15)

theorem upper_20_1060 : Upper (oddPrimorial 20) 1060 369 :=
  upper_step 19 71 1060 369 0
    (by decide) prime_19 upper_19_1060 (lower_trivial (oddPrimorial 19) 14)

theorem upper_21_1060 : Upper (oddPrimorial 21) 1060 369 :=
  upper_step 20 73 1060 369 0
    (by decide) prime_20 upper_20_1060 (lower_trivial (oddPrimorial 20) 14)

theorem upper_22_1060 : Upper (oddPrimorial 22) 1060 369 :=
  upper_step 21 79 1060 369 0
    (by decide) prime_21 upper_21_1060 (lower_trivial (oddPrimorial 21) 13)

theorem upper_23_1060 : Upper (oddPrimorial 23) 1060 369 :=
  upper_step 22 83 1060 369 0
    (by decide) prime_22 upper_22_1060 (lower_trivial (oddPrimorial 22) 12)

theorem upper_24_1060 : Upper (oddPrimorial 24) 1060 369 :=
  upper_step 23 89 1060 369 0
    (by decide) prime_23 upper_23_1060 (lower_trivial (oddPrimorial 23) 11)

theorem upper_25_1060 : Upper (oddPrimorial 25) 1060 369 :=
  upper_step 24 97 1060 369 0
    (by decide) prime_24 upper_24_1060 (lower_trivial (oddPrimorial 24) 10)

theorem upper_26_1060 : Upper (oddPrimorial 26) 1060 369 :=
  upper_step 25 101 1060 369 0
    (by decide) prime_25 upper_25_1060 (lower_trivial (oddPrimorial 25) 10)

theorem upper_27_1060 : Upper (oddPrimorial 27) 1060 369 :=
  upper_step 26 103 1060 369 0
    (by decide) prime_26 upper_26_1060 (lower_trivial (oddPrimorial 26) 10)

theorem upper_28_1060 : Upper (oddPrimorial 28) 1060 369 :=
  upper_step 27 107 1060 369 0
    (by decide) prime_27 upper_27_1060 (lower_trivial (oddPrimorial 27) 9)

theorem upper_29_1060 : Upper (oddPrimorial 29) 1060 369 :=
  upper_step 28 109 1060 369 0
    (by decide) prime_28 upper_28_1060 (lower_trivial (oddPrimorial 28) 9)

theorem upper_30_1060 : Upper (oddPrimorial 30) 1060 369 :=
  upper_step 29 113 1060 369 0
    (by decide) prime_29 upper_29_1060 (lower_trivial (oddPrimorial 29) 9)

theorem upper_31_1060 : Upper (oddPrimorial 31) 1060 369 :=
  upper_step 30 127 1060 369 0
    (by decide) prime_30 upper_30_1060 (lower_trivial (oddPrimorial 30) 8)

theorem upper_32_1060 : Upper (oddPrimorial 32) 1060 369 :=
  upper_step 31 131 1060 369 0
    (by decide) prime_31 upper_31_1060 (lower_trivial (oddPrimorial 31) 8)

theorem upper_33_1060 : Upper (oddPrimorial 33) 1060 369 :=
  upper_step 32 137 1060 369 0
    (by decide) prime_32 upper_32_1060 (lower_trivial (oddPrimorial 32) 7)

theorem upper_34_1060 : Upper (oddPrimorial 34) 1060 369 :=
  upper_step 33 139 1060 369 0
    (by decide) prime_33 upper_33_1060 (lower_trivial (oddPrimorial 33) 7)

theorem upper_35_1060 : Upper (oddPrimorial 35) 1060 369 :=
  upper_step 34 149 1060 369 0
    (by decide) prime_34 upper_34_1060 (lower_trivial (oddPrimorial 34) 7)

theorem upper_36_1060 : Upper (oddPrimorial 36) 1060 369 :=
  upper_step 35 151 1060 369 0
    (by decide) prime_35 upper_35_1060 (lower_trivial (oddPrimorial 35) 7)

theorem upper_37_1060 : Upper (oddPrimorial 37) 1060 369 :=
  upper_step 36 157 1060 369 0
    (by decide) prime_36 upper_36_1060 (lower_trivial (oddPrimorial 36) 6)

theorem upper_38_1060 : Upper (oddPrimorial 38) 1060 369 :=
  upper_step 37 163 1060 369 0
    (by decide) prime_37 upper_37_1060 (lower_trivial (oddPrimorial 37) 6)

theorem upper_39_1060 : Upper (oddPrimorial 39) 1060 369 :=
  upper_step 38 167 1060 369 0
    (by decide) prime_38 upper_38_1060 (lower_trivial (oddPrimorial 38) 6)

theorem upper_40_1060 : Upper (oddPrimorial 40) 1060 369 :=
  upper_step 39 173 1060 369 0
    (by decide) prime_39 upper_39_1060 (lower_trivial (oddPrimorial 39) 6)

theorem upper_41_1060 : Upper (oddPrimorial 41) 1060 369 :=
  upper_step 40 179 1060 369 0
    (by decide) prime_40 upper_40_1060 (lower_trivial (oddPrimorial 40) 5)

theorem upper_42_1060 : Upper (oddPrimorial 42) 1060 369 :=
  upper_step 41 181 1060 369 0
    (by decide) prime_41 upper_41_1060 (lower_trivial (oddPrimorial 41) 5)

theorem upper_43_1060 : Upper (oddPrimorial 43) 1060 369 :=
  upper_step 42 191 1060 369 0
    (by decide) prime_42 upper_42_1060 (lower_trivial (oddPrimorial 42) 5)

theorem upper_44_1060 : Upper (oddPrimorial 44) 1060 369 :=
  upper_step 43 193 1060 369 0
    (by decide) prime_43 upper_43_1060 (lower_trivial (oddPrimorial 43) 5)

theorem upper_45_1060 : Upper (oddPrimorial 45) 1060 369 :=
  upper_step 44 197 1060 369 0
    (by decide) prime_44 upper_44_1060 (lower_trivial (oddPrimorial 44) 5)

theorem upper_46_1060 : Upper (oddPrimorial 46) 1060 369 :=
  upper_step 45 199 1060 369 0
    (by decide) prime_45 upper_45_1060 (lower_trivial (oddPrimorial 45) 5)

theorem upper_4_203 : Upper (oddPrimorial 4) 203 94 :=
  upper_base 203 46 wheel_upper_98

theorem upper_5_203 : Upper (oddPrimorial 5) 203 87 :=
  upper_step 4 11 203 94 7
    (by decide) prime_4 upper_4_203 lower_4_18

theorem upper_6_203 : Upper (oddPrimorial 6) 203 83 :=
  upper_step 5 13 203 87 4
    (by decide) prime_5 upper_5_203 lower_5_15

theorem upper_7_203 : Upper (oddPrimorial 7) 203 82 :=
  upper_step 6 17 203 83 1
    (by decide) prime_6 upper_6_203 lower_6_11

theorem upper_8_203 : Upper (oddPrimorial 8) 203 82 :=
  upper_step 7 19 203 82 0
    (by decide) prime_7 upper_7_203 (lower_trivial (oddPrimorial 7) 10)

theorem upper_9_203 : Upper (oddPrimorial 9) 203 82 :=
  upper_step 8 23 203 82 0
    (by decide) prime_8 upper_8_203 (lower_trivial (oddPrimorial 8) 8)

theorem upper_10_203 : Upper (oddPrimorial 10) 203 82 :=
  upper_step 9 29 203 82 0
    (by decide) prime_9 upper_9_203 (lower_trivial (oddPrimorial 9) 7)

theorem upper_11_203 : Upper (oddPrimorial 11) 203 82 :=
  upper_step 10 31 203 82 0
    (by decide) prime_10 upper_10_203 (lower_trivial (oddPrimorial 10) 6)

theorem upper_12_203 : Upper (oddPrimorial 12) 203 82 :=
  upper_step 11 37 203 82 0
    (by decide) prime_11 upper_11_203 (lower_trivial (oddPrimorial 11) 5)

theorem upper_13_203 : Upper (oddPrimorial 13) 203 82 :=
  upper_step 12 41 203 82 0
    (by decide) prime_12 upper_12_203 (lower_trivial (oddPrimorial 12) 4)

theorem upper_14_203 : Upper (oddPrimorial 14) 203 82 :=
  upper_step 13 43 203 82 0
    (by decide) prime_13 upper_13_203 (lower_trivial (oddPrimorial 13) 4)

theorem upper_15_203 : Upper (oddPrimorial 15) 203 82 :=
  upper_step 14 47 203 82 0
    (by decide) prime_14 upper_14_203 (lower_trivial (oddPrimorial 14) 4)

theorem upper_16_203 : Upper (oddPrimorial 16) 203 82 :=
  upper_step 15 53 203 82 0
    (by decide) prime_15 upper_15_203 (lower_trivial (oddPrimorial 15) 3)

theorem upper_17_203 : Upper (oddPrimorial 17) 203 82 :=
  upper_step 16 59 203 82 0
    (by decide) prime_16 upper_16_203 (lower_trivial (oddPrimorial 16) 3)

theorem upper_18_203 : Upper (oddPrimorial 18) 203 82 :=
  upper_step 17 61 203 82 0
    (by decide) prime_17 upper_17_203 (lower_trivial (oddPrimorial 17) 3)

theorem upper_19_203 : Upper (oddPrimorial 19) 203 82 :=
  upper_step 18 67 203 82 0
    (by decide) prime_18 upper_18_203 (lower_trivial (oddPrimorial 18) 3)

theorem upper_20_203 : Upper (oddPrimorial 20) 203 82 :=
  upper_step 19 71 203 82 0
    (by decide) prime_19 upper_19_203 (lower_trivial (oddPrimorial 19) 2)

theorem upper_21_203 : Upper (oddPrimorial 21) 203 82 :=
  upper_step 20 73 203 82 0
    (by decide) prime_20 upper_20_203 (lower_trivial (oddPrimorial 20) 2)

theorem upper_22_203 : Upper (oddPrimorial 22) 203 82 :=
  upper_step 21 79 203 82 0
    (by decide) prime_21 upper_21_203 (lower_trivial (oddPrimorial 21) 2)

theorem upper_23_203 : Upper (oddPrimorial 23) 203 82 :=
  upper_step 22 83 203 82 0
    (by decide) prime_22 upper_22_203 (lower_trivial (oddPrimorial 22) 2)

theorem upper_24_203 : Upper (oddPrimorial 24) 203 82 :=
  upper_step 23 89 203 82 0
    (by decide) prime_23 upper_23_203 (lower_trivial (oddPrimorial 23) 2)

theorem upper_25_203 : Upper (oddPrimorial 25) 203 82 :=
  upper_step 24 97 203 82 0
    (by decide) prime_24 upper_24_203 (lower_trivial (oddPrimorial 24) 2)

theorem upper_26_203 : Upper (oddPrimorial 26) 203 82 :=
  upper_step 25 101 203 82 0
    (by decide) prime_25 upper_25_203 (lower_trivial (oddPrimorial 25) 2)

theorem upper_27_203 : Upper (oddPrimorial 27) 203 82 :=
  upper_step 26 103 203 82 0
    (by decide) prime_26 upper_26_203 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_203 : Upper (oddPrimorial 28) 203 82 :=
  upper_step 27 107 203 82 0
    (by decide) prime_27 upper_27_203 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_203 : Upper (oddPrimorial 29) 203 82 :=
  upper_step 28 109 203 82 0
    (by decide) prime_28 upper_28_203 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_203 : Upper (oddPrimorial 30) 203 82 :=
  upper_step 29 113 203 82 0
    (by decide) prime_29 upper_29_203 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_203 : Upper (oddPrimorial 31) 203 82 :=
  upper_step 30 127 203 82 0
    (by decide) prime_30 upper_30_203 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_203 : Upper (oddPrimorial 32) 203 82 :=
  upper_step 31 131 203 82 0
    (by decide) prime_31 upper_31_203 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_203 : Upper (oddPrimorial 33) 203 82 :=
  upper_step 32 137 203 82 0
    (by decide) prime_32 upper_32_203 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_203 : Upper (oddPrimorial 34) 203 82 :=
  upper_step 33 139 203 82 0
    (by decide) prime_33 upper_33_203 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_203 : Upper (oddPrimorial 35) 203 82 :=
  upper_step 34 149 203 82 0
    (by decide) prime_34 upper_34_203 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_203 : Upper (oddPrimorial 36) 203 82 :=
  upper_step 35 151 203 82 0
    (by decide) prime_35 upper_35_203 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_203 : Upper (oddPrimorial 37) 203 82 :=
  upper_step 36 157 203 82 0
    (by decide) prime_36 upper_36_203 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_203 : Upper (oddPrimorial 38) 203 82 :=
  upper_step 37 163 203 82 0
    (by decide) prime_37 upper_37_203 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_203 : Upper (oddPrimorial 39) 203 82 :=
  upper_step 38 167 203 82 0
    (by decide) prime_38 upper_38_203 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_203 : Upper (oddPrimorial 40) 203 82 :=
  upper_step 39 173 203 82 0
    (by decide) prime_39 upper_39_203 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_203 : Upper (oddPrimorial 41) 203 82 :=
  upper_step 40 179 203 82 0
    (by decide) prime_40 upper_40_203 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_203 : Upper (oddPrimorial 42) 203 82 :=
  upper_step 41 181 203 82 0
    (by decide) prime_41 upper_41_203 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_203 : Upper (oddPrimorial 43) 203 82 :=
  upper_step 42 191 203 82 0
    (by decide) prime_42 upper_42_203 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_203 : Upper (oddPrimorial 44) 203 82 :=
  upper_step 43 193 203 82 0
    (by decide) prime_43 upper_43_203 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_203 : Upper (oddPrimorial 45) 203 82 :=
  upper_step 44 197 203 82 0
    (by decide) prime_44 upper_44_203 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_203 : Upper (oddPrimorial 46) 203 82 :=
  upper_step 45 199 203 82 0
    (by decide) prime_45 upper_45_203 (lower_trivial (oddPrimorial 45) 1)

theorem lower_4_164 : Lower (oddPrimorial 4) 164 73 :=
  lower_base 164 25 wheel_lower_59

theorem lower_5_164 : Lower (oddPrimorial 5) 164 65 :=
  lower_step 4 11 164 73 8
    (by decide) prime_4 lower_4_164 upper_4_15

theorem lower_6_164 : Lower (oddPrimorial 6) 164 58 :=
  lower_step 5 13 164 65 7
    (by decide) prime_5 lower_5_164 upper_5_13

theorem lower_7_164 : Lower (oddPrimorial 7) 164 52 :=
  lower_step 6 17 164 58 6
    (by decide) prime_6 lower_6_164 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_10)

theorem lower_8_164 : Lower (oddPrimorial 8) 164 46 :=
  lower_step 7 19 164 52 6
    (by decide) prime_7 lower_7_164 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_9)

theorem lower_9_164 : Lower (oddPrimorial 9) 164 41 :=
  lower_step 8 23 164 46 5
    (by decide) prime_8 lower_8_164 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_8)

theorem upper_4_164 : Upper (oddPrimorial 4) 164 77 :=
  upper_base 164 29 wheel_upper_59

theorem upper_5_164 : Upper (oddPrimorial 5) 164 72 :=
  upper_step 4 11 164 77 5
    (by decide) prime_4 upper_4_164 lower_4_14

theorem upper_6_164 : Upper (oddPrimorial 6) 164 70 :=
  upper_step 5 13 164 72 2
    (by decide) prime_5 upper_5_164 lower_5_12

theorem upper_7_164 : Upper (oddPrimorial 7) 164 70 :=
  upper_step 6 17 164 70 0
    (by decide) prime_6 upper_6_164 (lower_trivial (oddPrimorial 6) 9)

theorem upper_8_164 : Upper (oddPrimorial 8) 164 70 :=
  upper_step 7 19 164 70 0
    (by decide) prime_7 upper_7_164 (lower_trivial (oddPrimorial 7) 8)

theorem upper_9_164 : Upper (oddPrimorial 9) 164 70 :=
  upper_step 8 23 164 70 0
    (by decide) prime_8 upper_8_164 (lower_trivial (oddPrimorial 8) 7)

theorem upper_10_164 : Upper (oddPrimorial 10) 164 70 :=
  upper_step 9 29 164 70 0
    (by decide) prime_9 upper_9_164 (lower_trivial (oddPrimorial 9) 5)

theorem upper_11_164 : Upper (oddPrimorial 11) 164 70 :=
  upper_step 10 31 164 70 0
    (by decide) prime_10 upper_10_164 (lower_trivial (oddPrimorial 10) 5)

theorem upper_12_164 : Upper (oddPrimorial 12) 164 70 :=
  upper_step 11 37 164 70 0
    (by decide) prime_11 upper_11_164 (lower_trivial (oddPrimorial 11) 4)

theorem upper_13_164 : Upper (oddPrimorial 13) 164 70 :=
  upper_step 12 41 164 70 0
    (by decide) prime_12 upper_12_164 (lower_trivial (oddPrimorial 12) 4)

theorem upper_14_164 : Upper (oddPrimorial 14) 164 70 :=
  upper_step 13 43 164 70 0
    (by decide) prime_13 upper_13_164 (lower_trivial (oddPrimorial 13) 3)

theorem upper_15_164 : Upper (oddPrimorial 15) 164 70 :=
  upper_step 14 47 164 70 0
    (by decide) prime_14 upper_14_164 (lower_trivial (oddPrimorial 14) 3)

theorem upper_16_164 : Upper (oddPrimorial 16) 164 70 :=
  upper_step 15 53 164 70 0
    (by decide) prime_15 upper_15_164 (lower_trivial (oddPrimorial 15) 3)

theorem upper_17_164 : Upper (oddPrimorial 17) 164 70 :=
  upper_step 16 59 164 70 0
    (by decide) prime_16 upper_16_164 (lower_trivial (oddPrimorial 16) 2)

theorem upper_18_164 : Upper (oddPrimorial 18) 164 70 :=
  upper_step 17 61 164 70 0
    (by decide) prime_17 upper_17_164 (lower_trivial (oddPrimorial 17) 2)

theorem upper_19_164 : Upper (oddPrimorial 19) 164 70 :=
  upper_step 18 67 164 70 0
    (by decide) prime_18 upper_18_164 (lower_trivial (oddPrimorial 18) 2)

theorem upper_20_164 : Upper (oddPrimorial 20) 164 70 :=
  upper_step 19 71 164 70 0
    (by decide) prime_19 upper_19_164 (lower_trivial (oddPrimorial 19) 2)

theorem upper_21_164 : Upper (oddPrimorial 21) 164 70 :=
  upper_step 20 73 164 70 0
    (by decide) prime_20 upper_20_164 (lower_trivial (oddPrimorial 20) 2)

theorem upper_22_164 : Upper (oddPrimorial 22) 164 70 :=
  upper_step 21 79 164 70 0
    (by decide) prime_21 upper_21_164 (lower_trivial (oddPrimorial 21) 2)

theorem upper_23_164 : Upper (oddPrimorial 23) 164 70 :=
  upper_step 22 83 164 70 0
    (by decide) prime_22 upper_22_164 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_164 : Upper (oddPrimorial 24) 164 70 :=
  upper_step 23 89 164 70 0
    (by decide) prime_23 upper_23_164 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_164 : Upper (oddPrimorial 25) 164 70 :=
  upper_step 24 97 164 70 0
    (by decide) prime_24 upper_24_164 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_164 : Upper (oddPrimorial 26) 164 70 :=
  upper_step 25 101 164 70 0
    (by decide) prime_25 upper_25_164 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_164 : Upper (oddPrimorial 27) 164 70 :=
  upper_step 26 103 164 70 0
    (by decide) prime_26 upper_26_164 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_164 : Upper (oddPrimorial 28) 164 70 :=
  upper_step 27 107 164 70 0
    (by decide) prime_27 upper_27_164 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_164 : Upper (oddPrimorial 29) 164 70 :=
  upper_step 28 109 164 70 0
    (by decide) prime_28 upper_28_164 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_164 : Upper (oddPrimorial 30) 164 70 :=
  upper_step 29 113 164 70 0
    (by decide) prime_29 upper_29_164 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_164 : Upper (oddPrimorial 31) 164 70 :=
  upper_step 30 127 164 70 0
    (by decide) prime_30 upper_30_164 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_164 : Upper (oddPrimorial 32) 164 70 :=
  upper_step 31 131 164 70 0
    (by decide) prime_31 upper_31_164 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_164 : Upper (oddPrimorial 33) 164 70 :=
  upper_step 32 137 164 70 0
    (by decide) prime_32 upper_32_164 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_164 : Upper (oddPrimorial 34) 164 70 :=
  upper_step 33 139 164 70 0
    (by decide) prime_33 upper_33_164 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_164 : Upper (oddPrimorial 35) 164 70 :=
  upper_step 34 149 164 70 0
    (by decide) prime_34 upper_34_164 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_164 : Upper (oddPrimorial 36) 164 70 :=
  upper_step 35 151 164 70 0
    (by decide) prime_35 upper_35_164 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_164 : Upper (oddPrimorial 37) 164 70 :=
  upper_step 36 157 164 70 0
    (by decide) prime_36 upper_36_164 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_164 : Upper (oddPrimorial 38) 164 70 :=
  upper_step 37 163 164 70 0
    (by decide) prime_37 upper_37_164 (lower_trivial (oddPrimorial 37) 1)

theorem upper_4_195 : Upper (oddPrimorial 4) 195 90 :=
  upper_base 195 42 wheel_upper_90

theorem upper_5_195 : Upper (oddPrimorial 5) 195 84 :=
  upper_step 4 11 195 90 6
    (by decide) prime_4 upper_4_195 lower_4_17

theorem upper_6_195 : Upper (oddPrimorial 6) 195 80 :=
  upper_step 5 13 195 84 4
    (by decide) prime_5 upper_5_195 lower_5_15

theorem upper_7_195 : Upper (oddPrimorial 7) 195 79 :=
  upper_step 6 17 195 80 1
    (by decide) prime_6 upper_6_195 lower_6_11

theorem upper_8_195 : Upper (oddPrimorial 8) 195 79 :=
  upper_step 7 19 195 79 0
    (by decide) prime_7 upper_7_195 (lower_trivial (oddPrimorial 7) 10)

theorem upper_9_195 : Upper (oddPrimorial 9) 195 79 :=
  upper_step 8 23 195 79 0
    (by decide) prime_8 upper_8_195 (lower_trivial (oddPrimorial 8) 8)

theorem upper_10_195 : Upper (oddPrimorial 10) 195 79 :=
  upper_step 9 29 195 79 0
    (by decide) prime_9 upper_9_195 (lower_trivial (oddPrimorial 9) 6)

theorem upper_11_195 : Upper (oddPrimorial 11) 195 79 :=
  upper_step 10 31 195 79 0
    (by decide) prime_10 upper_10_195 (lower_trivial (oddPrimorial 10) 6)

theorem upper_12_195 : Upper (oddPrimorial 12) 195 79 :=
  upper_step 11 37 195 79 0
    (by decide) prime_11 upper_11_195 (lower_trivial (oddPrimorial 11) 5)

theorem upper_13_195 : Upper (oddPrimorial 13) 195 79 :=
  upper_step 12 41 195 79 0
    (by decide) prime_12 upper_12_195 (lower_trivial (oddPrimorial 12) 4)

theorem upper_14_195 : Upper (oddPrimorial 14) 195 79 :=
  upper_step 13 43 195 79 0
    (by decide) prime_13 upper_13_195 (lower_trivial (oddPrimorial 13) 4)

theorem upper_15_195 : Upper (oddPrimorial 15) 195 79 :=
  upper_step 14 47 195 79 0
    (by decide) prime_14 upper_14_195 (lower_trivial (oddPrimorial 14) 4)

theorem upper_16_195 : Upper (oddPrimorial 16) 195 79 :=
  upper_step 15 53 195 79 0
    (by decide) prime_15 upper_15_195 (lower_trivial (oddPrimorial 15) 3)

theorem upper_17_195 : Upper (oddPrimorial 17) 195 79 :=
  upper_step 16 59 195 79 0
    (by decide) prime_16 upper_16_195 (lower_trivial (oddPrimorial 16) 3)

theorem upper_18_195 : Upper (oddPrimorial 18) 195 79 :=
  upper_step 17 61 195 79 0
    (by decide) prime_17 upper_17_195 (lower_trivial (oddPrimorial 17) 3)

theorem upper_19_195 : Upper (oddPrimorial 19) 195 79 :=
  upper_step 18 67 195 79 0
    (by decide) prime_18 upper_18_195 (lower_trivial (oddPrimorial 18) 2)

theorem upper_20_195 : Upper (oddPrimorial 20) 195 79 :=
  upper_step 19 71 195 79 0
    (by decide) prime_19 upper_19_195 (lower_trivial (oddPrimorial 19) 2)

theorem upper_21_195 : Upper (oddPrimorial 21) 195 79 :=
  upper_step 20 73 195 79 0
    (by decide) prime_20 upper_20_195 (lower_trivial (oddPrimorial 20) 2)

theorem upper_22_195 : Upper (oddPrimorial 22) 195 79 :=
  upper_step 21 79 195 79 0
    (by decide) prime_21 upper_21_195 (lower_trivial (oddPrimorial 21) 2)

theorem upper_23_195 : Upper (oddPrimorial 23) 195 79 :=
  upper_step 22 83 195 79 0
    (by decide) prime_22 upper_22_195 (lower_trivial (oddPrimorial 22) 2)

theorem upper_24_195 : Upper (oddPrimorial 24) 195 79 :=
  upper_step 23 89 195 79 0
    (by decide) prime_23 upper_23_195 (lower_trivial (oddPrimorial 23) 2)

theorem upper_25_195 : Upper (oddPrimorial 25) 195 79 :=
  upper_step 24 97 195 79 0
    (by decide) prime_24 upper_24_195 (lower_trivial (oddPrimorial 24) 2)

theorem upper_26_195 : Upper (oddPrimorial 26) 195 79 :=
  upper_step 25 101 195 79 0
    (by decide) prime_25 upper_25_195 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_195 : Upper (oddPrimorial 27) 195 79 :=
  upper_step 26 103 195 79 0
    (by decide) prime_26 upper_26_195 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_195 : Upper (oddPrimorial 28) 195 79 :=
  upper_step 27 107 195 79 0
    (by decide) prime_27 upper_27_195 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_195 : Upper (oddPrimorial 29) 195 79 :=
  upper_step 28 109 195 79 0
    (by decide) prime_28 upper_28_195 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_195 : Upper (oddPrimorial 30) 195 79 :=
  upper_step 29 113 195 79 0
    (by decide) prime_29 upper_29_195 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_195 : Upper (oddPrimorial 31) 195 79 :=
  upper_step 30 127 195 79 0
    (by decide) prime_30 upper_30_195 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_195 : Upper (oddPrimorial 32) 195 79 :=
  upper_step 31 131 195 79 0
    (by decide) prime_31 upper_31_195 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_195 : Upper (oddPrimorial 33) 195 79 :=
  upper_step 32 137 195 79 0
    (by decide) prime_32 upper_32_195 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_195 : Upper (oddPrimorial 34) 195 79 :=
  upper_step 33 139 195 79 0
    (by decide) prime_33 upper_33_195 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_195 : Upper (oddPrimorial 35) 195 79 :=
  upper_step 34 149 195 79 0
    (by decide) prime_34 upper_34_195 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_195 : Upper (oddPrimorial 36) 195 79 :=
  upper_step 35 151 195 79 0
    (by decide) prime_35 upper_35_195 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_195 : Upper (oddPrimorial 37) 195 79 :=
  upper_step 36 157 195 79 0
    (by decide) prime_36 upper_36_195 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_195 : Upper (oddPrimorial 38) 195 79 :=
  upper_step 37 163 195 79 0
    (by decide) prime_37 upper_37_195 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_195 : Upper (oddPrimorial 39) 195 79 :=
  upper_step 38 167 195 79 0
    (by decide) prime_38 upper_38_195 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_195 : Upper (oddPrimorial 40) 195 79 :=
  upper_step 39 173 195 79 0
    (by decide) prime_39 upper_39_195 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_195 : Upper (oddPrimorial 41) 195 79 :=
  upper_step 40 179 195 79 0
    (by decide) prime_40 upper_40_195 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_195 : Upper (oddPrimorial 42) 195 79 :=
  upper_step 41 181 195 79 0
    (by decide) prime_41 upper_41_195 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_195 : Upper (oddPrimorial 43) 195 79 :=
  upper_step 42 191 195 79 0
    (by decide) prime_42 upper_42_195 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_195 : Upper (oddPrimorial 44) 195 79 :=
  upper_step 43 193 195 79 0
    (by decide) prime_43 upper_43_195 (lower_trivial (oddPrimorial 43) 1)

theorem lower_4_165 : Lower (oddPrimorial 4) 165 74 :=
  lower_base 165 26 wheel_lower_60

theorem lower_5_165 : Lower (oddPrimorial 5) 165 66 :=
  lower_step 4 11 165 74 8
    (by decide) prime_4 lower_4_165 upper_4_15

theorem lower_6_165 : Lower (oddPrimorial 6) 165 59 :=
  lower_step 5 13 165 66 7
    (by decide) prime_5 lower_5_165 upper_5_13

theorem lower_7_165 : Lower (oddPrimorial 7) 165 53 :=
  lower_step 6 17 165 59 6
    (by decide) prime_6 lower_6_165 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_10)

theorem upper_4_165 : Upper (oddPrimorial 4) 165 77 :=
  upper_base 165 29 wheel_upper_60

theorem upper_5_165 : Upper (oddPrimorial 5) 165 71 :=
  upper_step 4 11 165 77 6
    (by decide) prime_4 upper_4_165 lower_4_15

theorem upper_6_165 : Upper (oddPrimorial 6) 165 69 :=
  upper_step 5 13 165 71 2
    (by decide) prime_5 upper_5_165 lower_5_12

theorem upper_7_165 : Upper (oddPrimorial 7) 165 69 :=
  upper_step 6 17 165 69 0
    (by decide) prime_6 upper_6_165 (lower_trivial (oddPrimorial 6) 9)

theorem upper_8_165 : Upper (oddPrimorial 8) 165 69 :=
  upper_step 7 19 165 69 0
    (by decide) prime_7 upper_7_165 (lower_trivial (oddPrimorial 7) 8)

theorem upper_9_165 : Upper (oddPrimorial 9) 165 69 :=
  upper_step 8 23 165 69 0
    (by decide) prime_8 upper_8_165 (lower_trivial (oddPrimorial 8) 7)

theorem upper_10_165 : Upper (oddPrimorial 10) 165 69 :=
  upper_step 9 29 165 69 0
    (by decide) prime_9 upper_9_165 (lower_trivial (oddPrimorial 9) 5)

theorem upper_11_165 : Upper (oddPrimorial 11) 165 69 :=
  upper_step 10 31 165 69 0
    (by decide) prime_10 upper_10_165 (lower_trivial (oddPrimorial 10) 5)

theorem upper_12_165 : Upper (oddPrimorial 12) 165 69 :=
  upper_step 11 37 165 69 0
    (by decide) prime_11 upper_11_165 (lower_trivial (oddPrimorial 11) 4)

theorem upper_13_165 : Upper (oddPrimorial 13) 165 69 :=
  upper_step 12 41 165 69 0
    (by decide) prime_12 upper_12_165 (lower_trivial (oddPrimorial 12) 4)

theorem upper_14_165 : Upper (oddPrimorial 14) 165 69 :=
  upper_step 13 43 165 69 0
    (by decide) prime_13 upper_13_165 (lower_trivial (oddPrimorial 13) 3)

theorem upper_15_165 : Upper (oddPrimorial 15) 165 69 :=
  upper_step 14 47 165 69 0
    (by decide) prime_14 upper_14_165 (lower_trivial (oddPrimorial 14) 3)

theorem upper_16_165 : Upper (oddPrimorial 16) 165 69 :=
  upper_step 15 53 165 69 0
    (by decide) prime_15 upper_15_165 (lower_trivial (oddPrimorial 15) 3)

theorem upper_17_165 : Upper (oddPrimorial 17) 165 69 :=
  upper_step 16 59 165 69 0
    (by decide) prime_16 upper_16_165 (lower_trivial (oddPrimorial 16) 2)

theorem upper_18_165 : Upper (oddPrimorial 18) 165 69 :=
  upper_step 17 61 165 69 0
    (by decide) prime_17 upper_17_165 (lower_trivial (oddPrimorial 17) 2)

theorem upper_19_165 : Upper (oddPrimorial 19) 165 69 :=
  upper_step 18 67 165 69 0
    (by decide) prime_18 upper_18_165 (lower_trivial (oddPrimorial 18) 2)

theorem upper_20_165 : Upper (oddPrimorial 20) 165 69 :=
  upper_step 19 71 165 69 0
    (by decide) prime_19 upper_19_165 (lower_trivial (oddPrimorial 19) 2)

theorem upper_21_165 : Upper (oddPrimorial 21) 165 69 :=
  upper_step 20 73 165 69 0
    (by decide) prime_20 upper_20_165 (lower_trivial (oddPrimorial 20) 2)

theorem upper_22_165 : Upper (oddPrimorial 22) 165 69 :=
  upper_step 21 79 165 69 0
    (by decide) prime_21 upper_21_165 (lower_trivial (oddPrimorial 21) 2)

theorem upper_23_165 : Upper (oddPrimorial 23) 165 69 :=
  upper_step 22 83 165 69 0
    (by decide) prime_22 upper_22_165 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_165 : Upper (oddPrimorial 24) 165 69 :=
  upper_step 23 89 165 69 0
    (by decide) prime_23 upper_23_165 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_165 : Upper (oddPrimorial 25) 165 69 :=
  upper_step 24 97 165 69 0
    (by decide) prime_24 upper_24_165 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_165 : Upper (oddPrimorial 26) 165 69 :=
  upper_step 25 101 165 69 0
    (by decide) prime_25 upper_25_165 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_165 : Upper (oddPrimorial 27) 165 69 :=
  upper_step 26 103 165 69 0
    (by decide) prime_26 upper_26_165 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_165 : Upper (oddPrimorial 28) 165 69 :=
  upper_step 27 107 165 69 0
    (by decide) prime_27 upper_27_165 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_165 : Upper (oddPrimorial 29) 165 69 :=
  upper_step 28 109 165 69 0
    (by decide) prime_28 upper_28_165 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_165 : Upper (oddPrimorial 30) 165 69 :=
  upper_step 29 113 165 69 0
    (by decide) prime_29 upper_29_165 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_165 : Upper (oddPrimorial 31) 165 69 :=
  upper_step 30 127 165 69 0
    (by decide) prime_30 upper_30_165 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_165 : Upper (oddPrimorial 32) 165 69 :=
  upper_step 31 131 165 69 0
    (by decide) prime_31 upper_31_165 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_165 : Upper (oddPrimorial 33) 165 69 :=
  upper_step 32 137 165 69 0
    (by decide) prime_32 upper_32_165 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_165 : Upper (oddPrimorial 34) 165 69 :=
  upper_step 33 139 165 69 0
    (by decide) prime_33 upper_33_165 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_165 : Upper (oddPrimorial 35) 165 69 :=
  upper_step 34 149 165 69 0
    (by decide) prime_34 upper_34_165 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_165 : Upper (oddPrimorial 36) 165 69 :=
  upper_step 35 151 165 69 0
    (by decide) prime_35 upper_35_165 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_165 : Upper (oddPrimorial 37) 165 69 :=
  upper_step 36 157 165 69 0
    (by decide) prime_36 upper_36_165 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_165 : Upper (oddPrimorial 38) 165 69 :=
  upper_step 37 163 165 69 0
    (by decide) prime_37 upper_37_165 (lower_trivial (oddPrimorial 37) 1)

theorem upper_4_184 : Upper (oddPrimorial 4) 184 86 :=
  upper_base 184 38 wheel_upper_79

theorem upper_5_184 : Upper (oddPrimorial 5) 184 80 :=
  upper_step 4 11 184 86 6
    (by decide) prime_4 upper_4_184 lower_4_16

theorem upper_6_184 : Upper (oddPrimorial 6) 184 77 :=
  upper_step 5 13 184 80 3
    (by decide) prime_5 upper_5_184 lower_5_14

theorem upper_7_184 : Upper (oddPrimorial 7) 184 77 :=
  upper_step 6 17 184 77 0
    (by decide) prime_6 upper_6_184 (lower_trivial (oddPrimorial 6) 10)

theorem upper_8_184 : Upper (oddPrimorial 8) 184 77 :=
  upper_step 7 19 184 77 0
    (by decide) prime_7 upper_7_184 (lower_trivial (oddPrimorial 7) 9)

theorem upper_9_184 : Upper (oddPrimorial 9) 184 77 :=
  upper_step 8 23 184 77 0
    (by decide) prime_8 upper_8_184 (lower_trivial (oddPrimorial 8) 8)

theorem upper_10_184 : Upper (oddPrimorial 10) 184 77 :=
  upper_step 9 29 184 77 0
    (by decide) prime_9 upper_9_184 (lower_trivial (oddPrimorial 9) 6)

theorem upper_11_184 : Upper (oddPrimorial 11) 184 77 :=
  upper_step 10 31 184 77 0
    (by decide) prime_10 upper_10_184 (lower_trivial (oddPrimorial 10) 5)

theorem upper_12_184 : Upper (oddPrimorial 12) 184 77 :=
  upper_step 11 37 184 77 0
    (by decide) prime_11 upper_11_184 (lower_trivial (oddPrimorial 11) 4)

theorem upper_13_184 : Upper (oddPrimorial 13) 184 77 :=
  upper_step 12 41 184 77 0
    (by decide) prime_12 upper_12_184 (lower_trivial (oddPrimorial 12) 4)

theorem upper_14_184 : Upper (oddPrimorial 14) 184 77 :=
  upper_step 13 43 184 77 0
    (by decide) prime_13 upper_13_184 (lower_trivial (oddPrimorial 13) 4)

theorem upper_15_184 : Upper (oddPrimorial 15) 184 77 :=
  upper_step 14 47 184 77 0
    (by decide) prime_14 upper_14_184 (lower_trivial (oddPrimorial 14) 3)

theorem upper_16_184 : Upper (oddPrimorial 16) 184 77 :=
  upper_step 15 53 184 77 0
    (by decide) prime_15 upper_15_184 (lower_trivial (oddPrimorial 15) 3)

theorem upper_17_184 : Upper (oddPrimorial 17) 184 77 :=
  upper_step 16 59 184 77 0
    (by decide) prime_16 upper_16_184 (lower_trivial (oddPrimorial 16) 3)

theorem upper_18_184 : Upper (oddPrimorial 18) 184 77 :=
  upper_step 17 61 184 77 0
    (by decide) prime_17 upper_17_184 (lower_trivial (oddPrimorial 17) 3)

theorem upper_19_184 : Upper (oddPrimorial 19) 184 77 :=
  upper_step 18 67 184 77 0
    (by decide) prime_18 upper_18_184 (lower_trivial (oddPrimorial 18) 2)

theorem upper_20_184 : Upper (oddPrimorial 20) 184 77 :=
  upper_step 19 71 184 77 0
    (by decide) prime_19 upper_19_184 (lower_trivial (oddPrimorial 19) 2)

theorem upper_21_184 : Upper (oddPrimorial 21) 184 77 :=
  upper_step 20 73 184 77 0
    (by decide) prime_20 upper_20_184 (lower_trivial (oddPrimorial 20) 2)

theorem upper_22_184 : Upper (oddPrimorial 22) 184 77 :=
  upper_step 21 79 184 77 0
    (by decide) prime_21 upper_21_184 (lower_trivial (oddPrimorial 21) 2)

theorem upper_23_184 : Upper (oddPrimorial 23) 184 77 :=
  upper_step 22 83 184 77 0
    (by decide) prime_22 upper_22_184 (lower_trivial (oddPrimorial 22) 2)

theorem upper_24_184 : Upper (oddPrimorial 24) 184 77 :=
  upper_step 23 89 184 77 0
    (by decide) prime_23 upper_23_184 (lower_trivial (oddPrimorial 23) 2)

theorem upper_25_184 : Upper (oddPrimorial 25) 184 77 :=
  upper_step 24 97 184 77 0
    (by decide) prime_24 upper_24_184 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_184 : Upper (oddPrimorial 26) 184 77 :=
  upper_step 25 101 184 77 0
    (by decide) prime_25 upper_25_184 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_184 : Upper (oddPrimorial 27) 184 77 :=
  upper_step 26 103 184 77 0
    (by decide) prime_26 upper_26_184 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_184 : Upper (oddPrimorial 28) 184 77 :=
  upper_step 27 107 184 77 0
    (by decide) prime_27 upper_27_184 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_184 : Upper (oddPrimorial 29) 184 77 :=
  upper_step 28 109 184 77 0
    (by decide) prime_28 upper_28_184 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_184 : Upper (oddPrimorial 30) 184 77 :=
  upper_step 29 113 184 77 0
    (by decide) prime_29 upper_29_184 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_184 : Upper (oddPrimorial 31) 184 77 :=
  upper_step 30 127 184 77 0
    (by decide) prime_30 upper_30_184 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_184 : Upper (oddPrimorial 32) 184 77 :=
  upper_step 31 131 184 77 0
    (by decide) prime_31 upper_31_184 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_184 : Upper (oddPrimorial 33) 184 77 :=
  upper_step 32 137 184 77 0
    (by decide) prime_32 upper_32_184 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_184 : Upper (oddPrimorial 34) 184 77 :=
  upper_step 33 139 184 77 0
    (by decide) prime_33 upper_33_184 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_184 : Upper (oddPrimorial 35) 184 77 :=
  upper_step 34 149 184 77 0
    (by decide) prime_34 upper_34_184 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_184 : Upper (oddPrimorial 36) 184 77 :=
  upper_step 35 151 184 77 0
    (by decide) prime_35 upper_35_184 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_184 : Upper (oddPrimorial 37) 184 77 :=
  upper_step 36 157 184 77 0
    (by decide) prime_36 upper_36_184 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_184 : Upper (oddPrimorial 38) 184 77 :=
  upper_step 37 163 184 77 0
    (by decide) prime_37 upper_37_184 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_184 : Upper (oddPrimorial 39) 184 77 :=
  upper_step 38 167 184 77 0
    (by decide) prime_38 upper_38_184 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_184 : Upper (oddPrimorial 40) 184 77 :=
  upper_step 39 173 184 77 0
    (by decide) prime_39 upper_39_184 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_184 : Upper (oddPrimorial 41) 184 77 :=
  upper_step 40 179 184 77 0
    (by decide) prime_40 upper_40_184 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_184 : Upper (oddPrimorial 42) 184 77 :=
  upper_step 41 181 184 77 0
    (by decide) prime_41 upper_41_184 (lower_trivial (oddPrimorial 41) 1)

theorem upper_4_1236 : Upper (oddPrimorial 4) 1236 567 :=
  upper_base 1236 39 wheel_upper_81

theorem upper_5_1236 : Upper (oddPrimorial 5) 1236 517 :=
  upper_step 4 11 1236 567 50
    (by decide) prime_4 upper_4_1236 lower_4_112

theorem upper_6_1236 : Upper (oddPrimorial 6) 1236 481 :=
  upper_step 5 13 1236 517 36
    (by decide) prime_5 upper_5_1236 lower_5_95

theorem upper_7_1236 : Upper (oddPrimorial 7) 1236 459 :=
  upper_step 6 17 1236 481 22
    (by decide) prime_6 upper_6_1236 lower_6_72

theorem upper_8_1236 : Upper (oddPrimorial 8) 1236 442 :=
  upper_step 7 19 1236 459 17
    (by decide) prime_7 upper_7_1236 lower_7_65

theorem upper_9_1236 : Upper (oddPrimorial 9) 1236 433 :=
  upper_step 8 23 1236 442 9
    (by decide) prime_8 upper_8_1236 lower_8_53

theorem upper_10_1236 : Upper (oddPrimorial 10) 1236 427 :=
  upper_step 9 29 1236 433 6
    (by decide) prime_9 upper_9_1236 lower_9_42

theorem upper_11_1236 : Upper (oddPrimorial 11) 1236 424 :=
  upper_step 10 31 1236 427 3
    (by decide) prime_10 upper_10_1236 lower_10_39

theorem upper_12_1236 : Upper (oddPrimorial 12) 1236 424 :=
  upper_step 11 37 1236 424 0
    (by decide) prime_11 upper_11_1236 (lower_trivial (oddPrimorial 11) 33)

theorem upper_13_1236 : Upper (oddPrimorial 13) 1236 424 :=
  upper_step 12 41 1236 424 0
    (by decide) prime_12 upper_12_1236 (lower_trivial (oddPrimorial 12) 30)

theorem upper_14_1236 : Upper (oddPrimorial 14) 1236 424 :=
  upper_step 13 43 1236 424 0
    (by decide) prime_13 upper_13_1236 (lower_trivial (oddPrimorial 13) 28)

theorem upper_15_1236 : Upper (oddPrimorial 15) 1236 424 :=
  upper_step 14 47 1236 424 0
    (by decide) prime_14 upper_14_1236 (lower_trivial (oddPrimorial 14) 26)

theorem upper_16_1236 : Upper (oddPrimorial 16) 1236 424 :=
  upper_step 15 53 1236 424 0
    (by decide) prime_15 upper_15_1236 (lower_trivial (oddPrimorial 15) 23)

theorem upper_17_1236 : Upper (oddPrimorial 17) 1236 424 :=
  upper_step 16 59 1236 424 0
    (by decide) prime_16 upper_16_1236 (lower_trivial (oddPrimorial 16) 20)

theorem upper_18_1236 : Upper (oddPrimorial 18) 1236 424 :=
  upper_step 17 61 1236 424 0
    (by decide) prime_17 upper_17_1236 (lower_trivial (oddPrimorial 17) 20)

theorem upper_19_1236 : Upper (oddPrimorial 19) 1236 424 :=
  upper_step 18 67 1236 424 0
    (by decide) prime_18 upper_18_1236 (lower_trivial (oddPrimorial 18) 18)

theorem upper_20_1236 : Upper (oddPrimorial 20) 1236 424 :=
  upper_step 19 71 1236 424 0
    (by decide) prime_19 upper_19_1236 (lower_trivial (oddPrimorial 19) 17)

theorem upper_21_1236 : Upper (oddPrimorial 21) 1236 424 :=
  upper_step 20 73 1236 424 0
    (by decide) prime_20 upper_20_1236 (lower_trivial (oddPrimorial 20) 16)

theorem upper_22_1236 : Upper (oddPrimorial 22) 1236 424 :=
  upper_step 21 79 1236 424 0
    (by decide) prime_21 upper_21_1236 (lower_trivial (oddPrimorial 21) 15)

theorem upper_23_1236 : Upper (oddPrimorial 23) 1236 424 :=
  upper_step 22 83 1236 424 0
    (by decide) prime_22 upper_22_1236 (lower_trivial (oddPrimorial 22) 14)

theorem upper_24_1236 : Upper (oddPrimorial 24) 1236 424 :=
  upper_step 23 89 1236 424 0
    (by decide) prime_23 upper_23_1236 (lower_trivial (oddPrimorial 23) 13)

theorem upper_25_1236 : Upper (oddPrimorial 25) 1236 424 :=
  upper_step 24 97 1236 424 0
    (by decide) prime_24 upper_24_1236 (lower_trivial (oddPrimorial 24) 12)

theorem upper_26_1236 : Upper (oddPrimorial 26) 1236 424 :=
  upper_step 25 101 1236 424 0
    (by decide) prime_25 upper_25_1236 (lower_trivial (oddPrimorial 25) 12)

theorem upper_27_1236 : Upper (oddPrimorial 27) 1236 424 :=
  upper_step 26 103 1236 424 0
    (by decide) prime_26 upper_26_1236 (lower_trivial (oddPrimorial 26) 12)

theorem upper_28_1236 : Upper (oddPrimorial 28) 1236 424 :=
  upper_step 27 107 1236 424 0
    (by decide) prime_27 upper_27_1236 (lower_trivial (oddPrimorial 27) 11)

theorem upper_29_1236 : Upper (oddPrimorial 29) 1236 424 :=
  upper_step 28 109 1236 424 0
    (by decide) prime_28 upper_28_1236 (lower_trivial (oddPrimorial 28) 11)

theorem upper_30_1236 : Upper (oddPrimorial 30) 1236 424 :=
  upper_step 29 113 1236 424 0
    (by decide) prime_29 upper_29_1236 (lower_trivial (oddPrimorial 29) 10)

theorem upper_31_1236 : Upper (oddPrimorial 31) 1236 424 :=
  upper_step 30 127 1236 424 0
    (by decide) prime_30 upper_30_1236 (lower_trivial (oddPrimorial 30) 9)

theorem upper_32_1236 : Upper (oddPrimorial 32) 1236 424 :=
  upper_step 31 131 1236 424 0
    (by decide) prime_31 upper_31_1236 (lower_trivial (oddPrimorial 31) 9)

theorem upper_33_1236 : Upper (oddPrimorial 33) 1236 424 :=
  upper_step 32 137 1236 424 0
    (by decide) prime_32 upper_32_1236 (lower_trivial (oddPrimorial 32) 9)

theorem upper_34_1236 : Upper (oddPrimorial 34) 1236 424 :=
  upper_step 33 139 1236 424 0
    (by decide) prime_33 upper_33_1236 (lower_trivial (oddPrimorial 33) 8)

theorem upper_35_1236 : Upper (oddPrimorial 35) 1236 424 :=
  upper_step 34 149 1236 424 0
    (by decide) prime_34 upper_34_1236 (lower_trivial (oddPrimorial 34) 8)

theorem upper_36_1236 : Upper (oddPrimorial 36) 1236 424 :=
  upper_step 35 151 1236 424 0
    (by decide) prime_35 upper_35_1236 (lower_trivial (oddPrimorial 35) 8)

theorem upper_37_1236 : Upper (oddPrimorial 37) 1236 424 :=
  upper_step 36 157 1236 424 0
    (by decide) prime_36 upper_36_1236 (lower_trivial (oddPrimorial 36) 7)

theorem upper_38_1236 : Upper (oddPrimorial 38) 1236 424 :=
  upper_step 37 163 1236 424 0
    (by decide) prime_37 upper_37_1236 (lower_trivial (oddPrimorial 37) 7)

theorem upper_39_1236 : Upper (oddPrimorial 39) 1236 424 :=
  upper_step 38 167 1236 424 0
    (by decide) prime_38 upper_38_1236 (lower_trivial (oddPrimorial 38) 7)

theorem upper_40_1236 : Upper (oddPrimorial 40) 1236 424 :=
  upper_step 39 173 1236 424 0
    (by decide) prime_39 upper_39_1236 (lower_trivial (oddPrimorial 39) 7)

theorem upper_41_1236 : Upper (oddPrimorial 41) 1236 424 :=
  upper_step 40 179 1236 424 0
    (by decide) prime_40 upper_40_1236 (lower_trivial (oddPrimorial 40) 6)

theorem lower_4_158 : Lower (oddPrimorial 4) 158 70 :=
  lower_base 158 22 wheel_lower_53

theorem lower_5_158 : Lower (oddPrimorial 5) 158 62 :=
  lower_step 4 11 158 70 8
    (by decide) prime_4 lower_4_158 upper_4_15

theorem lower_6_158 : Lower (oddPrimorial 6) 158 55 :=
  lower_step 5 13 158 62 7
    (by decide) prime_5 lower_5_158 upper_5_13

theorem upper_4_158 : Upper (oddPrimorial 4) 158 74 :=
  upper_base 158 26 wheel_upper_53

theorem upper_5_158 : Upper (oddPrimorial 5) 158 69 :=
  upper_step 4 11 158 74 5
    (by decide) prime_4 upper_4_158 lower_4_14

theorem upper_6_158 : Upper (oddPrimorial 6) 158 67 :=
  upper_step 5 13 158 69 2
    (by decide) prime_5 upper_5_158 lower_5_12

theorem upper_7_158 : Upper (oddPrimorial 7) 158 67 :=
  upper_step 6 17 158 67 0
    (by decide) prime_6 upper_6_158 (lower_trivial (oddPrimorial 6) 9)

theorem upper_8_158 : Upper (oddPrimorial 8) 158 67 :=
  upper_step 7 19 158 67 0
    (by decide) prime_7 upper_7_158 (lower_trivial (oddPrimorial 7) 8)

theorem upper_9_158 : Upper (oddPrimorial 9) 158 67 :=
  upper_step 8 23 158 67 0
    (by decide) prime_8 upper_8_158 (lower_trivial (oddPrimorial 8) 6)

theorem upper_10_158 : Upper (oddPrimorial 10) 158 67 :=
  upper_step 9 29 158 67 0
    (by decide) prime_9 upper_9_158 (lower_trivial (oddPrimorial 9) 5)

theorem upper_11_158 : Upper (oddPrimorial 11) 158 67 :=
  upper_step 10 31 158 67 0
    (by decide) prime_10 upper_10_158 (lower_trivial (oddPrimorial 10) 5)

theorem upper_12_158 : Upper (oddPrimorial 12) 158 67 :=
  upper_step 11 37 158 67 0
    (by decide) prime_11 upper_11_158 (lower_trivial (oddPrimorial 11) 4)

theorem upper_13_158 : Upper (oddPrimorial 13) 158 67 :=
  upper_step 12 41 158 67 0
    (by decide) prime_12 upper_12_158 (lower_trivial (oddPrimorial 12) 3)

theorem upper_14_158 : Upper (oddPrimorial 14) 158 67 :=
  upper_step 13 43 158 67 0
    (by decide) prime_13 upper_13_158 (lower_trivial (oddPrimorial 13) 3)

theorem upper_15_158 : Upper (oddPrimorial 15) 158 67 :=
  upper_step 14 47 158 67 0
    (by decide) prime_14 upper_14_158 (lower_trivial (oddPrimorial 14) 3)

theorem upper_16_158 : Upper (oddPrimorial 16) 158 67 :=
  upper_step 15 53 158 67 0
    (by decide) prime_15 upper_15_158 (lower_trivial (oddPrimorial 15) 2)

theorem upper_17_158 : Upper (oddPrimorial 17) 158 67 :=
  upper_step 16 59 158 67 0
    (by decide) prime_16 upper_16_158 (lower_trivial (oddPrimorial 16) 2)

theorem upper_18_158 : Upper (oddPrimorial 18) 158 67 :=
  upper_step 17 61 158 67 0
    (by decide) prime_17 upper_17_158 (lower_trivial (oddPrimorial 17) 2)

theorem upper_19_158 : Upper (oddPrimorial 19) 158 67 :=
  upper_step 18 67 158 67 0
    (by decide) prime_18 upper_18_158 (lower_trivial (oddPrimorial 18) 2)

theorem upper_20_158 : Upper (oddPrimorial 20) 158 67 :=
  upper_step 19 71 158 67 0
    (by decide) prime_19 upper_19_158 (lower_trivial (oddPrimorial 19) 2)

theorem upper_21_158 : Upper (oddPrimorial 21) 158 67 :=
  upper_step 20 73 158 67 0
    (by decide) prime_20 upper_20_158 (lower_trivial (oddPrimorial 20) 2)

theorem upper_22_158 : Upper (oddPrimorial 22) 158 67 :=
  upper_step 21 79 158 67 0
    (by decide) prime_21 upper_21_158 (lower_trivial (oddPrimorial 21) 2)

theorem upper_23_158 : Upper (oddPrimorial 23) 158 67 :=
  upper_step 22 83 158 67 0
    (by decide) prime_22 upper_22_158 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_158 : Upper (oddPrimorial 24) 158 67 :=
  upper_step 23 89 158 67 0
    (by decide) prime_23 upper_23_158 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_158 : Upper (oddPrimorial 25) 158 67 :=
  upper_step 24 97 158 67 0
    (by decide) prime_24 upper_24_158 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_158 : Upper (oddPrimorial 26) 158 67 :=
  upper_step 25 101 158 67 0
    (by decide) prime_25 upper_25_158 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_158 : Upper (oddPrimorial 27) 158 67 :=
  upper_step 26 103 158 67 0
    (by decide) prime_26 upper_26_158 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_158 : Upper (oddPrimorial 28) 158 67 :=
  upper_step 27 107 158 67 0
    (by decide) prime_27 upper_27_158 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_158 : Upper (oddPrimorial 29) 158 67 :=
  upper_step 28 109 158 67 0
    (by decide) prime_28 upper_28_158 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_158 : Upper (oddPrimorial 30) 158 67 :=
  upper_step 29 113 158 67 0
    (by decide) prime_29 upper_29_158 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_158 : Upper (oddPrimorial 31) 158 67 :=
  upper_step 30 127 158 67 0
    (by decide) prime_30 upper_30_158 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_158 : Upper (oddPrimorial 32) 158 67 :=
  upper_step 31 131 158 67 0
    (by decide) prime_31 upper_31_158 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_158 : Upper (oddPrimorial 33) 158 67 :=
  upper_step 32 137 158 67 0
    (by decide) prime_32 upper_32_158 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_158 : Upper (oddPrimorial 34) 158 67 :=
  upper_step 33 139 158 67 0
    (by decide) prime_33 upper_33_158 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_158 : Upper (oddPrimorial 35) 158 67 :=
  upper_step 34 149 158 67 0
    (by decide) prime_34 upper_34_158 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_158 : Upper (oddPrimorial 36) 158 67 :=
  upper_step 35 151 158 67 0
    (by decide) prime_35 upper_35_158 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_158 : Upper (oddPrimorial 37) 158 67 :=
  upper_step 36 157 158 67 0
    (by decide) prime_36 upper_36_158 (lower_trivial (oddPrimorial 36) 1)

theorem upper_4_174 : Upper (oddPrimorial 4) 174 81 :=
  upper_base 174 33 wheel_upper_69

theorem upper_5_174 : Upper (oddPrimorial 5) 174 75 :=
  upper_step 4 11 174 81 6
    (by decide) prime_4 upper_4_174 lower_4_15

theorem upper_6_174 : Upper (oddPrimorial 6) 174 73 :=
  upper_step 5 13 174 75 2
    (by decide) prime_5 upper_5_174 lower_5_13

theorem upper_7_174 : Upper (oddPrimorial 7) 174 73 :=
  upper_step 6 17 174 73 0
    (by decide) prime_6 upper_6_174 (lower_trivial (oddPrimorial 6) 10)

theorem upper_8_174 : Upper (oddPrimorial 8) 174 73 :=
  upper_step 7 19 174 73 0
    (by decide) prime_7 upper_7_174 (lower_trivial (oddPrimorial 7) 9)

theorem upper_9_174 : Upper (oddPrimorial 9) 174 73 :=
  upper_step 8 23 174 73 0
    (by decide) prime_8 upper_8_174 (lower_trivial (oddPrimorial 8) 7)

theorem upper_10_174 : Upper (oddPrimorial 10) 174 73 :=
  upper_step 9 29 174 73 0
    (by decide) prime_9 upper_9_174 (lower_trivial (oddPrimorial 9) 6)

theorem upper_11_174 : Upper (oddPrimorial 11) 174 73 :=
  upper_step 10 31 174 73 0
    (by decide) prime_10 upper_10_174 (lower_trivial (oddPrimorial 10) 5)

theorem upper_12_174 : Upper (oddPrimorial 12) 174 73 :=
  upper_step 11 37 174 73 0
    (by decide) prime_11 upper_11_174 (lower_trivial (oddPrimorial 11) 4)

theorem upper_13_174 : Upper (oddPrimorial 13) 174 73 :=
  upper_step 12 41 174 73 0
    (by decide) prime_12 upper_12_174 (lower_trivial (oddPrimorial 12) 4)

theorem upper_14_174 : Upper (oddPrimorial 14) 174 73 :=
  upper_step 13 43 174 73 0
    (by decide) prime_13 upper_13_174 (lower_trivial (oddPrimorial 13) 4)

theorem upper_15_174 : Upper (oddPrimorial 15) 174 73 :=
  upper_step 14 47 174 73 0
    (by decide) prime_14 upper_14_174 (lower_trivial (oddPrimorial 14) 3)

theorem upper_16_174 : Upper (oddPrimorial 16) 174 73 :=
  upper_step 15 53 174 73 0
    (by decide) prime_15 upper_15_174 (lower_trivial (oddPrimorial 15) 3)

theorem upper_17_174 : Upper (oddPrimorial 17) 174 73 :=
  upper_step 16 59 174 73 0
    (by decide) prime_16 upper_16_174 (lower_trivial (oddPrimorial 16) 2)

theorem upper_18_174 : Upper (oddPrimorial 18) 174 73 :=
  upper_step 17 61 174 73 0
    (by decide) prime_17 upper_17_174 (lower_trivial (oddPrimorial 17) 2)

theorem upper_19_174 : Upper (oddPrimorial 19) 174 73 :=
  upper_step 18 67 174 73 0
    (by decide) prime_18 upper_18_174 (lower_trivial (oddPrimorial 18) 2)

theorem upper_20_174 : Upper (oddPrimorial 20) 174 73 :=
  upper_step 19 71 174 73 0
    (by decide) prime_19 upper_19_174 (lower_trivial (oddPrimorial 19) 2)

theorem upper_21_174 : Upper (oddPrimorial 21) 174 73 :=
  upper_step 20 73 174 73 0
    (by decide) prime_20 upper_20_174 (lower_trivial (oddPrimorial 20) 2)

theorem upper_22_174 : Upper (oddPrimorial 22) 174 73 :=
  upper_step 21 79 174 73 0
    (by decide) prime_21 upper_21_174 (lower_trivial (oddPrimorial 21) 2)

theorem upper_23_174 : Upper (oddPrimorial 23) 174 73 :=
  upper_step 22 83 174 73 0
    (by decide) prime_22 upper_22_174 (lower_trivial (oddPrimorial 22) 2)

theorem upper_24_174 : Upper (oddPrimorial 24) 174 73 :=
  upper_step 23 89 174 73 0
    (by decide) prime_23 upper_23_174 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_174 : Upper (oddPrimorial 25) 174 73 :=
  upper_step 24 97 174 73 0
    (by decide) prime_24 upper_24_174 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_174 : Upper (oddPrimorial 26) 174 73 :=
  upper_step 25 101 174 73 0
    (by decide) prime_25 upper_25_174 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_174 : Upper (oddPrimorial 27) 174 73 :=
  upper_step 26 103 174 73 0
    (by decide) prime_26 upper_26_174 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_174 : Upper (oddPrimorial 28) 174 73 :=
  upper_step 27 107 174 73 0
    (by decide) prime_27 upper_27_174 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_174 : Upper (oddPrimorial 29) 174 73 :=
  upper_step 28 109 174 73 0
    (by decide) prime_28 upper_28_174 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_174 : Upper (oddPrimorial 30) 174 73 :=
  upper_step 29 113 174 73 0
    (by decide) prime_29 upper_29_174 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_174 : Upper (oddPrimorial 31) 174 73 :=
  upper_step 30 127 174 73 0
    (by decide) prime_30 upper_30_174 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_174 : Upper (oddPrimorial 32) 174 73 :=
  upper_step 31 131 174 73 0
    (by decide) prime_31 upper_31_174 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_174 : Upper (oddPrimorial 33) 174 73 :=
  upper_step 32 137 174 73 0
    (by decide) prime_32 upper_32_174 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_174 : Upper (oddPrimorial 34) 174 73 :=
  upper_step 33 139 174 73 0
    (by decide) prime_33 upper_33_174 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_174 : Upper (oddPrimorial 35) 174 73 :=
  upper_step 34 149 174 73 0
    (by decide) prime_34 upper_34_174 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_174 : Upper (oddPrimorial 36) 174 73 :=
  upper_step 35 151 174 73 0
    (by decide) prime_35 upper_35_174 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_174 : Upper (oddPrimorial 37) 174 73 :=
  upper_step 36 157 174 73 0
    (by decide) prime_36 upper_36_174 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_174 : Upper (oddPrimorial 38) 174 73 :=
  upper_step 37 163 174 73 0
    (by decide) prime_37 upper_37_174 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_174 : Upper (oddPrimorial 39) 174 73 :=
  upper_step 38 167 174 73 0
    (by decide) prime_38 upper_38_174 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_174 : Upper (oddPrimorial 40) 174 73 :=
  upper_step 39 173 174 73 0
    (by decide) prime_39 upper_39_174 (lower_trivial (oddPrimorial 39) 1)

theorem lower_4_157 : Lower (oddPrimorial 4) 157 70 :=
  lower_base 157 22 wheel_lower_52

theorem lower_5_157 : Lower (oddPrimorial 5) 157 62 :=
  lower_step 4 11 157 70 8
    (by decide) prime_4 lower_4_157 upper_4_15

theorem upper_4_157 : Upper (oddPrimorial 4) 157 74 :=
  upper_base 157 26 wheel_upper_52

theorem upper_5_157 : Upper (oddPrimorial 5) 157 69 :=
  upper_step 4 11 157 74 5
    (by decide) prime_4 upper_4_157 lower_4_14

theorem upper_6_157 : Upper (oddPrimorial 6) 157 67 :=
  upper_step 5 13 157 69 2
    (by decide) prime_5 upper_5_157 lower_5_12

theorem upper_7_157 : Upper (oddPrimorial 7) 157 67 :=
  upper_step 6 17 157 67 0
    (by decide) prime_6 upper_6_157 (lower_trivial (oddPrimorial 6) 9)

theorem upper_8_157 : Upper (oddPrimorial 8) 157 67 :=
  upper_step 7 19 157 67 0
    (by decide) prime_7 upper_7_157 (lower_trivial (oddPrimorial 7) 8)

theorem upper_9_157 : Upper (oddPrimorial 9) 157 67 :=
  upper_step 8 23 157 67 0
    (by decide) prime_8 upper_8_157 (lower_trivial (oddPrimorial 8) 6)

theorem upper_10_157 : Upper (oddPrimorial 10) 157 67 :=
  upper_step 9 29 157 67 0
    (by decide) prime_9 upper_9_157 (lower_trivial (oddPrimorial 9) 5)

theorem upper_11_157 : Upper (oddPrimorial 11) 157 67 :=
  upper_step 10 31 157 67 0
    (by decide) prime_10 upper_10_157 (lower_trivial (oddPrimorial 10) 5)

theorem upper_12_157 : Upper (oddPrimorial 12) 157 67 :=
  upper_step 11 37 157 67 0
    (by decide) prime_11 upper_11_157 (lower_trivial (oddPrimorial 11) 4)

theorem upper_13_157 : Upper (oddPrimorial 13) 157 67 :=
  upper_step 12 41 157 67 0
    (by decide) prime_12 upper_12_157 (lower_trivial (oddPrimorial 12) 3)

theorem upper_14_157 : Upper (oddPrimorial 14) 157 67 :=
  upper_step 13 43 157 67 0
    (by decide) prime_13 upper_13_157 (lower_trivial (oddPrimorial 13) 3)

theorem upper_15_157 : Upper (oddPrimorial 15) 157 67 :=
  upper_step 14 47 157 67 0
    (by decide) prime_14 upper_14_157 (lower_trivial (oddPrimorial 14) 3)

theorem upper_16_157 : Upper (oddPrimorial 16) 157 67 :=
  upper_step 15 53 157 67 0
    (by decide) prime_15 upper_15_157 (lower_trivial (oddPrimorial 15) 2)

theorem upper_17_157 : Upper (oddPrimorial 17) 157 67 :=
  upper_step 16 59 157 67 0
    (by decide) prime_16 upper_16_157 (lower_trivial (oddPrimorial 16) 2)

theorem upper_18_157 : Upper (oddPrimorial 18) 157 67 :=
  upper_step 17 61 157 67 0
    (by decide) prime_17 upper_17_157 (lower_trivial (oddPrimorial 17) 2)

theorem upper_19_157 : Upper (oddPrimorial 19) 157 67 :=
  upper_step 18 67 157 67 0
    (by decide) prime_18 upper_18_157 (lower_trivial (oddPrimorial 18) 2)

theorem upper_20_157 : Upper (oddPrimorial 20) 157 67 :=
  upper_step 19 71 157 67 0
    (by decide) prime_19 upper_19_157 (lower_trivial (oddPrimorial 19) 2)

theorem upper_21_157 : Upper (oddPrimorial 21) 157 67 :=
  upper_step 20 73 157 67 0
    (by decide) prime_20 upper_20_157 (lower_trivial (oddPrimorial 20) 2)

theorem upper_22_157 : Upper (oddPrimorial 22) 157 67 :=
  upper_step 21 79 157 67 0
    (by decide) prime_21 upper_21_157 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_157 : Upper (oddPrimorial 23) 157 67 :=
  upper_step 22 83 157 67 0
    (by decide) prime_22 upper_22_157 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_157 : Upper (oddPrimorial 24) 157 67 :=
  upper_step 23 89 157 67 0
    (by decide) prime_23 upper_23_157 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_157 : Upper (oddPrimorial 25) 157 67 :=
  upper_step 24 97 157 67 0
    (by decide) prime_24 upper_24_157 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_157 : Upper (oddPrimorial 26) 157 67 :=
  upper_step 25 101 157 67 0
    (by decide) prime_25 upper_25_157 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_157 : Upper (oddPrimorial 27) 157 67 :=
  upper_step 26 103 157 67 0
    (by decide) prime_26 upper_26_157 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_157 : Upper (oddPrimorial 28) 157 67 :=
  upper_step 27 107 157 67 0
    (by decide) prime_27 upper_27_157 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_157 : Upper (oddPrimorial 29) 157 67 :=
  upper_step 28 109 157 67 0
    (by decide) prime_28 upper_28_157 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_157 : Upper (oddPrimorial 30) 157 67 :=
  upper_step 29 113 157 67 0
    (by decide) prime_29 upper_29_157 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_157 : Upper (oddPrimorial 31) 157 67 :=
  upper_step 30 127 157 67 0
    (by decide) prime_30 upper_30_157 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_157 : Upper (oddPrimorial 32) 157 67 :=
  upper_step 31 131 157 67 0
    (by decide) prime_31 upper_31_157 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_157 : Upper (oddPrimorial 33) 157 67 :=
  upper_step 32 137 157 67 0
    (by decide) prime_32 upper_32_157 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_157 : Upper (oddPrimorial 34) 157 67 :=
  upper_step 33 139 157 67 0
    (by decide) prime_33 upper_33_157 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_157 : Upper (oddPrimorial 35) 157 67 :=
  upper_step 34 149 157 67 0
    (by decide) prime_34 upper_34_157 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_157 : Upper (oddPrimorial 36) 157 67 :=
  upper_step 35 151 157 67 0
    (by decide) prime_35 upper_35_157 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_157 : Upper (oddPrimorial 37) 157 67 :=
  upper_step 36 157 157 67 0
    (by decide) prime_36 upper_36_157 (lower_trivial (oddPrimorial 36) 1)

theorem lower_4_141 : Lower (oddPrimorial 4) 141 63 :=
  lower_base 141 15 wheel_lower_36

theorem lower_5_141 : Lower (oddPrimorial 5) 141 56 :=
  lower_step 4 11 141 63 7
    (by decide) prime_4 lower_4_141 upper_4_13

theorem lower_6_141 : Lower (oddPrimorial 6) 141 49 :=
  lower_step 5 13 141 56 7
    (by decide) prime_5 lower_5_141 upper_5_11

theorem lower_7_141 : Lower (oddPrimorial 7) 141 43 :=
  lower_step 6 17 141 49 6
    (by decide) prime_6 lower_6_141 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_9)

theorem upper_4_141 : Upper (oddPrimorial 4) 141 66 :=
  upper_base 141 18 wheel_upper_36

theorem upper_5_141 : Upper (oddPrimorial 5) 141 62 :=
  upper_step 4 11 141 66 4
    (by decide) prime_4 upper_4_141 lower_4_12

theorem upper_6_141 : Upper (oddPrimorial 6) 141 61 :=
  upper_step 5 13 141 62 1
    (by decide) prime_5 upper_5_141 lower_5_10

theorem upper_7_141 : Upper (oddPrimorial 7) 141 61 :=
  upper_step 6 17 141 61 0
    (by decide) prime_6 upper_6_141 (lower_trivial (oddPrimorial 6) 8)

theorem upper_8_141 : Upper (oddPrimorial 8) 141 61 :=
  upper_step 7 19 141 61 0
    (by decide) prime_7 upper_7_141 (lower_trivial (oddPrimorial 7) 7)

theorem upper_9_141 : Upper (oddPrimorial 9) 141 61 :=
  upper_step 8 23 141 61 0
    (by decide) prime_8 upper_8_141 (lower_trivial (oddPrimorial 8) 6)

theorem upper_10_141 : Upper (oddPrimorial 10) 141 61 :=
  upper_step 9 29 141 61 0
    (by decide) prime_9 upper_9_141 (lower_trivial (oddPrimorial 9) 4)

theorem upper_11_141 : Upper (oddPrimorial 11) 141 61 :=
  upper_step 10 31 141 61 0
    (by decide) prime_10 upper_10_141 (lower_trivial (oddPrimorial 10) 4)

theorem upper_12_141 : Upper (oddPrimorial 12) 141 61 :=
  upper_step 11 37 141 61 0
    (by decide) prime_11 upper_11_141 (lower_trivial (oddPrimorial 11) 3)

theorem upper_13_141 : Upper (oddPrimorial 13) 141 61 :=
  upper_step 12 41 141 61 0
    (by decide) prime_12 upper_12_141 (lower_trivial (oddPrimorial 12) 3)

theorem upper_14_141 : Upper (oddPrimorial 14) 141 61 :=
  upper_step 13 43 141 61 0
    (by decide) prime_13 upper_13_141 (lower_trivial (oddPrimorial 13) 3)

theorem upper_15_141 : Upper (oddPrimorial 15) 141 61 :=
  upper_step 14 47 141 61 0
    (by decide) prime_14 upper_14_141 (lower_trivial (oddPrimorial 14) 3)

theorem upper_16_141 : Upper (oddPrimorial 16) 141 61 :=
  upper_step 15 53 141 61 0
    (by decide) prime_15 upper_15_141 (lower_trivial (oddPrimorial 15) 2)

theorem upper_17_141 : Upper (oddPrimorial 17) 141 61 :=
  upper_step 16 59 141 61 0
    (by decide) prime_16 upper_16_141 (lower_trivial (oddPrimorial 16) 2)

theorem upper_18_141 : Upper (oddPrimorial 18) 141 61 :=
  upper_step 17 61 141 61 0
    (by decide) prime_17 upper_17_141 (lower_trivial (oddPrimorial 17) 2)

theorem upper_19_141 : Upper (oddPrimorial 19) 141 61 :=
  upper_step 18 67 141 61 0
    (by decide) prime_18 upper_18_141 (lower_trivial (oddPrimorial 18) 2)

theorem upper_20_141 : Upper (oddPrimorial 20) 141 61 :=
  upper_step 19 71 141 61 0
    (by decide) prime_19 upper_19_141 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_141 : Upper (oddPrimorial 21) 141 61 :=
  upper_step 20 73 141 61 0
    (by decide) prime_20 upper_20_141 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_141 : Upper (oddPrimorial 22) 141 61 :=
  upper_step 21 79 141 61 0
    (by decide) prime_21 upper_21_141 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_141 : Upper (oddPrimorial 23) 141 61 :=
  upper_step 22 83 141 61 0
    (by decide) prime_22 upper_22_141 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_141 : Upper (oddPrimorial 24) 141 61 :=
  upper_step 23 89 141 61 0
    (by decide) prime_23 upper_23_141 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_141 : Upper (oddPrimorial 25) 141 61 :=
  upper_step 24 97 141 61 0
    (by decide) prime_24 upper_24_141 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_141 : Upper (oddPrimorial 26) 141 61 :=
  upper_step 25 101 141 61 0
    (by decide) prime_25 upper_25_141 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_141 : Upper (oddPrimorial 27) 141 61 :=
  upper_step 26 103 141 61 0
    (by decide) prime_26 upper_26_141 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_141 : Upper (oddPrimorial 28) 141 61 :=
  upper_step 27 107 141 61 0
    (by decide) prime_27 upper_27_141 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_141 : Upper (oddPrimorial 29) 141 61 :=
  upper_step 28 109 141 61 0
    (by decide) prime_28 upper_28_141 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_141 : Upper (oddPrimorial 30) 141 61 :=
  upper_step 29 113 141 61 0
    (by decide) prime_29 upper_29_141 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_141 : Upper (oddPrimorial 31) 141 61 :=
  upper_step 30 127 141 61 0
    (by decide) prime_30 upper_30_141 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_141 : Upper (oddPrimorial 32) 141 61 :=
  upper_step 31 131 141 61 0
    (by decide) prime_31 upper_31_141 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_141 : Upper (oddPrimorial 33) 141 61 :=
  upper_step 32 137 141 61 0
    (by decide) prime_32 upper_32_141 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_141 : Upper (oddPrimorial 34) 141 61 :=
  upper_step 33 139 141 61 0
    (by decide) prime_33 upper_33_141 (lower_trivial (oddPrimorial 33) 1)

theorem upper_4_163 : Upper (oddPrimorial 4) 163 76 :=
  upper_base 163 28 wheel_upper_58

theorem upper_5_163 : Upper (oddPrimorial 5) 163 71 :=
  upper_step 4 11 163 76 5
    (by decide) prime_4 upper_4_163 lower_4_14

theorem upper_6_163 : Upper (oddPrimorial 6) 163 69 :=
  upper_step 5 13 163 71 2
    (by decide) prime_5 upper_5_163 lower_5_12

theorem upper_7_163 : Upper (oddPrimorial 7) 163 69 :=
  upper_step 6 17 163 69 0
    (by decide) prime_6 upper_6_163 (lower_trivial (oddPrimorial 6) 9)

theorem upper_8_163 : Upper (oddPrimorial 8) 163 69 :=
  upper_step 7 19 163 69 0
    (by decide) prime_7 upper_7_163 (lower_trivial (oddPrimorial 7) 8)

theorem upper_9_163 : Upper (oddPrimorial 9) 163 69 :=
  upper_step 8 23 163 69 0
    (by decide) prime_8 upper_8_163 (lower_trivial (oddPrimorial 8) 7)

theorem upper_10_163 : Upper (oddPrimorial 10) 163 69 :=
  upper_step 9 29 163 69 0
    (by decide) prime_9 upper_9_163 (lower_trivial (oddPrimorial 9) 5)

theorem upper_11_163 : Upper (oddPrimorial 11) 163 69 :=
  upper_step 10 31 163 69 0
    (by decide) prime_10 upper_10_163 (lower_trivial (oddPrimorial 10) 5)

theorem upper_12_163 : Upper (oddPrimorial 12) 163 69 :=
  upper_step 11 37 163 69 0
    (by decide) prime_11 upper_11_163 (lower_trivial (oddPrimorial 11) 4)

theorem upper_13_163 : Upper (oddPrimorial 13) 163 69 :=
  upper_step 12 41 163 69 0
    (by decide) prime_12 upper_12_163 (lower_trivial (oddPrimorial 12) 3)

theorem upper_14_163 : Upper (oddPrimorial 14) 163 69 :=
  upper_step 13 43 163 69 0
    (by decide) prime_13 upper_13_163 (lower_trivial (oddPrimorial 13) 3)

theorem upper_15_163 : Upper (oddPrimorial 15) 163 69 :=
  upper_step 14 47 163 69 0
    (by decide) prime_14 upper_14_163 (lower_trivial (oddPrimorial 14) 3)

theorem upper_16_163 : Upper (oddPrimorial 16) 163 69 :=
  upper_step 15 53 163 69 0
    (by decide) prime_15 upper_15_163 (lower_trivial (oddPrimorial 15) 3)

theorem upper_17_163 : Upper (oddPrimorial 17) 163 69 :=
  upper_step 16 59 163 69 0
    (by decide) prime_16 upper_16_163 (lower_trivial (oddPrimorial 16) 2)

theorem upper_18_163 : Upper (oddPrimorial 18) 163 69 :=
  upper_step 17 61 163 69 0
    (by decide) prime_17 upper_17_163 (lower_trivial (oddPrimorial 17) 2)

theorem upper_19_163 : Upper (oddPrimorial 19) 163 69 :=
  upper_step 18 67 163 69 0
    (by decide) prime_18 upper_18_163 (lower_trivial (oddPrimorial 18) 2)

theorem upper_20_163 : Upper (oddPrimorial 20) 163 69 :=
  upper_step 19 71 163 69 0
    (by decide) prime_19 upper_19_163 (lower_trivial (oddPrimorial 19) 2)

theorem upper_21_163 : Upper (oddPrimorial 21) 163 69 :=
  upper_step 20 73 163 69 0
    (by decide) prime_20 upper_20_163 (lower_trivial (oddPrimorial 20) 2)

theorem upper_22_163 : Upper (oddPrimorial 22) 163 69 :=
  upper_step 21 79 163 69 0
    (by decide) prime_21 upper_21_163 (lower_trivial (oddPrimorial 21) 2)

theorem upper_23_163 : Upper (oddPrimorial 23) 163 69 :=
  upper_step 22 83 163 69 0
    (by decide) prime_22 upper_22_163 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_163 : Upper (oddPrimorial 24) 163 69 :=
  upper_step 23 89 163 69 0
    (by decide) prime_23 upper_23_163 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_163 : Upper (oddPrimorial 25) 163 69 :=
  upper_step 24 97 163 69 0
    (by decide) prime_24 upper_24_163 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_163 : Upper (oddPrimorial 26) 163 69 :=
  upper_step 25 101 163 69 0
    (by decide) prime_25 upper_25_163 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_163 : Upper (oddPrimorial 27) 163 69 :=
  upper_step 26 103 163 69 0
    (by decide) prime_26 upper_26_163 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_163 : Upper (oddPrimorial 28) 163 69 :=
  upper_step 27 107 163 69 0
    (by decide) prime_27 upper_27_163 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_163 : Upper (oddPrimorial 29) 163 69 :=
  upper_step 28 109 163 69 0
    (by decide) prime_28 upper_28_163 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_163 : Upper (oddPrimorial 30) 163 69 :=
  upper_step 29 113 163 69 0
    (by decide) prime_29 upper_29_163 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_163 : Upper (oddPrimorial 31) 163 69 :=
  upper_step 30 127 163 69 0
    (by decide) prime_30 upper_30_163 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_163 : Upper (oddPrimorial 32) 163 69 :=
  upper_step 31 131 163 69 0
    (by decide) prime_31 upper_31_163 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_163 : Upper (oddPrimorial 33) 163 69 :=
  upper_step 32 137 163 69 0
    (by decide) prime_32 upper_32_163 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_163 : Upper (oddPrimorial 34) 163 69 :=
  upper_step 33 139 163 69 0
    (by decide) prime_33 upper_33_163 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_163 : Upper (oddPrimorial 35) 163 69 :=
  upper_step 34 149 163 69 0
    (by decide) prime_34 upper_34_163 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_163 : Upper (oddPrimorial 36) 163 69 :=
  upper_step 35 151 163 69 0
    (by decide) prime_35 upper_35_163 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_163 : Upper (oddPrimorial 37) 163 69 :=
  upper_step 36 157 163 69 0
    (by decide) prime_36 upper_36_163 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_163 : Upper (oddPrimorial 38) 163 69 :=
  upper_step 37 163 163 69 0
    (by decide) prime_37 upper_37_163 (lower_trivial (oddPrimorial 37) 1)

theorem upper_4_156 : Upper (oddPrimorial 4) 156 73 :=
  upper_base 156 25 wheel_upper_51

theorem upper_5_156 : Upper (oddPrimorial 5) 156 68 :=
  upper_step 4 11 156 73 5
    (by decide) prime_4 upper_4_156 lower_4_14

theorem upper_6_156 : Upper (oddPrimorial 6) 156 66 :=
  upper_step 5 13 156 68 2
    (by decide) prime_5 upper_5_156 lower_5_12

theorem upper_7_156 : Upper (oddPrimorial 7) 156 66 :=
  upper_step 6 17 156 66 0
    (by decide) prime_6 upper_6_156 (lower_trivial (oddPrimorial 6) 9)

theorem upper_8_156 : Upper (oddPrimorial 8) 156 66 :=
  upper_step 7 19 156 66 0
    (by decide) prime_7 upper_7_156 (lower_trivial (oddPrimorial 7) 8)

theorem upper_9_156 : Upper (oddPrimorial 9) 156 66 :=
  upper_step 8 23 156 66 0
    (by decide) prime_8 upper_8_156 (lower_trivial (oddPrimorial 8) 6)

theorem upper_10_156 : Upper (oddPrimorial 10) 156 66 :=
  upper_step 9 29 156 66 0
    (by decide) prime_9 upper_9_156 (lower_trivial (oddPrimorial 9) 5)

theorem upper_11_156 : Upper (oddPrimorial 11) 156 66 :=
  upper_step 10 31 156 66 0
    (by decide) prime_10 upper_10_156 (lower_trivial (oddPrimorial 10) 5)

theorem upper_12_156 : Upper (oddPrimorial 12) 156 66 :=
  upper_step 11 37 156 66 0
    (by decide) prime_11 upper_11_156 (lower_trivial (oddPrimorial 11) 4)

theorem upper_13_156 : Upper (oddPrimorial 13) 156 66 :=
  upper_step 12 41 156 66 0
    (by decide) prime_12 upper_12_156 (lower_trivial (oddPrimorial 12) 3)

theorem upper_14_156 : Upper (oddPrimorial 14) 156 66 :=
  upper_step 13 43 156 66 0
    (by decide) prime_13 upper_13_156 (lower_trivial (oddPrimorial 13) 3)

theorem upper_15_156 : Upper (oddPrimorial 15) 156 66 :=
  upper_step 14 47 156 66 0
    (by decide) prime_14 upper_14_156 (lower_trivial (oddPrimorial 14) 3)

theorem upper_16_156 : Upper (oddPrimorial 16) 156 66 :=
  upper_step 15 53 156 66 0
    (by decide) prime_15 upper_15_156 (lower_trivial (oddPrimorial 15) 2)

theorem upper_17_156 : Upper (oddPrimorial 17) 156 66 :=
  upper_step 16 59 156 66 0
    (by decide) prime_16 upper_16_156 (lower_trivial (oddPrimorial 16) 2)

theorem upper_18_156 : Upper (oddPrimorial 18) 156 66 :=
  upper_step 17 61 156 66 0
    (by decide) prime_17 upper_17_156 (lower_trivial (oddPrimorial 17) 2)

theorem upper_19_156 : Upper (oddPrimorial 19) 156 66 :=
  upper_step 18 67 156 66 0
    (by decide) prime_18 upper_18_156 (lower_trivial (oddPrimorial 18) 2)

theorem upper_20_156 : Upper (oddPrimorial 20) 156 66 :=
  upper_step 19 71 156 66 0
    (by decide) prime_19 upper_19_156 (lower_trivial (oddPrimorial 19) 2)

theorem upper_21_156 : Upper (oddPrimorial 21) 156 66 :=
  upper_step 20 73 156 66 0
    (by decide) prime_20 upper_20_156 (lower_trivial (oddPrimorial 20) 2)

theorem upper_22_156 : Upper (oddPrimorial 22) 156 66 :=
  upper_step 21 79 156 66 0
    (by decide) prime_21 upper_21_156 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_156 : Upper (oddPrimorial 23) 156 66 :=
  upper_step 22 83 156 66 0
    (by decide) prime_22 upper_22_156 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_156 : Upper (oddPrimorial 24) 156 66 :=
  upper_step 23 89 156 66 0
    (by decide) prime_23 upper_23_156 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_156 : Upper (oddPrimorial 25) 156 66 :=
  upper_step 24 97 156 66 0
    (by decide) prime_24 upper_24_156 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_156 : Upper (oddPrimorial 26) 156 66 :=
  upper_step 25 101 156 66 0
    (by decide) prime_25 upper_25_156 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_156 : Upper (oddPrimorial 27) 156 66 :=
  upper_step 26 103 156 66 0
    (by decide) prime_26 upper_26_156 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_156 : Upper (oddPrimorial 28) 156 66 :=
  upper_step 27 107 156 66 0
    (by decide) prime_27 upper_27_156 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_156 : Upper (oddPrimorial 29) 156 66 :=
  upper_step 28 109 156 66 0
    (by decide) prime_28 upper_28_156 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_156 : Upper (oddPrimorial 30) 156 66 :=
  upper_step 29 113 156 66 0
    (by decide) prime_29 upper_29_156 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_156 : Upper (oddPrimorial 31) 156 66 :=
  upper_step 30 127 156 66 0
    (by decide) prime_30 upper_30_156 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_156 : Upper (oddPrimorial 32) 156 66 :=
  upper_step 31 131 156 66 0
    (by decide) prime_31 upper_31_156 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_156 : Upper (oddPrimorial 33) 156 66 :=
  upper_step 32 137 156 66 0
    (by decide) prime_32 upper_32_156 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_156 : Upper (oddPrimorial 34) 156 66 :=
  upper_step 33 139 156 66 0
    (by decide) prime_33 upper_33_156 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_156 : Upper (oddPrimorial 35) 156 66 :=
  upper_step 34 149 156 66 0
    (by decide) prime_34 upper_34_156 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_156 : Upper (oddPrimorial 36) 156 66 :=
  upper_step 35 151 156 66 0
    (by decide) prime_35 upper_35_156 (lower_trivial (oddPrimorial 35) 1)

theorem upper_4_151 : Upper (oddPrimorial 4) 151 71 :=
  upper_base 151 23 wheel_upper_46

theorem upper_5_151 : Upper (oddPrimorial 5) 151 67 :=
  upper_step 4 11 151 71 4
    (by decide) prime_4 upper_4_151 lower_4_13

theorem upper_6_151 : Upper (oddPrimorial 6) 151 65 :=
  upper_step 5 13 151 67 2
    (by decide) prime_5 upper_5_151 lower_5_11

theorem upper_7_151 : Upper (oddPrimorial 7) 151 65 :=
  upper_step 6 17 151 65 0
    (by decide) prime_6 upper_6_151 (lower_trivial (oddPrimorial 6) 8)

theorem upper_8_151 : Upper (oddPrimorial 8) 151 65 :=
  upper_step 7 19 151 65 0
    (by decide) prime_7 upper_7_151 (lower_trivial (oddPrimorial 7) 7)

theorem upper_9_151 : Upper (oddPrimorial 9) 151 65 :=
  upper_step 8 23 151 65 0
    (by decide) prime_8 upper_8_151 (lower_trivial (oddPrimorial 8) 6)

theorem upper_10_151 : Upper (oddPrimorial 10) 151 65 :=
  upper_step 9 29 151 65 0
    (by decide) prime_9 upper_9_151 (lower_trivial (oddPrimorial 9) 5)

theorem upper_11_151 : Upper (oddPrimorial 11) 151 65 :=
  upper_step 10 31 151 65 0
    (by decide) prime_10 upper_10_151 (lower_trivial (oddPrimorial 10) 4)

theorem upper_12_151 : Upper (oddPrimorial 12) 151 65 :=
  upper_step 11 37 151 65 0
    (by decide) prime_11 upper_11_151 (lower_trivial (oddPrimorial 11) 4)

theorem upper_13_151 : Upper (oddPrimorial 13) 151 65 :=
  upper_step 12 41 151 65 0
    (by decide) prime_12 upper_12_151 (lower_trivial (oddPrimorial 12) 3)

theorem upper_14_151 : Upper (oddPrimorial 14) 151 65 :=
  upper_step 13 43 151 65 0
    (by decide) prime_13 upper_13_151 (lower_trivial (oddPrimorial 13) 3)

theorem upper_15_151 : Upper (oddPrimorial 15) 151 65 :=
  upper_step 14 47 151 65 0
    (by decide) prime_14 upper_14_151 (lower_trivial (oddPrimorial 14) 3)

theorem upper_16_151 : Upper (oddPrimorial 16) 151 65 :=
  upper_step 15 53 151 65 0
    (by decide) prime_15 upper_15_151 (lower_trivial (oddPrimorial 15) 2)

theorem upper_17_151 : Upper (oddPrimorial 17) 151 65 :=
  upper_step 16 59 151 65 0
    (by decide) prime_16 upper_16_151 (lower_trivial (oddPrimorial 16) 2)

theorem upper_18_151 : Upper (oddPrimorial 18) 151 65 :=
  upper_step 17 61 151 65 0
    (by decide) prime_17 upper_17_151 (lower_trivial (oddPrimorial 17) 2)

theorem upper_19_151 : Upper (oddPrimorial 19) 151 65 :=
  upper_step 18 67 151 65 0
    (by decide) prime_18 upper_18_151 (lower_trivial (oddPrimorial 18) 2)

theorem upper_20_151 : Upper (oddPrimorial 20) 151 65 :=
  upper_step 19 71 151 65 0
    (by decide) prime_19 upper_19_151 (lower_trivial (oddPrimorial 19) 2)

theorem upper_21_151 : Upper (oddPrimorial 21) 151 65 :=
  upper_step 20 73 151 65 0
    (by decide) prime_20 upper_20_151 (lower_trivial (oddPrimorial 20) 2)

theorem upper_22_151 : Upper (oddPrimorial 22) 151 65 :=
  upper_step 21 79 151 65 0
    (by decide) prime_21 upper_21_151 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_151 : Upper (oddPrimorial 23) 151 65 :=
  upper_step 22 83 151 65 0
    (by decide) prime_22 upper_22_151 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_151 : Upper (oddPrimorial 24) 151 65 :=
  upper_step 23 89 151 65 0
    (by decide) prime_23 upper_23_151 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_151 : Upper (oddPrimorial 25) 151 65 :=
  upper_step 24 97 151 65 0
    (by decide) prime_24 upper_24_151 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_151 : Upper (oddPrimorial 26) 151 65 :=
  upper_step 25 101 151 65 0
    (by decide) prime_25 upper_25_151 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_151 : Upper (oddPrimorial 27) 151 65 :=
  upper_step 26 103 151 65 0
    (by decide) prime_26 upper_26_151 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_151 : Upper (oddPrimorial 28) 151 65 :=
  upper_step 27 107 151 65 0
    (by decide) prime_27 upper_27_151 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_151 : Upper (oddPrimorial 29) 151 65 :=
  upper_step 28 109 151 65 0
    (by decide) prime_28 upper_28_151 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_151 : Upper (oddPrimorial 30) 151 65 :=
  upper_step 29 113 151 65 0
    (by decide) prime_29 upper_29_151 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_151 : Upper (oddPrimorial 31) 151 65 :=
  upper_step 30 127 151 65 0
    (by decide) prime_30 upper_30_151 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_151 : Upper (oddPrimorial 32) 151 65 :=
  upper_step 31 131 151 65 0
    (by decide) prime_31 upper_31_151 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_151 : Upper (oddPrimorial 33) 151 65 :=
  upper_step 32 137 151 65 0
    (by decide) prime_32 upper_32_151 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_151 : Upper (oddPrimorial 34) 151 65 :=
  upper_step 33 139 151 65 0
    (by decide) prime_33 upper_33_151 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_151 : Upper (oddPrimorial 35) 151 65 :=
  upper_step 34 149 151 65 0
    (by decide) prime_34 upper_34_151 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_151 : Upper (oddPrimorial 36) 151 65 :=
  upper_step 35 151 151 65 0
    (by decide) prime_35 upper_35_151 (lower_trivial (oddPrimorial 35) 1)

theorem upper_4_144 : Upper (oddPrimorial 4) 144 67 :=
  upper_base 144 19 wheel_upper_39

theorem upper_5_144 : Upper (oddPrimorial 5) 144 63 :=
  upper_step 4 11 144 67 4
    (by decide) prime_4 upper_4_144 lower_4_13

theorem upper_6_144 : Upper (oddPrimorial 6) 144 61 :=
  upper_step 5 13 144 63 2
    (by decide) prime_5 upper_5_144 lower_5_11

theorem upper_7_144 : Upper (oddPrimorial 7) 144 61 :=
  upper_step 6 17 144 61 0
    (by decide) prime_6 upper_6_144 (lower_trivial (oddPrimorial 6) 8)

theorem upper_8_144 : Upper (oddPrimorial 8) 144 61 :=
  upper_step 7 19 144 61 0
    (by decide) prime_7 upper_7_144 (lower_trivial (oddPrimorial 7) 7)

theorem upper_9_144 : Upper (oddPrimorial 9) 144 61 :=
  upper_step 8 23 144 61 0
    (by decide) prime_8 upper_8_144 (lower_trivial (oddPrimorial 8) 6)

theorem upper_10_144 : Upper (oddPrimorial 10) 144 61 :=
  upper_step 9 29 144 61 0
    (by decide) prime_9 upper_9_144 (lower_trivial (oddPrimorial 9) 4)

theorem upper_11_144 : Upper (oddPrimorial 11) 144 61 :=
  upper_step 10 31 144 61 0
    (by decide) prime_10 upper_10_144 (lower_trivial (oddPrimorial 10) 4)

theorem upper_12_144 : Upper (oddPrimorial 12) 144 61 :=
  upper_step 11 37 144 61 0
    (by decide) prime_11 upper_11_144 (lower_trivial (oddPrimorial 11) 3)

theorem upper_13_144 : Upper (oddPrimorial 13) 144 61 :=
  upper_step 12 41 144 61 0
    (by decide) prime_12 upper_12_144 (lower_trivial (oddPrimorial 12) 3)

theorem upper_14_144 : Upper (oddPrimorial 14) 144 61 :=
  upper_step 13 43 144 61 0
    (by decide) prime_13 upper_13_144 (lower_trivial (oddPrimorial 13) 3)

theorem upper_15_144 : Upper (oddPrimorial 15) 144 61 :=
  upper_step 14 47 144 61 0
    (by decide) prime_14 upper_14_144 (lower_trivial (oddPrimorial 14) 3)

theorem upper_16_144 : Upper (oddPrimorial 16) 144 61 :=
  upper_step 15 53 144 61 0
    (by decide) prime_15 upper_15_144 (lower_trivial (oddPrimorial 15) 2)

theorem upper_17_144 : Upper (oddPrimorial 17) 144 61 :=
  upper_step 16 59 144 61 0
    (by decide) prime_16 upper_16_144 (lower_trivial (oddPrimorial 16) 2)

theorem upper_18_144 : Upper (oddPrimorial 18) 144 61 :=
  upper_step 17 61 144 61 0
    (by decide) prime_17 upper_17_144 (lower_trivial (oddPrimorial 17) 2)

theorem upper_19_144 : Upper (oddPrimorial 19) 144 61 :=
  upper_step 18 67 144 61 0
    (by decide) prime_18 upper_18_144 (lower_trivial (oddPrimorial 18) 2)

theorem upper_20_144 : Upper (oddPrimorial 20) 144 61 :=
  upper_step 19 71 144 61 0
    (by decide) prime_19 upper_19_144 (lower_trivial (oddPrimorial 19) 2)

theorem upper_21_144 : Upper (oddPrimorial 21) 144 61 :=
  upper_step 20 73 144 61 0
    (by decide) prime_20 upper_20_144 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_144 : Upper (oddPrimorial 22) 144 61 :=
  upper_step 21 79 144 61 0
    (by decide) prime_21 upper_21_144 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_144 : Upper (oddPrimorial 23) 144 61 :=
  upper_step 22 83 144 61 0
    (by decide) prime_22 upper_22_144 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_144 : Upper (oddPrimorial 24) 144 61 :=
  upper_step 23 89 144 61 0
    (by decide) prime_23 upper_23_144 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_144 : Upper (oddPrimorial 25) 144 61 :=
  upper_step 24 97 144 61 0
    (by decide) prime_24 upper_24_144 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_144 : Upper (oddPrimorial 26) 144 61 :=
  upper_step 25 101 144 61 0
    (by decide) prime_25 upper_25_144 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_144 : Upper (oddPrimorial 27) 144 61 :=
  upper_step 26 103 144 61 0
    (by decide) prime_26 upper_26_144 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_144 : Upper (oddPrimorial 28) 144 61 :=
  upper_step 27 107 144 61 0
    (by decide) prime_27 upper_27_144 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_144 : Upper (oddPrimorial 29) 144 61 :=
  upper_step 28 109 144 61 0
    (by decide) prime_28 upper_28_144 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_144 : Upper (oddPrimorial 30) 144 61 :=
  upper_step 29 113 144 61 0
    (by decide) prime_29 upper_29_144 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_144 : Upper (oddPrimorial 31) 144 61 :=
  upper_step 30 127 144 61 0
    (by decide) prime_30 upper_30_144 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_144 : Upper (oddPrimorial 32) 144 61 :=
  upper_step 31 131 144 61 0
    (by decide) prime_31 upper_31_144 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_144 : Upper (oddPrimorial 33) 144 61 :=
  upper_step 32 137 144 61 0
    (by decide) prime_32 upper_32_144 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_144 : Upper (oddPrimorial 34) 144 61 :=
  upper_step 33 139 144 61 0
    (by decide) prime_33 upper_33_144 (lower_trivial (oddPrimorial 33) 1)

theorem upper_4_142 : Upper (oddPrimorial 4) 142 67 :=
  upper_base 142 19 wheel_upper_37

theorem upper_5_142 : Upper (oddPrimorial 5) 142 63 :=
  upper_step 4 11 142 67 4
    (by decide) prime_4 upper_4_142 lower_4_12

theorem upper_6_142 : Upper (oddPrimorial 6) 142 62 :=
  upper_step 5 13 142 63 1
    (by decide) prime_5 upper_5_142 lower_5_10

theorem upper_7_142 : Upper (oddPrimorial 7) 142 62 :=
  upper_step 6 17 142 62 0
    (by decide) prime_6 upper_6_142 (lower_trivial (oddPrimorial 6) 8)

theorem upper_8_142 : Upper (oddPrimorial 8) 142 62 :=
  upper_step 7 19 142 62 0
    (by decide) prime_7 upper_7_142 (lower_trivial (oddPrimorial 7) 7)

theorem upper_9_142 : Upper (oddPrimorial 9) 142 62 :=
  upper_step 8 23 142 62 0
    (by decide) prime_8 upper_8_142 (lower_trivial (oddPrimorial 8) 6)

theorem upper_10_142 : Upper (oddPrimorial 10) 142 62 :=
  upper_step 9 29 142 62 0
    (by decide) prime_9 upper_9_142 (lower_trivial (oddPrimorial 9) 4)

theorem upper_11_142 : Upper (oddPrimorial 11) 142 62 :=
  upper_step 10 31 142 62 0
    (by decide) prime_10 upper_10_142 (lower_trivial (oddPrimorial 10) 4)

theorem upper_12_142 : Upper (oddPrimorial 12) 142 62 :=
  upper_step 11 37 142 62 0
    (by decide) prime_11 upper_11_142 (lower_trivial (oddPrimorial 11) 3)

theorem upper_13_142 : Upper (oddPrimorial 13) 142 62 :=
  upper_step 12 41 142 62 0
    (by decide) prime_12 upper_12_142 (lower_trivial (oddPrimorial 12) 3)

theorem upper_14_142 : Upper (oddPrimorial 14) 142 62 :=
  upper_step 13 43 142 62 0
    (by decide) prime_13 upper_13_142 (lower_trivial (oddPrimorial 13) 3)

theorem upper_15_142 : Upper (oddPrimorial 15) 142 62 :=
  upper_step 14 47 142 62 0
    (by decide) prime_14 upper_14_142 (lower_trivial (oddPrimorial 14) 3)

theorem upper_16_142 : Upper (oddPrimorial 16) 142 62 :=
  upper_step 15 53 142 62 0
    (by decide) prime_15 upper_15_142 (lower_trivial (oddPrimorial 15) 2)

theorem upper_17_142 : Upper (oddPrimorial 17) 142 62 :=
  upper_step 16 59 142 62 0
    (by decide) prime_16 upper_16_142 (lower_trivial (oddPrimorial 16) 2)

theorem upper_18_142 : Upper (oddPrimorial 18) 142 62 :=
  upper_step 17 61 142 62 0
    (by decide) prime_17 upper_17_142 (lower_trivial (oddPrimorial 17) 2)

theorem upper_19_142 : Upper (oddPrimorial 19) 142 62 :=
  upper_step 18 67 142 62 0
    (by decide) prime_18 upper_18_142 (lower_trivial (oddPrimorial 18) 2)

theorem upper_20_142 : Upper (oddPrimorial 20) 142 62 :=
  upper_step 19 71 142 62 0
    (by decide) prime_19 upper_19_142 (lower_trivial (oddPrimorial 19) 2)

theorem upper_21_142 : Upper (oddPrimorial 21) 142 62 :=
  upper_step 20 73 142 62 0
    (by decide) prime_20 upper_20_142 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_142 : Upper (oddPrimorial 22) 142 62 :=
  upper_step 21 79 142 62 0
    (by decide) prime_21 upper_21_142 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_142 : Upper (oddPrimorial 23) 142 62 :=
  upper_step 22 83 142 62 0
    (by decide) prime_22 upper_22_142 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_142 : Upper (oddPrimorial 24) 142 62 :=
  upper_step 23 89 142 62 0
    (by decide) prime_23 upper_23_142 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_142 : Upper (oddPrimorial 25) 142 62 :=
  upper_step 24 97 142 62 0
    (by decide) prime_24 upper_24_142 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_142 : Upper (oddPrimorial 26) 142 62 :=
  upper_step 25 101 142 62 0
    (by decide) prime_25 upper_25_142 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_142 : Upper (oddPrimorial 27) 142 62 :=
  upper_step 26 103 142 62 0
    (by decide) prime_26 upper_26_142 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_142 : Upper (oddPrimorial 28) 142 62 :=
  upper_step 27 107 142 62 0
    (by decide) prime_27 upper_27_142 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_142 : Upper (oddPrimorial 29) 142 62 :=
  upper_step 28 109 142 62 0
    (by decide) prime_28 upper_28_142 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_142 : Upper (oddPrimorial 30) 142 62 :=
  upper_step 29 113 142 62 0
    (by decide) prime_29 upper_29_142 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_142 : Upper (oddPrimorial 31) 142 62 :=
  upper_step 30 127 142 62 0
    (by decide) prime_30 upper_30_142 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_142 : Upper (oddPrimorial 32) 142 62 :=
  upper_step 31 131 142 62 0
    (by decide) prime_31 upper_31_142 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_142 : Upper (oddPrimorial 33) 142 62 :=
  upper_step 32 137 142 62 0
    (by decide) prime_32 upper_32_142 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_142 : Upper (oddPrimorial 34) 142 62 :=
  upper_step 33 139 142 62 0
    (by decide) prime_33 upper_33_142 (lower_trivial (oddPrimorial 33) 1)

theorem lower_4_125 : Lower (oddPrimorial 4) 125 56 :=
  lower_base 125 8 wheel_lower_20

theorem lower_5_125 : Lower (oddPrimorial 5) 125 49 :=
  lower_step 4 11 125 56 7
    (by decide) prime_4 lower_4_125 upper_4_12

theorem upper_4_125 : Upper (oddPrimorial 4) 125 59 :=
  upper_base 125 11 wheel_upper_20

theorem upper_5_125 : Upper (oddPrimorial 5) 125 56 :=
  upper_step 4 11 125 59 3
    (by decide) prime_4 upper_4_125 lower_4_11

theorem upper_6_125 : Upper (oddPrimorial 6) 125 55 :=
  upper_step 5 13 125 56 1
    (by decide) prime_5 upper_5_125 lower_5_9

theorem upper_7_125 : Upper (oddPrimorial 7) 125 55 :=
  upper_step 6 17 125 55 0
    (by decide) prime_6 upper_6_125 (lower_trivial (oddPrimorial 6) 7)

theorem upper_8_125 : Upper (oddPrimorial 8) 125 55 :=
  upper_step 7 19 125 55 0
    (by decide) prime_7 upper_7_125 (lower_trivial (oddPrimorial 7) 6)

theorem upper_9_125 : Upper (oddPrimorial 9) 125 55 :=
  upper_step 8 23 125 55 0
    (by decide) prime_8 upper_8_125 (lower_trivial (oddPrimorial 8) 5)

theorem upper_10_125 : Upper (oddPrimorial 10) 125 55 :=
  upper_step 9 29 125 55 0
    (by decide) prime_9 upper_9_125 (lower_trivial (oddPrimorial 9) 4)

theorem upper_11_125 : Upper (oddPrimorial 11) 125 55 :=
  upper_step 10 31 125 55 0
    (by decide) prime_10 upper_10_125 (lower_trivial (oddPrimorial 10) 4)

theorem upper_12_125 : Upper (oddPrimorial 12) 125 55 :=
  upper_step 11 37 125 55 0
    (by decide) prime_11 upper_11_125 (lower_trivial (oddPrimorial 11) 3)

theorem upper_13_125 : Upper (oddPrimorial 13) 125 55 :=
  upper_step 12 41 125 55 0
    (by decide) prime_12 upper_12_125 (lower_trivial (oddPrimorial 12) 3)

theorem upper_14_125 : Upper (oddPrimorial 14) 125 55 :=
  upper_step 13 43 125 55 0
    (by decide) prime_13 upper_13_125 (lower_trivial (oddPrimorial 13) 2)

theorem upper_15_125 : Upper (oddPrimorial 15) 125 55 :=
  upper_step 14 47 125 55 0
    (by decide) prime_14 upper_14_125 (lower_trivial (oddPrimorial 14) 2)

theorem upper_16_125 : Upper (oddPrimorial 16) 125 55 :=
  upper_step 15 53 125 55 0
    (by decide) prime_15 upper_15_125 (lower_trivial (oddPrimorial 15) 2)

theorem upper_17_125 : Upper (oddPrimorial 17) 125 55 :=
  upper_step 16 59 125 55 0
    (by decide) prime_16 upper_16_125 (lower_trivial (oddPrimorial 16) 2)

theorem upper_18_125 : Upper (oddPrimorial 18) 125 55 :=
  upper_step 17 61 125 55 0
    (by decide) prime_17 upper_17_125 (lower_trivial (oddPrimorial 17) 2)

theorem upper_19_125 : Upper (oddPrimorial 19) 125 55 :=
  upper_step 18 67 125 55 0
    (by decide) prime_18 upper_18_125 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_125 : Upper (oddPrimorial 20) 125 55 :=
  upper_step 19 71 125 55 0
    (by decide) prime_19 upper_19_125 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_125 : Upper (oddPrimorial 21) 125 55 :=
  upper_step 20 73 125 55 0
    (by decide) prime_20 upper_20_125 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_125 : Upper (oddPrimorial 22) 125 55 :=
  upper_step 21 79 125 55 0
    (by decide) prime_21 upper_21_125 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_125 : Upper (oddPrimorial 23) 125 55 :=
  upper_step 22 83 125 55 0
    (by decide) prime_22 upper_22_125 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_125 : Upper (oddPrimorial 24) 125 55 :=
  upper_step 23 89 125 55 0
    (by decide) prime_23 upper_23_125 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_125 : Upper (oddPrimorial 25) 125 55 :=
  upper_step 24 97 125 55 0
    (by decide) prime_24 upper_24_125 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_125 : Upper (oddPrimorial 26) 125 55 :=
  upper_step 25 101 125 55 0
    (by decide) prime_25 upper_25_125 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_125 : Upper (oddPrimorial 27) 125 55 :=
  upper_step 26 103 125 55 0
    (by decide) prime_26 upper_26_125 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_125 : Upper (oddPrimorial 28) 125 55 :=
  upper_step 27 107 125 55 0
    (by decide) prime_27 upper_27_125 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_125 : Upper (oddPrimorial 29) 125 55 :=
  upper_step 28 109 125 55 0
    (by decide) prime_28 upper_28_125 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_125 : Upper (oddPrimorial 30) 125 55 :=
  upper_step 29 113 125 55 0
    (by decide) prime_29 upper_29_125 (lower_trivial (oddPrimorial 29) 1)

theorem lower_4_124 : Lower (oddPrimorial 4) 124 55 :=
  lower_base 124 7 wheel_lower_19

theorem upper_4_124 : Upper (oddPrimorial 4) 124 59 :=
  upper_base 124 11 wheel_upper_19

theorem upper_5_124 : Upper (oddPrimorial 5) 124 56 :=
  upper_step 4 11 124 59 3
    (by decide) prime_4 upper_4_124 lower_4_11

theorem upper_6_124 : Upper (oddPrimorial 6) 124 55 :=
  upper_step 5 13 124 56 1
    (by decide) prime_5 upper_5_124 lower_5_9

theorem upper_7_124 : Upper (oddPrimorial 7) 124 55 :=
  upper_step 6 17 124 55 0
    (by decide) prime_6 upper_6_124 (lower_trivial (oddPrimorial 6) 7)

theorem upper_8_124 : Upper (oddPrimorial 8) 124 55 :=
  upper_step 7 19 124 55 0
    (by decide) prime_7 upper_7_124 (lower_trivial (oddPrimorial 7) 6)

theorem upper_9_124 : Upper (oddPrimorial 9) 124 55 :=
  upper_step 8 23 124 55 0
    (by decide) prime_8 upper_8_124 (lower_trivial (oddPrimorial 8) 5)

theorem upper_10_124 : Upper (oddPrimorial 10) 124 55 :=
  upper_step 9 29 124 55 0
    (by decide) prime_9 upper_9_124 (lower_trivial (oddPrimorial 9) 4)

theorem upper_11_124 : Upper (oddPrimorial 11) 124 55 :=
  upper_step 10 31 124 55 0
    (by decide) prime_10 upper_10_124 (lower_trivial (oddPrimorial 10) 4)

theorem upper_12_124 : Upper (oddPrimorial 12) 124 55 :=
  upper_step 11 37 124 55 0
    (by decide) prime_11 upper_11_124 (lower_trivial (oddPrimorial 11) 3)

theorem upper_13_124 : Upper (oddPrimorial 13) 124 55 :=
  upper_step 12 41 124 55 0
    (by decide) prime_12 upper_12_124 (lower_trivial (oddPrimorial 12) 3)

theorem upper_14_124 : Upper (oddPrimorial 14) 124 55 :=
  upper_step 13 43 124 55 0
    (by decide) prime_13 upper_13_124 (lower_trivial (oddPrimorial 13) 2)

theorem upper_15_124 : Upper (oddPrimorial 15) 124 55 :=
  upper_step 14 47 124 55 0
    (by decide) prime_14 upper_14_124 (lower_trivial (oddPrimorial 14) 2)

theorem upper_16_124 : Upper (oddPrimorial 16) 124 55 :=
  upper_step 15 53 124 55 0
    (by decide) prime_15 upper_15_124 (lower_trivial (oddPrimorial 15) 2)

theorem upper_17_124 : Upper (oddPrimorial 17) 124 55 :=
  upper_step 16 59 124 55 0
    (by decide) prime_16 upper_16_124 (lower_trivial (oddPrimorial 16) 2)

theorem upper_18_124 : Upper (oddPrimorial 18) 124 55 :=
  upper_step 17 61 124 55 0
    (by decide) prime_17 upper_17_124 (lower_trivial (oddPrimorial 17) 2)

theorem upper_19_124 : Upper (oddPrimorial 19) 124 55 :=
  upper_step 18 67 124 55 0
    (by decide) prime_18 upper_18_124 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_124 : Upper (oddPrimorial 20) 124 55 :=
  upper_step 19 71 124 55 0
    (by decide) prime_19 upper_19_124 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_124 : Upper (oddPrimorial 21) 124 55 :=
  upper_step 20 73 124 55 0
    (by decide) prime_20 upper_20_124 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_124 : Upper (oddPrimorial 22) 124 55 :=
  upper_step 21 79 124 55 0
    (by decide) prime_21 upper_21_124 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_124 : Upper (oddPrimorial 23) 124 55 :=
  upper_step 22 83 124 55 0
    (by decide) prime_22 upper_22_124 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_124 : Upper (oddPrimorial 24) 124 55 :=
  upper_step 23 89 124 55 0
    (by decide) prime_23 upper_23_124 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_124 : Upper (oddPrimorial 25) 124 55 :=
  upper_step 24 97 124 55 0
    (by decide) prime_24 upper_24_124 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_124 : Upper (oddPrimorial 26) 124 55 :=
  upper_step 25 101 124 55 0
    (by decide) prime_25 upper_25_124 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_124 : Upper (oddPrimorial 27) 124 55 :=
  upper_step 26 103 124 55 0
    (by decide) prime_26 upper_26_124 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_124 : Upper (oddPrimorial 28) 124 55 :=
  upper_step 27 107 124 55 0
    (by decide) prime_27 upper_27_124 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_124 : Upper (oddPrimorial 29) 124 55 :=
  upper_step 28 109 124 55 0
    (by decide) prime_28 upper_28_124 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_124 : Upper (oddPrimorial 30) 124 55 :=
  upper_step 29 113 124 55 0
    (by decide) prime_29 upper_29_124 (lower_trivial (oddPrimorial 29) 1)

theorem lower_4_692 : Lower (oddPrimorial 4) 692 315 :=
  lower_base 692 27 wheel_lower_62

theorem lower_5_692 : Lower (oddPrimorial 5) 692 285 :=
  lower_step 4 11 692 315 30
    (by decide) prime_4 lower_4_692 upper_4_63

theorem lower_6_692 : Lower (oddPrimorial 6) 692 259 :=
  lower_step 5 13 692 285 26
    (by decide) prime_5 lower_5_692 upper_5_54

theorem lower_4_320 : Lower (oddPrimorial 4) 320 145 :=
  lower_base 320 1 wheel_lower_5

theorem lower_5_320 : Lower (oddPrimorial 5) 320 130 :=
  lower_step 4 11 320 145 15
    (by decide) prime_4 lower_4_320 upper_4_30

theorem lower_6_320 : Lower (oddPrimorial 6) 320 117 :=
  lower_step 5 13 320 130 13
    (by decide) prime_5 lower_5_320 upper_5_25

theorem lower_4_196 : Lower (oddPrimorial 4) 196 88 :=
  lower_base 196 40 wheel_lower_91

theorem lower_5_196 : Lower (oddPrimorial 5) 196 78 :=
  lower_step 4 11 196 88 10
    (by decide) prime_4 lower_4_196 upper_4_18

theorem lower_6_196 : Lower (oddPrimorial 6) 196 69 :=
  lower_step 5 13 196 78 9
    (by decide) prime_5 lower_5_196 upper_5_16

theorem lower_4_905 : Lower (oddPrimorial 4) 905 412 :=
  lower_base 905 28 wheel_lower_65

theorem lower_5_905 : Lower (oddPrimorial 5) 905 373 :=
  lower_step 4 11 905 412 39
    (by decide) prime_4 lower_4_905 upper_4_83

theorem lower_4_593 : Lower (oddPrimorial 4) 593 269 :=
  lower_base 593 29 wheel_lower_68

theorem lower_5_593 : Lower (oddPrimorial 5) 593 243 :=
  lower_step 4 11 593 269 26
    (by decide) prime_4 lower_4_593 upper_4_54

theorem lower_4_400 : Lower (oddPrimorial 4) 400 181 :=
  lower_base 400 37 wheel_lower_85

theorem lower_5_400 : Lower (oddPrimorial 5) 400 162 :=
  lower_step 4 11 400 181 19
    (by decide) prime_4 lower_4_400 upper_4_37

theorem lower_4_242 : Lower (oddPrimorial 4) 242 109 :=
  lower_base 242 13 wheel_lower_32

theorem lower_5_242 : Lower (oddPrimorial 5) 242 97 :=
  lower_step 4 11 242 109 12
    (by decide) prime_4 lower_4_242 upper_4_22

theorem lower_4_1069 : Lower (oddPrimorial 4) 1069 487 :=
  lower_base 1069 7 wheel_lower_19

theorem lower_4_549 : Lower (oddPrimorial 4) 549 249 :=
  lower_base 549 9 wheel_lower_24

theorem lower_4_383 : Lower (oddPrimorial 4) 383 173 :=
  lower_base 383 29 wheel_lower_68

theorem lower_4_257 : Lower (oddPrimorial 4) 257 116 :=
  lower_base 257 20 wheel_lower_47

theorem lower_4_146 : Lower (oddPrimorial 4) 146 65 :=
  lower_base 146 17 wheel_lower_41

end JacobsthalH612
