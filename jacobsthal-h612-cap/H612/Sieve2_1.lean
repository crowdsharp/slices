import H612.Sieve1_0
import H612.Sieve1_1
import H612.Sieve1_2
import H612.Sieve1_3


namespace JacobsthalH612
open JacobsthalFormal

theorem upper_4_479 : Upper (oddPrimorial 4) 479 221 :=
  upper_base 479 29 wheel_upper_59

theorem upper_5_479 : Upper (oddPrimorial 5) 479 203 :=
  upper_step 4 11 479 221 18
    (by decide) prime_4 upper_4_479 lower_4_43

theorem upper_6_479 : Upper (oddPrimorial 6) 479 191 :=
  upper_step 5 13 479 203 12
    (by decide) prime_5 upper_5_479 lower_5_36

theorem upper_7_479 : Upper (oddPrimorial 7) 479 184 :=
  upper_step 6 17 479 191 7
    (by decide) prime_6 upper_6_479 lower_6_28

theorem upper_8_479 : Upper (oddPrimorial 8) 479 180 :=
  upper_step 7 19 479 184 4
    (by decide) prime_7 upper_7_479 lower_7_25

theorem upper_9_479 : Upper (oddPrimorial 9) 479 180 :=
  upper_step 8 23 479 180 0
    (by decide) prime_8 upper_8_479 (lower_trivial (oddPrimorial 8) 20)

theorem upper_10_479 : Upper (oddPrimorial 10) 479 180 :=
  upper_step 9 29 479 180 0
    (by decide) prime_9 upper_9_479 (lower_trivial (oddPrimorial 9) 16)

theorem upper_11_479 : Upper (oddPrimorial 11) 479 180 :=
  upper_step 10 31 479 180 0
    (by decide) prime_10 upper_10_479 (lower_trivial (oddPrimorial 10) 15)

theorem upper_12_479 : Upper (oddPrimorial 12) 479 180 :=
  upper_step 11 37 479 180 0
    (by decide) prime_11 upper_11_479 (lower_trivial (oddPrimorial 11) 12)

theorem upper_13_479 : Upper (oddPrimorial 13) 479 180 :=
  upper_step 12 41 479 180 0
    (by decide) prime_12 upper_12_479 (lower_trivial (oddPrimorial 12) 11)

theorem upper_14_479 : Upper (oddPrimorial 14) 479 180 :=
  upper_step 13 43 479 180 0
    (by decide) prime_13 upper_13_479 (lower_trivial (oddPrimorial 13) 11)

theorem upper_15_479 : Upper (oddPrimorial 15) 479 180 :=
  upper_step 14 47 479 180 0
    (by decide) prime_14 upper_14_479 (lower_trivial (oddPrimorial 14) 10)

theorem upper_16_479 : Upper (oddPrimorial 16) 479 180 :=
  upper_step 15 53 479 180 0
    (by decide) prime_15 upper_15_479 (lower_trivial (oddPrimorial 15) 9)

theorem upper_17_479 : Upper (oddPrimorial 17) 479 180 :=
  upper_step 16 59 479 180 0
    (by decide) prime_16 upper_16_479 (lower_trivial (oddPrimorial 16) 8)

theorem upper_18_479 : Upper (oddPrimorial 18) 479 180 :=
  upper_step 17 61 479 180 0
    (by decide) prime_17 upper_17_479 (lower_trivial (oddPrimorial 17) 7)

theorem upper_19_479 : Upper (oddPrimorial 19) 479 180 :=
  upper_step 18 67 479 180 0
    (by decide) prime_18 upper_18_479 (lower_trivial (oddPrimorial 18) 7)

theorem upper_20_479 : Upper (oddPrimorial 20) 479 180 :=
  upper_step 19 71 479 180 0
    (by decide) prime_19 upper_19_479 (lower_trivial (oddPrimorial 19) 6)

theorem upper_21_479 : Upper (oddPrimorial 21) 479 180 :=
  upper_step 20 73 479 180 0
    (by decide) prime_20 upper_20_479 (lower_trivial (oddPrimorial 20) 6)

theorem upper_22_479 : Upper (oddPrimorial 22) 479 180 :=
  upper_step 21 79 479 180 0
    (by decide) prime_21 upper_21_479 (lower_trivial (oddPrimorial 21) 6)

theorem upper_23_479 : Upper (oddPrimorial 23) 479 180 :=
  upper_step 22 83 479 180 0
    (by decide) prime_22 upper_22_479 (lower_trivial (oddPrimorial 22) 5)

theorem upper_24_479 : Upper (oddPrimorial 24) 479 180 :=
  upper_step 23 89 479 180 0
    (by decide) prime_23 upper_23_479 (lower_trivial (oddPrimorial 23) 5)

theorem upper_25_479 : Upper (oddPrimorial 25) 479 180 :=
  upper_step 24 97 479 180 0
    (by decide) prime_24 upper_24_479 (lower_trivial (oddPrimorial 24) 4)

theorem upper_26_479 : Upper (oddPrimorial 26) 479 180 :=
  upper_step 25 101 479 180 0
    (by decide) prime_25 upper_25_479 (lower_trivial (oddPrimorial 25) 4)

theorem upper_27_479 : Upper (oddPrimorial 27) 479 180 :=
  upper_step 26 103 479 180 0
    (by decide) prime_26 upper_26_479 (lower_trivial (oddPrimorial 26) 4)

theorem upper_28_479 : Upper (oddPrimorial 28) 479 180 :=
  upper_step 27 107 479 180 0
    (by decide) prime_27 upper_27_479 (lower_trivial (oddPrimorial 27) 4)

theorem upper_29_479 : Upper (oddPrimorial 29) 479 180 :=
  upper_step 28 109 479 180 0
    (by decide) prime_28 upper_28_479 (lower_trivial (oddPrimorial 28) 4)

theorem upper_30_479 : Upper (oddPrimorial 30) 479 180 :=
  upper_step 29 113 479 180 0
    (by decide) prime_29 upper_29_479 (lower_trivial (oddPrimorial 29) 4)

theorem upper_31_479 : Upper (oddPrimorial 31) 479 180 :=
  upper_step 30 127 479 180 0
    (by decide) prime_30 upper_30_479 (lower_trivial (oddPrimorial 30) 3)

theorem upper_32_479 : Upper (oddPrimorial 32) 479 180 :=
  upper_step 31 131 479 180 0
    (by decide) prime_31 upper_31_479 (lower_trivial (oddPrimorial 31) 3)

theorem upper_33_479 : Upper (oddPrimorial 33) 479 180 :=
  upper_step 32 137 479 180 0
    (by decide) prime_32 upper_32_479 (lower_trivial (oddPrimorial 32) 3)

theorem upper_34_479 : Upper (oddPrimorial 34) 479 180 :=
  upper_step 33 139 479 180 0
    (by decide) prime_33 upper_33_479 (lower_trivial (oddPrimorial 33) 3)

theorem upper_35_479 : Upper (oddPrimorial 35) 479 180 :=
  upper_step 34 149 479 180 0
    (by decide) prime_34 upper_34_479 (lower_trivial (oddPrimorial 34) 3)

theorem upper_36_479 : Upper (oddPrimorial 36) 479 180 :=
  upper_step 35 151 479 180 0
    (by decide) prime_35 upper_35_479 (lower_trivial (oddPrimorial 35) 3)

theorem upper_37_479 : Upper (oddPrimorial 37) 479 180 :=
  upper_step 36 157 479 180 0
    (by decide) prime_36 upper_36_479 (lower_trivial (oddPrimorial 36) 3)

theorem upper_38_479 : Upper (oddPrimorial 38) 479 180 :=
  upper_step 37 163 479 180 0
    (by decide) prime_37 upper_37_479 (lower_trivial (oddPrimorial 37) 2)

theorem upper_39_479 : Upper (oddPrimorial 39) 479 180 :=
  upper_step 38 167 479 180 0
    (by decide) prime_38 upper_38_479 (lower_trivial (oddPrimorial 38) 2)

theorem upper_40_479 : Upper (oddPrimorial 40) 479 180 :=
  upper_step 39 173 479 180 0
    (by decide) prime_39 upper_39_479 (lower_trivial (oddPrimorial 39) 2)

theorem upper_41_479 : Upper (oddPrimorial 41) 479 180 :=
  upper_step 40 179 479 180 0
    (by decide) prime_40 upper_40_479 (lower_trivial (oddPrimorial 40) 2)

theorem upper_42_479 : Upper (oddPrimorial 42) 479 180 :=
  upper_step 41 181 479 180 0
    (by decide) prime_41 upper_41_479 (lower_trivial (oddPrimorial 41) 2)

theorem upper_43_479 : Upper (oddPrimorial 43) 479 180 :=
  upper_step 42 191 479 180 0
    (by decide) prime_42 upper_42_479 (lower_trivial (oddPrimorial 42) 2)

theorem upper_44_479 : Upper (oddPrimorial 44) 479 180 :=
  upper_step 43 193 479 180 0
    (by decide) prime_43 upper_43_479 (lower_trivial (oddPrimorial 43) 2)

theorem upper_45_479 : Upper (oddPrimorial 45) 479 180 :=
  upper_step 44 197 479 180 0
    (by decide) prime_44 upper_44_479 (lower_trivial (oddPrimorial 44) 2)

theorem upper_46_479 : Upper (oddPrimorial 46) 479 180 :=
  upper_step 45 199 479 180 0
    (by decide) prime_45 upper_45_479 (lower_trivial (oddPrimorial 45) 2)

theorem upper_47_479 : Upper (oddPrimorial 47) 479 180 :=
  upper_step 46 211 479 180 0
    (by decide) prime_46 upper_46_479 (lower_trivial (oddPrimorial 46) 2)

theorem upper_48_479 : Upper (oddPrimorial 48) 479 180 :=
  upper_step 47 223 479 180 0
    (by decide) prime_47 upper_47_479 (lower_trivial (oddPrimorial 47) 2)

theorem upper_49_479 : Upper (oddPrimorial 49) 479 180 :=
  upper_step 48 227 479 180 0
    (by decide) prime_48 upper_48_479 (lower_trivial (oddPrimorial 48) 2)

theorem upper_50_479 : Upper (oddPrimorial 50) 479 180 :=
  upper_step 49 229 479 180 0
    (by decide) prime_49 upper_49_479 (lower_trivial (oddPrimorial 49) 2)

theorem upper_51_479 : Upper (oddPrimorial 51) 479 180 :=
  upper_step 50 233 479 180 0
    (by decide) prime_50 upper_50_479 (lower_trivial (oddPrimorial 50) 2)

theorem upper_52_479 : Upper (oddPrimorial 52) 479 180 :=
  upper_step 51 239 479 180 0
    (by decide) prime_51 upper_51_479 (lower_trivial (oddPrimorial 51) 2)

theorem upper_53_479 : Upper (oddPrimorial 53) 479 180 :=
  upper_step 52 241 479 180 0
    (by decide) prime_52 upper_52_479 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_479 : Upper (oddPrimorial 54) 479 180 :=
  upper_step 53 251 479 180 0
    (by decide) prime_53 upper_53_479 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_479 : Upper (oddPrimorial 55) 479 180 :=
  upper_step 54 257 479 180 0
    (by decide) prime_54 upper_54_479 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_479 : Upper (oddPrimorial 56) 479 180 :=
  upper_step 55 263 479 180 0
    (by decide) prime_55 upper_55_479 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_479 : Upper (oddPrimorial 57) 479 180 :=
  upper_step 56 269 479 180 0
    (by decide) prime_56 upper_56_479 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_479 : Upper (oddPrimorial 58) 479 180 :=
  upper_step 57 271 479 180 0
    (by decide) prime_57 upper_57_479 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_479 : Upper (oddPrimorial 59) 479 180 :=
  upper_step 58 277 479 180 0
    (by decide) prime_58 upper_58_479 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_479 : Upper (oddPrimorial 60) 479 180 :=
  upper_step 59 281 479 180 0
    (by decide) prime_59 upper_59_479 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_479 : Upper (oddPrimorial 61) 479 180 :=
  upper_step 60 283 479 180 0
    (by decide) prime_60 upper_60_479 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_479 : Upper (oddPrimorial 62) 479 180 :=
  upper_step 61 293 479 180 0
    (by decide) prime_61 upper_61_479 (lower_trivial (oddPrimorial 61) 1)

theorem upper_63_479 : Upper (oddPrimorial 63) 479 180 :=
  upper_step 62 307 479 180 0
    (by decide) prime_62 upper_62_479 (lower_trivial (oddPrimorial 62) 1)

theorem upper_64_479 : Upper (oddPrimorial 64) 479 180 :=
  upper_step 63 311 479 180 0
    (by decide) prime_63 upper_63_479 (lower_trivial (oddPrimorial 63) 1)

theorem upper_65_479 : Upper (oddPrimorial 65) 479 180 :=
  upper_step 64 313 479 180 0
    (by decide) prime_64 upper_64_479 (lower_trivial (oddPrimorial 64) 1)

theorem upper_66_479 : Upper (oddPrimorial 66) 479 180 :=
  upper_step 65 317 479 180 0
    (by decide) prime_65 upper_65_479 (lower_trivial (oddPrimorial 65) 1)

theorem upper_67_479 : Upper (oddPrimorial 67) 479 180 :=
  upper_step 66 331 479 180 0
    (by decide) prime_66 upper_66_479 (lower_trivial (oddPrimorial 66) 1)

theorem upper_68_479 : Upper (oddPrimorial 68) 479 180 :=
  upper_step 67 337 479 180 0
    (by decide) prime_67 upper_67_479 (lower_trivial (oddPrimorial 67) 1)

theorem upper_69_479 : Upper (oddPrimorial 69) 479 180 :=
  upper_step 68 347 479 180 0
    (by decide) prime_68 upper_68_479 (lower_trivial (oddPrimorial 68) 1)

theorem upper_70_479 : Upper (oddPrimorial 70) 479 180 :=
  upper_step 69 349 479 180 0
    (by decide) prime_69 upper_69_479 (lower_trivial (oddPrimorial 69) 1)

theorem upper_71_479 : Upper (oddPrimorial 71) 479 180 :=
  upper_step 70 353 479 180 0
    (by decide) prime_70 upper_70_479 (lower_trivial (oddPrimorial 70) 1)

theorem upper_72_479 : Upper (oddPrimorial 72) 479 180 :=
  upper_step 71 359 479 180 0
    (by decide) prime_71 upper_71_479 (lower_trivial (oddPrimorial 71) 1)

theorem upper_73_479 : Upper (oddPrimorial 73) 479 180 :=
  upper_step 72 367 479 180 0
    (by decide) prime_72 upper_72_479 (lower_trivial (oddPrimorial 72) 1)

theorem upper_74_479 : Upper (oddPrimorial 74) 479 180 :=
  upper_step 73 373 479 180 0
    (by decide) prime_73 upper_73_479 (lower_trivial (oddPrimorial 73) 1)

theorem upper_75_479 : Upper (oddPrimorial 75) 479 180 :=
  upper_step 74 379 479 180 0
    (by decide) prime_74 upper_74_479 (lower_trivial (oddPrimorial 74) 1)

theorem upper_76_479 : Upper (oddPrimorial 76) 479 180 :=
  upper_step 75 383 479 180 0
    (by decide) prime_75 upper_75_479 (lower_trivial (oddPrimorial 75) 1)

theorem upper_77_479 : Upper (oddPrimorial 77) 479 180 :=
  upper_step 76 389 479 180 0
    (by decide) prime_76 upper_76_479 (lower_trivial (oddPrimorial 76) 1)

theorem upper_78_479 : Upper (oddPrimorial 78) 479 180 :=
  upper_step 77 397 479 180 0
    (by decide) prime_77 upper_77_479 (lower_trivial (oddPrimorial 77) 1)

theorem upper_79_479 : Upper (oddPrimorial 79) 479 180 :=
  upper_step 78 401 479 180 0
    (by decide) prime_78 upper_78_479 (lower_trivial (oddPrimorial 78) 1)

theorem upper_80_479 : Upper (oddPrimorial 80) 479 180 :=
  upper_step 79 409 479 180 0
    (by decide) prime_79 upper_79_479 (lower_trivial (oddPrimorial 79) 1)

theorem upper_81_479 : Upper (oddPrimorial 81) 479 180 :=
  upper_step 80 419 479 180 0
    (by decide) prime_80 upper_80_479 (lower_trivial (oddPrimorial 80) 1)

theorem upper_82_479 : Upper (oddPrimorial 82) 479 180 :=
  upper_step 81 421 479 180 0
    (by decide) prime_81 upper_81_479 (lower_trivial (oddPrimorial 81) 1)

theorem upper_83_479 : Upper (oddPrimorial 83) 479 180 :=
  upper_step 82 431 479 180 0
    (by decide) prime_82 upper_82_479 (lower_trivial (oddPrimorial 82) 1)

theorem upper_84_479 : Upper (oddPrimorial 84) 479 180 :=
  upper_step 83 433 479 180 0
    (by decide) prime_83 upper_83_479 (lower_trivial (oddPrimorial 83) 1)

theorem upper_85_479 : Upper (oddPrimorial 85) 479 180 :=
  upper_step 84 439 479 180 0
    (by decide) prime_84 upper_84_479 (lower_trivial (oddPrimorial 84) 1)

theorem upper_86_479 : Upper (oddPrimorial 86) 479 180 :=
  upper_step 85 443 479 180 0
    (by decide) prime_85 upper_85_479 (lower_trivial (oddPrimorial 85) 1)

theorem upper_87_479 : Upper (oddPrimorial 87) 479 180 :=
  upper_step 86 449 479 180 0
    (by decide) prime_86 upper_86_479 (lower_trivial (oddPrimorial 86) 1)

theorem upper_88_479 : Upper (oddPrimorial 88) 479 180 :=
  upper_step 87 457 479 180 0
    (by decide) prime_87 upper_87_479 (lower_trivial (oddPrimorial 87) 1)

theorem upper_89_479 : Upper (oddPrimorial 89) 479 180 :=
  upper_step 88 461 479 180 0
    (by decide) prime_88 upper_88_479 (lower_trivial (oddPrimorial 88) 1)

theorem upper_90_479 : Upper (oddPrimorial 90) 479 180 :=
  upper_step 89 463 479 180 0
    (by decide) prime_89 upper_89_479 (lower_trivial (oddPrimorial 89) 1)

theorem upper_4_456 : Upper (oddPrimorial 4) 456 210 :=
  upper_base 456 18 wheel_upper_36

theorem upper_5_456 : Upper (oddPrimorial 5) 456 193 :=
  upper_step 4 11 456 210 17
    (by decide) prime_4 upper_4_456 lower_4_41

theorem upper_6_456 : Upper (oddPrimorial 6) 456 181 :=
  upper_step 5 13 456 193 12
    (by decide) prime_5 upper_5_456 lower_5_35

theorem upper_7_456 : Upper (oddPrimorial 7) 456 175 :=
  upper_step 6 17 456 181 6
    (by decide) prime_6 upper_6_456 lower_6_26

theorem upper_8_456 : Upper (oddPrimorial 8) 456 172 :=
  upper_step 7 19 456 175 3
    (by decide) prime_7 upper_7_456 lower_7_24

theorem upper_9_456 : Upper (oddPrimorial 9) 456 172 :=
  upper_step 8 23 456 172 0
    (by decide) prime_8 upper_8_456 (lower_trivial (oddPrimorial 8) 19)

theorem upper_10_456 : Upper (oddPrimorial 10) 456 172 :=
  upper_step 9 29 456 172 0
    (by decide) prime_9 upper_9_456 (lower_trivial (oddPrimorial 9) 15)

theorem upper_11_456 : Upper (oddPrimorial 11) 456 172 :=
  upper_step 10 31 456 172 0
    (by decide) prime_10 upper_10_456 (lower_trivial (oddPrimorial 10) 14)

theorem upper_12_456 : Upper (oddPrimorial 12) 456 172 :=
  upper_step 11 37 456 172 0
    (by decide) prime_11 upper_11_456 (lower_trivial (oddPrimorial 11) 12)

theorem upper_13_456 : Upper (oddPrimorial 13) 456 172 :=
  upper_step 12 41 456 172 0
    (by decide) prime_12 upper_12_456 (lower_trivial (oddPrimorial 12) 11)

theorem upper_14_456 : Upper (oddPrimorial 14) 456 172 :=
  upper_step 13 43 456 172 0
    (by decide) prime_13 upper_13_456 (lower_trivial (oddPrimorial 13) 10)

theorem upper_15_456 : Upper (oddPrimorial 15) 456 172 :=
  upper_step 14 47 456 172 0
    (by decide) prime_14 upper_14_456 (lower_trivial (oddPrimorial 14) 9)

theorem upper_16_456 : Upper (oddPrimorial 16) 456 172 :=
  upper_step 15 53 456 172 0
    (by decide) prime_15 upper_15_456 (lower_trivial (oddPrimorial 15) 8)

theorem upper_17_456 : Upper (oddPrimorial 17) 456 172 :=
  upper_step 16 59 456 172 0
    (by decide) prime_16 upper_16_456 (lower_trivial (oddPrimorial 16) 7)

theorem upper_18_456 : Upper (oddPrimorial 18) 456 172 :=
  upper_step 17 61 456 172 0
    (by decide) prime_17 upper_17_456 (lower_trivial (oddPrimorial 17) 7)

theorem upper_19_456 : Upper (oddPrimorial 19) 456 172 :=
  upper_step 18 67 456 172 0
    (by decide) prime_18 upper_18_456 (lower_trivial (oddPrimorial 18) 6)

theorem upper_20_456 : Upper (oddPrimorial 20) 456 172 :=
  upper_step 19 71 456 172 0
    (by decide) prime_19 upper_19_456 (lower_trivial (oddPrimorial 19) 6)

theorem upper_21_456 : Upper (oddPrimorial 21) 456 172 :=
  upper_step 20 73 456 172 0
    (by decide) prime_20 upper_20_456 (lower_trivial (oddPrimorial 20) 6)

theorem upper_22_456 : Upper (oddPrimorial 22) 456 172 :=
  upper_step 21 79 456 172 0
    (by decide) prime_21 upper_21_456 (lower_trivial (oddPrimorial 21) 5)

theorem upper_23_456 : Upper (oddPrimorial 23) 456 172 :=
  upper_step 22 83 456 172 0
    (by decide) prime_22 upper_22_456 (lower_trivial (oddPrimorial 22) 5)

theorem upper_24_456 : Upper (oddPrimorial 24) 456 172 :=
  upper_step 23 89 456 172 0
    (by decide) prime_23 upper_23_456 (lower_trivial (oddPrimorial 23) 5)

theorem upper_25_456 : Upper (oddPrimorial 25) 456 172 :=
  upper_step 24 97 456 172 0
    (by decide) prime_24 upper_24_456 (lower_trivial (oddPrimorial 24) 4)

theorem upper_26_456 : Upper (oddPrimorial 26) 456 172 :=
  upper_step 25 101 456 172 0
    (by decide) prime_25 upper_25_456 (lower_trivial (oddPrimorial 25) 4)

theorem upper_27_456 : Upper (oddPrimorial 27) 456 172 :=
  upper_step 26 103 456 172 0
    (by decide) prime_26 upper_26_456 (lower_trivial (oddPrimorial 26) 4)

theorem upper_28_456 : Upper (oddPrimorial 28) 456 172 :=
  upper_step 27 107 456 172 0
    (by decide) prime_27 upper_27_456 (lower_trivial (oddPrimorial 27) 4)

theorem upper_29_456 : Upper (oddPrimorial 29) 456 172 :=
  upper_step 28 109 456 172 0
    (by decide) prime_28 upper_28_456 (lower_trivial (oddPrimorial 28) 4)

theorem upper_30_456 : Upper (oddPrimorial 30) 456 172 :=
  upper_step 29 113 456 172 0
    (by decide) prime_29 upper_29_456 (lower_trivial (oddPrimorial 29) 4)

theorem upper_31_456 : Upper (oddPrimorial 31) 456 172 :=
  upper_step 30 127 456 172 0
    (by decide) prime_30 upper_30_456 (lower_trivial (oddPrimorial 30) 3)

theorem upper_32_456 : Upper (oddPrimorial 32) 456 172 :=
  upper_step 31 131 456 172 0
    (by decide) prime_31 upper_31_456 (lower_trivial (oddPrimorial 31) 3)

theorem upper_33_456 : Upper (oddPrimorial 33) 456 172 :=
  upper_step 32 137 456 172 0
    (by decide) prime_32 upper_32_456 (lower_trivial (oddPrimorial 32) 3)

theorem upper_34_456 : Upper (oddPrimorial 34) 456 172 :=
  upper_step 33 139 456 172 0
    (by decide) prime_33 upper_33_456 (lower_trivial (oddPrimorial 33) 3)

theorem upper_35_456 : Upper (oddPrimorial 35) 456 172 :=
  upper_step 34 149 456 172 0
    (by decide) prime_34 upper_34_456 (lower_trivial (oddPrimorial 34) 3)

theorem upper_36_456 : Upper (oddPrimorial 36) 456 172 :=
  upper_step 35 151 456 172 0
    (by decide) prime_35 upper_35_456 (lower_trivial (oddPrimorial 35) 3)

theorem upper_37_456 : Upper (oddPrimorial 37) 456 172 :=
  upper_step 36 157 456 172 0
    (by decide) prime_36 upper_36_456 (lower_trivial (oddPrimorial 36) 2)

theorem upper_38_456 : Upper (oddPrimorial 38) 456 172 :=
  upper_step 37 163 456 172 0
    (by decide) prime_37 upper_37_456 (lower_trivial (oddPrimorial 37) 2)

theorem upper_39_456 : Upper (oddPrimorial 39) 456 172 :=
  upper_step 38 167 456 172 0
    (by decide) prime_38 upper_38_456 (lower_trivial (oddPrimorial 38) 2)

theorem upper_40_456 : Upper (oddPrimorial 40) 456 172 :=
  upper_step 39 173 456 172 0
    (by decide) prime_39 upper_39_456 (lower_trivial (oddPrimorial 39) 2)

theorem upper_41_456 : Upper (oddPrimorial 41) 456 172 :=
  upper_step 40 179 456 172 0
    (by decide) prime_40 upper_40_456 (lower_trivial (oddPrimorial 40) 2)

theorem upper_42_456 : Upper (oddPrimorial 42) 456 172 :=
  upper_step 41 181 456 172 0
    (by decide) prime_41 upper_41_456 (lower_trivial (oddPrimorial 41) 2)

theorem upper_43_456 : Upper (oddPrimorial 43) 456 172 :=
  upper_step 42 191 456 172 0
    (by decide) prime_42 upper_42_456 (lower_trivial (oddPrimorial 42) 2)

theorem upper_44_456 : Upper (oddPrimorial 44) 456 172 :=
  upper_step 43 193 456 172 0
    (by decide) prime_43 upper_43_456 (lower_trivial (oddPrimorial 43) 2)

theorem upper_45_456 : Upper (oddPrimorial 45) 456 172 :=
  upper_step 44 197 456 172 0
    (by decide) prime_44 upper_44_456 (lower_trivial (oddPrimorial 44) 2)

theorem upper_46_456 : Upper (oddPrimorial 46) 456 172 :=
  upper_step 45 199 456 172 0
    (by decide) prime_45 upper_45_456 (lower_trivial (oddPrimorial 45) 2)

theorem upper_47_456 : Upper (oddPrimorial 47) 456 172 :=
  upper_step 46 211 456 172 0
    (by decide) prime_46 upper_46_456 (lower_trivial (oddPrimorial 46) 2)

theorem upper_48_456 : Upper (oddPrimorial 48) 456 172 :=
  upper_step 47 223 456 172 0
    (by decide) prime_47 upper_47_456 (lower_trivial (oddPrimorial 47) 2)

theorem upper_49_456 : Upper (oddPrimorial 49) 456 172 :=
  upper_step 48 227 456 172 0
    (by decide) prime_48 upper_48_456 (lower_trivial (oddPrimorial 48) 2)

theorem upper_50_456 : Upper (oddPrimorial 50) 456 172 :=
  upper_step 49 229 456 172 0
    (by decide) prime_49 upper_49_456 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_456 : Upper (oddPrimorial 51) 456 172 :=
  upper_step 50 233 456 172 0
    (by decide) prime_50 upper_50_456 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_456 : Upper (oddPrimorial 52) 456 172 :=
  upper_step 51 239 456 172 0
    (by decide) prime_51 upper_51_456 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_456 : Upper (oddPrimorial 53) 456 172 :=
  upper_step 52 241 456 172 0
    (by decide) prime_52 upper_52_456 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_456 : Upper (oddPrimorial 54) 456 172 :=
  upper_step 53 251 456 172 0
    (by decide) prime_53 upper_53_456 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_456 : Upper (oddPrimorial 55) 456 172 :=
  upper_step 54 257 456 172 0
    (by decide) prime_54 upper_54_456 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_456 : Upper (oddPrimorial 56) 456 172 :=
  upper_step 55 263 456 172 0
    (by decide) prime_55 upper_55_456 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_456 : Upper (oddPrimorial 57) 456 172 :=
  upper_step 56 269 456 172 0
    (by decide) prime_56 upper_56_456 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_456 : Upper (oddPrimorial 58) 456 172 :=
  upper_step 57 271 456 172 0
    (by decide) prime_57 upper_57_456 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_456 : Upper (oddPrimorial 59) 456 172 :=
  upper_step 58 277 456 172 0
    (by decide) prime_58 upper_58_456 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_456 : Upper (oddPrimorial 60) 456 172 :=
  upper_step 59 281 456 172 0
    (by decide) prime_59 upper_59_456 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_456 : Upper (oddPrimorial 61) 456 172 :=
  upper_step 60 283 456 172 0
    (by decide) prime_60 upper_60_456 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_456 : Upper (oddPrimorial 62) 456 172 :=
  upper_step 61 293 456 172 0
    (by decide) prime_61 upper_61_456 (lower_trivial (oddPrimorial 61) 1)

theorem upper_63_456 : Upper (oddPrimorial 63) 456 172 :=
  upper_step 62 307 456 172 0
    (by decide) prime_62 upper_62_456 (lower_trivial (oddPrimorial 62) 1)

theorem upper_64_456 : Upper (oddPrimorial 64) 456 172 :=
  upper_step 63 311 456 172 0
    (by decide) prime_63 upper_63_456 (lower_trivial (oddPrimorial 63) 1)

theorem upper_65_456 : Upper (oddPrimorial 65) 456 172 :=
  upper_step 64 313 456 172 0
    (by decide) prime_64 upper_64_456 (lower_trivial (oddPrimorial 64) 1)

theorem upper_66_456 : Upper (oddPrimorial 66) 456 172 :=
  upper_step 65 317 456 172 0
    (by decide) prime_65 upper_65_456 (lower_trivial (oddPrimorial 65) 1)

theorem upper_67_456 : Upper (oddPrimorial 67) 456 172 :=
  upper_step 66 331 456 172 0
    (by decide) prime_66 upper_66_456 (lower_trivial (oddPrimorial 66) 1)

theorem upper_68_456 : Upper (oddPrimorial 68) 456 172 :=
  upper_step 67 337 456 172 0
    (by decide) prime_67 upper_67_456 (lower_trivial (oddPrimorial 67) 1)

theorem upper_69_456 : Upper (oddPrimorial 69) 456 172 :=
  upper_step 68 347 456 172 0
    (by decide) prime_68 upper_68_456 (lower_trivial (oddPrimorial 68) 1)

theorem upper_70_456 : Upper (oddPrimorial 70) 456 172 :=
  upper_step 69 349 456 172 0
    (by decide) prime_69 upper_69_456 (lower_trivial (oddPrimorial 69) 1)

theorem upper_71_456 : Upper (oddPrimorial 71) 456 172 :=
  upper_step 70 353 456 172 0
    (by decide) prime_70 upper_70_456 (lower_trivial (oddPrimorial 70) 1)

theorem upper_72_456 : Upper (oddPrimorial 72) 456 172 :=
  upper_step 71 359 456 172 0
    (by decide) prime_71 upper_71_456 (lower_trivial (oddPrimorial 71) 1)

theorem upper_73_456 : Upper (oddPrimorial 73) 456 172 :=
  upper_step 72 367 456 172 0
    (by decide) prime_72 upper_72_456 (lower_trivial (oddPrimorial 72) 1)

theorem upper_74_456 : Upper (oddPrimorial 74) 456 172 :=
  upper_step 73 373 456 172 0
    (by decide) prime_73 upper_73_456 (lower_trivial (oddPrimorial 73) 1)

theorem upper_75_456 : Upper (oddPrimorial 75) 456 172 :=
  upper_step 74 379 456 172 0
    (by decide) prime_74 upper_74_456 (lower_trivial (oddPrimorial 74) 1)

theorem upper_76_456 : Upper (oddPrimorial 76) 456 172 :=
  upper_step 75 383 456 172 0
    (by decide) prime_75 upper_75_456 (lower_trivial (oddPrimorial 75) 1)

theorem upper_77_456 : Upper (oddPrimorial 77) 456 172 :=
  upper_step 76 389 456 172 0
    (by decide) prime_76 upper_76_456 (lower_trivial (oddPrimorial 76) 1)

theorem upper_78_456 : Upper (oddPrimorial 78) 456 172 :=
  upper_step 77 397 456 172 0
    (by decide) prime_77 upper_77_456 (lower_trivial (oddPrimorial 77) 1)

theorem upper_79_456 : Upper (oddPrimorial 79) 456 172 :=
  upper_step 78 401 456 172 0
    (by decide) prime_78 upper_78_456 (lower_trivial (oddPrimorial 78) 1)

theorem upper_80_456 : Upper (oddPrimorial 80) 456 172 :=
  upper_step 79 409 456 172 0
    (by decide) prime_79 upper_79_456 (lower_trivial (oddPrimorial 79) 1)

theorem upper_81_456 : Upper (oddPrimorial 81) 456 172 :=
  upper_step 80 419 456 172 0
    (by decide) prime_80 upper_80_456 (lower_trivial (oddPrimorial 80) 1)

theorem upper_82_456 : Upper (oddPrimorial 82) 456 172 :=
  upper_step 81 421 456 172 0
    (by decide) prime_81 upper_81_456 (lower_trivial (oddPrimorial 81) 1)

theorem upper_83_456 : Upper (oddPrimorial 83) 456 172 :=
  upper_step 82 431 456 172 0
    (by decide) prime_82 upper_82_456 (lower_trivial (oddPrimorial 82) 1)

theorem upper_84_456 : Upper (oddPrimorial 84) 456 172 :=
  upper_step 83 433 456 172 0
    (by decide) prime_83 upper_83_456 (lower_trivial (oddPrimorial 83) 1)

theorem upper_85_456 : Upper (oddPrimorial 85) 456 172 :=
  upper_step 84 439 456 172 0
    (by decide) prime_84 upper_84_456 (lower_trivial (oddPrimorial 84) 1)

theorem upper_86_456 : Upper (oddPrimorial 86) 456 172 :=
  upper_step 85 443 456 172 0
    (by decide) prime_85 upper_85_456 (lower_trivial (oddPrimorial 85) 1)

theorem upper_87_456 : Upper (oddPrimorial 87) 456 172 :=
  upper_step 86 449 456 172 0
    (by decide) prime_86 upper_86_456 (lower_trivial (oddPrimorial 86) 1)

theorem upper_4_505 : Upper (oddPrimorial 4) 505 232 :=
  upper_base 505 40 wheel_upper_85

theorem upper_5_505 : Upper (oddPrimorial 5) 505 213 :=
  upper_step 4 11 505 232 19
    (by decide) prime_4 upper_4_505 lower_4_45

theorem upper_6_505 : Upper (oddPrimorial 6) 505 200 :=
  upper_step 5 13 505 213 13
    (by decide) prime_5 upper_5_505 lower_5_38

theorem upper_7_505 : Upper (oddPrimorial 7) 505 192 :=
  upper_step 6 17 505 200 8
    (by decide) prime_6 upper_6_505 lower_6_29

theorem upper_8_505 : Upper (oddPrimorial 8) 505 188 :=
  upper_step 7 19 505 192 4
    (by decide) prime_7 upper_7_505 lower_7_26

theorem upper_9_505 : Upper (oddPrimorial 9) 505 188 :=
  upper_step 8 23 505 188 0
    (by decide) prime_8 upper_8_505 (lower_trivial (oddPrimorial 8) 21)

theorem upper_10_505 : Upper (oddPrimorial 10) 505 188 :=
  upper_step 9 29 505 188 0
    (by decide) prime_9 upper_9_505 (lower_trivial (oddPrimorial 9) 17)

theorem upper_11_505 : Upper (oddPrimorial 11) 505 188 :=
  upper_step 10 31 505 188 0
    (by decide) prime_10 upper_10_505 (lower_trivial (oddPrimorial 10) 16)

theorem upper_12_505 : Upper (oddPrimorial 12) 505 188 :=
  upper_step 11 37 505 188 0
    (by decide) prime_11 upper_11_505 (lower_trivial (oddPrimorial 11) 13)

theorem upper_13_505 : Upper (oddPrimorial 13) 505 188 :=
  upper_step 12 41 505 188 0
    (by decide) prime_12 upper_12_505 (lower_trivial (oddPrimorial 12) 12)

theorem upper_14_505 : Upper (oddPrimorial 14) 505 188 :=
  upper_step 13 43 505 188 0
    (by decide) prime_13 upper_13_505 (lower_trivial (oddPrimorial 13) 11)

theorem upper_15_505 : Upper (oddPrimorial 15) 505 188 :=
  upper_step 14 47 505 188 0
    (by decide) prime_14 upper_14_505 (lower_trivial (oddPrimorial 14) 10)

theorem upper_16_505 : Upper (oddPrimorial 16) 505 188 :=
  upper_step 15 53 505 188 0
    (by decide) prime_15 upper_15_505 (lower_trivial (oddPrimorial 15) 9)

theorem upper_17_505 : Upper (oddPrimorial 17) 505 188 :=
  upper_step 16 59 505 188 0
    (by decide) prime_16 upper_16_505 (lower_trivial (oddPrimorial 16) 8)

theorem upper_18_505 : Upper (oddPrimorial 18) 505 188 :=
  upper_step 17 61 505 188 0
    (by decide) prime_17 upper_17_505 (lower_trivial (oddPrimorial 17) 8)

theorem upper_19_505 : Upper (oddPrimorial 19) 505 188 :=
  upper_step 18 67 505 188 0
    (by decide) prime_18 upper_18_505 (lower_trivial (oddPrimorial 18) 7)

theorem upper_20_505 : Upper (oddPrimorial 20) 505 188 :=
  upper_step 19 71 505 188 0
    (by decide) prime_19 upper_19_505 (lower_trivial (oddPrimorial 19) 7)

theorem upper_21_505 : Upper (oddPrimorial 21) 505 188 :=
  upper_step 20 73 505 188 0
    (by decide) prime_20 upper_20_505 (lower_trivial (oddPrimorial 20) 6)

theorem upper_22_505 : Upper (oddPrimorial 22) 505 188 :=
  upper_step 21 79 505 188 0
    (by decide) prime_21 upper_21_505 (lower_trivial (oddPrimorial 21) 6)

theorem upper_23_505 : Upper (oddPrimorial 23) 505 188 :=
  upper_step 22 83 505 188 0
    (by decide) prime_22 upper_22_505 (lower_trivial (oddPrimorial 22) 6)

theorem upper_24_505 : Upper (oddPrimorial 24) 505 188 :=
  upper_step 23 89 505 188 0
    (by decide) prime_23 upper_23_505 (lower_trivial (oddPrimorial 23) 5)

theorem upper_25_505 : Upper (oddPrimorial 25) 505 188 :=
  upper_step 24 97 505 188 0
    (by decide) prime_24 upper_24_505 (lower_trivial (oddPrimorial 24) 5)

theorem upper_26_505 : Upper (oddPrimorial 26) 505 188 :=
  upper_step 25 101 505 188 0
    (by decide) prime_25 upper_25_505 (lower_trivial (oddPrimorial 25) 5)

theorem upper_27_505 : Upper (oddPrimorial 27) 505 188 :=
  upper_step 26 103 505 188 0
    (by decide) prime_26 upper_26_505 (lower_trivial (oddPrimorial 26) 4)

theorem upper_28_505 : Upper (oddPrimorial 28) 505 188 :=
  upper_step 27 107 505 188 0
    (by decide) prime_27 upper_27_505 (lower_trivial (oddPrimorial 27) 4)

theorem upper_29_505 : Upper (oddPrimorial 29) 505 188 :=
  upper_step 28 109 505 188 0
    (by decide) prime_28 upper_28_505 (lower_trivial (oddPrimorial 28) 4)

theorem upper_30_505 : Upper (oddPrimorial 30) 505 188 :=
  upper_step 29 113 505 188 0
    (by decide) prime_29 upper_29_505 (lower_trivial (oddPrimorial 29) 4)

theorem upper_31_505 : Upper (oddPrimorial 31) 505 188 :=
  upper_step 30 127 505 188 0
    (by decide) prime_30 upper_30_505 (lower_trivial (oddPrimorial 30) 3)

theorem upper_32_505 : Upper (oddPrimorial 32) 505 188 :=
  upper_step 31 131 505 188 0
    (by decide) prime_31 upper_31_505 (lower_trivial (oddPrimorial 31) 3)

theorem upper_33_505 : Upper (oddPrimorial 33) 505 188 :=
  upper_step 32 137 505 188 0
    (by decide) prime_32 upper_32_505 (lower_trivial (oddPrimorial 32) 3)

theorem upper_34_505 : Upper (oddPrimorial 34) 505 188 :=
  upper_step 33 139 505 188 0
    (by decide) prime_33 upper_33_505 (lower_trivial (oddPrimorial 33) 3)

theorem upper_35_505 : Upper (oddPrimorial 35) 505 188 :=
  upper_step 34 149 505 188 0
    (by decide) prime_34 upper_34_505 (lower_trivial (oddPrimorial 34) 3)

theorem upper_36_505 : Upper (oddPrimorial 36) 505 188 :=
  upper_step 35 151 505 188 0
    (by decide) prime_35 upper_35_505 (lower_trivial (oddPrimorial 35) 3)

theorem upper_37_505 : Upper (oddPrimorial 37) 505 188 :=
  upper_step 36 157 505 188 0
    (by decide) prime_36 upper_36_505 (lower_trivial (oddPrimorial 36) 3)

theorem upper_38_505 : Upper (oddPrimorial 38) 505 188 :=
  upper_step 37 163 505 188 0
    (by decide) prime_37 upper_37_505 (lower_trivial (oddPrimorial 37) 3)

theorem upper_39_505 : Upper (oddPrimorial 39) 505 188 :=
  upper_step 38 167 505 188 0
    (by decide) prime_38 upper_38_505 (lower_trivial (oddPrimorial 38) 3)

theorem upper_40_505 : Upper (oddPrimorial 40) 505 188 :=
  upper_step 39 173 505 188 0
    (by decide) prime_39 upper_39_505 (lower_trivial (oddPrimorial 39) 2)

theorem upper_41_505 : Upper (oddPrimorial 41) 505 188 :=
  upper_step 40 179 505 188 0
    (by decide) prime_40 upper_40_505 (lower_trivial (oddPrimorial 40) 2)

theorem upper_42_505 : Upper (oddPrimorial 42) 505 188 :=
  upper_step 41 181 505 188 0
    (by decide) prime_41 upper_41_505 (lower_trivial (oddPrimorial 41) 2)

theorem upper_43_505 : Upper (oddPrimorial 43) 505 188 :=
  upper_step 42 191 505 188 0
    (by decide) prime_42 upper_42_505 (lower_trivial (oddPrimorial 42) 2)

theorem upper_44_505 : Upper (oddPrimorial 44) 505 188 :=
  upper_step 43 193 505 188 0
    (by decide) prime_43 upper_43_505 (lower_trivial (oddPrimorial 43) 2)

theorem upper_45_505 : Upper (oddPrimorial 45) 505 188 :=
  upper_step 44 197 505 188 0
    (by decide) prime_44 upper_44_505 (lower_trivial (oddPrimorial 44) 2)

theorem upper_46_505 : Upper (oddPrimorial 46) 505 188 :=
  upper_step 45 199 505 188 0
    (by decide) prime_45 upper_45_505 (lower_trivial (oddPrimorial 45) 2)

theorem upper_47_505 : Upper (oddPrimorial 47) 505 188 :=
  upper_step 46 211 505 188 0
    (by decide) prime_46 upper_46_505 (lower_trivial (oddPrimorial 46) 2)

theorem upper_48_505 : Upper (oddPrimorial 48) 505 188 :=
  upper_step 47 223 505 188 0
    (by decide) prime_47 upper_47_505 (lower_trivial (oddPrimorial 47) 2)

theorem upper_49_505 : Upper (oddPrimorial 49) 505 188 :=
  upper_step 48 227 505 188 0
    (by decide) prime_48 upper_48_505 (lower_trivial (oddPrimorial 48) 2)

theorem upper_50_505 : Upper (oddPrimorial 50) 505 188 :=
  upper_step 49 229 505 188 0
    (by decide) prime_49 upper_49_505 (lower_trivial (oddPrimorial 49) 2)

theorem upper_51_505 : Upper (oddPrimorial 51) 505 188 :=
  upper_step 50 233 505 188 0
    (by decide) prime_50 upper_50_505 (lower_trivial (oddPrimorial 50) 2)

theorem upper_52_505 : Upper (oddPrimorial 52) 505 188 :=
  upper_step 51 239 505 188 0
    (by decide) prime_51 upper_51_505 (lower_trivial (oddPrimorial 51) 2)

theorem upper_53_505 : Upper (oddPrimorial 53) 505 188 :=
  upper_step 52 241 505 188 0
    (by decide) prime_52 upper_52_505 (lower_trivial (oddPrimorial 52) 2)

theorem upper_54_505 : Upper (oddPrimorial 54) 505 188 :=
  upper_step 53 251 505 188 0
    (by decide) prime_53 upper_53_505 (lower_trivial (oddPrimorial 53) 2)

theorem upper_55_505 : Upper (oddPrimorial 55) 505 188 :=
  upper_step 54 257 505 188 0
    (by decide) prime_54 upper_54_505 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_505 : Upper (oddPrimorial 56) 505 188 :=
  upper_step 55 263 505 188 0
    (by decide) prime_55 upper_55_505 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_505 : Upper (oddPrimorial 57) 505 188 :=
  upper_step 56 269 505 188 0
    (by decide) prime_56 upper_56_505 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_505 : Upper (oddPrimorial 58) 505 188 :=
  upper_step 57 271 505 188 0
    (by decide) prime_57 upper_57_505 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_505 : Upper (oddPrimorial 59) 505 188 :=
  upper_step 58 277 505 188 0
    (by decide) prime_58 upper_58_505 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_505 : Upper (oddPrimorial 60) 505 188 :=
  upper_step 59 281 505 188 0
    (by decide) prime_59 upper_59_505 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_505 : Upper (oddPrimorial 61) 505 188 :=
  upper_step 60 283 505 188 0
    (by decide) prime_60 upper_60_505 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_505 : Upper (oddPrimorial 62) 505 188 :=
  upper_step 61 293 505 188 0
    (by decide) prime_61 upper_61_505 (lower_trivial (oddPrimorial 61) 1)

theorem upper_63_505 : Upper (oddPrimorial 63) 505 188 :=
  upper_step 62 307 505 188 0
    (by decide) prime_62 upper_62_505 (lower_trivial (oddPrimorial 62) 1)

theorem upper_64_505 : Upper (oddPrimorial 64) 505 188 :=
  upper_step 63 311 505 188 0
    (by decide) prime_63 upper_63_505 (lower_trivial (oddPrimorial 63) 1)

theorem upper_65_505 : Upper (oddPrimorial 65) 505 188 :=
  upper_step 64 313 505 188 0
    (by decide) prime_64 upper_64_505 (lower_trivial (oddPrimorial 64) 1)

theorem upper_66_505 : Upper (oddPrimorial 66) 505 188 :=
  upper_step 65 317 505 188 0
    (by decide) prime_65 upper_65_505 (lower_trivial (oddPrimorial 65) 1)

theorem upper_67_505 : Upper (oddPrimorial 67) 505 188 :=
  upper_step 66 331 505 188 0
    (by decide) prime_66 upper_66_505 (lower_trivial (oddPrimorial 66) 1)

theorem upper_68_505 : Upper (oddPrimorial 68) 505 188 :=
  upper_step 67 337 505 188 0
    (by decide) prime_67 upper_67_505 (lower_trivial (oddPrimorial 67) 1)

theorem upper_69_505 : Upper (oddPrimorial 69) 505 188 :=
  upper_step 68 347 505 188 0
    (by decide) prime_68 upper_68_505 (lower_trivial (oddPrimorial 68) 1)

theorem upper_70_505 : Upper (oddPrimorial 70) 505 188 :=
  upper_step 69 349 505 188 0
    (by decide) prime_69 upper_69_505 (lower_trivial (oddPrimorial 69) 1)

theorem upper_71_505 : Upper (oddPrimorial 71) 505 188 :=
  upper_step 70 353 505 188 0
    (by decide) prime_70 upper_70_505 (lower_trivial (oddPrimorial 70) 1)

theorem upper_72_505 : Upper (oddPrimorial 72) 505 188 :=
  upper_step 71 359 505 188 0
    (by decide) prime_71 upper_71_505 (lower_trivial (oddPrimorial 71) 1)

theorem upper_73_505 : Upper (oddPrimorial 73) 505 188 :=
  upper_step 72 367 505 188 0
    (by decide) prime_72 upper_72_505 (lower_trivial (oddPrimorial 72) 1)

theorem upper_74_505 : Upper (oddPrimorial 74) 505 188 :=
  upper_step 73 373 505 188 0
    (by decide) prime_73 upper_73_505 (lower_trivial (oddPrimorial 73) 1)

theorem upper_75_505 : Upper (oddPrimorial 75) 505 188 :=
  upper_step 74 379 505 188 0
    (by decide) prime_74 upper_74_505 (lower_trivial (oddPrimorial 74) 1)

theorem upper_76_505 : Upper (oddPrimorial 76) 505 188 :=
  upper_step 75 383 505 188 0
    (by decide) prime_75 upper_75_505 (lower_trivial (oddPrimorial 75) 1)

theorem upper_77_505 : Upper (oddPrimorial 77) 505 188 :=
  upper_step 76 389 505 188 0
    (by decide) prime_76 upper_76_505 (lower_trivial (oddPrimorial 76) 1)

theorem upper_78_505 : Upper (oddPrimorial 78) 505 188 :=
  upper_step 77 397 505 188 0
    (by decide) prime_77 upper_77_505 (lower_trivial (oddPrimorial 77) 1)

theorem upper_79_505 : Upper (oddPrimorial 79) 505 188 :=
  upper_step 78 401 505 188 0
    (by decide) prime_78 upper_78_505 (lower_trivial (oddPrimorial 78) 1)

theorem upper_80_505 : Upper (oddPrimorial 80) 505 188 :=
  upper_step 79 409 505 188 0
    (by decide) prime_79 upper_79_505 (lower_trivial (oddPrimorial 79) 1)

theorem upper_81_505 : Upper (oddPrimorial 81) 505 188 :=
  upper_step 80 419 505 188 0
    (by decide) prime_80 upper_80_505 (lower_trivial (oddPrimorial 80) 1)

theorem upper_82_505 : Upper (oddPrimorial 82) 505 188 :=
  upper_step 81 421 505 188 0
    (by decide) prime_81 upper_81_505 (lower_trivial (oddPrimorial 81) 1)

theorem upper_83_505 : Upper (oddPrimorial 83) 505 188 :=
  upper_step 82 431 505 188 0
    (by decide) prime_82 upper_82_505 (lower_trivial (oddPrimorial 82) 1)

theorem upper_84_505 : Upper (oddPrimorial 84) 505 188 :=
  upper_step 83 433 505 188 0
    (by decide) prime_83 upper_83_505 (lower_trivial (oddPrimorial 83) 1)

theorem upper_85_505 : Upper (oddPrimorial 85) 505 188 :=
  upper_step 84 439 505 188 0
    (by decide) prime_84 upper_84_505 (lower_trivial (oddPrimorial 84) 1)

theorem upper_4_510 : Upper (oddPrimorial 4) 510 234 :=
  upper_base 510 42 wheel_upper_90

theorem upper_5_510 : Upper (oddPrimorial 5) 510 215 :=
  upper_step 4 11 510 234 19
    (by decide) prime_4 upper_4_510 lower_4_46

theorem upper_6_510 : Upper (oddPrimorial 6) 510 202 :=
  upper_step 5 13 510 215 13
    (by decide) prime_5 upper_5_510 lower_5_39

theorem upper_7_510 : Upper (oddPrimorial 7) 510 194 :=
  upper_step 6 17 510 202 8
    (by decide) prime_6 upper_6_510 lower_6_30

theorem upper_8_510 : Upper (oddPrimorial 8) 510 190 :=
  upper_step 7 19 510 194 4
    (by decide) prime_7 upper_7_510 lower_7_26

theorem upper_9_510 : Upper (oddPrimorial 9) 510 189 :=
  upper_step 8 23 510 190 1
    (by decide) prime_8 upper_8_510 lower_8_22

theorem upper_10_510 : Upper (oddPrimorial 10) 510 189 :=
  upper_step 9 29 510 189 0
    (by decide) prime_9 upper_9_510 (lower_trivial (oddPrimorial 9) 17)

theorem upper_11_510 : Upper (oddPrimorial 11) 510 189 :=
  upper_step 10 31 510 189 0
    (by decide) prime_10 upper_10_510 (lower_trivial (oddPrimorial 10) 16)

theorem upper_12_510 : Upper (oddPrimorial 12) 510 189 :=
  upper_step 11 37 510 189 0
    (by decide) prime_11 upper_11_510 (lower_trivial (oddPrimorial 11) 13)

theorem upper_13_510 : Upper (oddPrimorial 13) 510 189 :=
  upper_step 12 41 510 189 0
    (by decide) prime_12 upper_12_510 (lower_trivial (oddPrimorial 12) 12)

theorem upper_14_510 : Upper (oddPrimorial 14) 510 189 :=
  upper_step 13 43 510 189 0
    (by decide) prime_13 upper_13_510 (lower_trivial (oddPrimorial 13) 11)

theorem upper_15_510 : Upper (oddPrimorial 15) 510 189 :=
  upper_step 14 47 510 189 0
    (by decide) prime_14 upper_14_510 (lower_trivial (oddPrimorial 14) 10)

theorem upper_16_510 : Upper (oddPrimorial 16) 510 189 :=
  upper_step 15 53 510 189 0
    (by decide) prime_15 upper_15_510 (lower_trivial (oddPrimorial 15) 9)

theorem upper_17_510 : Upper (oddPrimorial 17) 510 189 :=
  upper_step 16 59 510 189 0
    (by decide) prime_16 upper_16_510 (lower_trivial (oddPrimorial 16) 8)

theorem upper_18_510 : Upper (oddPrimorial 18) 510 189 :=
  upper_step 17 61 510 189 0
    (by decide) prime_17 upper_17_510 (lower_trivial (oddPrimorial 17) 8)

theorem upper_19_510 : Upper (oddPrimorial 19) 510 189 :=
  upper_step 18 67 510 189 0
    (by decide) prime_18 upper_18_510 (lower_trivial (oddPrimorial 18) 7)

theorem upper_20_510 : Upper (oddPrimorial 20) 510 189 :=
  upper_step 19 71 510 189 0
    (by decide) prime_19 upper_19_510 (lower_trivial (oddPrimorial 19) 7)

theorem upper_21_510 : Upper (oddPrimorial 21) 510 189 :=
  upper_step 20 73 510 189 0
    (by decide) prime_20 upper_20_510 (lower_trivial (oddPrimorial 20) 6)

theorem upper_22_510 : Upper (oddPrimorial 22) 510 189 :=
  upper_step 21 79 510 189 0
    (by decide) prime_21 upper_21_510 (lower_trivial (oddPrimorial 21) 6)

theorem upper_23_510 : Upper (oddPrimorial 23) 510 189 :=
  upper_step 22 83 510 189 0
    (by decide) prime_22 upper_22_510 (lower_trivial (oddPrimorial 22) 6)

theorem upper_24_510 : Upper (oddPrimorial 24) 510 189 :=
  upper_step 23 89 510 189 0
    (by decide) prime_23 upper_23_510 (lower_trivial (oddPrimorial 23) 5)

theorem upper_25_510 : Upper (oddPrimorial 25) 510 189 :=
  upper_step 24 97 510 189 0
    (by decide) prime_24 upper_24_510 (lower_trivial (oddPrimorial 24) 5)

theorem upper_26_510 : Upper (oddPrimorial 26) 510 189 :=
  upper_step 25 101 510 189 0
    (by decide) prime_25 upper_25_510 (lower_trivial (oddPrimorial 25) 5)

theorem upper_27_510 : Upper (oddPrimorial 27) 510 189 :=
  upper_step 26 103 510 189 0
    (by decide) prime_26 upper_26_510 (lower_trivial (oddPrimorial 26) 4)

theorem upper_28_510 : Upper (oddPrimorial 28) 510 189 :=
  upper_step 27 107 510 189 0
    (by decide) prime_27 upper_27_510 (lower_trivial (oddPrimorial 27) 4)

theorem upper_29_510 : Upper (oddPrimorial 29) 510 189 :=
  upper_step 28 109 510 189 0
    (by decide) prime_28 upper_28_510 (lower_trivial (oddPrimorial 28) 4)

theorem upper_30_510 : Upper (oddPrimorial 30) 510 189 :=
  upper_step 29 113 510 189 0
    (by decide) prime_29 upper_29_510 (lower_trivial (oddPrimorial 29) 4)

theorem upper_31_510 : Upper (oddPrimorial 31) 510 189 :=
  upper_step 30 127 510 189 0
    (by decide) prime_30 upper_30_510 (lower_trivial (oddPrimorial 30) 4)

theorem upper_32_510 : Upper (oddPrimorial 32) 510 189 :=
  upper_step 31 131 510 189 0
    (by decide) prime_31 upper_31_510 (lower_trivial (oddPrimorial 31) 3)

theorem upper_33_510 : Upper (oddPrimorial 33) 510 189 :=
  upper_step 32 137 510 189 0
    (by decide) prime_32 upper_32_510 (lower_trivial (oddPrimorial 32) 3)

theorem upper_34_510 : Upper (oddPrimorial 34) 510 189 :=
  upper_step 33 139 510 189 0
    (by decide) prime_33 upper_33_510 (lower_trivial (oddPrimorial 33) 3)

theorem upper_35_510 : Upper (oddPrimorial 35) 510 189 :=
  upper_step 34 149 510 189 0
    (by decide) prime_34 upper_34_510 (lower_trivial (oddPrimorial 34) 3)

theorem upper_36_510 : Upper (oddPrimorial 36) 510 189 :=
  upper_step 35 151 510 189 0
    (by decide) prime_35 upper_35_510 (lower_trivial (oddPrimorial 35) 3)

theorem upper_37_510 : Upper (oddPrimorial 37) 510 189 :=
  upper_step 36 157 510 189 0
    (by decide) prime_36 upper_36_510 (lower_trivial (oddPrimorial 36) 3)

theorem upper_38_510 : Upper (oddPrimorial 38) 510 189 :=
  upper_step 37 163 510 189 0
    (by decide) prime_37 upper_37_510 (lower_trivial (oddPrimorial 37) 3)

theorem upper_39_510 : Upper (oddPrimorial 39) 510 189 :=
  upper_step 38 167 510 189 0
    (by decide) prime_38 upper_38_510 (lower_trivial (oddPrimorial 38) 3)

theorem upper_40_510 : Upper (oddPrimorial 40) 510 189 :=
  upper_step 39 173 510 189 0
    (by decide) prime_39 upper_39_510 (lower_trivial (oddPrimorial 39) 2)

theorem upper_41_510 : Upper (oddPrimorial 41) 510 189 :=
  upper_step 40 179 510 189 0
    (by decide) prime_40 upper_40_510 (lower_trivial (oddPrimorial 40) 2)

theorem upper_42_510 : Upper (oddPrimorial 42) 510 189 :=
  upper_step 41 181 510 189 0
    (by decide) prime_41 upper_41_510 (lower_trivial (oddPrimorial 41) 2)

theorem upper_43_510 : Upper (oddPrimorial 43) 510 189 :=
  upper_step 42 191 510 189 0
    (by decide) prime_42 upper_42_510 (lower_trivial (oddPrimorial 42) 2)

theorem upper_44_510 : Upper (oddPrimorial 44) 510 189 :=
  upper_step 43 193 510 189 0
    (by decide) prime_43 upper_43_510 (lower_trivial (oddPrimorial 43) 2)

theorem upper_45_510 : Upper (oddPrimorial 45) 510 189 :=
  upper_step 44 197 510 189 0
    (by decide) prime_44 upper_44_510 (lower_trivial (oddPrimorial 44) 2)

theorem upper_46_510 : Upper (oddPrimorial 46) 510 189 :=
  upper_step 45 199 510 189 0
    (by decide) prime_45 upper_45_510 (lower_trivial (oddPrimorial 45) 2)

theorem upper_47_510 : Upper (oddPrimorial 47) 510 189 :=
  upper_step 46 211 510 189 0
    (by decide) prime_46 upper_46_510 (lower_trivial (oddPrimorial 46) 2)

theorem upper_48_510 : Upper (oddPrimorial 48) 510 189 :=
  upper_step 47 223 510 189 0
    (by decide) prime_47 upper_47_510 (lower_trivial (oddPrimorial 47) 2)

theorem upper_49_510 : Upper (oddPrimorial 49) 510 189 :=
  upper_step 48 227 510 189 0
    (by decide) prime_48 upper_48_510 (lower_trivial (oddPrimorial 48) 2)

theorem upper_50_510 : Upper (oddPrimorial 50) 510 189 :=
  upper_step 49 229 510 189 0
    (by decide) prime_49 upper_49_510 (lower_trivial (oddPrimorial 49) 2)

theorem upper_51_510 : Upper (oddPrimorial 51) 510 189 :=
  upper_step 50 233 510 189 0
    (by decide) prime_50 upper_50_510 (lower_trivial (oddPrimorial 50) 2)

theorem upper_52_510 : Upper (oddPrimorial 52) 510 189 :=
  upper_step 51 239 510 189 0
    (by decide) prime_51 upper_51_510 (lower_trivial (oddPrimorial 51) 2)

theorem upper_53_510 : Upper (oddPrimorial 53) 510 189 :=
  upper_step 52 241 510 189 0
    (by decide) prime_52 upper_52_510 (lower_trivial (oddPrimorial 52) 2)

theorem upper_54_510 : Upper (oddPrimorial 54) 510 189 :=
  upper_step 53 251 510 189 0
    (by decide) prime_53 upper_53_510 (lower_trivial (oddPrimorial 53) 2)

theorem upper_55_510 : Upper (oddPrimorial 55) 510 189 :=
  upper_step 54 257 510 189 0
    (by decide) prime_54 upper_54_510 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_510 : Upper (oddPrimorial 56) 510 189 :=
  upper_step 55 263 510 189 0
    (by decide) prime_55 upper_55_510 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_510 : Upper (oddPrimorial 57) 510 189 :=
  upper_step 56 269 510 189 0
    (by decide) prime_56 upper_56_510 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_510 : Upper (oddPrimorial 58) 510 189 :=
  upper_step 57 271 510 189 0
    (by decide) prime_57 upper_57_510 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_510 : Upper (oddPrimorial 59) 510 189 :=
  upper_step 58 277 510 189 0
    (by decide) prime_58 upper_58_510 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_510 : Upper (oddPrimorial 60) 510 189 :=
  upper_step 59 281 510 189 0
    (by decide) prime_59 upper_59_510 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_510 : Upper (oddPrimorial 61) 510 189 :=
  upper_step 60 283 510 189 0
    (by decide) prime_60 upper_60_510 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_510 : Upper (oddPrimorial 62) 510 189 :=
  upper_step 61 293 510 189 0
    (by decide) prime_61 upper_61_510 (lower_trivial (oddPrimorial 61) 1)

theorem upper_63_510 : Upper (oddPrimorial 63) 510 189 :=
  upper_step 62 307 510 189 0
    (by decide) prime_62 upper_62_510 (lower_trivial (oddPrimorial 62) 1)

theorem upper_64_510 : Upper (oddPrimorial 64) 510 189 :=
  upper_step 63 311 510 189 0
    (by decide) prime_63 upper_63_510 (lower_trivial (oddPrimorial 63) 1)

theorem upper_65_510 : Upper (oddPrimorial 65) 510 189 :=
  upper_step 64 313 510 189 0
    (by decide) prime_64 upper_64_510 (lower_trivial (oddPrimorial 64) 1)

theorem upper_66_510 : Upper (oddPrimorial 66) 510 189 :=
  upper_step 65 317 510 189 0
    (by decide) prime_65 upper_65_510 (lower_trivial (oddPrimorial 65) 1)

theorem upper_67_510 : Upper (oddPrimorial 67) 510 189 :=
  upper_step 66 331 510 189 0
    (by decide) prime_66 upper_66_510 (lower_trivial (oddPrimorial 66) 1)

theorem upper_68_510 : Upper (oddPrimorial 68) 510 189 :=
  upper_step 67 337 510 189 0
    (by decide) prime_67 upper_67_510 (lower_trivial (oddPrimorial 67) 1)

theorem upper_69_510 : Upper (oddPrimorial 69) 510 189 :=
  upper_step 68 347 510 189 0
    (by decide) prime_68 upper_68_510 (lower_trivial (oddPrimorial 68) 1)

theorem upper_70_510 : Upper (oddPrimorial 70) 510 189 :=
  upper_step 69 349 510 189 0
    (by decide) prime_69 upper_69_510 (lower_trivial (oddPrimorial 69) 1)

theorem upper_71_510 : Upper (oddPrimorial 71) 510 189 :=
  upper_step 70 353 510 189 0
    (by decide) prime_70 upper_70_510 (lower_trivial (oddPrimorial 70) 1)

theorem upper_72_510 : Upper (oddPrimorial 72) 510 189 :=
  upper_step 71 359 510 189 0
    (by decide) prime_71 upper_71_510 (lower_trivial (oddPrimorial 71) 1)

theorem upper_73_510 : Upper (oddPrimorial 73) 510 189 :=
  upper_step 72 367 510 189 0
    (by decide) prime_72 upper_72_510 (lower_trivial (oddPrimorial 72) 1)

theorem upper_74_510 : Upper (oddPrimorial 74) 510 189 :=
  upper_step 73 373 510 189 0
    (by decide) prime_73 upper_73_510 (lower_trivial (oddPrimorial 73) 1)

theorem upper_75_510 : Upper (oddPrimorial 75) 510 189 :=
  upper_step 74 379 510 189 0
    (by decide) prime_74 upper_74_510 (lower_trivial (oddPrimorial 74) 1)

theorem upper_76_510 : Upper (oddPrimorial 76) 510 189 :=
  upper_step 75 383 510 189 0
    (by decide) prime_75 upper_75_510 (lower_trivial (oddPrimorial 75) 1)

theorem upper_77_510 : Upper (oddPrimorial 77) 510 189 :=
  upper_step 76 389 510 189 0
    (by decide) prime_76 upper_76_510 (lower_trivial (oddPrimorial 76) 1)

theorem upper_78_510 : Upper (oddPrimorial 78) 510 189 :=
  upper_step 77 397 510 189 0
    (by decide) prime_77 upper_77_510 (lower_trivial (oddPrimorial 77) 1)

theorem upper_79_510 : Upper (oddPrimorial 79) 510 189 :=
  upper_step 78 401 510 189 0
    (by decide) prime_78 upper_78_510 (lower_trivial (oddPrimorial 78) 1)

theorem upper_80_510 : Upper (oddPrimorial 80) 510 189 :=
  upper_step 79 409 510 189 0
    (by decide) prime_79 upper_79_510 (lower_trivial (oddPrimorial 79) 1)

theorem upper_81_510 : Upper (oddPrimorial 81) 510 189 :=
  upper_step 80 419 510 189 0
    (by decide) prime_80 upper_80_510 (lower_trivial (oddPrimorial 80) 1)

theorem upper_82_510 : Upper (oddPrimorial 82) 510 189 :=
  upper_step 81 421 510 189 0
    (by decide) prime_81 upper_81_510 (lower_trivial (oddPrimorial 81) 1)

theorem upper_83_510 : Upper (oddPrimorial 83) 510 189 :=
  upper_step 82 431 510 189 0
    (by decide) prime_82 upper_82_510 (lower_trivial (oddPrimorial 82) 1)

theorem upper_84_510 : Upper (oddPrimorial 84) 510 189 :=
  upper_step 83 433 510 189 0
    (by decide) prime_83 upper_83_510 (lower_trivial (oddPrimorial 83) 1)

theorem upper_4_414 : Upper (oddPrimorial 4) 414 191 :=
  upper_base 414 47 wheel_upper_99

theorem upper_5_414 : Upper (oddPrimorial 5) 414 176 :=
  upper_step 4 11 414 191 15
    (by decide) prime_4 upper_4_414 lower_4_37

theorem upper_6_414 : Upper (oddPrimorial 6) 414 166 :=
  upper_step 5 13 414 176 10
    (by decide) prime_5 upper_5_414 lower_5_31

theorem upper_7_414 : Upper (oddPrimorial 7) 414 161 :=
  upper_step 6 17 414 166 5
    (by decide) prime_6 upper_6_414 lower_6_24

theorem upper_8_414 : Upper (oddPrimorial 8) 414 159 :=
  upper_step 7 19 414 161 2
    (by decide) prime_7 upper_7_414 lower_7_21

theorem upper_9_414 : Upper (oddPrimorial 9) 414 159 :=
  upper_step 8 23 414 159 0
    (by decide) prime_8 upper_8_414 (lower_trivial (oddPrimorial 8) 18)

theorem upper_10_414 : Upper (oddPrimorial 10) 414 159 :=
  upper_step 9 29 414 159 0
    (by decide) prime_9 upper_9_414 (lower_trivial (oddPrimorial 9) 14)

theorem upper_11_414 : Upper (oddPrimorial 11) 414 159 :=
  upper_step 10 31 414 159 0
    (by decide) prime_10 upper_10_414 (lower_trivial (oddPrimorial 10) 13)

theorem upper_12_414 : Upper (oddPrimorial 12) 414 159 :=
  upper_step 11 37 414 159 0
    (by decide) prime_11 upper_11_414 (lower_trivial (oddPrimorial 11) 11)

theorem upper_13_414 : Upper (oddPrimorial 13) 414 159 :=
  upper_step 12 41 414 159 0
    (by decide) prime_12 upper_12_414 (lower_trivial (oddPrimorial 12) 10)

theorem upper_14_414 : Upper (oddPrimorial 14) 414 159 :=
  upper_step 13 43 414 159 0
    (by decide) prime_13 upper_13_414 (lower_trivial (oddPrimorial 13) 9)

theorem upper_15_414 : Upper (oddPrimorial 15) 414 159 :=
  upper_step 14 47 414 159 0
    (by decide) prime_14 upper_14_414 (lower_trivial (oddPrimorial 14) 8)

theorem upper_16_414 : Upper (oddPrimorial 16) 414 159 :=
  upper_step 15 53 414 159 0
    (by decide) prime_15 upper_15_414 (lower_trivial (oddPrimorial 15) 7)

theorem upper_17_414 : Upper (oddPrimorial 17) 414 159 :=
  upper_step 16 59 414 159 0
    (by decide) prime_16 upper_16_414 (lower_trivial (oddPrimorial 16) 7)

theorem upper_18_414 : Upper (oddPrimorial 18) 414 159 :=
  upper_step 17 61 414 159 0
    (by decide) prime_17 upper_17_414 (lower_trivial (oddPrimorial 17) 6)

theorem upper_19_414 : Upper (oddPrimorial 19) 414 159 :=
  upper_step 18 67 414 159 0
    (by decide) prime_18 upper_18_414 (lower_trivial (oddPrimorial 18) 6)

theorem upper_20_414 : Upper (oddPrimorial 20) 414 159 :=
  upper_step 19 71 414 159 0
    (by decide) prime_19 upper_19_414 (lower_trivial (oddPrimorial 19) 5)

theorem upper_21_414 : Upper (oddPrimorial 21) 414 159 :=
  upper_step 20 73 414 159 0
    (by decide) prime_20 upper_20_414 (lower_trivial (oddPrimorial 20) 5)

theorem upper_22_414 : Upper (oddPrimorial 22) 414 159 :=
  upper_step 21 79 414 159 0
    (by decide) prime_21 upper_21_414 (lower_trivial (oddPrimorial 21) 5)

theorem upper_23_414 : Upper (oddPrimorial 23) 414 159 :=
  upper_step 22 83 414 159 0
    (by decide) prime_22 upper_22_414 (lower_trivial (oddPrimorial 22) 4)

theorem upper_24_414 : Upper (oddPrimorial 24) 414 159 :=
  upper_step 23 89 414 159 0
    (by decide) prime_23 upper_23_414 (lower_trivial (oddPrimorial 23) 4)

theorem upper_25_414 : Upper (oddPrimorial 25) 414 159 :=
  upper_step 24 97 414 159 0
    (by decide) prime_24 upper_24_414 (lower_trivial (oddPrimorial 24) 4)

theorem upper_26_414 : Upper (oddPrimorial 26) 414 159 :=
  upper_step 25 101 414 159 0
    (by decide) prime_25 upper_25_414 (lower_trivial (oddPrimorial 25) 4)

theorem upper_27_414 : Upper (oddPrimorial 27) 414 159 :=
  upper_step 26 103 414 159 0
    (by decide) prime_26 upper_26_414 (lower_trivial (oddPrimorial 26) 4)

theorem upper_28_414 : Upper (oddPrimorial 28) 414 159 :=
  upper_step 27 107 414 159 0
    (by decide) prime_27 upper_27_414 (lower_trivial (oddPrimorial 27) 3)

theorem upper_29_414 : Upper (oddPrimorial 29) 414 159 :=
  upper_step 28 109 414 159 0
    (by decide) prime_28 upper_28_414 (lower_trivial (oddPrimorial 28) 3)

theorem upper_30_414 : Upper (oddPrimorial 30) 414 159 :=
  upper_step 29 113 414 159 0
    (by decide) prime_29 upper_29_414 (lower_trivial (oddPrimorial 29) 3)

theorem upper_31_414 : Upper (oddPrimorial 31) 414 159 :=
  upper_step 30 127 414 159 0
    (by decide) prime_30 upper_30_414 (lower_trivial (oddPrimorial 30) 3)

theorem upper_32_414 : Upper (oddPrimorial 32) 414 159 :=
  upper_step 31 131 414 159 0
    (by decide) prime_31 upper_31_414 (lower_trivial (oddPrimorial 31) 3)

theorem upper_33_414 : Upper (oddPrimorial 33) 414 159 :=
  upper_step 32 137 414 159 0
    (by decide) prime_32 upper_32_414 (lower_trivial (oddPrimorial 32) 3)

theorem upper_34_414 : Upper (oddPrimorial 34) 414 159 :=
  upper_step 33 139 414 159 0
    (by decide) prime_33 upper_33_414 (lower_trivial (oddPrimorial 33) 2)

theorem upper_35_414 : Upper (oddPrimorial 35) 414 159 :=
  upper_step 34 149 414 159 0
    (by decide) prime_34 upper_34_414 (lower_trivial (oddPrimorial 34) 2)

theorem upper_36_414 : Upper (oddPrimorial 36) 414 159 :=
  upper_step 35 151 414 159 0
    (by decide) prime_35 upper_35_414 (lower_trivial (oddPrimorial 35) 2)

theorem upper_37_414 : Upper (oddPrimorial 37) 414 159 :=
  upper_step 36 157 414 159 0
    (by decide) prime_36 upper_36_414 (lower_trivial (oddPrimorial 36) 2)

theorem upper_38_414 : Upper (oddPrimorial 38) 414 159 :=
  upper_step 37 163 414 159 0
    (by decide) prime_37 upper_37_414 (lower_trivial (oddPrimorial 37) 2)

theorem upper_39_414 : Upper (oddPrimorial 39) 414 159 :=
  upper_step 38 167 414 159 0
    (by decide) prime_38 upper_38_414 (lower_trivial (oddPrimorial 38) 2)

theorem upper_40_414 : Upper (oddPrimorial 40) 414 159 :=
  upper_step 39 173 414 159 0
    (by decide) prime_39 upper_39_414 (lower_trivial (oddPrimorial 39) 2)

theorem upper_41_414 : Upper (oddPrimorial 41) 414 159 :=
  upper_step 40 179 414 159 0
    (by decide) prime_40 upper_40_414 (lower_trivial (oddPrimorial 40) 2)

theorem upper_42_414 : Upper (oddPrimorial 42) 414 159 :=
  upper_step 41 181 414 159 0
    (by decide) prime_41 upper_41_414 (lower_trivial (oddPrimorial 41) 2)

theorem upper_43_414 : Upper (oddPrimorial 43) 414 159 :=
  upper_step 42 191 414 159 0
    (by decide) prime_42 upper_42_414 (lower_trivial (oddPrimorial 42) 2)

theorem upper_44_414 : Upper (oddPrimorial 44) 414 159 :=
  upper_step 43 193 414 159 0
    (by decide) prime_43 upper_43_414 (lower_trivial (oddPrimorial 43) 2)

theorem upper_45_414 : Upper (oddPrimorial 45) 414 159 :=
  upper_step 44 197 414 159 0
    (by decide) prime_44 upper_44_414 (lower_trivial (oddPrimorial 44) 2)

theorem upper_46_414 : Upper (oddPrimorial 46) 414 159 :=
  upper_step 45 199 414 159 0
    (by decide) prime_45 upper_45_414 (lower_trivial (oddPrimorial 45) 2)

theorem upper_47_414 : Upper (oddPrimorial 47) 414 159 :=
  upper_step 46 211 414 159 0
    (by decide) prime_46 upper_46_414 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_414 : Upper (oddPrimorial 48) 414 159 :=
  upper_step 47 223 414 159 0
    (by decide) prime_47 upper_47_414 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_414 : Upper (oddPrimorial 49) 414 159 :=
  upper_step 48 227 414 159 0
    (by decide) prime_48 upper_48_414 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_414 : Upper (oddPrimorial 50) 414 159 :=
  upper_step 49 229 414 159 0
    (by decide) prime_49 upper_49_414 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_414 : Upper (oddPrimorial 51) 414 159 :=
  upper_step 50 233 414 159 0
    (by decide) prime_50 upper_50_414 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_414 : Upper (oddPrimorial 52) 414 159 :=
  upper_step 51 239 414 159 0
    (by decide) prime_51 upper_51_414 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_414 : Upper (oddPrimorial 53) 414 159 :=
  upper_step 52 241 414 159 0
    (by decide) prime_52 upper_52_414 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_414 : Upper (oddPrimorial 54) 414 159 :=
  upper_step 53 251 414 159 0
    (by decide) prime_53 upper_53_414 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_414 : Upper (oddPrimorial 55) 414 159 :=
  upper_step 54 257 414 159 0
    (by decide) prime_54 upper_54_414 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_414 : Upper (oddPrimorial 56) 414 159 :=
  upper_step 55 263 414 159 0
    (by decide) prime_55 upper_55_414 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_414 : Upper (oddPrimorial 57) 414 159 :=
  upper_step 56 269 414 159 0
    (by decide) prime_56 upper_56_414 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_414 : Upper (oddPrimorial 58) 414 159 :=
  upper_step 57 271 414 159 0
    (by decide) prime_57 upper_57_414 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_414 : Upper (oddPrimorial 59) 414 159 :=
  upper_step 58 277 414 159 0
    (by decide) prime_58 upper_58_414 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_414 : Upper (oddPrimorial 60) 414 159 :=
  upper_step 59 281 414 159 0
    (by decide) prime_59 upper_59_414 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_414 : Upper (oddPrimorial 61) 414 159 :=
  upper_step 60 283 414 159 0
    (by decide) prime_60 upper_60_414 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_414 : Upper (oddPrimorial 62) 414 159 :=
  upper_step 61 293 414 159 0
    (by decide) prime_61 upper_61_414 (lower_trivial (oddPrimorial 61) 1)

theorem upper_63_414 : Upper (oddPrimorial 63) 414 159 :=
  upper_step 62 307 414 159 0
    (by decide) prime_62 upper_62_414 (lower_trivial (oddPrimorial 62) 1)

theorem upper_64_414 : Upper (oddPrimorial 64) 414 159 :=
  upper_step 63 311 414 159 0
    (by decide) prime_63 upper_63_414 (lower_trivial (oddPrimorial 63) 1)

theorem upper_65_414 : Upper (oddPrimorial 65) 414 159 :=
  upper_step 64 313 414 159 0
    (by decide) prime_64 upper_64_414 (lower_trivial (oddPrimorial 64) 1)

theorem upper_66_414 : Upper (oddPrimorial 66) 414 159 :=
  upper_step 65 317 414 159 0
    (by decide) prime_65 upper_65_414 (lower_trivial (oddPrimorial 65) 1)

theorem upper_67_414 : Upper (oddPrimorial 67) 414 159 :=
  upper_step 66 331 414 159 0
    (by decide) prime_66 upper_66_414 (lower_trivial (oddPrimorial 66) 1)

theorem upper_68_414 : Upper (oddPrimorial 68) 414 159 :=
  upper_step 67 337 414 159 0
    (by decide) prime_67 upper_67_414 (lower_trivial (oddPrimorial 67) 1)

theorem upper_69_414 : Upper (oddPrimorial 69) 414 159 :=
  upper_step 68 347 414 159 0
    (by decide) prime_68 upper_68_414 (lower_trivial (oddPrimorial 68) 1)

theorem upper_70_414 : Upper (oddPrimorial 70) 414 159 :=
  upper_step 69 349 414 159 0
    (by decide) prime_69 upper_69_414 (lower_trivial (oddPrimorial 69) 1)

theorem upper_71_414 : Upper (oddPrimorial 71) 414 159 :=
  upper_step 70 353 414 159 0
    (by decide) prime_70 upper_70_414 (lower_trivial (oddPrimorial 70) 1)

theorem upper_72_414 : Upper (oddPrimorial 72) 414 159 :=
  upper_step 71 359 414 159 0
    (by decide) prime_71 upper_71_414 (lower_trivial (oddPrimorial 71) 1)

theorem upper_73_414 : Upper (oddPrimorial 73) 414 159 :=
  upper_step 72 367 414 159 0
    (by decide) prime_72 upper_72_414 (lower_trivial (oddPrimorial 72) 1)

theorem upper_74_414 : Upper (oddPrimorial 74) 414 159 :=
  upper_step 73 373 414 159 0
    (by decide) prime_73 upper_73_414 (lower_trivial (oddPrimorial 73) 1)

theorem upper_75_414 : Upper (oddPrimorial 75) 414 159 :=
  upper_step 74 379 414 159 0
    (by decide) prime_74 upper_74_414 (lower_trivial (oddPrimorial 74) 1)

theorem upper_76_414 : Upper (oddPrimorial 76) 414 159 :=
  upper_step 75 383 414 159 0
    (by decide) prime_75 upper_75_414 (lower_trivial (oddPrimorial 75) 1)

theorem upper_77_414 : Upper (oddPrimorial 77) 414 159 :=
  upper_step 76 389 414 159 0
    (by decide) prime_76 upper_76_414 (lower_trivial (oddPrimorial 76) 1)

theorem upper_78_414 : Upper (oddPrimorial 78) 414 159 :=
  upper_step 77 397 414 159 0
    (by decide) prime_77 upper_77_414 (lower_trivial (oddPrimorial 77) 1)

theorem upper_79_414 : Upper (oddPrimorial 79) 414 159 :=
  upper_step 78 401 414 159 0
    (by decide) prime_78 upper_78_414 (lower_trivial (oddPrimorial 78) 1)

theorem upper_80_414 : Upper (oddPrimorial 80) 414 159 :=
  upper_step 79 409 414 159 0
    (by decide) prime_79 upper_79_414 (lower_trivial (oddPrimorial 79) 1)

theorem upper_4_402 : Upper (oddPrimorial 4) 402 185 :=
  upper_base 402 41 wheel_upper_87

theorem upper_5_402 : Upper (oddPrimorial 5) 402 170 :=
  upper_step 4 11 402 185 15
    (by decide) prime_4 upper_4_402 lower_4_36

theorem upper_6_402 : Upper (oddPrimorial 6) 402 160 :=
  upper_step 5 13 402 170 10
    (by decide) prime_5 upper_5_402 lower_5_30

theorem upper_7_402 : Upper (oddPrimorial 7) 402 155 :=
  upper_step 6 17 402 160 5
    (by decide) prime_6 upper_6_402 lower_6_23

theorem upper_8_402 : Upper (oddPrimorial 8) 402 153 :=
  upper_step 7 19 402 155 2
    (by decide) prime_7 upper_7_402 lower_7_21

theorem upper_9_402 : Upper (oddPrimorial 9) 402 153 :=
  upper_step 8 23 402 153 0
    (by decide) prime_8 upper_8_402 (lower_trivial (oddPrimorial 8) 17)

theorem upper_10_402 : Upper (oddPrimorial 10) 402 153 :=
  upper_step 9 29 402 153 0
    (by decide) prime_9 upper_9_402 (lower_trivial (oddPrimorial 9) 13)

theorem upper_11_402 : Upper (oddPrimorial 11) 402 153 :=
  upper_step 10 31 402 153 0
    (by decide) prime_10 upper_10_402 (lower_trivial (oddPrimorial 10) 12)

theorem upper_12_402 : Upper (oddPrimorial 12) 402 153 :=
  upper_step 11 37 402 153 0
    (by decide) prime_11 upper_11_402 (lower_trivial (oddPrimorial 11) 10)

theorem upper_13_402 : Upper (oddPrimorial 13) 402 153 :=
  upper_step 12 41 402 153 0
    (by decide) prime_12 upper_12_402 (lower_trivial (oddPrimorial 12) 9)

theorem upper_14_402 : Upper (oddPrimorial 14) 402 153 :=
  upper_step 13 43 402 153 0
    (by decide) prime_13 upper_13_402 (lower_trivial (oddPrimorial 13) 9)

theorem upper_15_402 : Upper (oddPrimorial 15) 402 153 :=
  upper_step 14 47 402 153 0
    (by decide) prime_14 upper_14_402 (lower_trivial (oddPrimorial 14) 8)

theorem upper_16_402 : Upper (oddPrimorial 16) 402 153 :=
  upper_step 15 53 402 153 0
    (by decide) prime_15 upper_15_402 (lower_trivial (oddPrimorial 15) 7)

theorem upper_17_402 : Upper (oddPrimorial 17) 402 153 :=
  upper_step 16 59 402 153 0
    (by decide) prime_16 upper_16_402 (lower_trivial (oddPrimorial 16) 6)

theorem upper_18_402 : Upper (oddPrimorial 18) 402 153 :=
  upper_step 17 61 402 153 0
    (by decide) prime_17 upper_17_402 (lower_trivial (oddPrimorial 17) 6)

theorem upper_19_402 : Upper (oddPrimorial 19) 402 153 :=
  upper_step 18 67 402 153 0
    (by decide) prime_18 upper_18_402 (lower_trivial (oddPrimorial 18) 6)

theorem upper_20_402 : Upper (oddPrimorial 20) 402 153 :=
  upper_step 19 71 402 153 0
    (by decide) prime_19 upper_19_402 (lower_trivial (oddPrimorial 19) 5)

theorem upper_21_402 : Upper (oddPrimorial 21) 402 153 :=
  upper_step 20 73 402 153 0
    (by decide) prime_20 upper_20_402 (lower_trivial (oddPrimorial 20) 5)

theorem upper_22_402 : Upper (oddPrimorial 22) 402 153 :=
  upper_step 21 79 402 153 0
    (by decide) prime_21 upper_21_402 (lower_trivial (oddPrimorial 21) 5)

theorem upper_23_402 : Upper (oddPrimorial 23) 402 153 :=
  upper_step 22 83 402 153 0
    (by decide) prime_22 upper_22_402 (lower_trivial (oddPrimorial 22) 4)

theorem upper_24_402 : Upper (oddPrimorial 24) 402 153 :=
  upper_step 23 89 402 153 0
    (by decide) prime_23 upper_23_402 (lower_trivial (oddPrimorial 23) 4)

theorem upper_25_402 : Upper (oddPrimorial 25) 402 153 :=
  upper_step 24 97 402 153 0
    (by decide) prime_24 upper_24_402 (lower_trivial (oddPrimorial 24) 4)

theorem upper_26_402 : Upper (oddPrimorial 26) 402 153 :=
  upper_step 25 101 402 153 0
    (by decide) prime_25 upper_25_402 (lower_trivial (oddPrimorial 25) 3)

theorem upper_27_402 : Upper (oddPrimorial 27) 402 153 :=
  upper_step 26 103 402 153 0
    (by decide) prime_26 upper_26_402 (lower_trivial (oddPrimorial 26) 3)

theorem upper_28_402 : Upper (oddPrimorial 28) 402 153 :=
  upper_step 27 107 402 153 0
    (by decide) prime_27 upper_27_402 (lower_trivial (oddPrimorial 27) 3)

theorem upper_29_402 : Upper (oddPrimorial 29) 402 153 :=
  upper_step 28 109 402 153 0
    (by decide) prime_28 upper_28_402 (lower_trivial (oddPrimorial 28) 3)

theorem upper_30_402 : Upper (oddPrimorial 30) 402 153 :=
  upper_step 29 113 402 153 0
    (by decide) prime_29 upper_29_402 (lower_trivial (oddPrimorial 29) 3)

theorem upper_31_402 : Upper (oddPrimorial 31) 402 153 :=
  upper_step 30 127 402 153 0
    (by decide) prime_30 upper_30_402 (lower_trivial (oddPrimorial 30) 3)

theorem upper_32_402 : Upper (oddPrimorial 32) 402 153 :=
  upper_step 31 131 402 153 0
    (by decide) prime_31 upper_31_402 (lower_trivial (oddPrimorial 31) 3)

theorem upper_33_402 : Upper (oddPrimorial 33) 402 153 :=
  upper_step 32 137 402 153 0
    (by decide) prime_32 upper_32_402 (lower_trivial (oddPrimorial 32) 2)

theorem upper_34_402 : Upper (oddPrimorial 34) 402 153 :=
  upper_step 33 139 402 153 0
    (by decide) prime_33 upper_33_402 (lower_trivial (oddPrimorial 33) 2)

theorem upper_35_402 : Upper (oddPrimorial 35) 402 153 :=
  upper_step 34 149 402 153 0
    (by decide) prime_34 upper_34_402 (lower_trivial (oddPrimorial 34) 2)

theorem upper_36_402 : Upper (oddPrimorial 36) 402 153 :=
  upper_step 35 151 402 153 0
    (by decide) prime_35 upper_35_402 (lower_trivial (oddPrimorial 35) 2)

theorem upper_37_402 : Upper (oddPrimorial 37) 402 153 :=
  upper_step 36 157 402 153 0
    (by decide) prime_36 upper_36_402 (lower_trivial (oddPrimorial 36) 2)

theorem upper_38_402 : Upper (oddPrimorial 38) 402 153 :=
  upper_step 37 163 402 153 0
    (by decide) prime_37 upper_37_402 (lower_trivial (oddPrimorial 37) 2)

theorem upper_39_402 : Upper (oddPrimorial 39) 402 153 :=
  upper_step 38 167 402 153 0
    (by decide) prime_38 upper_38_402 (lower_trivial (oddPrimorial 38) 2)

theorem upper_40_402 : Upper (oddPrimorial 40) 402 153 :=
  upper_step 39 173 402 153 0
    (by decide) prime_39 upper_39_402 (lower_trivial (oddPrimorial 39) 2)

theorem upper_41_402 : Upper (oddPrimorial 41) 402 153 :=
  upper_step 40 179 402 153 0
    (by decide) prime_40 upper_40_402 (lower_trivial (oddPrimorial 40) 2)

theorem upper_42_402 : Upper (oddPrimorial 42) 402 153 :=
  upper_step 41 181 402 153 0
    (by decide) prime_41 upper_41_402 (lower_trivial (oddPrimorial 41) 2)

theorem upper_43_402 : Upper (oddPrimorial 43) 402 153 :=
  upper_step 42 191 402 153 0
    (by decide) prime_42 upper_42_402 (lower_trivial (oddPrimorial 42) 2)

theorem upper_44_402 : Upper (oddPrimorial 44) 402 153 :=
  upper_step 43 193 402 153 0
    (by decide) prime_43 upper_43_402 (lower_trivial (oddPrimorial 43) 2)

theorem upper_45_402 : Upper (oddPrimorial 45) 402 153 :=
  upper_step 44 197 402 153 0
    (by decide) prime_44 upper_44_402 (lower_trivial (oddPrimorial 44) 2)

theorem upper_46_402 : Upper (oddPrimorial 46) 402 153 :=
  upper_step 45 199 402 153 0
    (by decide) prime_45 upper_45_402 (lower_trivial (oddPrimorial 45) 2)

theorem upper_47_402 : Upper (oddPrimorial 47) 402 153 :=
  upper_step 46 211 402 153 0
    (by decide) prime_46 upper_46_402 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_402 : Upper (oddPrimorial 48) 402 153 :=
  upper_step 47 223 402 153 0
    (by decide) prime_47 upper_47_402 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_402 : Upper (oddPrimorial 49) 402 153 :=
  upper_step 48 227 402 153 0
    (by decide) prime_48 upper_48_402 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_402 : Upper (oddPrimorial 50) 402 153 :=
  upper_step 49 229 402 153 0
    (by decide) prime_49 upper_49_402 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_402 : Upper (oddPrimorial 51) 402 153 :=
  upper_step 50 233 402 153 0
    (by decide) prime_50 upper_50_402 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_402 : Upper (oddPrimorial 52) 402 153 :=
  upper_step 51 239 402 153 0
    (by decide) prime_51 upper_51_402 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_402 : Upper (oddPrimorial 53) 402 153 :=
  upper_step 52 241 402 153 0
    (by decide) prime_52 upper_52_402 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_402 : Upper (oddPrimorial 54) 402 153 :=
  upper_step 53 251 402 153 0
    (by decide) prime_53 upper_53_402 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_402 : Upper (oddPrimorial 55) 402 153 :=
  upper_step 54 257 402 153 0
    (by decide) prime_54 upper_54_402 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_402 : Upper (oddPrimorial 56) 402 153 :=
  upper_step 55 263 402 153 0
    (by decide) prime_55 upper_55_402 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_402 : Upper (oddPrimorial 57) 402 153 :=
  upper_step 56 269 402 153 0
    (by decide) prime_56 upper_56_402 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_402 : Upper (oddPrimorial 58) 402 153 :=
  upper_step 57 271 402 153 0
    (by decide) prime_57 upper_57_402 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_402 : Upper (oddPrimorial 59) 402 153 :=
  upper_step 58 277 402 153 0
    (by decide) prime_58 upper_58_402 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_402 : Upper (oddPrimorial 60) 402 153 :=
  upper_step 59 281 402 153 0
    (by decide) prime_59 upper_59_402 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_402 : Upper (oddPrimorial 61) 402 153 :=
  upper_step 60 283 402 153 0
    (by decide) prime_60 upper_60_402 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_402 : Upper (oddPrimorial 62) 402 153 :=
  upper_step 61 293 402 153 0
    (by decide) prime_61 upper_61_402 (lower_trivial (oddPrimorial 61) 1)

theorem upper_63_402 : Upper (oddPrimorial 63) 402 153 :=
  upper_step 62 307 402 153 0
    (by decide) prime_62 upper_62_402 (lower_trivial (oddPrimorial 62) 1)

theorem upper_64_402 : Upper (oddPrimorial 64) 402 153 :=
  upper_step 63 311 402 153 0
    (by decide) prime_63 upper_63_402 (lower_trivial (oddPrimorial 63) 1)

theorem upper_65_402 : Upper (oddPrimorial 65) 402 153 :=
  upper_step 64 313 402 153 0
    (by decide) prime_64 upper_64_402 (lower_trivial (oddPrimorial 64) 1)

theorem upper_66_402 : Upper (oddPrimorial 66) 402 153 :=
  upper_step 65 317 402 153 0
    (by decide) prime_65 upper_65_402 (lower_trivial (oddPrimorial 65) 1)

theorem upper_67_402 : Upper (oddPrimorial 67) 402 153 :=
  upper_step 66 331 402 153 0
    (by decide) prime_66 upper_66_402 (lower_trivial (oddPrimorial 66) 1)

theorem upper_68_402 : Upper (oddPrimorial 68) 402 153 :=
  upper_step 67 337 402 153 0
    (by decide) prime_67 upper_67_402 (lower_trivial (oddPrimorial 67) 1)

theorem upper_69_402 : Upper (oddPrimorial 69) 402 153 :=
  upper_step 68 347 402 153 0
    (by decide) prime_68 upper_68_402 (lower_trivial (oddPrimorial 68) 1)

theorem upper_70_402 : Upper (oddPrimorial 70) 402 153 :=
  upper_step 69 349 402 153 0
    (by decide) prime_69 upper_69_402 (lower_trivial (oddPrimorial 69) 1)

theorem upper_71_402 : Upper (oddPrimorial 71) 402 153 :=
  upper_step 70 353 402 153 0
    (by decide) prime_70 upper_70_402 (lower_trivial (oddPrimorial 70) 1)

theorem upper_72_402 : Upper (oddPrimorial 72) 402 153 :=
  upper_step 71 359 402 153 0
    (by decide) prime_71 upper_71_402 (lower_trivial (oddPrimorial 71) 1)

theorem upper_73_402 : Upper (oddPrimorial 73) 402 153 :=
  upper_step 72 367 402 153 0
    (by decide) prime_72 upper_72_402 (lower_trivial (oddPrimorial 72) 1)

theorem upper_74_402 : Upper (oddPrimorial 74) 402 153 :=
  upper_step 73 373 402 153 0
    (by decide) prime_73 upper_73_402 (lower_trivial (oddPrimorial 73) 1)

theorem upper_75_402 : Upper (oddPrimorial 75) 402 153 :=
  upper_step 74 379 402 153 0
    (by decide) prime_74 upper_74_402 (lower_trivial (oddPrimorial 74) 1)

theorem upper_76_402 : Upper (oddPrimorial 76) 402 153 :=
  upper_step 75 383 402 153 0
    (by decide) prime_75 upper_75_402 (lower_trivial (oddPrimorial 75) 1)

theorem upper_77_402 : Upper (oddPrimorial 77) 402 153 :=
  upper_step 76 389 402 153 0
    (by decide) prime_76 upper_76_402 (lower_trivial (oddPrimorial 76) 1)

theorem upper_78_402 : Upper (oddPrimorial 78) 402 153 :=
  upper_step 77 397 402 153 0
    (by decide) prime_77 upper_77_402 (lower_trivial (oddPrimorial 77) 1)

theorem upper_79_402 : Upper (oddPrimorial 79) 402 153 :=
  upper_step 78 401 402 153 0
    (by decide) prime_78 upper_78_402 (lower_trivial (oddPrimorial 78) 1)

theorem upper_4_393 : Upper (oddPrimorial 4) 393 181 :=
  upper_base 393 37 wheel_upper_78

theorem upper_5_393 : Upper (oddPrimorial 5) 393 166 :=
  upper_step 4 11 393 181 15
    (by decide) prime_4 upper_4_393 lower_4_35

theorem upper_6_393 : Upper (oddPrimorial 6) 393 156 :=
  upper_step 5 13 393 166 10
    (by decide) prime_5 upper_5_393 lower_5_30

theorem upper_7_393 : Upper (oddPrimorial 7) 393 151 :=
  upper_step 6 17 393 156 5
    (by decide) prime_6 upper_6_393 lower_6_23

theorem upper_8_393 : Upper (oddPrimorial 8) 393 149 :=
  upper_step 7 19 393 151 2
    (by decide) prime_7 upper_7_393 lower_7_20

theorem upper_9_393 : Upper (oddPrimorial 9) 393 149 :=
  upper_step 8 23 393 149 0
    (by decide) prime_8 upper_8_393 (lower_trivial (oddPrimorial 8) 17)

theorem upper_10_393 : Upper (oddPrimorial 10) 393 149 :=
  upper_step 9 29 393 149 0
    (by decide) prime_9 upper_9_393 (lower_trivial (oddPrimorial 9) 13)

theorem upper_11_393 : Upper (oddPrimorial 11) 393 149 :=
  upper_step 10 31 393 149 0
    (by decide) prime_10 upper_10_393 (lower_trivial (oddPrimorial 10) 12)

theorem upper_12_393 : Upper (oddPrimorial 12) 393 149 :=
  upper_step 11 37 393 149 0
    (by decide) prime_11 upper_11_393 (lower_trivial (oddPrimorial 11) 10)

theorem upper_13_393 : Upper (oddPrimorial 13) 393 149 :=
  upper_step 12 41 393 149 0
    (by decide) prime_12 upper_12_393 (lower_trivial (oddPrimorial 12) 9)

theorem upper_14_393 : Upper (oddPrimorial 14) 393 149 :=
  upper_step 13 43 393 149 0
    (by decide) prime_13 upper_13_393 (lower_trivial (oddPrimorial 13) 9)

theorem upper_15_393 : Upper (oddPrimorial 15) 393 149 :=
  upper_step 14 47 393 149 0
    (by decide) prime_14 upper_14_393 (lower_trivial (oddPrimorial 14) 8)

theorem upper_16_393 : Upper (oddPrimorial 16) 393 149 :=
  upper_step 15 53 393 149 0
    (by decide) prime_15 upper_15_393 (lower_trivial (oddPrimorial 15) 7)

theorem upper_17_393 : Upper (oddPrimorial 17) 393 149 :=
  upper_step 16 59 393 149 0
    (by decide) prime_16 upper_16_393 (lower_trivial (oddPrimorial 16) 6)

theorem upper_18_393 : Upper (oddPrimorial 18) 393 149 :=
  upper_step 17 61 393 149 0
    (by decide) prime_17 upper_17_393 (lower_trivial (oddPrimorial 17) 6)

theorem upper_19_393 : Upper (oddPrimorial 19) 393 149 :=
  upper_step 18 67 393 149 0
    (by decide) prime_18 upper_18_393 (lower_trivial (oddPrimorial 18) 5)

theorem upper_20_393 : Upper (oddPrimorial 20) 393 149 :=
  upper_step 19 71 393 149 0
    (by decide) prime_19 upper_19_393 (lower_trivial (oddPrimorial 19) 5)

theorem upper_21_393 : Upper (oddPrimorial 21) 393 149 :=
  upper_step 20 73 393 149 0
    (by decide) prime_20 upper_20_393 (lower_trivial (oddPrimorial 20) 5)

theorem upper_22_393 : Upper (oddPrimorial 22) 393 149 :=
  upper_step 21 79 393 149 0
    (by decide) prime_21 upper_21_393 (lower_trivial (oddPrimorial 21) 4)

theorem upper_23_393 : Upper (oddPrimorial 23) 393 149 :=
  upper_step 22 83 393 149 0
    (by decide) prime_22 upper_22_393 (lower_trivial (oddPrimorial 22) 4)

theorem upper_24_393 : Upper (oddPrimorial 24) 393 149 :=
  upper_step 23 89 393 149 0
    (by decide) prime_23 upper_23_393 (lower_trivial (oddPrimorial 23) 4)

theorem upper_25_393 : Upper (oddPrimorial 25) 393 149 :=
  upper_step 24 97 393 149 0
    (by decide) prime_24 upper_24_393 (lower_trivial (oddPrimorial 24) 4)

theorem upper_26_393 : Upper (oddPrimorial 26) 393 149 :=
  upper_step 25 101 393 149 0
    (by decide) prime_25 upper_25_393 (lower_trivial (oddPrimorial 25) 3)

theorem upper_27_393 : Upper (oddPrimorial 27) 393 149 :=
  upper_step 26 103 393 149 0
    (by decide) prime_26 upper_26_393 (lower_trivial (oddPrimorial 26) 3)

theorem upper_28_393 : Upper (oddPrimorial 28) 393 149 :=
  upper_step 27 107 393 149 0
    (by decide) prime_27 upper_27_393 (lower_trivial (oddPrimorial 27) 3)

theorem upper_29_393 : Upper (oddPrimorial 29) 393 149 :=
  upper_step 28 109 393 149 0
    (by decide) prime_28 upper_28_393 (lower_trivial (oddPrimorial 28) 3)

theorem upper_30_393 : Upper (oddPrimorial 30) 393 149 :=
  upper_step 29 113 393 149 0
    (by decide) prime_29 upper_29_393 (lower_trivial (oddPrimorial 29) 3)

theorem upper_31_393 : Upper (oddPrimorial 31) 393 149 :=
  upper_step 30 127 393 149 0
    (by decide) prime_30 upper_30_393 (lower_trivial (oddPrimorial 30) 3)

theorem upper_32_393 : Upper (oddPrimorial 32) 393 149 :=
  upper_step 31 131 393 149 0
    (by decide) prime_31 upper_31_393 (lower_trivial (oddPrimorial 31) 3)

theorem upper_33_393 : Upper (oddPrimorial 33) 393 149 :=
  upper_step 32 137 393 149 0
    (by decide) prime_32 upper_32_393 (lower_trivial (oddPrimorial 32) 2)

theorem upper_34_393 : Upper (oddPrimorial 34) 393 149 :=
  upper_step 33 139 393 149 0
    (by decide) prime_33 upper_33_393 (lower_trivial (oddPrimorial 33) 2)

theorem upper_35_393 : Upper (oddPrimorial 35) 393 149 :=
  upper_step 34 149 393 149 0
    (by decide) prime_34 upper_34_393 (lower_trivial (oddPrimorial 34) 2)

theorem upper_36_393 : Upper (oddPrimorial 36) 393 149 :=
  upper_step 35 151 393 149 0
    (by decide) prime_35 upper_35_393 (lower_trivial (oddPrimorial 35) 2)

theorem upper_37_393 : Upper (oddPrimorial 37) 393 149 :=
  upper_step 36 157 393 149 0
    (by decide) prime_36 upper_36_393 (lower_trivial (oddPrimorial 36) 2)

theorem upper_38_393 : Upper (oddPrimorial 38) 393 149 :=
  upper_step 37 163 393 149 0
    (by decide) prime_37 upper_37_393 (lower_trivial (oddPrimorial 37) 2)

theorem upper_39_393 : Upper (oddPrimorial 39) 393 149 :=
  upper_step 38 167 393 149 0
    (by decide) prime_38 upper_38_393 (lower_trivial (oddPrimorial 38) 2)

theorem upper_40_393 : Upper (oddPrimorial 40) 393 149 :=
  upper_step 39 173 393 149 0
    (by decide) prime_39 upper_39_393 (lower_trivial (oddPrimorial 39) 2)

theorem upper_41_393 : Upper (oddPrimorial 41) 393 149 :=
  upper_step 40 179 393 149 0
    (by decide) prime_40 upper_40_393 (lower_trivial (oddPrimorial 40) 2)

theorem upper_42_393 : Upper (oddPrimorial 42) 393 149 :=
  upper_step 41 181 393 149 0
    (by decide) prime_41 upper_41_393 (lower_trivial (oddPrimorial 41) 2)

theorem upper_43_393 : Upper (oddPrimorial 43) 393 149 :=
  upper_step 42 191 393 149 0
    (by decide) prime_42 upper_42_393 (lower_trivial (oddPrimorial 42) 2)

theorem upper_44_393 : Upper (oddPrimorial 44) 393 149 :=
  upper_step 43 193 393 149 0
    (by decide) prime_43 upper_43_393 (lower_trivial (oddPrimorial 43) 2)

theorem upper_45_393 : Upper (oddPrimorial 45) 393 149 :=
  upper_step 44 197 393 149 0
    (by decide) prime_44 upper_44_393 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_393 : Upper (oddPrimorial 46) 393 149 :=
  upper_step 45 199 393 149 0
    (by decide) prime_45 upper_45_393 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_393 : Upper (oddPrimorial 47) 393 149 :=
  upper_step 46 211 393 149 0
    (by decide) prime_46 upper_46_393 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_393 : Upper (oddPrimorial 48) 393 149 :=
  upper_step 47 223 393 149 0
    (by decide) prime_47 upper_47_393 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_393 : Upper (oddPrimorial 49) 393 149 :=
  upper_step 48 227 393 149 0
    (by decide) prime_48 upper_48_393 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_393 : Upper (oddPrimorial 50) 393 149 :=
  upper_step 49 229 393 149 0
    (by decide) prime_49 upper_49_393 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_393 : Upper (oddPrimorial 51) 393 149 :=
  upper_step 50 233 393 149 0
    (by decide) prime_50 upper_50_393 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_393 : Upper (oddPrimorial 52) 393 149 :=
  upper_step 51 239 393 149 0
    (by decide) prime_51 upper_51_393 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_393 : Upper (oddPrimorial 53) 393 149 :=
  upper_step 52 241 393 149 0
    (by decide) prime_52 upper_52_393 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_393 : Upper (oddPrimorial 54) 393 149 :=
  upper_step 53 251 393 149 0
    (by decide) prime_53 upper_53_393 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_393 : Upper (oddPrimorial 55) 393 149 :=
  upper_step 54 257 393 149 0
    (by decide) prime_54 upper_54_393 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_393 : Upper (oddPrimorial 56) 393 149 :=
  upper_step 55 263 393 149 0
    (by decide) prime_55 upper_55_393 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_393 : Upper (oddPrimorial 57) 393 149 :=
  upper_step 56 269 393 149 0
    (by decide) prime_56 upper_56_393 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_393 : Upper (oddPrimorial 58) 393 149 :=
  upper_step 57 271 393 149 0
    (by decide) prime_57 upper_57_393 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_393 : Upper (oddPrimorial 59) 393 149 :=
  upper_step 58 277 393 149 0
    (by decide) prime_58 upper_58_393 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_393 : Upper (oddPrimorial 60) 393 149 :=
  upper_step 59 281 393 149 0
    (by decide) prime_59 upper_59_393 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_393 : Upper (oddPrimorial 61) 393 149 :=
  upper_step 60 283 393 149 0
    (by decide) prime_60 upper_60_393 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_393 : Upper (oddPrimorial 62) 393 149 :=
  upper_step 61 293 393 149 0
    (by decide) prime_61 upper_61_393 (lower_trivial (oddPrimorial 61) 1)

theorem upper_63_393 : Upper (oddPrimorial 63) 393 149 :=
  upper_step 62 307 393 149 0
    (by decide) prime_62 upper_62_393 (lower_trivial (oddPrimorial 62) 1)

theorem upper_64_393 : Upper (oddPrimorial 64) 393 149 :=
  upper_step 63 311 393 149 0
    (by decide) prime_63 upper_63_393 (lower_trivial (oddPrimorial 63) 1)

theorem upper_65_393 : Upper (oddPrimorial 65) 393 149 :=
  upper_step 64 313 393 149 0
    (by decide) prime_64 upper_64_393 (lower_trivial (oddPrimorial 64) 1)

theorem upper_66_393 : Upper (oddPrimorial 66) 393 149 :=
  upper_step 65 317 393 149 0
    (by decide) prime_65 upper_65_393 (lower_trivial (oddPrimorial 65) 1)

theorem upper_67_393 : Upper (oddPrimorial 67) 393 149 :=
  upper_step 66 331 393 149 0
    (by decide) prime_66 upper_66_393 (lower_trivial (oddPrimorial 66) 1)

theorem upper_68_393 : Upper (oddPrimorial 68) 393 149 :=
  upper_step 67 337 393 149 0
    (by decide) prime_67 upper_67_393 (lower_trivial (oddPrimorial 67) 1)

theorem upper_69_393 : Upper (oddPrimorial 69) 393 149 :=
  upper_step 68 347 393 149 0
    (by decide) prime_68 upper_68_393 (lower_trivial (oddPrimorial 68) 1)

theorem upper_70_393 : Upper (oddPrimorial 70) 393 149 :=
  upper_step 69 349 393 149 0
    (by decide) prime_69 upper_69_393 (lower_trivial (oddPrimorial 69) 1)

theorem upper_71_393 : Upper (oddPrimorial 71) 393 149 :=
  upper_step 70 353 393 149 0
    (by decide) prime_70 upper_70_393 (lower_trivial (oddPrimorial 70) 1)

theorem upper_72_393 : Upper (oddPrimorial 72) 393 149 :=
  upper_step 71 359 393 149 0
    (by decide) prime_71 upper_71_393 (lower_trivial (oddPrimorial 71) 1)

theorem upper_73_393 : Upper (oddPrimorial 73) 393 149 :=
  upper_step 72 367 393 149 0
    (by decide) prime_72 upper_72_393 (lower_trivial (oddPrimorial 72) 1)

theorem upper_74_393 : Upper (oddPrimorial 74) 393 149 :=
  upper_step 73 373 393 149 0
    (by decide) prime_73 upper_73_393 (lower_trivial (oddPrimorial 73) 1)

theorem upper_75_393 : Upper (oddPrimorial 75) 393 149 :=
  upper_step 74 379 393 149 0
    (by decide) prime_74 upper_74_393 (lower_trivial (oddPrimorial 74) 1)

theorem upper_76_393 : Upper (oddPrimorial 76) 393 149 :=
  upper_step 75 383 393 149 0
    (by decide) prime_75 upper_75_393 (lower_trivial (oddPrimorial 75) 1)

theorem upper_77_393 : Upper (oddPrimorial 77) 393 149 :=
  upper_step 76 389 393 149 0
    (by decide) prime_76 upper_76_393 (lower_trivial (oddPrimorial 76) 1)

theorem upper_4_388 : Upper (oddPrimorial 4) 388 179 :=
  upper_base 388 35 wheel_upper_73

theorem upper_5_388 : Upper (oddPrimorial 5) 388 164 :=
  upper_step 4 11 388 179 15
    (by decide) prime_4 upper_4_388 lower_4_35

theorem upper_6_388 : Upper (oddPrimorial 6) 388 154 :=
  upper_step 5 13 388 164 10
    (by decide) prime_5 upper_5_388 lower_5_29

theorem upper_7_388 : Upper (oddPrimorial 7) 388 149 :=
  upper_step 6 17 388 154 5
    (by decide) prime_6 upper_6_388 lower_6_22

theorem upper_8_388 : Upper (oddPrimorial 8) 388 147 :=
  upper_step 7 19 388 149 2
    (by decide) prime_7 upper_7_388 lower_7_20

theorem upper_9_388 : Upper (oddPrimorial 9) 388 147 :=
  upper_step 8 23 388 147 0
    (by decide) prime_8 upper_8_388 (lower_trivial (oddPrimorial 8) 16)

theorem upper_10_388 : Upper (oddPrimorial 10) 388 147 :=
  upper_step 9 29 388 147 0
    (by decide) prime_9 upper_9_388 (lower_trivial (oddPrimorial 9) 13)

theorem upper_11_388 : Upper (oddPrimorial 11) 388 147 :=
  upper_step 10 31 388 147 0
    (by decide) prime_10 upper_10_388 (lower_trivial (oddPrimorial 10) 12)

theorem upper_12_388 : Upper (oddPrimorial 12) 388 147 :=
  upper_step 11 37 388 147 0
    (by decide) prime_11 upper_11_388 (lower_trivial (oddPrimorial 11) 10)

theorem upper_13_388 : Upper (oddPrimorial 13) 388 147 :=
  upper_step 12 41 388 147 0
    (by decide) prime_12 upper_12_388 (lower_trivial (oddPrimorial 12) 9)

theorem upper_14_388 : Upper (oddPrimorial 14) 388 147 :=
  upper_step 13 43 388 147 0
    (by decide) prime_13 upper_13_388 (lower_trivial (oddPrimorial 13) 9)

theorem upper_15_388 : Upper (oddPrimorial 15) 388 147 :=
  upper_step 14 47 388 147 0
    (by decide) prime_14 upper_14_388 (lower_trivial (oddPrimorial 14) 8)

theorem upper_16_388 : Upper (oddPrimorial 16) 388 147 :=
  upper_step 15 53 388 147 0
    (by decide) prime_15 upper_15_388 (lower_trivial (oddPrimorial 15) 7)

theorem upper_17_388 : Upper (oddPrimorial 17) 388 147 :=
  upper_step 16 59 388 147 0
    (by decide) prime_16 upper_16_388 (lower_trivial (oddPrimorial 16) 6)

theorem upper_18_388 : Upper (oddPrimorial 18) 388 147 :=
  upper_step 17 61 388 147 0
    (by decide) prime_17 upper_17_388 (lower_trivial (oddPrimorial 17) 6)

theorem upper_19_388 : Upper (oddPrimorial 19) 388 147 :=
  upper_step 18 67 388 147 0
    (by decide) prime_18 upper_18_388 (lower_trivial (oddPrimorial 18) 5)

theorem upper_20_388 : Upper (oddPrimorial 20) 388 147 :=
  upper_step 19 71 388 147 0
    (by decide) prime_19 upper_19_388 (lower_trivial (oddPrimorial 19) 5)

theorem upper_21_388 : Upper (oddPrimorial 21) 388 147 :=
  upper_step 20 73 388 147 0
    (by decide) prime_20 upper_20_388 (lower_trivial (oddPrimorial 20) 5)

theorem upper_22_388 : Upper (oddPrimorial 22) 388 147 :=
  upper_step 21 79 388 147 0
    (by decide) prime_21 upper_21_388 (lower_trivial (oddPrimorial 21) 4)

theorem upper_23_388 : Upper (oddPrimorial 23) 388 147 :=
  upper_step 22 83 388 147 0
    (by decide) prime_22 upper_22_388 (lower_trivial (oddPrimorial 22) 4)

theorem upper_24_388 : Upper (oddPrimorial 24) 388 147 :=
  upper_step 23 89 388 147 0
    (by decide) prime_23 upper_23_388 (lower_trivial (oddPrimorial 23) 4)

theorem upper_25_388 : Upper (oddPrimorial 25) 388 147 :=
  upper_step 24 97 388 147 0
    (by decide) prime_24 upper_24_388 (lower_trivial (oddPrimorial 24) 4)

theorem upper_26_388 : Upper (oddPrimorial 26) 388 147 :=
  upper_step 25 101 388 147 0
    (by decide) prime_25 upper_25_388 (lower_trivial (oddPrimorial 25) 3)

theorem upper_27_388 : Upper (oddPrimorial 27) 388 147 :=
  upper_step 26 103 388 147 0
    (by decide) prime_26 upper_26_388 (lower_trivial (oddPrimorial 26) 3)

theorem upper_28_388 : Upper (oddPrimorial 28) 388 147 :=
  upper_step 27 107 388 147 0
    (by decide) prime_27 upper_27_388 (lower_trivial (oddPrimorial 27) 3)

theorem upper_29_388 : Upper (oddPrimorial 29) 388 147 :=
  upper_step 28 109 388 147 0
    (by decide) prime_28 upper_28_388 (lower_trivial (oddPrimorial 28) 3)

theorem upper_30_388 : Upper (oddPrimorial 30) 388 147 :=
  upper_step 29 113 388 147 0
    (by decide) prime_29 upper_29_388 (lower_trivial (oddPrimorial 29) 3)

theorem upper_31_388 : Upper (oddPrimorial 31) 388 147 :=
  upper_step 30 127 388 147 0
    (by decide) prime_30 upper_30_388 (lower_trivial (oddPrimorial 30) 3)

theorem upper_32_388 : Upper (oddPrimorial 32) 388 147 :=
  upper_step 31 131 388 147 0
    (by decide) prime_31 upper_31_388 (lower_trivial (oddPrimorial 31) 2)

theorem upper_33_388 : Upper (oddPrimorial 33) 388 147 :=
  upper_step 32 137 388 147 0
    (by decide) prime_32 upper_32_388 (lower_trivial (oddPrimorial 32) 2)

theorem upper_34_388 : Upper (oddPrimorial 34) 388 147 :=
  upper_step 33 139 388 147 0
    (by decide) prime_33 upper_33_388 (lower_trivial (oddPrimorial 33) 2)

theorem upper_35_388 : Upper (oddPrimorial 35) 388 147 :=
  upper_step 34 149 388 147 0
    (by decide) prime_34 upper_34_388 (lower_trivial (oddPrimorial 34) 2)

theorem upper_36_388 : Upper (oddPrimorial 36) 388 147 :=
  upper_step 35 151 388 147 0
    (by decide) prime_35 upper_35_388 (lower_trivial (oddPrimorial 35) 2)

theorem upper_37_388 : Upper (oddPrimorial 37) 388 147 :=
  upper_step 36 157 388 147 0
    (by decide) prime_36 upper_36_388 (lower_trivial (oddPrimorial 36) 2)

theorem upper_38_388 : Upper (oddPrimorial 38) 388 147 :=
  upper_step 37 163 388 147 0
    (by decide) prime_37 upper_37_388 (lower_trivial (oddPrimorial 37) 2)

theorem upper_39_388 : Upper (oddPrimorial 39) 388 147 :=
  upper_step 38 167 388 147 0
    (by decide) prime_38 upper_38_388 (lower_trivial (oddPrimorial 38) 2)

theorem upper_40_388 : Upper (oddPrimorial 40) 388 147 :=
  upper_step 39 173 388 147 0
    (by decide) prime_39 upper_39_388 (lower_trivial (oddPrimorial 39) 2)

theorem upper_41_388 : Upper (oddPrimorial 41) 388 147 :=
  upper_step 40 179 388 147 0
    (by decide) prime_40 upper_40_388 (lower_trivial (oddPrimorial 40) 2)

theorem upper_42_388 : Upper (oddPrimorial 42) 388 147 :=
  upper_step 41 181 388 147 0
    (by decide) prime_41 upper_41_388 (lower_trivial (oddPrimorial 41) 2)

theorem upper_43_388 : Upper (oddPrimorial 43) 388 147 :=
  upper_step 42 191 388 147 0
    (by decide) prime_42 upper_42_388 (lower_trivial (oddPrimorial 42) 2)

theorem upper_44_388 : Upper (oddPrimorial 44) 388 147 :=
  upper_step 43 193 388 147 0
    (by decide) prime_43 upper_43_388 (lower_trivial (oddPrimorial 43) 2)

theorem upper_45_388 : Upper (oddPrimorial 45) 388 147 :=
  upper_step 44 197 388 147 0
    (by decide) prime_44 upper_44_388 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_388 : Upper (oddPrimorial 46) 388 147 :=
  upper_step 45 199 388 147 0
    (by decide) prime_45 upper_45_388 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_388 : Upper (oddPrimorial 47) 388 147 :=
  upper_step 46 211 388 147 0
    (by decide) prime_46 upper_46_388 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_388 : Upper (oddPrimorial 48) 388 147 :=
  upper_step 47 223 388 147 0
    (by decide) prime_47 upper_47_388 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_388 : Upper (oddPrimorial 49) 388 147 :=
  upper_step 48 227 388 147 0
    (by decide) prime_48 upper_48_388 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_388 : Upper (oddPrimorial 50) 388 147 :=
  upper_step 49 229 388 147 0
    (by decide) prime_49 upper_49_388 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_388 : Upper (oddPrimorial 51) 388 147 :=
  upper_step 50 233 388 147 0
    (by decide) prime_50 upper_50_388 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_388 : Upper (oddPrimorial 52) 388 147 :=
  upper_step 51 239 388 147 0
    (by decide) prime_51 upper_51_388 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_388 : Upper (oddPrimorial 53) 388 147 :=
  upper_step 52 241 388 147 0
    (by decide) prime_52 upper_52_388 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_388 : Upper (oddPrimorial 54) 388 147 :=
  upper_step 53 251 388 147 0
    (by decide) prime_53 upper_53_388 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_388 : Upper (oddPrimorial 55) 388 147 :=
  upper_step 54 257 388 147 0
    (by decide) prime_54 upper_54_388 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_388 : Upper (oddPrimorial 56) 388 147 :=
  upper_step 55 263 388 147 0
    (by decide) prime_55 upper_55_388 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_388 : Upper (oddPrimorial 57) 388 147 :=
  upper_step 56 269 388 147 0
    (by decide) prime_56 upper_56_388 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_388 : Upper (oddPrimorial 58) 388 147 :=
  upper_step 57 271 388 147 0
    (by decide) prime_57 upper_57_388 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_388 : Upper (oddPrimorial 59) 388 147 :=
  upper_step 58 277 388 147 0
    (by decide) prime_58 upper_58_388 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_388 : Upper (oddPrimorial 60) 388 147 :=
  upper_step 59 281 388 147 0
    (by decide) prime_59 upper_59_388 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_388 : Upper (oddPrimorial 61) 388 147 :=
  upper_step 60 283 388 147 0
    (by decide) prime_60 upper_60_388 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_388 : Upper (oddPrimorial 62) 388 147 :=
  upper_step 61 293 388 147 0
    (by decide) prime_61 upper_61_388 (lower_trivial (oddPrimorial 61) 1)

theorem upper_63_388 : Upper (oddPrimorial 63) 388 147 :=
  upper_step 62 307 388 147 0
    (by decide) prime_62 upper_62_388 (lower_trivial (oddPrimorial 62) 1)

theorem upper_64_388 : Upper (oddPrimorial 64) 388 147 :=
  upper_step 63 311 388 147 0
    (by decide) prime_63 upper_63_388 (lower_trivial (oddPrimorial 63) 1)

theorem upper_65_388 : Upper (oddPrimorial 65) 388 147 :=
  upper_step 64 313 388 147 0
    (by decide) prime_64 upper_64_388 (lower_trivial (oddPrimorial 64) 1)

theorem upper_66_388 : Upper (oddPrimorial 66) 388 147 :=
  upper_step 65 317 388 147 0
    (by decide) prime_65 upper_65_388 (lower_trivial (oddPrimorial 65) 1)

theorem upper_67_388 : Upper (oddPrimorial 67) 388 147 :=
  upper_step 66 331 388 147 0
    (by decide) prime_66 upper_66_388 (lower_trivial (oddPrimorial 66) 1)

theorem upper_68_388 : Upper (oddPrimorial 68) 388 147 :=
  upper_step 67 337 388 147 0
    (by decide) prime_67 upper_67_388 (lower_trivial (oddPrimorial 67) 1)

theorem upper_69_388 : Upper (oddPrimorial 69) 388 147 :=
  upper_step 68 347 388 147 0
    (by decide) prime_68 upper_68_388 (lower_trivial (oddPrimorial 68) 1)

theorem upper_70_388 : Upper (oddPrimorial 70) 388 147 :=
  upper_step 69 349 388 147 0
    (by decide) prime_69 upper_69_388 (lower_trivial (oddPrimorial 69) 1)

theorem upper_71_388 : Upper (oddPrimorial 71) 388 147 :=
  upper_step 70 353 388 147 0
    (by decide) prime_70 upper_70_388 (lower_trivial (oddPrimorial 70) 1)

theorem upper_72_388 : Upper (oddPrimorial 72) 388 147 :=
  upper_step 71 359 388 147 0
    (by decide) prime_71 upper_71_388 (lower_trivial (oddPrimorial 71) 1)

theorem upper_73_388 : Upper (oddPrimorial 73) 388 147 :=
  upper_step 72 367 388 147 0
    (by decide) prime_72 upper_72_388 (lower_trivial (oddPrimorial 72) 1)

theorem upper_74_388 : Upper (oddPrimorial 74) 388 147 :=
  upper_step 73 373 388 147 0
    (by decide) prime_73 upper_73_388 (lower_trivial (oddPrimorial 73) 1)

theorem upper_75_388 : Upper (oddPrimorial 75) 388 147 :=
  upper_step 74 379 388 147 0
    (by decide) prime_74 upper_74_388 (lower_trivial (oddPrimorial 74) 1)

theorem upper_76_388 : Upper (oddPrimorial 76) 388 147 :=
  upper_step 75 383 388 147 0
    (by decide) prime_75 upper_75_388 (lower_trivial (oddPrimorial 75) 1)

theorem upper_4_374 : Upper (oddPrimorial 4) 374 173 :=
  upper_base 374 29 wheel_upper_59

theorem upper_5_374 : Upper (oddPrimorial 5) 374 159 :=
  upper_step 4 11 374 173 14
    (by decide) prime_4 upper_4_374 lower_4_34

theorem upper_6_374 : Upper (oddPrimorial 6) 374 150 :=
  upper_step 5 13 374 159 9
    (by decide) prime_5 upper_5_374 lower_5_28

theorem upper_7_374 : Upper (oddPrimorial 7) 374 145 :=
  upper_step 6 17 374 150 5
    (by decide) prime_6 upper_6_374 lower_6_22

theorem upper_8_374 : Upper (oddPrimorial 8) 374 144 :=
  upper_step 7 19 374 145 1
    (by decide) prime_7 upper_7_374 lower_7_19

theorem upper_9_374 : Upper (oddPrimorial 9) 374 144 :=
  upper_step 8 23 374 144 0
    (by decide) prime_8 upper_8_374 (lower_trivial (oddPrimorial 8) 16)

theorem upper_10_374 : Upper (oddPrimorial 10) 374 144 :=
  upper_step 9 29 374 144 0
    (by decide) prime_9 upper_9_374 (lower_trivial (oddPrimorial 9) 12)

theorem upper_11_374 : Upper (oddPrimorial 11) 374 144 :=
  upper_step 10 31 374 144 0
    (by decide) prime_10 upper_10_374 (lower_trivial (oddPrimorial 10) 12)

theorem upper_12_374 : Upper (oddPrimorial 12) 374 144 :=
  upper_step 11 37 374 144 0
    (by decide) prime_11 upper_11_374 (lower_trivial (oddPrimorial 11) 10)

theorem upper_13_374 : Upper (oddPrimorial 13) 374 144 :=
  upper_step 12 41 374 144 0
    (by decide) prime_12 upper_12_374 (lower_trivial (oddPrimorial 12) 9)

theorem upper_14_374 : Upper (oddPrimorial 14) 374 144 :=
  upper_step 13 43 374 144 0
    (by decide) prime_13 upper_13_374 (lower_trivial (oddPrimorial 13) 8)

theorem upper_15_374 : Upper (oddPrimorial 15) 374 144 :=
  upper_step 14 47 374 144 0
    (by decide) prime_14 upper_14_374 (lower_trivial (oddPrimorial 14) 7)

theorem upper_16_374 : Upper (oddPrimorial 16) 374 144 :=
  upper_step 15 53 374 144 0
    (by decide) prime_15 upper_15_374 (lower_trivial (oddPrimorial 15) 7)

theorem upper_17_374 : Upper (oddPrimorial 17) 374 144 :=
  upper_step 16 59 374 144 0
    (by decide) prime_16 upper_16_374 (lower_trivial (oddPrimorial 16) 6)

theorem upper_18_374 : Upper (oddPrimorial 18) 374 144 :=
  upper_step 17 61 374 144 0
    (by decide) prime_17 upper_17_374 (lower_trivial (oddPrimorial 17) 6)

theorem upper_19_374 : Upper (oddPrimorial 19) 374 144 :=
  upper_step 18 67 374 144 0
    (by decide) prime_18 upper_18_374 (lower_trivial (oddPrimorial 18) 5)

theorem upper_20_374 : Upper (oddPrimorial 20) 374 144 :=
  upper_step 19 71 374 144 0
    (by decide) prime_19 upper_19_374 (lower_trivial (oddPrimorial 19) 5)

theorem upper_21_374 : Upper (oddPrimorial 21) 374 144 :=
  upper_step 20 73 374 144 0
    (by decide) prime_20 upper_20_374 (lower_trivial (oddPrimorial 20) 5)

theorem upper_22_374 : Upper (oddPrimorial 22) 374 144 :=
  upper_step 21 79 374 144 0
    (by decide) prime_21 upper_21_374 (lower_trivial (oddPrimorial 21) 4)

theorem upper_23_374 : Upper (oddPrimorial 23) 374 144 :=
  upper_step 22 83 374 144 0
    (by decide) prime_22 upper_22_374 (lower_trivial (oddPrimorial 22) 4)

theorem upper_24_374 : Upper (oddPrimorial 24) 374 144 :=
  upper_step 23 89 374 144 0
    (by decide) prime_23 upper_23_374 (lower_trivial (oddPrimorial 23) 4)

theorem upper_25_374 : Upper (oddPrimorial 25) 374 144 :=
  upper_step 24 97 374 144 0
    (by decide) prime_24 upper_24_374 (lower_trivial (oddPrimorial 24) 3)

theorem upper_26_374 : Upper (oddPrimorial 26) 374 144 :=
  upper_step 25 101 374 144 0
    (by decide) prime_25 upper_25_374 (lower_trivial (oddPrimorial 25) 3)

theorem upper_27_374 : Upper (oddPrimorial 27) 374 144 :=
  upper_step 26 103 374 144 0
    (by decide) prime_26 upper_26_374 (lower_trivial (oddPrimorial 26) 3)

theorem upper_28_374 : Upper (oddPrimorial 28) 374 144 :=
  upper_step 27 107 374 144 0
    (by decide) prime_27 upper_27_374 (lower_trivial (oddPrimorial 27) 3)

theorem upper_29_374 : Upper (oddPrimorial 29) 374 144 :=
  upper_step 28 109 374 144 0
    (by decide) prime_28 upper_28_374 (lower_trivial (oddPrimorial 28) 3)

theorem upper_30_374 : Upper (oddPrimorial 30) 374 144 :=
  upper_step 29 113 374 144 0
    (by decide) prime_29 upper_29_374 (lower_trivial (oddPrimorial 29) 3)

theorem upper_31_374 : Upper (oddPrimorial 31) 374 144 :=
  upper_step 30 127 374 144 0
    (by decide) prime_30 upper_30_374 (lower_trivial (oddPrimorial 30) 2)

theorem upper_32_374 : Upper (oddPrimorial 32) 374 144 :=
  upper_step 31 131 374 144 0
    (by decide) prime_31 upper_31_374 (lower_trivial (oddPrimorial 31) 2)

theorem upper_33_374 : Upper (oddPrimorial 33) 374 144 :=
  upper_step 32 137 374 144 0
    (by decide) prime_32 upper_32_374 (lower_trivial (oddPrimorial 32) 2)

theorem upper_34_374 : Upper (oddPrimorial 34) 374 144 :=
  upper_step 33 139 374 144 0
    (by decide) prime_33 upper_33_374 (lower_trivial (oddPrimorial 33) 2)

theorem upper_35_374 : Upper (oddPrimorial 35) 374 144 :=
  upper_step 34 149 374 144 0
    (by decide) prime_34 upper_34_374 (lower_trivial (oddPrimorial 34) 2)

theorem upper_36_374 : Upper (oddPrimorial 36) 374 144 :=
  upper_step 35 151 374 144 0
    (by decide) prime_35 upper_35_374 (lower_trivial (oddPrimorial 35) 2)

theorem upper_37_374 : Upper (oddPrimorial 37) 374 144 :=
  upper_step 36 157 374 144 0
    (by decide) prime_36 upper_36_374 (lower_trivial (oddPrimorial 36) 2)

theorem upper_38_374 : Upper (oddPrimorial 38) 374 144 :=
  upper_step 37 163 374 144 0
    (by decide) prime_37 upper_37_374 (lower_trivial (oddPrimorial 37) 2)

theorem upper_39_374 : Upper (oddPrimorial 39) 374 144 :=
  upper_step 38 167 374 144 0
    (by decide) prime_38 upper_38_374 (lower_trivial (oddPrimorial 38) 2)

theorem upper_40_374 : Upper (oddPrimorial 40) 374 144 :=
  upper_step 39 173 374 144 0
    (by decide) prime_39 upper_39_374 (lower_trivial (oddPrimorial 39) 2)

theorem upper_41_374 : Upper (oddPrimorial 41) 374 144 :=
  upper_step 40 179 374 144 0
    (by decide) prime_40 upper_40_374 (lower_trivial (oddPrimorial 40) 2)

theorem upper_42_374 : Upper (oddPrimorial 42) 374 144 :=
  upper_step 41 181 374 144 0
    (by decide) prime_41 upper_41_374 (lower_trivial (oddPrimorial 41) 2)

theorem upper_43_374 : Upper (oddPrimorial 43) 374 144 :=
  upper_step 42 191 374 144 0
    (by decide) prime_42 upper_42_374 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_374 : Upper (oddPrimorial 44) 374 144 :=
  upper_step 43 193 374 144 0
    (by decide) prime_43 upper_43_374 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_374 : Upper (oddPrimorial 45) 374 144 :=
  upper_step 44 197 374 144 0
    (by decide) prime_44 upper_44_374 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_374 : Upper (oddPrimorial 46) 374 144 :=
  upper_step 45 199 374 144 0
    (by decide) prime_45 upper_45_374 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_374 : Upper (oddPrimorial 47) 374 144 :=
  upper_step 46 211 374 144 0
    (by decide) prime_46 upper_46_374 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_374 : Upper (oddPrimorial 48) 374 144 :=
  upper_step 47 223 374 144 0
    (by decide) prime_47 upper_47_374 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_374 : Upper (oddPrimorial 49) 374 144 :=
  upper_step 48 227 374 144 0
    (by decide) prime_48 upper_48_374 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_374 : Upper (oddPrimorial 50) 374 144 :=
  upper_step 49 229 374 144 0
    (by decide) prime_49 upper_49_374 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_374 : Upper (oddPrimorial 51) 374 144 :=
  upper_step 50 233 374 144 0
    (by decide) prime_50 upper_50_374 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_374 : Upper (oddPrimorial 52) 374 144 :=
  upper_step 51 239 374 144 0
    (by decide) prime_51 upper_51_374 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_374 : Upper (oddPrimorial 53) 374 144 :=
  upper_step 52 241 374 144 0
    (by decide) prime_52 upper_52_374 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_374 : Upper (oddPrimorial 54) 374 144 :=
  upper_step 53 251 374 144 0
    (by decide) prime_53 upper_53_374 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_374 : Upper (oddPrimorial 55) 374 144 :=
  upper_step 54 257 374 144 0
    (by decide) prime_54 upper_54_374 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_374 : Upper (oddPrimorial 56) 374 144 :=
  upper_step 55 263 374 144 0
    (by decide) prime_55 upper_55_374 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_374 : Upper (oddPrimorial 57) 374 144 :=
  upper_step 56 269 374 144 0
    (by decide) prime_56 upper_56_374 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_374 : Upper (oddPrimorial 58) 374 144 :=
  upper_step 57 271 374 144 0
    (by decide) prime_57 upper_57_374 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_374 : Upper (oddPrimorial 59) 374 144 :=
  upper_step 58 277 374 144 0
    (by decide) prime_58 upper_58_374 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_374 : Upper (oddPrimorial 60) 374 144 :=
  upper_step 59 281 374 144 0
    (by decide) prime_59 upper_59_374 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_374 : Upper (oddPrimorial 61) 374 144 :=
  upper_step 60 283 374 144 0
    (by decide) prime_60 upper_60_374 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_374 : Upper (oddPrimorial 62) 374 144 :=
  upper_step 61 293 374 144 0
    (by decide) prime_61 upper_61_374 (lower_trivial (oddPrimorial 61) 1)

theorem upper_63_374 : Upper (oddPrimorial 63) 374 144 :=
  upper_step 62 307 374 144 0
    (by decide) prime_62 upper_62_374 (lower_trivial (oddPrimorial 62) 1)

theorem upper_64_374 : Upper (oddPrimorial 64) 374 144 :=
  upper_step 63 311 374 144 0
    (by decide) prime_63 upper_63_374 (lower_trivial (oddPrimorial 63) 1)

theorem upper_65_374 : Upper (oddPrimorial 65) 374 144 :=
  upper_step 64 313 374 144 0
    (by decide) prime_64 upper_64_374 (lower_trivial (oddPrimorial 64) 1)

theorem upper_66_374 : Upper (oddPrimorial 66) 374 144 :=
  upper_step 65 317 374 144 0
    (by decide) prime_65 upper_65_374 (lower_trivial (oddPrimorial 65) 1)

theorem upper_67_374 : Upper (oddPrimorial 67) 374 144 :=
  upper_step 66 331 374 144 0
    (by decide) prime_66 upper_66_374 (lower_trivial (oddPrimorial 66) 1)

theorem upper_68_374 : Upper (oddPrimorial 68) 374 144 :=
  upper_step 67 337 374 144 0
    (by decide) prime_67 upper_67_374 (lower_trivial (oddPrimorial 67) 1)

theorem upper_69_374 : Upper (oddPrimorial 69) 374 144 :=
  upper_step 68 347 374 144 0
    (by decide) prime_68 upper_68_374 (lower_trivial (oddPrimorial 68) 1)

theorem upper_70_374 : Upper (oddPrimorial 70) 374 144 :=
  upper_step 69 349 374 144 0
    (by decide) prime_69 upper_69_374 (lower_trivial (oddPrimorial 69) 1)

theorem upper_71_374 : Upper (oddPrimorial 71) 374 144 :=
  upper_step 70 353 374 144 0
    (by decide) prime_70 upper_70_374 (lower_trivial (oddPrimorial 70) 1)

theorem upper_72_374 : Upper (oddPrimorial 72) 374 144 :=
  upper_step 71 359 374 144 0
    (by decide) prime_71 upper_71_374 (lower_trivial (oddPrimorial 71) 1)

theorem upper_73_374 : Upper (oddPrimorial 73) 374 144 :=
  upper_step 72 367 374 144 0
    (by decide) prime_72 upper_72_374 (lower_trivial (oddPrimorial 72) 1)

theorem upper_74_374 : Upper (oddPrimorial 74) 374 144 :=
  upper_step 73 373 374 144 0
    (by decide) prime_73 upper_73_374 (lower_trivial (oddPrimorial 73) 1)

theorem upper_4_610 : Upper (oddPrimorial 4) 610 280 :=
  upper_base 610 40 wheel_upper_85

theorem upper_5_610 : Upper (oddPrimorial 5) 610 257 :=
  upper_step 4 11 610 280 23
    (by decide) prime_4 upper_4_610 lower_4_55

theorem upper_6_610 : Upper (oddPrimorial 6) 610 242 :=
  upper_step 5 13 610 257 15
    (by decide) prime_5 upper_5_610 lower_5_46

theorem upper_7_610 : Upper (oddPrimorial 7) 610 232 :=
  upper_step 6 17 610 242 10
    (by decide) prime_6 upper_6_610 lower_6_35

theorem upper_8_610 : Upper (oddPrimorial 8) 610 225 :=
  upper_step 7 19 610 232 7
    (by decide) prime_7 upper_7_610 lower_7_32

theorem upper_9_610 : Upper (oddPrimorial 9) 610 223 :=
  upper_step 8 23 610 225 2
    (by decide) prime_8 upper_8_610 lower_8_26

theorem upper_10_610 : Upper (oddPrimorial 10) 610 223 :=
  upper_step 9 29 610 223 0
    (by decide) prime_9 upper_9_610 (lower_trivial (oddPrimorial 9) 21)

theorem upper_11_610 : Upper (oddPrimorial 11) 610 223 :=
  upper_step 10 31 610 223 0
    (by decide) prime_10 upper_10_610 (lower_trivial (oddPrimorial 10) 19)

theorem upper_12_610 : Upper (oddPrimorial 12) 610 223 :=
  upper_step 11 37 610 223 0
    (by decide) prime_11 upper_11_610 (lower_trivial (oddPrimorial 11) 16)

theorem upper_13_610 : Upper (oddPrimorial 13) 610 223 :=
  upper_step 12 41 610 223 0
    (by decide) prime_12 upper_12_610 (lower_trivial (oddPrimorial 12) 14)

theorem upper_14_610 : Upper (oddPrimorial 14) 610 223 :=
  upper_step 13 43 610 223 0
    (by decide) prime_13 upper_13_610 (lower_trivial (oddPrimorial 13) 14)

theorem upper_15_610 : Upper (oddPrimorial 15) 610 223 :=
  upper_step 14 47 610 223 0
    (by decide) prime_14 upper_14_610 (lower_trivial (oddPrimorial 14) 12)

theorem upper_16_610 : Upper (oddPrimorial 16) 610 223 :=
  upper_step 15 53 610 223 0
    (by decide) prime_15 upper_15_610 (lower_trivial (oddPrimorial 15) 11)

theorem upper_17_610 : Upper (oddPrimorial 17) 610 223 :=
  upper_step 16 59 610 223 0
    (by decide) prime_16 upper_16_610 (lower_trivial (oddPrimorial 16) 10)

theorem upper_18_610 : Upper (oddPrimorial 18) 610 223 :=
  upper_step 17 61 610 223 0
    (by decide) prime_17 upper_17_610 (lower_trivial (oddPrimorial 17) 10)

theorem upper_19_610 : Upper (oddPrimorial 19) 610 223 :=
  upper_step 18 67 610 223 0
    (by decide) prime_18 upper_18_610 (lower_trivial (oddPrimorial 18) 9)

theorem upper_20_610 : Upper (oddPrimorial 20) 610 223 :=
  upper_step 19 71 610 223 0
    (by decide) prime_19 upper_19_610 (lower_trivial (oddPrimorial 19) 8)

theorem upper_21_610 : Upper (oddPrimorial 21) 610 223 :=
  upper_step 20 73 610 223 0
    (by decide) prime_20 upper_20_610 (lower_trivial (oddPrimorial 20) 8)

theorem upper_22_610 : Upper (oddPrimorial 22) 610 223 :=
  upper_step 21 79 610 223 0
    (by decide) prime_21 upper_21_610 (lower_trivial (oddPrimorial 21) 7)

theorem upper_23_610 : Upper (oddPrimorial 23) 610 223 :=
  upper_step 22 83 610 223 0
    (by decide) prime_22 upper_22_610 (lower_trivial (oddPrimorial 22) 7)

theorem upper_24_610 : Upper (oddPrimorial 24) 610 223 :=
  upper_step 23 89 610 223 0
    (by decide) prime_23 upper_23_610 (lower_trivial (oddPrimorial 23) 6)

theorem upper_25_610 : Upper (oddPrimorial 25) 610 223 :=
  upper_step 24 97 610 223 0
    (by decide) prime_24 upper_24_610 (lower_trivial (oddPrimorial 24) 6)

theorem upper_26_610 : Upper (oddPrimorial 26) 610 223 :=
  upper_step 25 101 610 223 0
    (by decide) prime_25 upper_25_610 (lower_trivial (oddPrimorial 25) 6)

theorem upper_27_610 : Upper (oddPrimorial 27) 610 223 :=
  upper_step 26 103 610 223 0
    (by decide) prime_26 upper_26_610 (lower_trivial (oddPrimorial 26) 5)

theorem upper_28_610 : Upper (oddPrimorial 28) 610 223 :=
  upper_step 27 107 610 223 0
    (by decide) prime_27 upper_27_610 (lower_trivial (oddPrimorial 27) 5)

theorem upper_29_610 : Upper (oddPrimorial 29) 610 223 :=
  upper_step 28 109 610 223 0
    (by decide) prime_28 upper_28_610 (lower_trivial (oddPrimorial 28) 5)

theorem upper_30_610 : Upper (oddPrimorial 30) 610 223 :=
  upper_step 29 113 610 223 0
    (by decide) prime_29 upper_29_610 (lower_trivial (oddPrimorial 29) 5)

theorem upper_31_610 : Upper (oddPrimorial 31) 610 223 :=
  upper_step 30 127 610 223 0
    (by decide) prime_30 upper_30_610 (lower_trivial (oddPrimorial 30) 4)

theorem upper_32_610 : Upper (oddPrimorial 32) 610 223 :=
  upper_step 31 131 610 223 0
    (by decide) prime_31 upper_31_610 (lower_trivial (oddPrimorial 31) 4)

theorem upper_33_610 : Upper (oddPrimorial 33) 610 223 :=
  upper_step 32 137 610 223 0
    (by decide) prime_32 upper_32_610 (lower_trivial (oddPrimorial 32) 4)

theorem upper_34_610 : Upper (oddPrimorial 34) 610 223 :=
  upper_step 33 139 610 223 0
    (by decide) prime_33 upper_33_610 (lower_trivial (oddPrimorial 33) 4)

theorem upper_35_610 : Upper (oddPrimorial 35) 610 223 :=
  upper_step 34 149 610 223 0
    (by decide) prime_34 upper_34_610 (lower_trivial (oddPrimorial 34) 4)

theorem upper_36_610 : Upper (oddPrimorial 36) 610 223 :=
  upper_step 35 151 610 223 0
    (by decide) prime_35 upper_35_610 (lower_trivial (oddPrimorial 35) 4)

theorem upper_37_610 : Upper (oddPrimorial 37) 610 223 :=
  upper_step 36 157 610 223 0
    (by decide) prime_36 upper_36_610 (lower_trivial (oddPrimorial 36) 3)

theorem upper_38_610 : Upper (oddPrimorial 38) 610 223 :=
  upper_step 37 163 610 223 0
    (by decide) prime_37 upper_37_610 (lower_trivial (oddPrimorial 37) 3)

theorem upper_39_610 : Upper (oddPrimorial 39) 610 223 :=
  upper_step 38 167 610 223 0
    (by decide) prime_38 upper_38_610 (lower_trivial (oddPrimorial 38) 3)

theorem upper_40_610 : Upper (oddPrimorial 40) 610 223 :=
  upper_step 39 173 610 223 0
    (by decide) prime_39 upper_39_610 (lower_trivial (oddPrimorial 39) 3)

theorem upper_41_610 : Upper (oddPrimorial 41) 610 223 :=
  upper_step 40 179 610 223 0
    (by decide) prime_40 upper_40_610 (lower_trivial (oddPrimorial 40) 3)

theorem upper_42_610 : Upper (oddPrimorial 42) 610 223 :=
  upper_step 41 181 610 223 0
    (by decide) prime_41 upper_41_610 (lower_trivial (oddPrimorial 41) 3)

theorem upper_43_610 : Upper (oddPrimorial 43) 610 223 :=
  upper_step 42 191 610 223 0
    (by decide) prime_42 upper_42_610 (lower_trivial (oddPrimorial 42) 3)

theorem upper_44_610 : Upper (oddPrimorial 44) 610 223 :=
  upper_step 43 193 610 223 0
    (by decide) prime_43 upper_43_610 (lower_trivial (oddPrimorial 43) 3)

theorem upper_45_610 : Upper (oddPrimorial 45) 610 223 :=
  upper_step 44 197 610 223 0
    (by decide) prime_44 upper_44_610 (lower_trivial (oddPrimorial 44) 3)

theorem upper_46_610 : Upper (oddPrimorial 46) 610 223 :=
  upper_step 45 199 610 223 0
    (by decide) prime_45 upper_45_610 (lower_trivial (oddPrimorial 45) 3)

theorem upper_47_610 : Upper (oddPrimorial 47) 610 223 :=
  upper_step 46 211 610 223 0
    (by decide) prime_46 upper_46_610 (lower_trivial (oddPrimorial 46) 2)

theorem upper_48_610 : Upper (oddPrimorial 48) 610 223 :=
  upper_step 47 223 610 223 0
    (by decide) prime_47 upper_47_610 (lower_trivial (oddPrimorial 47) 2)

theorem upper_49_610 : Upper (oddPrimorial 49) 610 223 :=
  upper_step 48 227 610 223 0
    (by decide) prime_48 upper_48_610 (lower_trivial (oddPrimorial 48) 2)

theorem upper_50_610 : Upper (oddPrimorial 50) 610 223 :=
  upper_step 49 229 610 223 0
    (by decide) prime_49 upper_49_610 (lower_trivial (oddPrimorial 49) 2)

theorem upper_51_610 : Upper (oddPrimorial 51) 610 223 :=
  upper_step 50 233 610 223 0
    (by decide) prime_50 upper_50_610 (lower_trivial (oddPrimorial 50) 2)

theorem upper_52_610 : Upper (oddPrimorial 52) 610 223 :=
  upper_step 51 239 610 223 0
    (by decide) prime_51 upper_51_610 (lower_trivial (oddPrimorial 51) 2)

theorem upper_53_610 : Upper (oddPrimorial 53) 610 223 :=
  upper_step 52 241 610 223 0
    (by decide) prime_52 upper_52_610 (lower_trivial (oddPrimorial 52) 2)

theorem upper_54_610 : Upper (oddPrimorial 54) 610 223 :=
  upper_step 53 251 610 223 0
    (by decide) prime_53 upper_53_610 (lower_trivial (oddPrimorial 53) 2)

theorem upper_55_610 : Upper (oddPrimorial 55) 610 223 :=
  upper_step 54 257 610 223 0
    (by decide) prime_54 upper_54_610 (lower_trivial (oddPrimorial 54) 2)

theorem upper_56_610 : Upper (oddPrimorial 56) 610 223 :=
  upper_step 55 263 610 223 0
    (by decide) prime_55 upper_55_610 (lower_trivial (oddPrimorial 55) 2)

theorem upper_57_610 : Upper (oddPrimorial 57) 610 223 :=
  upper_step 56 269 610 223 0
    (by decide) prime_56 upper_56_610 (lower_trivial (oddPrimorial 56) 2)

theorem upper_58_610 : Upper (oddPrimorial 58) 610 223 :=
  upper_step 57 271 610 223 0
    (by decide) prime_57 upper_57_610 (lower_trivial (oddPrimorial 57) 2)

theorem upper_59_610 : Upper (oddPrimorial 59) 610 223 :=
  upper_step 58 277 610 223 0
    (by decide) prime_58 upper_58_610 (lower_trivial (oddPrimorial 58) 2)

theorem upper_60_610 : Upper (oddPrimorial 60) 610 223 :=
  upper_step 59 281 610 223 0
    (by decide) prime_59 upper_59_610 (lower_trivial (oddPrimorial 59) 2)

theorem upper_61_610 : Upper (oddPrimorial 61) 610 223 :=
  upper_step 60 283 610 223 0
    (by decide) prime_60 upper_60_610 (lower_trivial (oddPrimorial 60) 2)

theorem upper_62_610 : Upper (oddPrimorial 62) 610 223 :=
  upper_step 61 293 610 223 0
    (by decide) prime_61 upper_61_610 (lower_trivial (oddPrimorial 61) 2)

theorem upper_63_610 : Upper (oddPrimorial 63) 610 223 :=
  upper_step 62 307 610 223 0
    (by decide) prime_62 upper_62_610 (lower_trivial (oddPrimorial 62) 1)

theorem upper_64_610 : Upper (oddPrimorial 64) 610 223 :=
  upper_step 63 311 610 223 0
    (by decide) prime_63 upper_63_610 (lower_trivial (oddPrimorial 63) 1)

theorem upper_65_610 : Upper (oddPrimorial 65) 610 223 :=
  upper_step 64 313 610 223 0
    (by decide) prime_64 upper_64_610 (lower_trivial (oddPrimorial 64) 1)

theorem upper_66_610 : Upper (oddPrimorial 66) 610 223 :=
  upper_step 65 317 610 223 0
    (by decide) prime_65 upper_65_610 (lower_trivial (oddPrimorial 65) 1)

theorem upper_67_610 : Upper (oddPrimorial 67) 610 223 :=
  upper_step 66 331 610 223 0
    (by decide) prime_66 upper_66_610 (lower_trivial (oddPrimorial 66) 1)

theorem upper_68_610 : Upper (oddPrimorial 68) 610 223 :=
  upper_step 67 337 610 223 0
    (by decide) prime_67 upper_67_610 (lower_trivial (oddPrimorial 67) 1)

theorem upper_69_610 : Upper (oddPrimorial 69) 610 223 :=
  upper_step 68 347 610 223 0
    (by decide) prime_68 upper_68_610 (lower_trivial (oddPrimorial 68) 1)

theorem upper_70_610 : Upper (oddPrimorial 70) 610 223 :=
  upper_step 69 349 610 223 0
    (by decide) prime_69 upper_69_610 (lower_trivial (oddPrimorial 69) 1)

theorem upper_71_610 : Upper (oddPrimorial 71) 610 223 :=
  upper_step 70 353 610 223 0
    (by decide) prime_70 upper_70_610 (lower_trivial (oddPrimorial 70) 1)

theorem upper_72_610 : Upper (oddPrimorial 72) 610 223 :=
  upper_step 71 359 610 223 0
    (by decide) prime_71 upper_71_610 (lower_trivial (oddPrimorial 71) 1)

theorem upper_4_365 : Upper (oddPrimorial 4) 365 169 :=
  upper_base 365 25 wheel_upper_50

theorem upper_5_365 : Upper (oddPrimorial 5) 365 155 :=
  upper_step 4 11 365 169 14
    (by decide) prime_4 upper_4_365 lower_4_33

theorem upper_6_365 : Upper (oddPrimorial 6) 365 146 :=
  upper_step 5 13 365 155 9
    (by decide) prime_5 upper_5_365 lower_5_28

theorem upper_7_365 : Upper (oddPrimorial 7) 365 142 :=
  upper_step 6 17 365 146 4
    (by decide) prime_6 upper_6_365 lower_6_21

theorem upper_8_365 : Upper (oddPrimorial 8) 365 141 :=
  upper_step 7 19 365 142 1
    (by decide) prime_7 upper_7_365 lower_7_19

theorem upper_9_365 : Upper (oddPrimorial 9) 365 141 :=
  upper_step 8 23 365 141 0
    (by decide) prime_8 upper_8_365 (lower_trivial (oddPrimorial 8) 15)

theorem upper_10_365 : Upper (oddPrimorial 10) 365 141 :=
  upper_step 9 29 365 141 0
    (by decide) prime_9 upper_9_365 (lower_trivial (oddPrimorial 9) 12)

theorem upper_11_365 : Upper (oddPrimorial 11) 365 141 :=
  upper_step 10 31 365 141 0
    (by decide) prime_10 upper_10_365 (lower_trivial (oddPrimorial 10) 11)

theorem upper_12_365 : Upper (oddPrimorial 12) 365 141 :=
  upper_step 11 37 365 141 0
    (by decide) prime_11 upper_11_365 (lower_trivial (oddPrimorial 11) 9)

theorem upper_13_365 : Upper (oddPrimorial 13) 365 141 :=
  upper_step 12 41 365 141 0
    (by decide) prime_12 upper_12_365 (lower_trivial (oddPrimorial 12) 8)

theorem upper_14_365 : Upper (oddPrimorial 14) 365 141 :=
  upper_step 13 43 365 141 0
    (by decide) prime_13 upper_13_365 (lower_trivial (oddPrimorial 13) 8)

theorem upper_15_365 : Upper (oddPrimorial 15) 365 141 :=
  upper_step 14 47 365 141 0
    (by decide) prime_14 upper_14_365 (lower_trivial (oddPrimorial 14) 7)

theorem upper_16_365 : Upper (oddPrimorial 16) 365 141 :=
  upper_step 15 53 365 141 0
    (by decide) prime_15 upper_15_365 (lower_trivial (oddPrimorial 15) 6)

theorem upper_17_365 : Upper (oddPrimorial 17) 365 141 :=
  upper_step 16 59 365 141 0
    (by decide) prime_16 upper_16_365 (lower_trivial (oddPrimorial 16) 6)

theorem upper_18_365 : Upper (oddPrimorial 18) 365 141 :=
  upper_step 17 61 365 141 0
    (by decide) prime_17 upper_17_365 (lower_trivial (oddPrimorial 17) 5)

theorem upper_19_365 : Upper (oddPrimorial 19) 365 141 :=
  upper_step 18 67 365 141 0
    (by decide) prime_18 upper_18_365 (lower_trivial (oddPrimorial 18) 5)

theorem upper_20_365 : Upper (oddPrimorial 20) 365 141 :=
  upper_step 19 71 365 141 0
    (by decide) prime_19 upper_19_365 (lower_trivial (oddPrimorial 19) 5)

theorem upper_21_365 : Upper (oddPrimorial 21) 365 141 :=
  upper_step 20 73 365 141 0
    (by decide) prime_20 upper_20_365 (lower_trivial (oddPrimorial 20) 5)

theorem upper_22_365 : Upper (oddPrimorial 22) 365 141 :=
  upper_step 21 79 365 141 0
    (by decide) prime_21 upper_21_365 (lower_trivial (oddPrimorial 21) 4)

theorem upper_23_365 : Upper (oddPrimorial 23) 365 141 :=
  upper_step 22 83 365 141 0
    (by decide) prime_22 upper_22_365 (lower_trivial (oddPrimorial 22) 4)

theorem upper_24_365 : Upper (oddPrimorial 24) 365 141 :=
  upper_step 23 89 365 141 0
    (by decide) prime_23 upper_23_365 (lower_trivial (oddPrimorial 23) 4)

theorem upper_25_365 : Upper (oddPrimorial 25) 365 141 :=
  upper_step 24 97 365 141 0
    (by decide) prime_24 upper_24_365 (lower_trivial (oddPrimorial 24) 3)

theorem upper_26_365 : Upper (oddPrimorial 26) 365 141 :=
  upper_step 25 101 365 141 0
    (by decide) prime_25 upper_25_365 (lower_trivial (oddPrimorial 25) 3)

theorem upper_27_365 : Upper (oddPrimorial 27) 365 141 :=
  upper_step 26 103 365 141 0
    (by decide) prime_26 upper_26_365 (lower_trivial (oddPrimorial 26) 3)

theorem upper_28_365 : Upper (oddPrimorial 28) 365 141 :=
  upper_step 27 107 365 141 0
    (by decide) prime_27 upper_27_365 (lower_trivial (oddPrimorial 27) 3)

theorem upper_29_365 : Upper (oddPrimorial 29) 365 141 :=
  upper_step 28 109 365 141 0
    (by decide) prime_28 upper_28_365 (lower_trivial (oddPrimorial 28) 3)

theorem upper_30_365 : Upper (oddPrimorial 30) 365 141 :=
  upper_step 29 113 365 141 0
    (by decide) prime_29 upper_29_365 (lower_trivial (oddPrimorial 29) 3)

theorem upper_31_365 : Upper (oddPrimorial 31) 365 141 :=
  upper_step 30 127 365 141 0
    (by decide) prime_30 upper_30_365 (lower_trivial (oddPrimorial 30) 2)

theorem upper_32_365 : Upper (oddPrimorial 32) 365 141 :=
  upper_step 31 131 365 141 0
    (by decide) prime_31 upper_31_365 (lower_trivial (oddPrimorial 31) 2)

theorem upper_33_365 : Upper (oddPrimorial 33) 365 141 :=
  upper_step 32 137 365 141 0
    (by decide) prime_32 upper_32_365 (lower_trivial (oddPrimorial 32) 2)

theorem upper_34_365 : Upper (oddPrimorial 34) 365 141 :=
  upper_step 33 139 365 141 0
    (by decide) prime_33 upper_33_365 (lower_trivial (oddPrimorial 33) 2)

theorem upper_35_365 : Upper (oddPrimorial 35) 365 141 :=
  upper_step 34 149 365 141 0
    (by decide) prime_34 upper_34_365 (lower_trivial (oddPrimorial 34) 2)

theorem upper_36_365 : Upper (oddPrimorial 36) 365 141 :=
  upper_step 35 151 365 141 0
    (by decide) prime_35 upper_35_365 (lower_trivial (oddPrimorial 35) 2)

theorem upper_37_365 : Upper (oddPrimorial 37) 365 141 :=
  upper_step 36 157 365 141 0
    (by decide) prime_36 upper_36_365 (lower_trivial (oddPrimorial 36) 2)

theorem upper_38_365 : Upper (oddPrimorial 38) 365 141 :=
  upper_step 37 163 365 141 0
    (by decide) prime_37 upper_37_365 (lower_trivial (oddPrimorial 37) 2)

theorem upper_39_365 : Upper (oddPrimorial 39) 365 141 :=
  upper_step 38 167 365 141 0
    (by decide) prime_38 upper_38_365 (lower_trivial (oddPrimorial 38) 2)

theorem upper_40_365 : Upper (oddPrimorial 40) 365 141 :=
  upper_step 39 173 365 141 0
    (by decide) prime_39 upper_39_365 (lower_trivial (oddPrimorial 39) 2)

theorem upper_41_365 : Upper (oddPrimorial 41) 365 141 :=
  upper_step 40 179 365 141 0
    (by decide) prime_40 upper_40_365 (lower_trivial (oddPrimorial 40) 2)

theorem upper_42_365 : Upper (oddPrimorial 42) 365 141 :=
  upper_step 41 181 365 141 0
    (by decide) prime_41 upper_41_365 (lower_trivial (oddPrimorial 41) 2)

theorem upper_43_365 : Upper (oddPrimorial 43) 365 141 :=
  upper_step 42 191 365 141 0
    (by decide) prime_42 upper_42_365 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_365 : Upper (oddPrimorial 44) 365 141 :=
  upper_step 43 193 365 141 0
    (by decide) prime_43 upper_43_365 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_365 : Upper (oddPrimorial 45) 365 141 :=
  upper_step 44 197 365 141 0
    (by decide) prime_44 upper_44_365 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_365 : Upper (oddPrimorial 46) 365 141 :=
  upper_step 45 199 365 141 0
    (by decide) prime_45 upper_45_365 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_365 : Upper (oddPrimorial 47) 365 141 :=
  upper_step 46 211 365 141 0
    (by decide) prime_46 upper_46_365 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_365 : Upper (oddPrimorial 48) 365 141 :=
  upper_step 47 223 365 141 0
    (by decide) prime_47 upper_47_365 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_365 : Upper (oddPrimorial 49) 365 141 :=
  upper_step 48 227 365 141 0
    (by decide) prime_48 upper_48_365 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_365 : Upper (oddPrimorial 50) 365 141 :=
  upper_step 49 229 365 141 0
    (by decide) prime_49 upper_49_365 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_365 : Upper (oddPrimorial 51) 365 141 :=
  upper_step 50 233 365 141 0
    (by decide) prime_50 upper_50_365 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_365 : Upper (oddPrimorial 52) 365 141 :=
  upper_step 51 239 365 141 0
    (by decide) prime_51 upper_51_365 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_365 : Upper (oddPrimorial 53) 365 141 :=
  upper_step 52 241 365 141 0
    (by decide) prime_52 upper_52_365 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_365 : Upper (oddPrimorial 54) 365 141 :=
  upper_step 53 251 365 141 0
    (by decide) prime_53 upper_53_365 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_365 : Upper (oddPrimorial 55) 365 141 :=
  upper_step 54 257 365 141 0
    (by decide) prime_54 upper_54_365 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_365 : Upper (oddPrimorial 56) 365 141 :=
  upper_step 55 263 365 141 0
    (by decide) prime_55 upper_55_365 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_365 : Upper (oddPrimorial 57) 365 141 :=
  upper_step 56 269 365 141 0
    (by decide) prime_56 upper_56_365 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_365 : Upper (oddPrimorial 58) 365 141 :=
  upper_step 57 271 365 141 0
    (by decide) prime_57 upper_57_365 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_365 : Upper (oddPrimorial 59) 365 141 :=
  upper_step 58 277 365 141 0
    (by decide) prime_58 upper_58_365 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_365 : Upper (oddPrimorial 60) 365 141 :=
  upper_step 59 281 365 141 0
    (by decide) prime_59 upper_59_365 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_365 : Upper (oddPrimorial 61) 365 141 :=
  upper_step 60 283 365 141 0
    (by decide) prime_60 upper_60_365 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_365 : Upper (oddPrimorial 62) 365 141 :=
  upper_step 61 293 365 141 0
    (by decide) prime_61 upper_61_365 (lower_trivial (oddPrimorial 61) 1)

theorem upper_63_365 : Upper (oddPrimorial 63) 365 141 :=
  upper_step 62 307 365 141 0
    (by decide) prime_62 upper_62_365 (lower_trivial (oddPrimorial 62) 1)

theorem upper_64_365 : Upper (oddPrimorial 64) 365 141 :=
  upper_step 63 311 365 141 0
    (by decide) prime_63 upper_63_365 (lower_trivial (oddPrimorial 63) 1)

theorem upper_65_365 : Upper (oddPrimorial 65) 365 141 :=
  upper_step 64 313 365 141 0
    (by decide) prime_64 upper_64_365 (lower_trivial (oddPrimorial 64) 1)

theorem upper_66_365 : Upper (oddPrimorial 66) 365 141 :=
  upper_step 65 317 365 141 0
    (by decide) prime_65 upper_65_365 (lower_trivial (oddPrimorial 65) 1)

theorem upper_67_365 : Upper (oddPrimorial 67) 365 141 :=
  upper_step 66 331 365 141 0
    (by decide) prime_66 upper_66_365 (lower_trivial (oddPrimorial 66) 1)

theorem upper_68_365 : Upper (oddPrimorial 68) 365 141 :=
  upper_step 67 337 365 141 0
    (by decide) prime_67 upper_67_365 (lower_trivial (oddPrimorial 67) 1)

theorem upper_69_365 : Upper (oddPrimorial 69) 365 141 :=
  upper_step 68 347 365 141 0
    (by decide) prime_68 upper_68_365 (lower_trivial (oddPrimorial 68) 1)

theorem upper_70_365 : Upper (oddPrimorial 70) 365 141 :=
  upper_step 69 349 365 141 0
    (by decide) prime_69 upper_69_365 (lower_trivial (oddPrimorial 69) 1)

theorem upper_71_365 : Upper (oddPrimorial 71) 365 141 :=
  upper_step 70 353 365 141 0
    (by decide) prime_70 upper_70_365 (lower_trivial (oddPrimorial 70) 1)

theorem upper_72_365 : Upper (oddPrimorial 72) 365 141 :=
  upper_step 71 359 365 141 0
    (by decide) prime_71 upper_71_365 (lower_trivial (oddPrimorial 71) 1)

theorem upper_4_634 : Upper (oddPrimorial 4) 634 291 :=
  upper_base 634 3 wheel_upper_4

theorem upper_5_634 : Upper (oddPrimorial 5) 634 267 :=
  upper_step 4 11 634 291 24
    (by decide) prime_4 upper_4_634 lower_4_57

theorem upper_6_634 : Upper (oddPrimorial 6) 634 250 :=
  upper_step 5 13 634 267 17
    (by decide) prime_5 upper_5_634 lower_5_48

theorem upper_7_634 : Upper (oddPrimorial 7) 634 240 :=
  upper_step 6 17 634 250 10
    (by decide) prime_6 upper_6_634 lower_6_37

theorem upper_8_634 : Upper (oddPrimorial 8) 634 232 :=
  upper_step 7 19 634 240 8
    (by decide) prime_7 upper_7_634 lower_7_33

theorem upper_9_634 : Upper (oddPrimorial 9) 634 229 :=
  upper_step 8 23 634 232 3
    (by decide) prime_8 upper_8_634 lower_8_27

theorem upper_10_634 : Upper (oddPrimorial 10) 634 229 :=
  upper_step 9 29 634 229 0
    (by decide) prime_9 upper_9_634 (lower_trivial (oddPrimorial 9) 21)

theorem upper_11_634 : Upper (oddPrimorial 11) 634 229 :=
  upper_step 10 31 634 229 0
    (by decide) prime_10 upper_10_634 (lower_trivial (oddPrimorial 10) 20)

theorem upper_12_634 : Upper (oddPrimorial 12) 634 229 :=
  upper_step 11 37 634 229 0
    (by decide) prime_11 upper_11_634 (lower_trivial (oddPrimorial 11) 17)

theorem upper_13_634 : Upper (oddPrimorial 13) 634 229 :=
  upper_step 12 41 634 229 0
    (by decide) prime_12 upper_12_634 (lower_trivial (oddPrimorial 12) 15)

theorem upper_14_634 : Upper (oddPrimorial 14) 634 229 :=
  upper_step 13 43 634 229 0
    (by decide) prime_13 upper_13_634 (lower_trivial (oddPrimorial 13) 14)

theorem upper_15_634 : Upper (oddPrimorial 15) 634 229 :=
  upper_step 14 47 634 229 0
    (by decide) prime_14 upper_14_634 (lower_trivial (oddPrimorial 14) 13)

theorem upper_16_634 : Upper (oddPrimorial 16) 634 229 :=
  upper_step 15 53 634 229 0
    (by decide) prime_15 upper_15_634 (lower_trivial (oddPrimorial 15) 11)

theorem upper_17_634 : Upper (oddPrimorial 17) 634 229 :=
  upper_step 16 59 634 229 0
    (by decide) prime_16 upper_16_634 (lower_trivial (oddPrimorial 16) 10)

theorem upper_18_634 : Upper (oddPrimorial 18) 634 229 :=
  upper_step 17 61 634 229 0
    (by decide) prime_17 upper_17_634 (lower_trivial (oddPrimorial 17) 10)

theorem upper_19_634 : Upper (oddPrimorial 19) 634 229 :=
  upper_step 18 67 634 229 0
    (by decide) prime_18 upper_18_634 (lower_trivial (oddPrimorial 18) 9)

theorem upper_20_634 : Upper (oddPrimorial 20) 634 229 :=
  upper_step 19 71 634 229 0
    (by decide) prime_19 upper_19_634 (lower_trivial (oddPrimorial 19) 8)

theorem upper_21_634 : Upper (oddPrimorial 21) 634 229 :=
  upper_step 20 73 634 229 0
    (by decide) prime_20 upper_20_634 (lower_trivial (oddPrimorial 20) 8)

theorem upper_22_634 : Upper (oddPrimorial 22) 634 229 :=
  upper_step 21 79 634 229 0
    (by decide) prime_21 upper_21_634 (lower_trivial (oddPrimorial 21) 8)

theorem upper_23_634 : Upper (oddPrimorial 23) 634 229 :=
  upper_step 22 83 634 229 0
    (by decide) prime_22 upper_22_634 (lower_trivial (oddPrimorial 22) 7)

theorem upper_24_634 : Upper (oddPrimorial 24) 634 229 :=
  upper_step 23 89 634 229 0
    (by decide) prime_23 upper_23_634 (lower_trivial (oddPrimorial 23) 7)

theorem upper_25_634 : Upper (oddPrimorial 25) 634 229 :=
  upper_step 24 97 634 229 0
    (by decide) prime_24 upper_24_634 (lower_trivial (oddPrimorial 24) 6)

theorem upper_26_634 : Upper (oddPrimorial 26) 634 229 :=
  upper_step 25 101 634 229 0
    (by decide) prime_25 upper_25_634 (lower_trivial (oddPrimorial 25) 6)

theorem upper_27_634 : Upper (oddPrimorial 27) 634 229 :=
  upper_step 26 103 634 229 0
    (by decide) prime_26 upper_26_634 (lower_trivial (oddPrimorial 26) 6)

theorem upper_28_634 : Upper (oddPrimorial 28) 634 229 :=
  upper_step 27 107 634 229 0
    (by decide) prime_27 upper_27_634 (lower_trivial (oddPrimorial 27) 5)

theorem upper_29_634 : Upper (oddPrimorial 29) 634 229 :=
  upper_step 28 109 634 229 0
    (by decide) prime_28 upper_28_634 (lower_trivial (oddPrimorial 28) 5)

theorem upper_30_634 : Upper (oddPrimorial 30) 634 229 :=
  upper_step 29 113 634 229 0
    (by decide) prime_29 upper_29_634 (lower_trivial (oddPrimorial 29) 5)

theorem upper_31_634 : Upper (oddPrimorial 31) 634 229 :=
  upper_step 30 127 634 229 0
    (by decide) prime_30 upper_30_634 (lower_trivial (oddPrimorial 30) 4)

theorem upper_32_634 : Upper (oddPrimorial 32) 634 229 :=
  upper_step 31 131 634 229 0
    (by decide) prime_31 upper_31_634 (lower_trivial (oddPrimorial 31) 4)

theorem upper_33_634 : Upper (oddPrimorial 33) 634 229 :=
  upper_step 32 137 634 229 0
    (by decide) prime_32 upper_32_634 (lower_trivial (oddPrimorial 32) 4)

theorem upper_34_634 : Upper (oddPrimorial 34) 634 229 :=
  upper_step 33 139 634 229 0
    (by decide) prime_33 upper_33_634 (lower_trivial (oddPrimorial 33) 4)

theorem upper_35_634 : Upper (oddPrimorial 35) 634 229 :=
  upper_step 34 149 634 229 0
    (by decide) prime_34 upper_34_634 (lower_trivial (oddPrimorial 34) 4)

theorem upper_36_634 : Upper (oddPrimorial 36) 634 229 :=
  upper_step 35 151 634 229 0
    (by decide) prime_35 upper_35_634 (lower_trivial (oddPrimorial 35) 4)

theorem upper_37_634 : Upper (oddPrimorial 37) 634 229 :=
  upper_step 36 157 634 229 0
    (by decide) prime_36 upper_36_634 (lower_trivial (oddPrimorial 36) 4)

theorem upper_38_634 : Upper (oddPrimorial 38) 634 229 :=
  upper_step 37 163 634 229 0
    (by decide) prime_37 upper_37_634 (lower_trivial (oddPrimorial 37) 3)

theorem upper_39_634 : Upper (oddPrimorial 39) 634 229 :=
  upper_step 38 167 634 229 0
    (by decide) prime_38 upper_38_634 (lower_trivial (oddPrimorial 38) 3)

theorem upper_40_634 : Upper (oddPrimorial 40) 634 229 :=
  upper_step 39 173 634 229 0
    (by decide) prime_39 upper_39_634 (lower_trivial (oddPrimorial 39) 3)

theorem upper_41_634 : Upper (oddPrimorial 41) 634 229 :=
  upper_step 40 179 634 229 0
    (by decide) prime_40 upper_40_634 (lower_trivial (oddPrimorial 40) 3)

theorem upper_42_634 : Upper (oddPrimorial 42) 634 229 :=
  upper_step 41 181 634 229 0
    (by decide) prime_41 upper_41_634 (lower_trivial (oddPrimorial 41) 3)

theorem upper_43_634 : Upper (oddPrimorial 43) 634 229 :=
  upper_step 42 191 634 229 0
    (by decide) prime_42 upper_42_634 (lower_trivial (oddPrimorial 42) 3)

theorem upper_44_634 : Upper (oddPrimorial 44) 634 229 :=
  upper_step 43 193 634 229 0
    (by decide) prime_43 upper_43_634 (lower_trivial (oddPrimorial 43) 3)

theorem upper_45_634 : Upper (oddPrimorial 45) 634 229 :=
  upper_step 44 197 634 229 0
    (by decide) prime_44 upper_44_634 (lower_trivial (oddPrimorial 44) 3)

theorem upper_46_634 : Upper (oddPrimorial 46) 634 229 :=
  upper_step 45 199 634 229 0
    (by decide) prime_45 upper_45_634 (lower_trivial (oddPrimorial 45) 3)

theorem upper_47_634 : Upper (oddPrimorial 47) 634 229 :=
  upper_step 46 211 634 229 0
    (by decide) prime_46 upper_46_634 (lower_trivial (oddPrimorial 46) 3)

theorem upper_48_634 : Upper (oddPrimorial 48) 634 229 :=
  upper_step 47 223 634 229 0
    (by decide) prime_47 upper_47_634 (lower_trivial (oddPrimorial 47) 2)

theorem upper_49_634 : Upper (oddPrimorial 49) 634 229 :=
  upper_step 48 227 634 229 0
    (by decide) prime_48 upper_48_634 (lower_trivial (oddPrimorial 48) 2)

theorem upper_50_634 : Upper (oddPrimorial 50) 634 229 :=
  upper_step 49 229 634 229 0
    (by decide) prime_49 upper_49_634 (lower_trivial (oddPrimorial 49) 2)

theorem upper_51_634 : Upper (oddPrimorial 51) 634 229 :=
  upper_step 50 233 634 229 0
    (by decide) prime_50 upper_50_634 (lower_trivial (oddPrimorial 50) 2)

theorem upper_52_634 : Upper (oddPrimorial 52) 634 229 :=
  upper_step 51 239 634 229 0
    (by decide) prime_51 upper_51_634 (lower_trivial (oddPrimorial 51) 2)

theorem upper_53_634 : Upper (oddPrimorial 53) 634 229 :=
  upper_step 52 241 634 229 0
    (by decide) prime_52 upper_52_634 (lower_trivial (oddPrimorial 52) 2)

theorem upper_54_634 : Upper (oddPrimorial 54) 634 229 :=
  upper_step 53 251 634 229 0
    (by decide) prime_53 upper_53_634 (lower_trivial (oddPrimorial 53) 2)

theorem upper_55_634 : Upper (oddPrimorial 55) 634 229 :=
  upper_step 54 257 634 229 0
    (by decide) prime_54 upper_54_634 (lower_trivial (oddPrimorial 54) 2)

theorem upper_56_634 : Upper (oddPrimorial 56) 634 229 :=
  upper_step 55 263 634 229 0
    (by decide) prime_55 upper_55_634 (lower_trivial (oddPrimorial 55) 2)

theorem upper_57_634 : Upper (oddPrimorial 57) 634 229 :=
  upper_step 56 269 634 229 0
    (by decide) prime_56 upper_56_634 (lower_trivial (oddPrimorial 56) 2)

theorem upper_58_634 : Upper (oddPrimorial 58) 634 229 :=
  upper_step 57 271 634 229 0
    (by decide) prime_57 upper_57_634 (lower_trivial (oddPrimorial 57) 2)

theorem upper_59_634 : Upper (oddPrimorial 59) 634 229 :=
  upper_step 58 277 634 229 0
    (by decide) prime_58 upper_58_634 (lower_trivial (oddPrimorial 58) 2)

theorem upper_60_634 : Upper (oddPrimorial 60) 634 229 :=
  upper_step 59 281 634 229 0
    (by decide) prime_59 upper_59_634 (lower_trivial (oddPrimorial 59) 2)

theorem upper_61_634 : Upper (oddPrimorial 61) 634 229 :=
  upper_step 60 283 634 229 0
    (by decide) prime_60 upper_60_634 (lower_trivial (oddPrimorial 60) 2)

theorem upper_62_634 : Upper (oddPrimorial 62) 634 229 :=
  upper_step 61 293 634 229 0
    (by decide) prime_61 upper_61_634 (lower_trivial (oddPrimorial 61) 2)

theorem upper_63_634 : Upper (oddPrimorial 63) 634 229 :=
  upper_step 62 307 634 229 0
    (by decide) prime_62 upper_62_634 (lower_trivial (oddPrimorial 62) 2)

theorem upper_64_634 : Upper (oddPrimorial 64) 634 229 :=
  upper_step 63 311 634 229 0
    (by decide) prime_63 upper_63_634 (lower_trivial (oddPrimorial 63) 2)

theorem upper_65_634 : Upper (oddPrimorial 65) 634 229 :=
  upper_step 64 313 634 229 0
    (by decide) prime_64 upper_64_634 (lower_trivial (oddPrimorial 64) 2)

theorem upper_66_634 : Upper (oddPrimorial 66) 634 229 :=
  upper_step 65 317 634 229 0
    (by decide) prime_65 upper_65_634 (lower_trivial (oddPrimorial 65) 2)

theorem upper_67_634 : Upper (oddPrimorial 67) 634 229 :=
  upper_step 66 331 634 229 0
    (by decide) prime_66 upper_66_634 (lower_trivial (oddPrimorial 66) 1)

theorem upper_68_634 : Upper (oddPrimorial 68) 634 229 :=
  upper_step 67 337 634 229 0
    (by decide) prime_67 upper_67_634 (lower_trivial (oddPrimorial 67) 1)

theorem upper_69_634 : Upper (oddPrimorial 69) 634 229 :=
  upper_step 68 347 634 229 0
    (by decide) prime_68 upper_68_634 (lower_trivial (oddPrimorial 68) 1)

theorem upper_70_634 : Upper (oddPrimorial 70) 634 229 :=
  upper_step 69 349 634 229 0
    (by decide) prime_69 upper_69_634 (lower_trivial (oddPrimorial 69) 1)

theorem upper_4_645 : Upper (oddPrimorial 4) 645 296 :=
  upper_base 645 8 wheel_upper_15

theorem upper_5_645 : Upper (oddPrimorial 5) 645 271 :=
  upper_step 4 11 645 296 25
    (by decide) prime_4 upper_4_645 lower_4_58

theorem upper_6_645 : Upper (oddPrimorial 6) 645 254 :=
  upper_step 5 13 645 271 17
    (by decide) prime_5 upper_5_645 lower_5_49

theorem upper_7_645 : Upper (oddPrimorial 7) 645 244 :=
  upper_step 6 17 645 254 10
    (by decide) prime_6 upper_6_645 lower_6_37

theorem upper_8_645 : Upper (oddPrimorial 8) 645 236 :=
  upper_step 7 19 645 244 8
    (by decide) prime_7 upper_7_645 lower_7_33

theorem upper_9_645 : Upper (oddPrimorial 9) 645 233 :=
  upper_step 8 23 645 236 3
    (by decide) prime_8 upper_8_645 lower_8_28

theorem upper_10_645 : Upper (oddPrimorial 10) 645 233 :=
  upper_step 9 29 645 233 0
    (by decide) prime_9 upper_9_645 (lower_trivial (oddPrimorial 9) 22)

theorem upper_11_645 : Upper (oddPrimorial 11) 645 233 :=
  upper_step 10 31 645 233 0
    (by decide) prime_10 upper_10_645 (lower_trivial (oddPrimorial 10) 20)

theorem upper_12_645 : Upper (oddPrimorial 12) 645 233 :=
  upper_step 11 37 645 233 0
    (by decide) prime_11 upper_11_645 (lower_trivial (oddPrimorial 11) 17)

theorem upper_13_645 : Upper (oddPrimorial 13) 645 233 :=
  upper_step 12 41 645 233 0
    (by decide) prime_12 upper_12_645 (lower_trivial (oddPrimorial 12) 15)

theorem upper_14_645 : Upper (oddPrimorial 14) 645 233 :=
  upper_step 13 43 645 233 0
    (by decide) prime_13 upper_13_645 (lower_trivial (oddPrimorial 13) 15)

theorem upper_15_645 : Upper (oddPrimorial 15) 645 233 :=
  upper_step 14 47 645 233 0
    (by decide) prime_14 upper_14_645 (lower_trivial (oddPrimorial 14) 13)

theorem upper_16_645 : Upper (oddPrimorial 16) 645 233 :=
  upper_step 15 53 645 233 0
    (by decide) prime_15 upper_15_645 (lower_trivial (oddPrimorial 15) 12)

theorem upper_17_645 : Upper (oddPrimorial 17) 645 233 :=
  upper_step 16 59 645 233 0
    (by decide) prime_16 upper_16_645 (lower_trivial (oddPrimorial 16) 10)

theorem upper_18_645 : Upper (oddPrimorial 18) 645 233 :=
  upper_step 17 61 645 233 0
    (by decide) prime_17 upper_17_645 (lower_trivial (oddPrimorial 17) 10)

theorem upper_19_645 : Upper (oddPrimorial 19) 645 233 :=
  upper_step 18 67 645 233 0
    (by decide) prime_18 upper_18_645 (lower_trivial (oddPrimorial 18) 9)

theorem upper_20_645 : Upper (oddPrimorial 20) 645 233 :=
  upper_step 19 71 645 233 0
    (by decide) prime_19 upper_19_645 (lower_trivial (oddPrimorial 19) 9)

theorem upper_21_645 : Upper (oddPrimorial 21) 645 233 :=
  upper_step 20 73 645 233 0
    (by decide) prime_20 upper_20_645 (lower_trivial (oddPrimorial 20) 8)

theorem upper_22_645 : Upper (oddPrimorial 22) 645 233 :=
  upper_step 21 79 645 233 0
    (by decide) prime_21 upper_21_645 (lower_trivial (oddPrimorial 21) 8)

theorem upper_23_645 : Upper (oddPrimorial 23) 645 233 :=
  upper_step 22 83 645 233 0
    (by decide) prime_22 upper_22_645 (lower_trivial (oddPrimorial 22) 7)

theorem upper_24_645 : Upper (oddPrimorial 24) 645 233 :=
  upper_step 23 89 645 233 0
    (by decide) prime_23 upper_23_645 (lower_trivial (oddPrimorial 23) 7)

theorem upper_25_645 : Upper (oddPrimorial 25) 645 233 :=
  upper_step 24 97 645 233 0
    (by decide) prime_24 upper_24_645 (lower_trivial (oddPrimorial 24) 6)

theorem upper_26_645 : Upper (oddPrimorial 26) 645 233 :=
  upper_step 25 101 645 233 0
    (by decide) prime_25 upper_25_645 (lower_trivial (oddPrimorial 25) 6)

theorem upper_27_645 : Upper (oddPrimorial 27) 645 233 :=
  upper_step 26 103 645 233 0
    (by decide) prime_26 upper_26_645 (lower_trivial (oddPrimorial 26) 6)

theorem upper_28_645 : Upper (oddPrimorial 28) 645 233 :=
  upper_step 27 107 645 233 0
    (by decide) prime_27 upper_27_645 (lower_trivial (oddPrimorial 27) 6)

theorem upper_29_645 : Upper (oddPrimorial 29) 645 233 :=
  upper_step 28 109 645 233 0
    (by decide) prime_28 upper_28_645 (lower_trivial (oddPrimorial 28) 5)

theorem upper_30_645 : Upper (oddPrimorial 30) 645 233 :=
  upper_step 29 113 645 233 0
    (by decide) prime_29 upper_29_645 (lower_trivial (oddPrimorial 29) 5)

theorem upper_31_645 : Upper (oddPrimorial 31) 645 233 :=
  upper_step 30 127 645 233 0
    (by decide) prime_30 upper_30_645 (lower_trivial (oddPrimorial 30) 5)

theorem upper_32_645 : Upper (oddPrimorial 32) 645 233 :=
  upper_step 31 131 645 233 0
    (by decide) prime_31 upper_31_645 (lower_trivial (oddPrimorial 31) 4)

theorem upper_33_645 : Upper (oddPrimorial 33) 645 233 :=
  upper_step 32 137 645 233 0
    (by decide) prime_32 upper_32_645 (lower_trivial (oddPrimorial 32) 4)

theorem upper_34_645 : Upper (oddPrimorial 34) 645 233 :=
  upper_step 33 139 645 233 0
    (by decide) prime_33 upper_33_645 (lower_trivial (oddPrimorial 33) 4)

theorem upper_35_645 : Upper (oddPrimorial 35) 645 233 :=
  upper_step 34 149 645 233 0
    (by decide) prime_34 upper_34_645 (lower_trivial (oddPrimorial 34) 4)

theorem upper_36_645 : Upper (oddPrimorial 36) 645 233 :=
  upper_step 35 151 645 233 0
    (by decide) prime_35 upper_35_645 (lower_trivial (oddPrimorial 35) 4)

theorem upper_37_645 : Upper (oddPrimorial 37) 645 233 :=
  upper_step 36 157 645 233 0
    (by decide) prime_36 upper_36_645 (lower_trivial (oddPrimorial 36) 4)

theorem upper_38_645 : Upper (oddPrimorial 38) 645 233 :=
  upper_step 37 163 645 233 0
    (by decide) prime_37 upper_37_645 (lower_trivial (oddPrimorial 37) 3)

theorem upper_39_645 : Upper (oddPrimorial 39) 645 233 :=
  upper_step 38 167 645 233 0
    (by decide) prime_38 upper_38_645 (lower_trivial (oddPrimorial 38) 3)

theorem upper_40_645 : Upper (oddPrimorial 40) 645 233 :=
  upper_step 39 173 645 233 0
    (by decide) prime_39 upper_39_645 (lower_trivial (oddPrimorial 39) 3)

theorem upper_41_645 : Upper (oddPrimorial 41) 645 233 :=
  upper_step 40 179 645 233 0
    (by decide) prime_40 upper_40_645 (lower_trivial (oddPrimorial 40) 3)

theorem upper_42_645 : Upper (oddPrimorial 42) 645 233 :=
  upper_step 41 181 645 233 0
    (by decide) prime_41 upper_41_645 (lower_trivial (oddPrimorial 41) 3)

theorem upper_43_645 : Upper (oddPrimorial 43) 645 233 :=
  upper_step 42 191 645 233 0
    (by decide) prime_42 upper_42_645 (lower_trivial (oddPrimorial 42) 3)

theorem upper_44_645 : Upper (oddPrimorial 44) 645 233 :=
  upper_step 43 193 645 233 0
    (by decide) prime_43 upper_43_645 (lower_trivial (oddPrimorial 43) 3)

theorem upper_45_645 : Upper (oddPrimorial 45) 645 233 :=
  upper_step 44 197 645 233 0
    (by decide) prime_44 upper_44_645 (lower_trivial (oddPrimorial 44) 3)

theorem upper_46_645 : Upper (oddPrimorial 46) 645 233 :=
  upper_step 45 199 645 233 0
    (by decide) prime_45 upper_45_645 (lower_trivial (oddPrimorial 45) 3)

theorem upper_47_645 : Upper (oddPrimorial 47) 645 233 :=
  upper_step 46 211 645 233 0
    (by decide) prime_46 upper_46_645 (lower_trivial (oddPrimorial 46) 3)

theorem upper_48_645 : Upper (oddPrimorial 48) 645 233 :=
  upper_step 47 223 645 233 0
    (by decide) prime_47 upper_47_645 (lower_trivial (oddPrimorial 47) 2)

theorem upper_49_645 : Upper (oddPrimorial 49) 645 233 :=
  upper_step 48 227 645 233 0
    (by decide) prime_48 upper_48_645 (lower_trivial (oddPrimorial 48) 2)

theorem upper_50_645 : Upper (oddPrimorial 50) 645 233 :=
  upper_step 49 229 645 233 0
    (by decide) prime_49 upper_49_645 (lower_trivial (oddPrimorial 49) 2)

theorem upper_51_645 : Upper (oddPrimorial 51) 645 233 :=
  upper_step 50 233 645 233 0
    (by decide) prime_50 upper_50_645 (lower_trivial (oddPrimorial 50) 2)

theorem upper_52_645 : Upper (oddPrimorial 52) 645 233 :=
  upper_step 51 239 645 233 0
    (by decide) prime_51 upper_51_645 (lower_trivial (oddPrimorial 51) 2)

theorem upper_53_645 : Upper (oddPrimorial 53) 645 233 :=
  upper_step 52 241 645 233 0
    (by decide) prime_52 upper_52_645 (lower_trivial (oddPrimorial 52) 2)

theorem upper_54_645 : Upper (oddPrimorial 54) 645 233 :=
  upper_step 53 251 645 233 0
    (by decide) prime_53 upper_53_645 (lower_trivial (oddPrimorial 53) 2)

theorem upper_55_645 : Upper (oddPrimorial 55) 645 233 :=
  upper_step 54 257 645 233 0
    (by decide) prime_54 upper_54_645 (lower_trivial (oddPrimorial 54) 2)

theorem upper_56_645 : Upper (oddPrimorial 56) 645 233 :=
  upper_step 55 263 645 233 0
    (by decide) prime_55 upper_55_645 (lower_trivial (oddPrimorial 55) 2)

theorem upper_57_645 : Upper (oddPrimorial 57) 645 233 :=
  upper_step 56 269 645 233 0
    (by decide) prime_56 upper_56_645 (lower_trivial (oddPrimorial 56) 2)

theorem upper_58_645 : Upper (oddPrimorial 58) 645 233 :=
  upper_step 57 271 645 233 0
    (by decide) prime_57 upper_57_645 (lower_trivial (oddPrimorial 57) 2)

theorem upper_59_645 : Upper (oddPrimorial 59) 645 233 :=
  upper_step 58 277 645 233 0
    (by decide) prime_58 upper_58_645 (lower_trivial (oddPrimorial 58) 2)

theorem upper_60_645 : Upper (oddPrimorial 60) 645 233 :=
  upper_step 59 281 645 233 0
    (by decide) prime_59 upper_59_645 (lower_trivial (oddPrimorial 59) 2)

theorem upper_61_645 : Upper (oddPrimorial 61) 645 233 :=
  upper_step 60 283 645 233 0
    (by decide) prime_60 upper_60_645 (lower_trivial (oddPrimorial 60) 2)

theorem upper_62_645 : Upper (oddPrimorial 62) 645 233 :=
  upper_step 61 293 645 233 0
    (by decide) prime_61 upper_61_645 (lower_trivial (oddPrimorial 61) 2)

theorem upper_63_645 : Upper (oddPrimorial 63) 645 233 :=
  upper_step 62 307 645 233 0
    (by decide) prime_62 upper_62_645 (lower_trivial (oddPrimorial 62) 2)

theorem upper_64_645 : Upper (oddPrimorial 64) 645 233 :=
  upper_step 63 311 645 233 0
    (by decide) prime_63 upper_63_645 (lower_trivial (oddPrimorial 63) 2)

theorem upper_65_645 : Upper (oddPrimorial 65) 645 233 :=
  upper_step 64 313 645 233 0
    (by decide) prime_64 upper_64_645 (lower_trivial (oddPrimorial 64) 2)

theorem upper_66_645 : Upper (oddPrimorial 66) 645 233 :=
  upper_step 65 317 645 233 0
    (by decide) prime_65 upper_65_645 (lower_trivial (oddPrimorial 65) 2)

theorem upper_67_645 : Upper (oddPrimorial 67) 645 233 :=
  upper_step 66 331 645 233 0
    (by decide) prime_66 upper_66_645 (lower_trivial (oddPrimorial 66) 1)

theorem upper_68_645 : Upper (oddPrimorial 68) 645 233 :=
  upper_step 67 337 645 233 0
    (by decide) prime_67 upper_67_645 (lower_trivial (oddPrimorial 67) 1)

theorem upper_4_339 : Upper (oddPrimorial 4) 339 156 :=
  upper_base 339 12 wheel_upper_24

theorem upper_5_339 : Upper (oddPrimorial 5) 339 144 :=
  upper_step 4 11 339 156 12
    (by decide) prime_4 upper_4_339 lower_4_30

theorem upper_6_339 : Upper (oddPrimorial 6) 339 136 :=
  upper_step 5 13 339 144 8
    (by decide) prime_5 upper_5_339 lower_5_26

theorem upper_7_339 : Upper (oddPrimorial 7) 339 133 :=
  upper_step 6 17 339 136 3
    (by decide) prime_6 upper_6_339 lower_6_19

theorem upper_8_339 : Upper (oddPrimorial 8) 339 132 :=
  upper_step 7 19 339 133 1
    (by decide) prime_7 upper_7_339 lower_7_17

theorem upper_9_339 : Upper (oddPrimorial 9) 339 132 :=
  upper_step 8 23 339 132 0
    (by decide) prime_8 upper_8_339 (lower_trivial (oddPrimorial 8) 14)

theorem upper_10_339 : Upper (oddPrimorial 10) 339 132 :=
  upper_step 9 29 339 132 0
    (by decide) prime_9 upper_9_339 (lower_trivial (oddPrimorial 9) 11)

theorem upper_11_339 : Upper (oddPrimorial 11) 339 132 :=
  upper_step 10 31 339 132 0
    (by decide) prime_10 upper_10_339 (lower_trivial (oddPrimorial 10) 10)

theorem upper_12_339 : Upper (oddPrimorial 12) 339 132 :=
  upper_step 11 37 339 132 0
    (by decide) prime_11 upper_11_339 (lower_trivial (oddPrimorial 11) 9)

theorem upper_13_339 : Upper (oddPrimorial 13) 339 132 :=
  upper_step 12 41 339 132 0
    (by decide) prime_12 upper_12_339 (lower_trivial (oddPrimorial 12) 8)

theorem upper_14_339 : Upper (oddPrimorial 14) 339 132 :=
  upper_step 13 43 339 132 0
    (by decide) prime_13 upper_13_339 (lower_trivial (oddPrimorial 13) 7)

theorem upper_15_339 : Upper (oddPrimorial 15) 339 132 :=
  upper_step 14 47 339 132 0
    (by decide) prime_14 upper_14_339 (lower_trivial (oddPrimorial 14) 7)

theorem upper_16_339 : Upper (oddPrimorial 16) 339 132 :=
  upper_step 15 53 339 132 0
    (by decide) prime_15 upper_15_339 (lower_trivial (oddPrimorial 15) 6)

theorem upper_17_339 : Upper (oddPrimorial 17) 339 132 :=
  upper_step 16 59 339 132 0
    (by decide) prime_16 upper_16_339 (lower_trivial (oddPrimorial 16) 5)

theorem upper_18_339 : Upper (oddPrimorial 18) 339 132 :=
  upper_step 17 61 339 132 0
    (by decide) prime_17 upper_17_339 (lower_trivial (oddPrimorial 17) 5)

theorem upper_19_339 : Upper (oddPrimorial 19) 339 132 :=
  upper_step 18 67 339 132 0
    (by decide) prime_18 upper_18_339 (lower_trivial (oddPrimorial 18) 5)

theorem upper_20_339 : Upper (oddPrimorial 20) 339 132 :=
  upper_step 19 71 339 132 0
    (by decide) prime_19 upper_19_339 (lower_trivial (oddPrimorial 19) 4)

theorem upper_21_339 : Upper (oddPrimorial 21) 339 132 :=
  upper_step 20 73 339 132 0
    (by decide) prime_20 upper_20_339 (lower_trivial (oddPrimorial 20) 4)

theorem upper_22_339 : Upper (oddPrimorial 22) 339 132 :=
  upper_step 21 79 339 132 0
    (by decide) prime_21 upper_21_339 (lower_trivial (oddPrimorial 21) 4)

theorem upper_23_339 : Upper (oddPrimorial 23) 339 132 :=
  upper_step 22 83 339 132 0
    (by decide) prime_22 upper_22_339 (lower_trivial (oddPrimorial 22) 4)

theorem upper_24_339 : Upper (oddPrimorial 24) 339 132 :=
  upper_step 23 89 339 132 0
    (by decide) prime_23 upper_23_339 (lower_trivial (oddPrimorial 23) 3)

theorem upper_25_339 : Upper (oddPrimorial 25) 339 132 :=
  upper_step 24 97 339 132 0
    (by decide) prime_24 upper_24_339 (lower_trivial (oddPrimorial 24) 3)

theorem upper_26_339 : Upper (oddPrimorial 26) 339 132 :=
  upper_step 25 101 339 132 0
    (by decide) prime_25 upper_25_339 (lower_trivial (oddPrimorial 25) 3)

theorem upper_27_339 : Upper (oddPrimorial 27) 339 132 :=
  upper_step 26 103 339 132 0
    (by decide) prime_26 upper_26_339 (lower_trivial (oddPrimorial 26) 3)

theorem upper_28_339 : Upper (oddPrimorial 28) 339 132 :=
  upper_step 27 107 339 132 0
    (by decide) prime_27 upper_27_339 (lower_trivial (oddPrimorial 27) 3)

theorem upper_29_339 : Upper (oddPrimorial 29) 339 132 :=
  upper_step 28 109 339 132 0
    (by decide) prime_28 upper_28_339 (lower_trivial (oddPrimorial 28) 3)

theorem upper_30_339 : Upper (oddPrimorial 30) 339 132 :=
  upper_step 29 113 339 132 0
    (by decide) prime_29 upper_29_339 (lower_trivial (oddPrimorial 29) 3)

theorem upper_31_339 : Upper (oddPrimorial 31) 339 132 :=
  upper_step 30 127 339 132 0
    (by decide) prime_30 upper_30_339 (lower_trivial (oddPrimorial 30) 2)

theorem upper_32_339 : Upper (oddPrimorial 32) 339 132 :=
  upper_step 31 131 339 132 0
    (by decide) prime_31 upper_31_339 (lower_trivial (oddPrimorial 31) 2)

theorem upper_33_339 : Upper (oddPrimorial 33) 339 132 :=
  upper_step 32 137 339 132 0
    (by decide) prime_32 upper_32_339 (lower_trivial (oddPrimorial 32) 2)

theorem upper_34_339 : Upper (oddPrimorial 34) 339 132 :=
  upper_step 33 139 339 132 0
    (by decide) prime_33 upper_33_339 (lower_trivial (oddPrimorial 33) 2)

theorem upper_35_339 : Upper (oddPrimorial 35) 339 132 :=
  upper_step 34 149 339 132 0
    (by decide) prime_34 upper_34_339 (lower_trivial (oddPrimorial 34) 2)

theorem upper_36_339 : Upper (oddPrimorial 36) 339 132 :=
  upper_step 35 151 339 132 0
    (by decide) prime_35 upper_35_339 (lower_trivial (oddPrimorial 35) 2)

theorem upper_37_339 : Upper (oddPrimorial 37) 339 132 :=
  upper_step 36 157 339 132 0
    (by decide) prime_36 upper_36_339 (lower_trivial (oddPrimorial 36) 2)

theorem upper_38_339 : Upper (oddPrimorial 38) 339 132 :=
  upper_step 37 163 339 132 0
    (by decide) prime_37 upper_37_339 (lower_trivial (oddPrimorial 37) 2)

theorem upper_39_339 : Upper (oddPrimorial 39) 339 132 :=
  upper_step 38 167 339 132 0
    (by decide) prime_38 upper_38_339 (lower_trivial (oddPrimorial 38) 2)

theorem upper_40_339 : Upper (oddPrimorial 40) 339 132 :=
  upper_step 39 173 339 132 0
    (by decide) prime_39 upper_39_339 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_339 : Upper (oddPrimorial 41) 339 132 :=
  upper_step 40 179 339 132 0
    (by decide) prime_40 upper_40_339 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_339 : Upper (oddPrimorial 42) 339 132 :=
  upper_step 41 181 339 132 0
    (by decide) prime_41 upper_41_339 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_339 : Upper (oddPrimorial 43) 339 132 :=
  upper_step 42 191 339 132 0
    (by decide) prime_42 upper_42_339 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_339 : Upper (oddPrimorial 44) 339 132 :=
  upper_step 43 193 339 132 0
    (by decide) prime_43 upper_43_339 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_339 : Upper (oddPrimorial 45) 339 132 :=
  upper_step 44 197 339 132 0
    (by decide) prime_44 upper_44_339 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_339 : Upper (oddPrimorial 46) 339 132 :=
  upper_step 45 199 339 132 0
    (by decide) prime_45 upper_45_339 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_339 : Upper (oddPrimorial 47) 339 132 :=
  upper_step 46 211 339 132 0
    (by decide) prime_46 upper_46_339 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_339 : Upper (oddPrimorial 48) 339 132 :=
  upper_step 47 223 339 132 0
    (by decide) prime_47 upper_47_339 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_339 : Upper (oddPrimorial 49) 339 132 :=
  upper_step 48 227 339 132 0
    (by decide) prime_48 upper_48_339 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_339 : Upper (oddPrimorial 50) 339 132 :=
  upper_step 49 229 339 132 0
    (by decide) prime_49 upper_49_339 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_339 : Upper (oddPrimorial 51) 339 132 :=
  upper_step 50 233 339 132 0
    (by decide) prime_50 upper_50_339 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_339 : Upper (oddPrimorial 52) 339 132 :=
  upper_step 51 239 339 132 0
    (by decide) prime_51 upper_51_339 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_339 : Upper (oddPrimorial 53) 339 132 :=
  upper_step 52 241 339 132 0
    (by decide) prime_52 upper_52_339 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_339 : Upper (oddPrimorial 54) 339 132 :=
  upper_step 53 251 339 132 0
    (by decide) prime_53 upper_53_339 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_339 : Upper (oddPrimorial 55) 339 132 :=
  upper_step 54 257 339 132 0
    (by decide) prime_54 upper_54_339 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_339 : Upper (oddPrimorial 56) 339 132 :=
  upper_step 55 263 339 132 0
    (by decide) prime_55 upper_55_339 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_339 : Upper (oddPrimorial 57) 339 132 :=
  upper_step 56 269 339 132 0
    (by decide) prime_56 upper_56_339 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_339 : Upper (oddPrimorial 58) 339 132 :=
  upper_step 57 271 339 132 0
    (by decide) prime_57 upper_57_339 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_339 : Upper (oddPrimorial 59) 339 132 :=
  upper_step 58 277 339 132 0
    (by decide) prime_58 upper_58_339 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_339 : Upper (oddPrimorial 60) 339 132 :=
  upper_step 59 281 339 132 0
    (by decide) prime_59 upper_59_339 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_339 : Upper (oddPrimorial 61) 339 132 :=
  upper_step 60 283 339 132 0
    (by decide) prime_60 upper_60_339 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_339 : Upper (oddPrimorial 62) 339 132 :=
  upper_step 61 293 339 132 0
    (by decide) prime_61 upper_61_339 (lower_trivial (oddPrimorial 61) 1)

theorem upper_63_339 : Upper (oddPrimorial 63) 339 132 :=
  upper_step 62 307 339 132 0
    (by decide) prime_62 upper_62_339 (lower_trivial (oddPrimorial 62) 1)

theorem upper_64_339 : Upper (oddPrimorial 64) 339 132 :=
  upper_step 63 311 339 132 0
    (by decide) prime_63 upper_63_339 (lower_trivial (oddPrimorial 63) 1)

theorem upper_65_339 : Upper (oddPrimorial 65) 339 132 :=
  upper_step 64 313 339 132 0
    (by decide) prime_64 upper_64_339 (lower_trivial (oddPrimorial 64) 1)

theorem upper_66_339 : Upper (oddPrimorial 66) 339 132 :=
  upper_step 65 317 339 132 0
    (by decide) prime_65 upper_65_339 (lower_trivial (oddPrimorial 65) 1)

theorem upper_67_339 : Upper (oddPrimorial 67) 339 132 :=
  upper_step 66 331 339 132 0
    (by decide) prime_66 upper_66_339 (lower_trivial (oddPrimorial 66) 1)

theorem upper_68_339 : Upper (oddPrimorial 68) 339 132 :=
  upper_step 67 337 339 132 0
    (by decide) prime_67 upper_67_339 (lower_trivial (oddPrimorial 67) 1)

theorem upper_4_319 : Upper (oddPrimorial 4) 319 147 :=
  upper_base 319 3 wheel_upper_4

theorem upper_5_319 : Upper (oddPrimorial 5) 319 135 :=
  upper_step 4 11 319 147 12
    (by decide) prime_4 upper_4_319 lower_4_29

theorem upper_6_319 : Upper (oddPrimorial 6) 319 128 :=
  upper_step 5 13 319 135 7
    (by decide) prime_5 upper_5_319 lower_5_24

theorem upper_7_319 : Upper (oddPrimorial 7) 319 125 :=
  upper_step 6 17 319 128 3
    (by decide) prime_6 upper_6_319 lower_6_18

theorem upper_8_319 : Upper (oddPrimorial 8) 319 124 :=
  upper_step 7 19 319 125 1
    (by decide) prime_7 upper_7_319 lower_7_16

theorem upper_9_319 : Upper (oddPrimorial 9) 319 124 :=
  upper_step 8 23 319 124 0
    (by decide) prime_8 upper_8_319 (lower_trivial (oddPrimorial 8) 13)

theorem upper_10_319 : Upper (oddPrimorial 10) 319 124 :=
  upper_step 9 29 319 124 0
    (by decide) prime_9 upper_9_319 (lower_trivial (oddPrimorial 9) 11)

theorem upper_11_319 : Upper (oddPrimorial 11) 319 124 :=
  upper_step 10 31 319 124 0
    (by decide) prime_10 upper_10_319 (lower_trivial (oddPrimorial 10) 10)

theorem upper_12_319 : Upper (oddPrimorial 12) 319 124 :=
  upper_step 11 37 319 124 0
    (by decide) prime_11 upper_11_319 (lower_trivial (oddPrimorial 11) 8)

theorem upper_13_319 : Upper (oddPrimorial 13) 319 124 :=
  upper_step 12 41 319 124 0
    (by decide) prime_12 upper_12_319 (lower_trivial (oddPrimorial 12) 7)

theorem upper_14_319 : Upper (oddPrimorial 14) 319 124 :=
  upper_step 13 43 319 124 0
    (by decide) prime_13 upper_13_319 (lower_trivial (oddPrimorial 13) 7)

theorem upper_15_319 : Upper (oddPrimorial 15) 319 124 :=
  upper_step 14 47 319 124 0
    (by decide) prime_14 upper_14_319 (lower_trivial (oddPrimorial 14) 6)

theorem upper_16_319 : Upper (oddPrimorial 16) 319 124 :=
  upper_step 15 53 319 124 0
    (by decide) prime_15 upper_15_319 (lower_trivial (oddPrimorial 15) 6)

theorem upper_17_319 : Upper (oddPrimorial 17) 319 124 :=
  upper_step 16 59 319 124 0
    (by decide) prime_16 upper_16_319 (lower_trivial (oddPrimorial 16) 5)

theorem upper_18_319 : Upper (oddPrimorial 18) 319 124 :=
  upper_step 17 61 319 124 0
    (by decide) prime_17 upper_17_319 (lower_trivial (oddPrimorial 17) 5)

theorem upper_19_319 : Upper (oddPrimorial 19) 319 124 :=
  upper_step 18 67 319 124 0
    (by decide) prime_18 upper_18_319 (lower_trivial (oddPrimorial 18) 4)

theorem upper_20_319 : Upper (oddPrimorial 20) 319 124 :=
  upper_step 19 71 319 124 0
    (by decide) prime_19 upper_19_319 (lower_trivial (oddPrimorial 19) 4)

theorem upper_21_319 : Upper (oddPrimorial 21) 319 124 :=
  upper_step 20 73 319 124 0
    (by decide) prime_20 upper_20_319 (lower_trivial (oddPrimorial 20) 4)

theorem upper_22_319 : Upper (oddPrimorial 22) 319 124 :=
  upper_step 21 79 319 124 0
    (by decide) prime_21 upper_21_319 (lower_trivial (oddPrimorial 21) 4)

theorem upper_23_319 : Upper (oddPrimorial 23) 319 124 :=
  upper_step 22 83 319 124 0
    (by decide) prime_22 upper_22_319 (lower_trivial (oddPrimorial 22) 3)

theorem upper_24_319 : Upper (oddPrimorial 24) 319 124 :=
  upper_step 23 89 319 124 0
    (by decide) prime_23 upper_23_319 (lower_trivial (oddPrimorial 23) 3)

theorem upper_25_319 : Upper (oddPrimorial 25) 319 124 :=
  upper_step 24 97 319 124 0
    (by decide) prime_24 upper_24_319 (lower_trivial (oddPrimorial 24) 3)

theorem upper_26_319 : Upper (oddPrimorial 26) 319 124 :=
  upper_step 25 101 319 124 0
    (by decide) prime_25 upper_25_319 (lower_trivial (oddPrimorial 25) 3)

theorem upper_27_319 : Upper (oddPrimorial 27) 319 124 :=
  upper_step 26 103 319 124 0
    (by decide) prime_26 upper_26_319 (lower_trivial (oddPrimorial 26) 3)

theorem upper_28_319 : Upper (oddPrimorial 28) 319 124 :=
  upper_step 27 107 319 124 0
    (by decide) prime_27 upper_27_319 (lower_trivial (oddPrimorial 27) 2)

theorem upper_29_319 : Upper (oddPrimorial 29) 319 124 :=
  upper_step 28 109 319 124 0
    (by decide) prime_28 upper_28_319 (lower_trivial (oddPrimorial 28) 2)

theorem upper_30_319 : Upper (oddPrimorial 30) 319 124 :=
  upper_step 29 113 319 124 0
    (by decide) prime_29 upper_29_319 (lower_trivial (oddPrimorial 29) 2)

theorem upper_31_319 : Upper (oddPrimorial 31) 319 124 :=
  upper_step 30 127 319 124 0
    (by decide) prime_30 upper_30_319 (lower_trivial (oddPrimorial 30) 2)

theorem upper_32_319 : Upper (oddPrimorial 32) 319 124 :=
  upper_step 31 131 319 124 0
    (by decide) prime_31 upper_31_319 (lower_trivial (oddPrimorial 31) 2)

theorem upper_33_319 : Upper (oddPrimorial 33) 319 124 :=
  upper_step 32 137 319 124 0
    (by decide) prime_32 upper_32_319 (lower_trivial (oddPrimorial 32) 2)

theorem upper_34_319 : Upper (oddPrimorial 34) 319 124 :=
  upper_step 33 139 319 124 0
    (by decide) prime_33 upper_33_319 (lower_trivial (oddPrimorial 33) 2)

theorem upper_35_319 : Upper (oddPrimorial 35) 319 124 :=
  upper_step 34 149 319 124 0
    (by decide) prime_34 upper_34_319 (lower_trivial (oddPrimorial 34) 2)

theorem upper_36_319 : Upper (oddPrimorial 36) 319 124 :=
  upper_step 35 151 319 124 0
    (by decide) prime_35 upper_35_319 (lower_trivial (oddPrimorial 35) 2)

theorem upper_37_319 : Upper (oddPrimorial 37) 319 124 :=
  upper_step 36 157 319 124 0
    (by decide) prime_36 upper_36_319 (lower_trivial (oddPrimorial 36) 2)

theorem upper_38_319 : Upper (oddPrimorial 38) 319 124 :=
  upper_step 37 163 319 124 0
    (by decide) prime_37 upper_37_319 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_319 : Upper (oddPrimorial 39) 319 124 :=
  upper_step 38 167 319 124 0
    (by decide) prime_38 upper_38_319 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_319 : Upper (oddPrimorial 40) 319 124 :=
  upper_step 39 173 319 124 0
    (by decide) prime_39 upper_39_319 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_319 : Upper (oddPrimorial 41) 319 124 :=
  upper_step 40 179 319 124 0
    (by decide) prime_40 upper_40_319 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_319 : Upper (oddPrimorial 42) 319 124 :=
  upper_step 41 181 319 124 0
    (by decide) prime_41 upper_41_319 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_319 : Upper (oddPrimorial 43) 319 124 :=
  upper_step 42 191 319 124 0
    (by decide) prime_42 upper_42_319 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_319 : Upper (oddPrimorial 44) 319 124 :=
  upper_step 43 193 319 124 0
    (by decide) prime_43 upper_43_319 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_319 : Upper (oddPrimorial 45) 319 124 :=
  upper_step 44 197 319 124 0
    (by decide) prime_44 upper_44_319 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_319 : Upper (oddPrimorial 46) 319 124 :=
  upper_step 45 199 319 124 0
    (by decide) prime_45 upper_45_319 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_319 : Upper (oddPrimorial 47) 319 124 :=
  upper_step 46 211 319 124 0
    (by decide) prime_46 upper_46_319 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_319 : Upper (oddPrimorial 48) 319 124 :=
  upper_step 47 223 319 124 0
    (by decide) prime_47 upper_47_319 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_319 : Upper (oddPrimorial 49) 319 124 :=
  upper_step 48 227 319 124 0
    (by decide) prime_48 upper_48_319 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_319 : Upper (oddPrimorial 50) 319 124 :=
  upper_step 49 229 319 124 0
    (by decide) prime_49 upper_49_319 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_319 : Upper (oddPrimorial 51) 319 124 :=
  upper_step 50 233 319 124 0
    (by decide) prime_50 upper_50_319 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_319 : Upper (oddPrimorial 52) 319 124 :=
  upper_step 51 239 319 124 0
    (by decide) prime_51 upper_51_319 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_319 : Upper (oddPrimorial 53) 319 124 :=
  upper_step 52 241 319 124 0
    (by decide) prime_52 upper_52_319 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_319 : Upper (oddPrimorial 54) 319 124 :=
  upper_step 53 251 319 124 0
    (by decide) prime_53 upper_53_319 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_319 : Upper (oddPrimorial 55) 319 124 :=
  upper_step 54 257 319 124 0
    (by decide) prime_54 upper_54_319 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_319 : Upper (oddPrimorial 56) 319 124 :=
  upper_step 55 263 319 124 0
    (by decide) prime_55 upper_55_319 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_319 : Upper (oddPrimorial 57) 319 124 :=
  upper_step 56 269 319 124 0
    (by decide) prime_56 upper_56_319 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_319 : Upper (oddPrimorial 58) 319 124 :=
  upper_step 57 271 319 124 0
    (by decide) prime_57 upper_57_319 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_319 : Upper (oddPrimorial 59) 319 124 :=
  upper_step 58 277 319 124 0
    (by decide) prime_58 upper_58_319 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_319 : Upper (oddPrimorial 60) 319 124 :=
  upper_step 59 281 319 124 0
    (by decide) prime_59 upper_59_319 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_319 : Upper (oddPrimorial 61) 319 124 :=
  upper_step 60 283 319 124 0
    (by decide) prime_60 upper_60_319 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_319 : Upper (oddPrimorial 62) 319 124 :=
  upper_step 61 293 319 124 0
    (by decide) prime_61 upper_61_319 (lower_trivial (oddPrimorial 61) 1)

theorem upper_63_319 : Upper (oddPrimorial 63) 319 124 :=
  upper_step 62 307 319 124 0
    (by decide) prime_62 upper_62_319 (lower_trivial (oddPrimorial 62) 1)

theorem upper_64_319 : Upper (oddPrimorial 64) 319 124 :=
  upper_step 63 311 319 124 0
    (by decide) prime_63 upper_63_319 (lower_trivial (oddPrimorial 63) 1)

theorem upper_65_319 : Upper (oddPrimorial 65) 319 124 :=
  upper_step 64 313 319 124 0
    (by decide) prime_64 upper_64_319 (lower_trivial (oddPrimorial 64) 1)

theorem upper_66_319 : Upper (oddPrimorial 66) 319 124 :=
  upper_step 65 317 319 124 0
    (by decide) prime_65 upper_65_319 (lower_trivial (oddPrimorial 65) 1)

theorem upper_4_715 : Upper (oddPrimorial 4) 715 328 :=
  upper_base 715 40 wheel_upper_85

theorem upper_5_715 : Upper (oddPrimorial 5) 715 300 :=
  upper_step 4 11 715 328 28
    (by decide) prime_4 upper_4_715 lower_4_65

theorem upper_6_715 : Upper (oddPrimorial 6) 715 281 :=
  upper_step 5 13 715 300 19
    (by decide) prime_5 upper_5_715 lower_5_55

theorem upper_7_715 : Upper (oddPrimorial 7) 715 269 :=
  upper_step 6 17 715 281 12
    (by decide) prime_6 upper_6_715 lower_6_42

theorem upper_8_715 : Upper (oddPrimorial 8) 715 261 :=
  upper_step 7 19 715 269 8
    (by decide) prime_7 upper_7_715 lower_7_37

theorem upper_9_715 : Upper (oddPrimorial 9) 715 257 :=
  upper_step 8 23 715 261 4
    (by decide) prime_8 upper_8_715 lower_8_31

theorem upper_10_715 : Upper (oddPrimorial 10) 715 257 :=
  upper_step 9 29 715 257 0
    (by decide) prime_9 upper_9_715 (lower_trivial (oddPrimorial 9) 24)

theorem upper_11_715 : Upper (oddPrimorial 11) 715 257 :=
  upper_step 10 31 715 257 0
    (by decide) prime_10 upper_10_715 (lower_trivial (oddPrimorial 10) 23)

theorem upper_12_715 : Upper (oddPrimorial 12) 715 257 :=
  upper_step 11 37 715 257 0
    (by decide) prime_11 upper_11_715 (lower_trivial (oddPrimorial 11) 19)

theorem upper_13_715 : Upper (oddPrimorial 13) 715 257 :=
  upper_step 12 41 715 257 0
    (by decide) prime_12 upper_12_715 (lower_trivial (oddPrimorial 12) 17)

theorem upper_14_715 : Upper (oddPrimorial 14) 715 257 :=
  upper_step 13 43 715 257 0
    (by decide) prime_13 upper_13_715 (lower_trivial (oddPrimorial 13) 16)

theorem upper_15_715 : Upper (oddPrimorial 15) 715 257 :=
  upper_step 14 47 715 257 0
    (by decide) prime_14 upper_14_715 (lower_trivial (oddPrimorial 14) 15)

theorem upper_16_715 : Upper (oddPrimorial 16) 715 257 :=
  upper_step 15 53 715 257 0
    (by decide) prime_15 upper_15_715 (lower_trivial (oddPrimorial 15) 13)

theorem upper_17_715 : Upper (oddPrimorial 17) 715 257 :=
  upper_step 16 59 715 257 0
    (by decide) prime_16 upper_16_715 (lower_trivial (oddPrimorial 16) 12)

theorem upper_18_715 : Upper (oddPrimorial 18) 715 257 :=
  upper_step 17 61 715 257 0
    (by decide) prime_17 upper_17_715 (lower_trivial (oddPrimorial 17) 11)

theorem upper_19_715 : Upper (oddPrimorial 19) 715 257 :=
  upper_step 18 67 715 257 0
    (by decide) prime_18 upper_18_715 (lower_trivial (oddPrimorial 18) 10)

theorem upper_20_715 : Upper (oddPrimorial 20) 715 257 :=
  upper_step 19 71 715 257 0
    (by decide) prime_19 upper_19_715 (lower_trivial (oddPrimorial 19) 10)

theorem upper_21_715 : Upper (oddPrimorial 21) 715 257 :=
  upper_step 20 73 715 257 0
    (by decide) prime_20 upper_20_715 (lower_trivial (oddPrimorial 20) 9)

theorem upper_22_715 : Upper (oddPrimorial 22) 715 257 :=
  upper_step 21 79 715 257 0
    (by decide) prime_21 upper_21_715 (lower_trivial (oddPrimorial 21) 9)

theorem upper_23_715 : Upper (oddPrimorial 23) 715 257 :=
  upper_step 22 83 715 257 0
    (by decide) prime_22 upper_22_715 (lower_trivial (oddPrimorial 22) 8)

theorem upper_24_715 : Upper (oddPrimorial 24) 715 257 :=
  upper_step 23 89 715 257 0
    (by decide) prime_23 upper_23_715 (lower_trivial (oddPrimorial 23) 8)

theorem upper_25_715 : Upper (oddPrimorial 25) 715 257 :=
  upper_step 24 97 715 257 0
    (by decide) prime_24 upper_24_715 (lower_trivial (oddPrimorial 24) 7)

theorem upper_26_715 : Upper (oddPrimorial 26) 715 257 :=
  upper_step 25 101 715 257 0
    (by decide) prime_25 upper_25_715 (lower_trivial (oddPrimorial 25) 7)

theorem upper_27_715 : Upper (oddPrimorial 27) 715 257 :=
  upper_step 26 103 715 257 0
    (by decide) prime_26 upper_26_715 (lower_trivial (oddPrimorial 26) 6)

theorem upper_28_715 : Upper (oddPrimorial 28) 715 257 :=
  upper_step 27 107 715 257 0
    (by decide) prime_27 upper_27_715 (lower_trivial (oddPrimorial 27) 6)

theorem upper_29_715 : Upper (oddPrimorial 29) 715 257 :=
  upper_step 28 109 715 257 0
    (by decide) prime_28 upper_28_715 (lower_trivial (oddPrimorial 28) 6)

theorem upper_30_715 : Upper (oddPrimorial 30) 715 257 :=
  upper_step 29 113 715 257 0
    (by decide) prime_29 upper_29_715 (lower_trivial (oddPrimorial 29) 6)

theorem upper_31_715 : Upper (oddPrimorial 31) 715 257 :=
  upper_step 30 127 715 257 0
    (by decide) prime_30 upper_30_715 (lower_trivial (oddPrimorial 30) 5)

theorem upper_32_715 : Upper (oddPrimorial 32) 715 257 :=
  upper_step 31 131 715 257 0
    (by decide) prime_31 upper_31_715 (lower_trivial (oddPrimorial 31) 5)

theorem upper_33_715 : Upper (oddPrimorial 33) 715 257 :=
  upper_step 32 137 715 257 0
    (by decide) prime_32 upper_32_715 (lower_trivial (oddPrimorial 32) 5)

theorem upper_34_715 : Upper (oddPrimorial 34) 715 257 :=
  upper_step 33 139 715 257 0
    (by decide) prime_33 upper_33_715 (lower_trivial (oddPrimorial 33) 5)

theorem upper_35_715 : Upper (oddPrimorial 35) 715 257 :=
  upper_step 34 149 715 257 0
    (by decide) prime_34 upper_34_715 (lower_trivial (oddPrimorial 34) 4)

theorem upper_36_715 : Upper (oddPrimorial 36) 715 257 :=
  upper_step 35 151 715 257 0
    (by decide) prime_35 upper_35_715 (lower_trivial (oddPrimorial 35) 4)

theorem upper_37_715 : Upper (oddPrimorial 37) 715 257 :=
  upper_step 36 157 715 257 0
    (by decide) prime_36 upper_36_715 (lower_trivial (oddPrimorial 36) 4)

theorem upper_38_715 : Upper (oddPrimorial 38) 715 257 :=
  upper_step 37 163 715 257 0
    (by decide) prime_37 upper_37_715 (lower_trivial (oddPrimorial 37) 4)

theorem upper_39_715 : Upper (oddPrimorial 39) 715 257 :=
  upper_step 38 167 715 257 0
    (by decide) prime_38 upper_38_715 (lower_trivial (oddPrimorial 38) 4)

theorem upper_40_715 : Upper (oddPrimorial 40) 715 257 :=
  upper_step 39 173 715 257 0
    (by decide) prime_39 upper_39_715 (lower_trivial (oddPrimorial 39) 4)

theorem upper_41_715 : Upper (oddPrimorial 41) 715 257 :=
  upper_step 40 179 715 257 0
    (by decide) prime_40 upper_40_715 (lower_trivial (oddPrimorial 40) 3)

theorem upper_42_715 : Upper (oddPrimorial 42) 715 257 :=
  upper_step 41 181 715 257 0
    (by decide) prime_41 upper_41_715 (lower_trivial (oddPrimorial 41) 3)

theorem upper_43_715 : Upper (oddPrimorial 43) 715 257 :=
  upper_step 42 191 715 257 0
    (by decide) prime_42 upper_42_715 (lower_trivial (oddPrimorial 42) 3)

theorem upper_44_715 : Upper (oddPrimorial 44) 715 257 :=
  upper_step 43 193 715 257 0
    (by decide) prime_43 upper_43_715 (lower_trivial (oddPrimorial 43) 3)

theorem upper_45_715 : Upper (oddPrimorial 45) 715 257 :=
  upper_step 44 197 715 257 0
    (by decide) prime_44 upper_44_715 (lower_trivial (oddPrimorial 44) 3)

theorem upper_46_715 : Upper (oddPrimorial 46) 715 257 :=
  upper_step 45 199 715 257 0
    (by decide) prime_45 upper_45_715 (lower_trivial (oddPrimorial 45) 3)

theorem upper_47_715 : Upper (oddPrimorial 47) 715 257 :=
  upper_step 46 211 715 257 0
    (by decide) prime_46 upper_46_715 (lower_trivial (oddPrimorial 46) 3)

theorem upper_48_715 : Upper (oddPrimorial 48) 715 257 :=
  upper_step 47 223 715 257 0
    (by decide) prime_47 upper_47_715 (lower_trivial (oddPrimorial 47) 3)

theorem upper_49_715 : Upper (oddPrimorial 49) 715 257 :=
  upper_step 48 227 715 257 0
    (by decide) prime_48 upper_48_715 (lower_trivial (oddPrimorial 48) 3)

theorem upper_50_715 : Upper (oddPrimorial 50) 715 257 :=
  upper_step 49 229 715 257 0
    (by decide) prime_49 upper_49_715 (lower_trivial (oddPrimorial 49) 3)

theorem upper_51_715 : Upper (oddPrimorial 51) 715 257 :=
  upper_step 50 233 715 257 0
    (by decide) prime_50 upper_50_715 (lower_trivial (oddPrimorial 50) 3)

theorem upper_52_715 : Upper (oddPrimorial 52) 715 257 :=
  upper_step 51 239 715 257 0
    (by decide) prime_51 upper_51_715 (lower_trivial (oddPrimorial 51) 2)

theorem upper_53_715 : Upper (oddPrimorial 53) 715 257 :=
  upper_step 52 241 715 257 0
    (by decide) prime_52 upper_52_715 (lower_trivial (oddPrimorial 52) 2)

theorem upper_54_715 : Upper (oddPrimorial 54) 715 257 :=
  upper_step 53 251 715 257 0
    (by decide) prime_53 upper_53_715 (lower_trivial (oddPrimorial 53) 2)

theorem upper_55_715 : Upper (oddPrimorial 55) 715 257 :=
  upper_step 54 257 715 257 0
    (by decide) prime_54 upper_54_715 (lower_trivial (oddPrimorial 54) 2)

theorem upper_56_715 : Upper (oddPrimorial 56) 715 257 :=
  upper_step 55 263 715 257 0
    (by decide) prime_55 upper_55_715 (lower_trivial (oddPrimorial 55) 2)

theorem upper_57_715 : Upper (oddPrimorial 57) 715 257 :=
  upper_step 56 269 715 257 0
    (by decide) prime_56 upper_56_715 (lower_trivial (oddPrimorial 56) 2)

theorem upper_58_715 : Upper (oddPrimorial 58) 715 257 :=
  upper_step 57 271 715 257 0
    (by decide) prime_57 upper_57_715 (lower_trivial (oddPrimorial 57) 2)

theorem upper_59_715 : Upper (oddPrimorial 59) 715 257 :=
  upper_step 58 277 715 257 0
    (by decide) prime_58 upper_58_715 (lower_trivial (oddPrimorial 58) 2)

theorem upper_60_715 : Upper (oddPrimorial 60) 715 257 :=
  upper_step 59 281 715 257 0
    (by decide) prime_59 upper_59_715 (lower_trivial (oddPrimorial 59) 2)

theorem upper_61_715 : Upper (oddPrimorial 61) 715 257 :=
  upper_step 60 283 715 257 0
    (by decide) prime_60 upper_60_715 (lower_trivial (oddPrimorial 60) 2)

theorem upper_62_715 : Upper (oddPrimorial 62) 715 257 :=
  upper_step 61 293 715 257 0
    (by decide) prime_61 upper_61_715 (lower_trivial (oddPrimorial 61) 2)

theorem upper_63_715 : Upper (oddPrimorial 63) 715 257 :=
  upper_step 62 307 715 257 0
    (by decide) prime_62 upper_62_715 (lower_trivial (oddPrimorial 62) 2)

theorem upper_64_715 : Upper (oddPrimorial 64) 715 257 :=
  upper_step 63 311 715 257 0
    (by decide) prime_63 upper_63_715 (lower_trivial (oddPrimorial 63) 2)

theorem lower_4_291 : Lower (oddPrimorial 4) 291 132 :=
  lower_base 291 36 wheel_lower_81

theorem lower_5_291 : Lower (oddPrimorial 5) 291 118 :=
  lower_step 4 11 291 132 14
    (by decide) prime_4 lower_4_291 upper_4_27

theorem upper_4_291 : Upper (oddPrimorial 4) 291 135 :=
  upper_base 291 39 wheel_upper_81

theorem upper_5_291 : Upper (oddPrimorial 5) 291 125 :=
  upper_step 4 11 291 135 10
    (by decide) prime_4 upper_4_291 lower_4_26

theorem upper_6_291 : Upper (oddPrimorial 6) 291 118 :=
  upper_step 5 13 291 125 7
    (by decide) prime_5 upper_5_291 lower_5_22

theorem upper_7_291 : Upper (oddPrimorial 7) 291 116 :=
  upper_step 6 17 291 118 2
    (by decide) prime_6 upper_6_291 lower_6_17

theorem upper_8_291 : Upper (oddPrimorial 8) 291 115 :=
  upper_step 7 19 291 116 1
    (by decide) prime_7 upper_7_291 lower_7_15

theorem upper_9_291 : Upper (oddPrimorial 9) 291 115 :=
  upper_step 8 23 291 115 0
    (by decide) prime_8 upper_8_291 (lower_trivial (oddPrimorial 8) 12)

theorem upper_10_291 : Upper (oddPrimorial 10) 291 115 :=
  upper_step 9 29 291 115 0
    (by decide) prime_9 upper_9_291 (lower_trivial (oddPrimorial 9) 10)

theorem upper_11_291 : Upper (oddPrimorial 11) 291 115 :=
  upper_step 10 31 291 115 0
    (by decide) prime_10 upper_10_291 (lower_trivial (oddPrimorial 10) 9)

theorem upper_12_291 : Upper (oddPrimorial 12) 291 115 :=
  upper_step 11 37 291 115 0
    (by decide) prime_11 upper_11_291 (lower_trivial (oddPrimorial 11) 7)

theorem upper_13_291 : Upper (oddPrimorial 13) 291 115 :=
  upper_step 12 41 291 115 0
    (by decide) prime_12 upper_12_291 (lower_trivial (oddPrimorial 12) 7)

theorem upper_14_291 : Upper (oddPrimorial 14) 291 115 :=
  upper_step 13 43 291 115 0
    (by decide) prime_13 upper_13_291 (lower_trivial (oddPrimorial 13) 6)

theorem upper_15_291 : Upper (oddPrimorial 15) 291 115 :=
  upper_step 14 47 291 115 0
    (by decide) prime_14 upper_14_291 (lower_trivial (oddPrimorial 14) 6)

theorem upper_16_291 : Upper (oddPrimorial 16) 291 115 :=
  upper_step 15 53 291 115 0
    (by decide) prime_15 upper_15_291 (lower_trivial (oddPrimorial 15) 5)

theorem upper_17_291 : Upper (oddPrimorial 17) 291 115 :=
  upper_step 16 59 291 115 0
    (by decide) prime_16 upper_16_291 (lower_trivial (oddPrimorial 16) 4)

theorem upper_18_291 : Upper (oddPrimorial 18) 291 115 :=
  upper_step 17 61 291 115 0
    (by decide) prime_17 upper_17_291 (lower_trivial (oddPrimorial 17) 4)

theorem upper_19_291 : Upper (oddPrimorial 19) 291 115 :=
  upper_step 18 67 291 115 0
    (by decide) prime_18 upper_18_291 (lower_trivial (oddPrimorial 18) 4)

theorem upper_20_291 : Upper (oddPrimorial 20) 291 115 :=
  upper_step 19 71 291 115 0
    (by decide) prime_19 upper_19_291 (lower_trivial (oddPrimorial 19) 4)

theorem upper_21_291 : Upper (oddPrimorial 21) 291 115 :=
  upper_step 20 73 291 115 0
    (by decide) prime_20 upper_20_291 (lower_trivial (oddPrimorial 20) 3)

theorem upper_22_291 : Upper (oddPrimorial 22) 291 115 :=
  upper_step 21 79 291 115 0
    (by decide) prime_21 upper_21_291 (lower_trivial (oddPrimorial 21) 3)

theorem upper_23_291 : Upper (oddPrimorial 23) 291 115 :=
  upper_step 22 83 291 115 0
    (by decide) prime_22 upper_22_291 (lower_trivial (oddPrimorial 22) 3)

theorem upper_24_291 : Upper (oddPrimorial 24) 291 115 :=
  upper_step 23 89 291 115 0
    (by decide) prime_23 upper_23_291 (lower_trivial (oddPrimorial 23) 3)

theorem upper_25_291 : Upper (oddPrimorial 25) 291 115 :=
  upper_step 24 97 291 115 0
    (by decide) prime_24 upper_24_291 (lower_trivial (oddPrimorial 24) 3)

theorem upper_26_291 : Upper (oddPrimorial 26) 291 115 :=
  upper_step 25 101 291 115 0
    (by decide) prime_25 upper_25_291 (lower_trivial (oddPrimorial 25) 2)

theorem upper_27_291 : Upper (oddPrimorial 27) 291 115 :=
  upper_step 26 103 291 115 0
    (by decide) prime_26 upper_26_291 (lower_trivial (oddPrimorial 26) 2)

theorem upper_28_291 : Upper (oddPrimorial 28) 291 115 :=
  upper_step 27 107 291 115 0
    (by decide) prime_27 upper_27_291 (lower_trivial (oddPrimorial 27) 2)

theorem upper_29_291 : Upper (oddPrimorial 29) 291 115 :=
  upper_step 28 109 291 115 0
    (by decide) prime_28 upper_28_291 (lower_trivial (oddPrimorial 28) 2)

theorem upper_30_291 : Upper (oddPrimorial 30) 291 115 :=
  upper_step 29 113 291 115 0
    (by decide) prime_29 upper_29_291 (lower_trivial (oddPrimorial 29) 2)

theorem upper_31_291 : Upper (oddPrimorial 31) 291 115 :=
  upper_step 30 127 291 115 0
    (by decide) prime_30 upper_30_291 (lower_trivial (oddPrimorial 30) 2)

theorem upper_32_291 : Upper (oddPrimorial 32) 291 115 :=
  upper_step 31 131 291 115 0
    (by decide) prime_31 upper_31_291 (lower_trivial (oddPrimorial 31) 2)

theorem upper_33_291 : Upper (oddPrimorial 33) 291 115 :=
  upper_step 32 137 291 115 0
    (by decide) prime_32 upper_32_291 (lower_trivial (oddPrimorial 32) 2)

theorem upper_34_291 : Upper (oddPrimorial 34) 291 115 :=
  upper_step 33 139 291 115 0
    (by decide) prime_33 upper_33_291 (lower_trivial (oddPrimorial 33) 2)

theorem upper_35_291 : Upper (oddPrimorial 35) 291 115 :=
  upper_step 34 149 291 115 0
    (by decide) prime_34 upper_34_291 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_291 : Upper (oddPrimorial 36) 291 115 :=
  upper_step 35 151 291 115 0
    (by decide) prime_35 upper_35_291 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_291 : Upper (oddPrimorial 37) 291 115 :=
  upper_step 36 157 291 115 0
    (by decide) prime_36 upper_36_291 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_291 : Upper (oddPrimorial 38) 291 115 :=
  upper_step 37 163 291 115 0
    (by decide) prime_37 upper_37_291 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_291 : Upper (oddPrimorial 39) 291 115 :=
  upper_step 38 167 291 115 0
    (by decide) prime_38 upper_38_291 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_291 : Upper (oddPrimorial 40) 291 115 :=
  upper_step 39 173 291 115 0
    (by decide) prime_39 upper_39_291 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_291 : Upper (oddPrimorial 41) 291 115 :=
  upper_step 40 179 291 115 0
    (by decide) prime_40 upper_40_291 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_291 : Upper (oddPrimorial 42) 291 115 :=
  upper_step 41 181 291 115 0
    (by decide) prime_41 upper_41_291 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_291 : Upper (oddPrimorial 43) 291 115 :=
  upper_step 42 191 291 115 0
    (by decide) prime_42 upper_42_291 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_291 : Upper (oddPrimorial 44) 291 115 :=
  upper_step 43 193 291 115 0
    (by decide) prime_43 upper_43_291 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_291 : Upper (oddPrimorial 45) 291 115 :=
  upper_step 44 197 291 115 0
    (by decide) prime_44 upper_44_291 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_291 : Upper (oddPrimorial 46) 291 115 :=
  upper_step 45 199 291 115 0
    (by decide) prime_45 upper_45_291 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_291 : Upper (oddPrimorial 47) 291 115 :=
  upper_step 46 211 291 115 0
    (by decide) prime_46 upper_46_291 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_291 : Upper (oddPrimorial 48) 291 115 :=
  upper_step 47 223 291 115 0
    (by decide) prime_47 upper_47_291 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_291 : Upper (oddPrimorial 49) 291 115 :=
  upper_step 48 227 291 115 0
    (by decide) prime_48 upper_48_291 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_291 : Upper (oddPrimorial 50) 291 115 :=
  upper_step 49 229 291 115 0
    (by decide) prime_49 upper_49_291 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_291 : Upper (oddPrimorial 51) 291 115 :=
  upper_step 50 233 291 115 0
    (by decide) prime_50 upper_50_291 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_291 : Upper (oddPrimorial 52) 291 115 :=
  upper_step 51 239 291 115 0
    (by decide) prime_51 upper_51_291 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_291 : Upper (oddPrimorial 53) 291 115 :=
  upper_step 52 241 291 115 0
    (by decide) prime_52 upper_52_291 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_291 : Upper (oddPrimorial 54) 291 115 :=
  upper_step 53 251 291 115 0
    (by decide) prime_53 upper_53_291 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_291 : Upper (oddPrimorial 55) 291 115 :=
  upper_step 54 257 291 115 0
    (by decide) prime_54 upper_54_291 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_291 : Upper (oddPrimorial 56) 291 115 :=
  upper_step 55 263 291 115 0
    (by decide) prime_55 upper_55_291 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_291 : Upper (oddPrimorial 57) 291 115 :=
  upper_step 56 269 291 115 0
    (by decide) prime_56 upper_56_291 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_291 : Upper (oddPrimorial 58) 291 115 :=
  upper_step 57 271 291 115 0
    (by decide) prime_57 upper_57_291 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_291 : Upper (oddPrimorial 59) 291 115 :=
  upper_step 58 277 291 115 0
    (by decide) prime_58 upper_58_291 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_291 : Upper (oddPrimorial 60) 291 115 :=
  upper_step 59 281 291 115 0
    (by decide) prime_59 upper_59_291 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_291 : Upper (oddPrimorial 61) 291 115 :=
  upper_step 60 283 291 115 0
    (by decide) prime_60 upper_60_291 (lower_trivial (oddPrimorial 60) 1)

theorem lower_4_273 : Lower (oddPrimorial 4) 273 124 :=
  lower_base 273 28 wheel_lower_63

theorem lower_5_273 : Lower (oddPrimorial 5) 273 111 :=
  lower_step 4 11 273 124 13
    (by decide) prime_4 lower_4_273 upper_4_25

theorem lower_6_273 : Lower (oddPrimorial 6) 273 100 :=
  lower_step 5 13 273 111 11
    (by decide) prime_5 lower_5_273 upper_5_21

theorem lower_7_273 : Lower (oddPrimorial 7) 273 90 :=
  lower_step 6 17 273 100 10
    (by decide) prime_6 lower_6_273 upper_6_17

theorem upper_4_273 : Upper (oddPrimorial 4) 273 126 :=
  upper_base 273 30 wheel_upper_63

theorem upper_5_273 : Upper (oddPrimorial 5) 273 117 :=
  upper_step 4 11 273 126 9
    (by decide) prime_4 upper_4_273 lower_4_24

theorem upper_6_273 : Upper (oddPrimorial 6) 273 111 :=
  upper_step 5 13 273 117 6
    (by decide) prime_5 upper_5_273 lower_5_21

theorem upper_7_273 : Upper (oddPrimorial 7) 273 109 :=
  upper_step 6 17 273 111 2
    (by decide) prime_6 upper_6_273 lower_6_16

theorem upper_8_273 : Upper (oddPrimorial 8) 273 109 :=
  upper_step 7 19 273 109 0
    (by decide) prime_7 upper_7_273 (lower_trivial (oddPrimorial 7) 14)

theorem upper_9_273 : Upper (oddPrimorial 9) 273 109 :=
  upper_step 8 23 273 109 0
    (by decide) prime_8 upper_8_273 (lower_trivial (oddPrimorial 8) 11)

theorem upper_10_273 : Upper (oddPrimorial 10) 273 109 :=
  upper_step 9 29 273 109 0
    (by decide) prime_9 upper_9_273 (lower_trivial (oddPrimorial 9) 9)

theorem upper_11_273 : Upper (oddPrimorial 11) 273 109 :=
  upper_step 10 31 273 109 0
    (by decide) prime_10 upper_10_273 (lower_trivial (oddPrimorial 10) 8)

theorem upper_12_273 : Upper (oddPrimorial 12) 273 109 :=
  upper_step 11 37 273 109 0
    (by decide) prime_11 upper_11_273 (lower_trivial (oddPrimorial 11) 7)

theorem upper_13_273 : Upper (oddPrimorial 13) 273 109 :=
  upper_step 12 41 273 109 0
    (by decide) prime_12 upper_12_273 (lower_trivial (oddPrimorial 12) 6)

theorem upper_14_273 : Upper (oddPrimorial 14) 273 109 :=
  upper_step 13 43 273 109 0
    (by decide) prime_13 upper_13_273 (lower_trivial (oddPrimorial 13) 6)

theorem upper_15_273 : Upper (oddPrimorial 15) 273 109 :=
  upper_step 14 47 273 109 0
    (by decide) prime_14 upper_14_273 (lower_trivial (oddPrimorial 14) 5)

theorem upper_16_273 : Upper (oddPrimorial 16) 273 109 :=
  upper_step 15 53 273 109 0
    (by decide) prime_15 upper_15_273 (lower_trivial (oddPrimorial 15) 5)

theorem upper_17_273 : Upper (oddPrimorial 17) 273 109 :=
  upper_step 16 59 273 109 0
    (by decide) prime_16 upper_16_273 (lower_trivial (oddPrimorial 16) 4)

theorem upper_18_273 : Upper (oddPrimorial 18) 273 109 :=
  upper_step 17 61 273 109 0
    (by decide) prime_17 upper_17_273 (lower_trivial (oddPrimorial 17) 4)

theorem upper_19_273 : Upper (oddPrimorial 19) 273 109 :=
  upper_step 18 67 273 109 0
    (by decide) prime_18 upper_18_273 (lower_trivial (oddPrimorial 18) 4)

theorem upper_20_273 : Upper (oddPrimorial 20) 273 109 :=
  upper_step 19 71 273 109 0
    (by decide) prime_19 upper_19_273 (lower_trivial (oddPrimorial 19) 3)

theorem upper_21_273 : Upper (oddPrimorial 21) 273 109 :=
  upper_step 20 73 273 109 0
    (by decide) prime_20 upper_20_273 (lower_trivial (oddPrimorial 20) 3)

theorem upper_22_273 : Upper (oddPrimorial 22) 273 109 :=
  upper_step 21 79 273 109 0
    (by decide) prime_21 upper_21_273 (lower_trivial (oddPrimorial 21) 3)

theorem upper_23_273 : Upper (oddPrimorial 23) 273 109 :=
  upper_step 22 83 273 109 0
    (by decide) prime_22 upper_22_273 (lower_trivial (oddPrimorial 22) 3)

theorem upper_24_273 : Upper (oddPrimorial 24) 273 109 :=
  upper_step 23 89 273 109 0
    (by decide) prime_23 upper_23_273 (lower_trivial (oddPrimorial 23) 3)

theorem upper_25_273 : Upper (oddPrimorial 25) 273 109 :=
  upper_step 24 97 273 109 0
    (by decide) prime_24 upper_24_273 (lower_trivial (oddPrimorial 24) 2)

theorem upper_26_273 : Upper (oddPrimorial 26) 273 109 :=
  upper_step 25 101 273 109 0
    (by decide) prime_25 upper_25_273 (lower_trivial (oddPrimorial 25) 2)

theorem upper_27_273 : Upper (oddPrimorial 27) 273 109 :=
  upper_step 26 103 273 109 0
    (by decide) prime_26 upper_26_273 (lower_trivial (oddPrimorial 26) 2)

theorem upper_28_273 : Upper (oddPrimorial 28) 273 109 :=
  upper_step 27 107 273 109 0
    (by decide) prime_27 upper_27_273 (lower_trivial (oddPrimorial 27) 2)

theorem upper_29_273 : Upper (oddPrimorial 29) 273 109 :=
  upper_step 28 109 273 109 0
    (by decide) prime_28 upper_28_273 (lower_trivial (oddPrimorial 28) 2)

theorem upper_30_273 : Upper (oddPrimorial 30) 273 109 :=
  upper_step 29 113 273 109 0
    (by decide) prime_29 upper_29_273 (lower_trivial (oddPrimorial 29) 2)

theorem upper_31_273 : Upper (oddPrimorial 31) 273 109 :=
  upper_step 30 127 273 109 0
    (by decide) prime_30 upper_30_273 (lower_trivial (oddPrimorial 30) 2)

theorem upper_32_273 : Upper (oddPrimorial 32) 273 109 :=
  upper_step 31 131 273 109 0
    (by decide) prime_31 upper_31_273 (lower_trivial (oddPrimorial 31) 2)

theorem upper_33_273 : Upper (oddPrimorial 33) 273 109 :=
  upper_step 32 137 273 109 0
    (by decide) prime_32 upper_32_273 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_273 : Upper (oddPrimorial 34) 273 109 :=
  upper_step 33 139 273 109 0
    (by decide) prime_33 upper_33_273 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_273 : Upper (oddPrimorial 35) 273 109 :=
  upper_step 34 149 273 109 0
    (by decide) prime_34 upper_34_273 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_273 : Upper (oddPrimorial 36) 273 109 :=
  upper_step 35 151 273 109 0
    (by decide) prime_35 upper_35_273 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_273 : Upper (oddPrimorial 37) 273 109 :=
  upper_step 36 157 273 109 0
    (by decide) prime_36 upper_36_273 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_273 : Upper (oddPrimorial 38) 273 109 :=
  upper_step 37 163 273 109 0
    (by decide) prime_37 upper_37_273 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_273 : Upper (oddPrimorial 39) 273 109 :=
  upper_step 38 167 273 109 0
    (by decide) prime_38 upper_38_273 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_273 : Upper (oddPrimorial 40) 273 109 :=
  upper_step 39 173 273 109 0
    (by decide) prime_39 upper_39_273 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_273 : Upper (oddPrimorial 41) 273 109 :=
  upper_step 40 179 273 109 0
    (by decide) prime_40 upper_40_273 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_273 : Upper (oddPrimorial 42) 273 109 :=
  upper_step 41 181 273 109 0
    (by decide) prime_41 upper_41_273 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_273 : Upper (oddPrimorial 43) 273 109 :=
  upper_step 42 191 273 109 0
    (by decide) prime_42 upper_42_273 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_273 : Upper (oddPrimorial 44) 273 109 :=
  upper_step 43 193 273 109 0
    (by decide) prime_43 upper_43_273 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_273 : Upper (oddPrimorial 45) 273 109 :=
  upper_step 44 197 273 109 0
    (by decide) prime_44 upper_44_273 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_273 : Upper (oddPrimorial 46) 273 109 :=
  upper_step 45 199 273 109 0
    (by decide) prime_45 upper_45_273 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_273 : Upper (oddPrimorial 47) 273 109 :=
  upper_step 46 211 273 109 0
    (by decide) prime_46 upper_46_273 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_273 : Upper (oddPrimorial 48) 273 109 :=
  upper_step 47 223 273 109 0
    (by decide) prime_47 upper_47_273 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_273 : Upper (oddPrimorial 49) 273 109 :=
  upper_step 48 227 273 109 0
    (by decide) prime_48 upper_48_273 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_273 : Upper (oddPrimorial 50) 273 109 :=
  upper_step 49 229 273 109 0
    (by decide) prime_49 upper_49_273 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_273 : Upper (oddPrimorial 51) 273 109 :=
  upper_step 50 233 273 109 0
    (by decide) prime_50 upper_50_273 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_273 : Upper (oddPrimorial 52) 273 109 :=
  upper_step 51 239 273 109 0
    (by decide) prime_51 upper_51_273 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_273 : Upper (oddPrimorial 53) 273 109 :=
  upper_step 52 241 273 109 0
    (by decide) prime_52 upper_52_273 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_273 : Upper (oddPrimorial 54) 273 109 :=
  upper_step 53 251 273 109 0
    (by decide) prime_53 upper_53_273 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_273 : Upper (oddPrimorial 55) 273 109 :=
  upper_step 54 257 273 109 0
    (by decide) prime_54 upper_54_273 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_273 : Upper (oddPrimorial 56) 273 109 :=
  upper_step 55 263 273 109 0
    (by decide) prime_55 upper_55_273 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_273 : Upper (oddPrimorial 57) 273 109 :=
  upper_step 56 269 273 109 0
    (by decide) prime_56 upper_56_273 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_273 : Upper (oddPrimorial 58) 273 109 :=
  upper_step 57 271 273 109 0
    (by decide) prime_57 upper_57_273 (lower_trivial (oddPrimorial 57) 1)

theorem upper_4_298 : Upper (oddPrimorial 4) 298 138 :=
  upper_base 298 42 wheel_upper_88

theorem upper_5_298 : Upper (oddPrimorial 5) 298 127 :=
  upper_step 4 11 298 138 11
    (by decide) prime_4 upper_4_298 lower_4_27

theorem upper_6_298 : Upper (oddPrimorial 6) 298 120 :=
  upper_step 5 13 298 127 7
    (by decide) prime_5 upper_5_298 lower_5_22

theorem upper_7_298 : Upper (oddPrimorial 7) 298 118 :=
  upper_step 6 17 298 120 2
    (by decide) prime_6 upper_6_298 lower_6_17

theorem upper_8_298 : Upper (oddPrimorial 8) 298 117 :=
  upper_step 7 19 298 118 1
    (by decide) prime_7 upper_7_298 lower_7_15

theorem upper_9_298 : Upper (oddPrimorial 9) 298 117 :=
  upper_step 8 23 298 117 0
    (by decide) prime_8 upper_8_298 (lower_trivial (oddPrimorial 8) 12)

theorem upper_10_298 : Upper (oddPrimorial 10) 298 117 :=
  upper_step 9 29 298 117 0
    (by decide) prime_9 upper_9_298 (lower_trivial (oddPrimorial 9) 10)

theorem upper_11_298 : Upper (oddPrimorial 11) 298 117 :=
  upper_step 10 31 298 117 0
    (by decide) prime_10 upper_10_298 (lower_trivial (oddPrimorial 10) 9)

theorem upper_12_298 : Upper (oddPrimorial 12) 298 117 :=
  upper_step 11 37 298 117 0
    (by decide) prime_11 upper_11_298 (lower_trivial (oddPrimorial 11) 8)

theorem upper_13_298 : Upper (oddPrimorial 13) 298 117 :=
  upper_step 12 41 298 117 0
    (by decide) prime_12 upper_12_298 (lower_trivial (oddPrimorial 12) 7)

theorem upper_14_298 : Upper (oddPrimorial 14) 298 117 :=
  upper_step 13 43 298 117 0
    (by decide) prime_13 upper_13_298 (lower_trivial (oddPrimorial 13) 6)

theorem upper_15_298 : Upper (oddPrimorial 15) 298 117 :=
  upper_step 14 47 298 117 0
    (by decide) prime_14 upper_14_298 (lower_trivial (oddPrimorial 14) 6)

theorem upper_16_298 : Upper (oddPrimorial 16) 298 117 :=
  upper_step 15 53 298 117 0
    (by decide) prime_15 upper_15_298 (lower_trivial (oddPrimorial 15) 5)

theorem upper_17_298 : Upper (oddPrimorial 17) 298 117 :=
  upper_step 16 59 298 117 0
    (by decide) prime_16 upper_16_298 (lower_trivial (oddPrimorial 16) 5)

theorem upper_18_298 : Upper (oddPrimorial 18) 298 117 :=
  upper_step 17 61 298 117 0
    (by decide) prime_17 upper_17_298 (lower_trivial (oddPrimorial 17) 4)

theorem upper_19_298 : Upper (oddPrimorial 19) 298 117 :=
  upper_step 18 67 298 117 0
    (by decide) prime_18 upper_18_298 (lower_trivial (oddPrimorial 18) 4)

theorem upper_20_298 : Upper (oddPrimorial 20) 298 117 :=
  upper_step 19 71 298 117 0
    (by decide) prime_19 upper_19_298 (lower_trivial (oddPrimorial 19) 4)

theorem upper_21_298 : Upper (oddPrimorial 21) 298 117 :=
  upper_step 20 73 298 117 0
    (by decide) prime_20 upper_20_298 (lower_trivial (oddPrimorial 20) 4)

theorem upper_22_298 : Upper (oddPrimorial 22) 298 117 :=
  upper_step 21 79 298 117 0
    (by decide) prime_21 upper_21_298 (lower_trivial (oddPrimorial 21) 3)

theorem upper_23_298 : Upper (oddPrimorial 23) 298 117 :=
  upper_step 22 83 298 117 0
    (by decide) prime_22 upper_22_298 (lower_trivial (oddPrimorial 22) 3)

theorem upper_24_298 : Upper (oddPrimorial 24) 298 117 :=
  upper_step 23 89 298 117 0
    (by decide) prime_23 upper_23_298 (lower_trivial (oddPrimorial 23) 3)

theorem upper_25_298 : Upper (oddPrimorial 25) 298 117 :=
  upper_step 24 97 298 117 0
    (by decide) prime_24 upper_24_298 (lower_trivial (oddPrimorial 24) 3)

theorem upper_26_298 : Upper (oddPrimorial 26) 298 117 :=
  upper_step 25 101 298 117 0
    (by decide) prime_25 upper_25_298 (lower_trivial (oddPrimorial 25) 2)

theorem upper_27_298 : Upper (oddPrimorial 27) 298 117 :=
  upper_step 26 103 298 117 0
    (by decide) prime_26 upper_26_298 (lower_trivial (oddPrimorial 26) 2)

theorem upper_28_298 : Upper (oddPrimorial 28) 298 117 :=
  upper_step 27 107 298 117 0
    (by decide) prime_27 upper_27_298 (lower_trivial (oddPrimorial 27) 2)

theorem upper_29_298 : Upper (oddPrimorial 29) 298 117 :=
  upper_step 28 109 298 117 0
    (by decide) prime_28 upper_28_298 (lower_trivial (oddPrimorial 28) 2)

theorem upper_30_298 : Upper (oddPrimorial 30) 298 117 :=
  upper_step 29 113 298 117 0
    (by decide) prime_29 upper_29_298 (lower_trivial (oddPrimorial 29) 2)

theorem upper_31_298 : Upper (oddPrimorial 31) 298 117 :=
  upper_step 30 127 298 117 0
    (by decide) prime_30 upper_30_298 (lower_trivial (oddPrimorial 30) 2)

theorem upper_32_298 : Upper (oddPrimorial 32) 298 117 :=
  upper_step 31 131 298 117 0
    (by decide) prime_31 upper_31_298 (lower_trivial (oddPrimorial 31) 2)

theorem upper_33_298 : Upper (oddPrimorial 33) 298 117 :=
  upper_step 32 137 298 117 0
    (by decide) prime_32 upper_32_298 (lower_trivial (oddPrimorial 32) 2)

theorem upper_34_298 : Upper (oddPrimorial 34) 298 117 :=
  upper_step 33 139 298 117 0
    (by decide) prime_33 upper_33_298 (lower_trivial (oddPrimorial 33) 2)

theorem upper_35_298 : Upper (oddPrimorial 35) 298 117 :=
  upper_step 34 149 298 117 0
    (by decide) prime_34 upper_34_298 (lower_trivial (oddPrimorial 34) 2)

theorem upper_36_298 : Upper (oddPrimorial 36) 298 117 :=
  upper_step 35 151 298 117 0
    (by decide) prime_35 upper_35_298 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_298 : Upper (oddPrimorial 37) 298 117 :=
  upper_step 36 157 298 117 0
    (by decide) prime_36 upper_36_298 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_298 : Upper (oddPrimorial 38) 298 117 :=
  upper_step 37 163 298 117 0
    (by decide) prime_37 upper_37_298 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_298 : Upper (oddPrimorial 39) 298 117 :=
  upper_step 38 167 298 117 0
    (by decide) prime_38 upper_38_298 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_298 : Upper (oddPrimorial 40) 298 117 :=
  upper_step 39 173 298 117 0
    (by decide) prime_39 upper_39_298 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_298 : Upper (oddPrimorial 41) 298 117 :=
  upper_step 40 179 298 117 0
    (by decide) prime_40 upper_40_298 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_298 : Upper (oddPrimorial 42) 298 117 :=
  upper_step 41 181 298 117 0
    (by decide) prime_41 upper_41_298 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_298 : Upper (oddPrimorial 43) 298 117 :=
  upper_step 42 191 298 117 0
    (by decide) prime_42 upper_42_298 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_298 : Upper (oddPrimorial 44) 298 117 :=
  upper_step 43 193 298 117 0
    (by decide) prime_43 upper_43_298 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_298 : Upper (oddPrimorial 45) 298 117 :=
  upper_step 44 197 298 117 0
    (by decide) prime_44 upper_44_298 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_298 : Upper (oddPrimorial 46) 298 117 :=
  upper_step 45 199 298 117 0
    (by decide) prime_45 upper_45_298 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_298 : Upper (oddPrimorial 47) 298 117 :=
  upper_step 46 211 298 117 0
    (by decide) prime_46 upper_46_298 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_298 : Upper (oddPrimorial 48) 298 117 :=
  upper_step 47 223 298 117 0
    (by decide) prime_47 upper_47_298 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_298 : Upper (oddPrimorial 49) 298 117 :=
  upper_step 48 227 298 117 0
    (by decide) prime_48 upper_48_298 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_298 : Upper (oddPrimorial 50) 298 117 :=
  upper_step 49 229 298 117 0
    (by decide) prime_49 upper_49_298 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_298 : Upper (oddPrimorial 51) 298 117 :=
  upper_step 50 233 298 117 0
    (by decide) prime_50 upper_50_298 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_298 : Upper (oddPrimorial 52) 298 117 :=
  upper_step 51 239 298 117 0
    (by decide) prime_51 upper_51_298 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_298 : Upper (oddPrimorial 53) 298 117 :=
  upper_step 52 241 298 117 0
    (by decide) prime_52 upper_52_298 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_298 : Upper (oddPrimorial 54) 298 117 :=
  upper_step 53 251 298 117 0
    (by decide) prime_53 upper_53_298 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_298 : Upper (oddPrimorial 55) 298 117 :=
  upper_step 54 257 298 117 0
    (by decide) prime_54 upper_54_298 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_298 : Upper (oddPrimorial 56) 298 117 :=
  upper_step 55 263 298 117 0
    (by decide) prime_55 upper_55_298 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_298 : Upper (oddPrimorial 57) 298 117 :=
  upper_step 56 269 298 117 0
    (by decide) prime_56 upper_56_298 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_298 : Upper (oddPrimorial 58) 298 117 :=
  upper_step 57 271 298 117 0
    (by decide) prime_57 upper_57_298 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_298 : Upper (oddPrimorial 59) 298 117 :=
  upper_step 58 277 298 117 0
    (by decide) prime_58 upper_58_298 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_298 : Upper (oddPrimorial 60) 298 117 :=
  upper_step 59 281 298 117 0
    (by decide) prime_59 upper_59_298 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_298 : Upper (oddPrimorial 61) 298 117 :=
  upper_step 60 283 298 117 0
    (by decide) prime_60 upper_60_298 (lower_trivial (oddPrimorial 60) 1)

theorem upper_62_298 : Upper (oddPrimorial 62) 298 117 :=
  upper_step 61 293 298 117 0
    (by decide) prime_61 upper_61_298 (lower_trivial (oddPrimorial 61) 1)

theorem upper_4_285 : Upper (oddPrimorial 4) 285 132 :=
  upper_base 285 36 wheel_upper_75

theorem upper_5_285 : Upper (oddPrimorial 5) 285 122 :=
  upper_step 4 11 285 132 10
    (by decide) prime_4 upper_4_285 lower_4_25

theorem upper_6_285 : Upper (oddPrimorial 6) 285 116 :=
  upper_step 5 13 285 122 6
    (by decide) prime_5 upper_5_285 lower_5_21

theorem upper_7_285 : Upper (oddPrimorial 7) 285 114 :=
  upper_step 6 17 285 116 2
    (by decide) prime_6 upper_6_285 lower_6_16

theorem upper_8_285 : Upper (oddPrimorial 8) 285 113 :=
  upper_step 7 19 285 114 1
    (by decide) prime_7 upper_7_285 lower_7_15

theorem upper_9_285 : Upper (oddPrimorial 9) 285 113 :=
  upper_step 8 23 285 113 0
    (by decide) prime_8 upper_8_285 (lower_trivial (oddPrimorial 8) 12)

theorem upper_10_285 : Upper (oddPrimorial 10) 285 113 :=
  upper_step 9 29 285 113 0
    (by decide) prime_9 upper_9_285 (lower_trivial (oddPrimorial 9) 9)

theorem upper_11_285 : Upper (oddPrimorial 11) 285 113 :=
  upper_step 10 31 285 113 0
    (by decide) prime_10 upper_10_285 (lower_trivial (oddPrimorial 10) 9)

theorem upper_12_285 : Upper (oddPrimorial 12) 285 113 :=
  upper_step 11 37 285 113 0
    (by decide) prime_11 upper_11_285 (lower_trivial (oddPrimorial 11) 7)

theorem upper_13_285 : Upper (oddPrimorial 13) 285 113 :=
  upper_step 12 41 285 113 0
    (by decide) prime_12 upper_12_285 (lower_trivial (oddPrimorial 12) 6)

theorem upper_14_285 : Upper (oddPrimorial 14) 285 113 :=
  upper_step 13 43 285 113 0
    (by decide) prime_13 upper_13_285 (lower_trivial (oddPrimorial 13) 6)

theorem upper_15_285 : Upper (oddPrimorial 15) 285 113 :=
  upper_step 14 47 285 113 0
    (by decide) prime_14 upper_14_285 (lower_trivial (oddPrimorial 14) 6)

theorem upper_16_285 : Upper (oddPrimorial 16) 285 113 :=
  upper_step 15 53 285 113 0
    (by decide) prime_15 upper_15_285 (lower_trivial (oddPrimorial 15) 5)

theorem upper_17_285 : Upper (oddPrimorial 17) 285 113 :=
  upper_step 16 59 285 113 0
    (by decide) prime_16 upper_16_285 (lower_trivial (oddPrimorial 16) 4)

theorem upper_18_285 : Upper (oddPrimorial 18) 285 113 :=
  upper_step 17 61 285 113 0
    (by decide) prime_17 upper_17_285 (lower_trivial (oddPrimorial 17) 4)

theorem upper_19_285 : Upper (oddPrimorial 19) 285 113 :=
  upper_step 18 67 285 113 0
    (by decide) prime_18 upper_18_285 (lower_trivial (oddPrimorial 18) 4)

theorem upper_20_285 : Upper (oddPrimorial 20) 285 113 :=
  upper_step 19 71 285 113 0
    (by decide) prime_19 upper_19_285 (lower_trivial (oddPrimorial 19) 4)

theorem upper_21_285 : Upper (oddPrimorial 21) 285 113 :=
  upper_step 20 73 285 113 0
    (by decide) prime_20 upper_20_285 (lower_trivial (oddPrimorial 20) 3)

theorem upper_22_285 : Upper (oddPrimorial 22) 285 113 :=
  upper_step 21 79 285 113 0
    (by decide) prime_21 upper_21_285 (lower_trivial (oddPrimorial 21) 3)

theorem upper_23_285 : Upper (oddPrimorial 23) 285 113 :=
  upper_step 22 83 285 113 0
    (by decide) prime_22 upper_22_285 (lower_trivial (oddPrimorial 22) 3)

theorem upper_24_285 : Upper (oddPrimorial 24) 285 113 :=
  upper_step 23 89 285 113 0
    (by decide) prime_23 upper_23_285 (lower_trivial (oddPrimorial 23) 3)

theorem upper_25_285 : Upper (oddPrimorial 25) 285 113 :=
  upper_step 24 97 285 113 0
    (by decide) prime_24 upper_24_285 (lower_trivial (oddPrimorial 24) 2)

theorem upper_26_285 : Upper (oddPrimorial 26) 285 113 :=
  upper_step 25 101 285 113 0
    (by decide) prime_25 upper_25_285 (lower_trivial (oddPrimorial 25) 2)

theorem upper_27_285 : Upper (oddPrimorial 27) 285 113 :=
  upper_step 26 103 285 113 0
    (by decide) prime_26 upper_26_285 (lower_trivial (oddPrimorial 26) 2)

theorem upper_28_285 : Upper (oddPrimorial 28) 285 113 :=
  upper_step 27 107 285 113 0
    (by decide) prime_27 upper_27_285 (lower_trivial (oddPrimorial 27) 2)

theorem upper_29_285 : Upper (oddPrimorial 29) 285 113 :=
  upper_step 28 109 285 113 0
    (by decide) prime_28 upper_28_285 (lower_trivial (oddPrimorial 28) 2)

theorem upper_30_285 : Upper (oddPrimorial 30) 285 113 :=
  upper_step 29 113 285 113 0
    (by decide) prime_29 upper_29_285 (lower_trivial (oddPrimorial 29) 2)

theorem upper_31_285 : Upper (oddPrimorial 31) 285 113 :=
  upper_step 30 127 285 113 0
    (by decide) prime_30 upper_30_285 (lower_trivial (oddPrimorial 30) 2)

theorem upper_32_285 : Upper (oddPrimorial 32) 285 113 :=
  upper_step 31 131 285 113 0
    (by decide) prime_31 upper_31_285 (lower_trivial (oddPrimorial 31) 2)

theorem upper_33_285 : Upper (oddPrimorial 33) 285 113 :=
  upper_step 32 137 285 113 0
    (by decide) prime_32 upper_32_285 (lower_trivial (oddPrimorial 32) 2)

theorem upper_34_285 : Upper (oddPrimorial 34) 285 113 :=
  upper_step 33 139 285 113 0
    (by decide) prime_33 upper_33_285 (lower_trivial (oddPrimorial 33) 2)

theorem upper_35_285 : Upper (oddPrimorial 35) 285 113 :=
  upper_step 34 149 285 113 0
    (by decide) prime_34 upper_34_285 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_285 : Upper (oddPrimorial 36) 285 113 :=
  upper_step 35 151 285 113 0
    (by decide) prime_35 upper_35_285 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_285 : Upper (oddPrimorial 37) 285 113 :=
  upper_step 36 157 285 113 0
    (by decide) prime_36 upper_36_285 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_285 : Upper (oddPrimorial 38) 285 113 :=
  upper_step 37 163 285 113 0
    (by decide) prime_37 upper_37_285 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_285 : Upper (oddPrimorial 39) 285 113 :=
  upper_step 38 167 285 113 0
    (by decide) prime_38 upper_38_285 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_285 : Upper (oddPrimorial 40) 285 113 :=
  upper_step 39 173 285 113 0
    (by decide) prime_39 upper_39_285 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_285 : Upper (oddPrimorial 41) 285 113 :=
  upper_step 40 179 285 113 0
    (by decide) prime_40 upper_40_285 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_285 : Upper (oddPrimorial 42) 285 113 :=
  upper_step 41 181 285 113 0
    (by decide) prime_41 upper_41_285 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_285 : Upper (oddPrimorial 43) 285 113 :=
  upper_step 42 191 285 113 0
    (by decide) prime_42 upper_42_285 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_285 : Upper (oddPrimorial 44) 285 113 :=
  upper_step 43 193 285 113 0
    (by decide) prime_43 upper_43_285 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_285 : Upper (oddPrimorial 45) 285 113 :=
  upper_step 44 197 285 113 0
    (by decide) prime_44 upper_44_285 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_285 : Upper (oddPrimorial 46) 285 113 :=
  upper_step 45 199 285 113 0
    (by decide) prime_45 upper_45_285 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_285 : Upper (oddPrimorial 47) 285 113 :=
  upper_step 46 211 285 113 0
    (by decide) prime_46 upper_46_285 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_285 : Upper (oddPrimorial 48) 285 113 :=
  upper_step 47 223 285 113 0
    (by decide) prime_47 upper_47_285 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_285 : Upper (oddPrimorial 49) 285 113 :=
  upper_step 48 227 285 113 0
    (by decide) prime_48 upper_48_285 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_285 : Upper (oddPrimorial 50) 285 113 :=
  upper_step 49 229 285 113 0
    (by decide) prime_49 upper_49_285 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_285 : Upper (oddPrimorial 51) 285 113 :=
  upper_step 50 233 285 113 0
    (by decide) prime_50 upper_50_285 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_285 : Upper (oddPrimorial 52) 285 113 :=
  upper_step 51 239 285 113 0
    (by decide) prime_51 upper_51_285 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_285 : Upper (oddPrimorial 53) 285 113 :=
  upper_step 52 241 285 113 0
    (by decide) prime_52 upper_52_285 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_285 : Upper (oddPrimorial 54) 285 113 :=
  upper_step 53 251 285 113 0
    (by decide) prime_53 upper_53_285 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_285 : Upper (oddPrimorial 55) 285 113 :=
  upper_step 54 257 285 113 0
    (by decide) prime_54 upper_54_285 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_285 : Upper (oddPrimorial 56) 285 113 :=
  upper_step 55 263 285 113 0
    (by decide) prime_55 upper_55_285 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_285 : Upper (oddPrimorial 57) 285 113 :=
  upper_step 56 269 285 113 0
    (by decide) prime_56 upper_56_285 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_285 : Upper (oddPrimorial 58) 285 113 :=
  upper_step 57 271 285 113 0
    (by decide) prime_57 upper_57_285 (lower_trivial (oddPrimorial 57) 1)

theorem upper_59_285 : Upper (oddPrimorial 59) 285 113 :=
  upper_step 58 277 285 113 0
    (by decide) prime_58 upper_58_285 (lower_trivial (oddPrimorial 58) 1)

theorem upper_60_285 : Upper (oddPrimorial 60) 285 113 :=
  upper_step 59 281 285 113 0
    (by decide) prime_59 upper_59_285 (lower_trivial (oddPrimorial 59) 1)

theorem upper_61_285 : Upper (oddPrimorial 61) 285 113 :=
  upper_step 60 283 285 113 0
    (by decide) prime_60 upper_60_285 (lower_trivial (oddPrimorial 60) 1)

theorem upper_4_276 : Upper (oddPrimorial 4) 276 128 :=
  upper_base 276 32 wheel_upper_66

theorem upper_5_276 : Upper (oddPrimorial 5) 276 118 :=
  upper_step 4 11 276 128 10
    (by decide) prime_4 upper_4_276 lower_4_25

theorem upper_6_276 : Upper (oddPrimorial 6) 276 112 :=
  upper_step 5 13 276 118 6
    (by decide) prime_5 upper_5_276 lower_5_21

theorem upper_7_276 : Upper (oddPrimorial 7) 276 110 :=
  upper_step 6 17 276 112 2
    (by decide) prime_6 upper_6_276 lower_6_16

theorem upper_8_276 : Upper (oddPrimorial 8) 276 110 :=
  upper_step 7 19 276 110 0
    (by decide) prime_7 upper_7_276 (lower_trivial (oddPrimorial 7) 14)

theorem upper_9_276 : Upper (oddPrimorial 9) 276 110 :=
  upper_step 8 23 276 110 0
    (by decide) prime_8 upper_8_276 (lower_trivial (oddPrimorial 8) 12)

theorem upper_10_276 : Upper (oddPrimorial 10) 276 110 :=
  upper_step 9 29 276 110 0
    (by decide) prime_9 upper_9_276 (lower_trivial (oddPrimorial 9) 9)

theorem upper_11_276 : Upper (oddPrimorial 11) 276 110 :=
  upper_step 10 31 276 110 0
    (by decide) prime_10 upper_10_276 (lower_trivial (oddPrimorial 10) 8)

theorem upper_12_276 : Upper (oddPrimorial 12) 276 110 :=
  upper_step 11 37 276 110 0
    (by decide) prime_11 upper_11_276 (lower_trivial (oddPrimorial 11) 7)

theorem upper_13_276 : Upper (oddPrimorial 13) 276 110 :=
  upper_step 12 41 276 110 0
    (by decide) prime_12 upper_12_276 (lower_trivial (oddPrimorial 12) 6)

theorem upper_14_276 : Upper (oddPrimorial 14) 276 110 :=
  upper_step 13 43 276 110 0
    (by decide) prime_13 upper_13_276 (lower_trivial (oddPrimorial 13) 6)

theorem upper_15_276 : Upper (oddPrimorial 15) 276 110 :=
  upper_step 14 47 276 110 0
    (by decide) prime_14 upper_14_276 (lower_trivial (oddPrimorial 14) 5)

theorem upper_16_276 : Upper (oddPrimorial 16) 276 110 :=
  upper_step 15 53 276 110 0
    (by decide) prime_15 upper_15_276 (lower_trivial (oddPrimorial 15) 5)

theorem upper_17_276 : Upper (oddPrimorial 17) 276 110 :=
  upper_step 16 59 276 110 0
    (by decide) prime_16 upper_16_276 (lower_trivial (oddPrimorial 16) 4)

theorem upper_18_276 : Upper (oddPrimorial 18) 276 110 :=
  upper_step 17 61 276 110 0
    (by decide) prime_17 upper_17_276 (lower_trivial (oddPrimorial 17) 4)

theorem upper_19_276 : Upper (oddPrimorial 19) 276 110 :=
  upper_step 18 67 276 110 0
    (by decide) prime_18 upper_18_276 (lower_trivial (oddPrimorial 18) 4)

theorem upper_20_276 : Upper (oddPrimorial 20) 276 110 :=
  upper_step 19 71 276 110 0
    (by decide) prime_19 upper_19_276 (lower_trivial (oddPrimorial 19) 3)

theorem upper_21_276 : Upper (oddPrimorial 21) 276 110 :=
  upper_step 20 73 276 110 0
    (by decide) prime_20 upper_20_276 (lower_trivial (oddPrimorial 20) 3)

theorem upper_22_276 : Upper (oddPrimorial 22) 276 110 :=
  upper_step 21 79 276 110 0
    (by decide) prime_21 upper_21_276 (lower_trivial (oddPrimorial 21) 3)

theorem upper_23_276 : Upper (oddPrimorial 23) 276 110 :=
  upper_step 22 83 276 110 0
    (by decide) prime_22 upper_22_276 (lower_trivial (oddPrimorial 22) 3)

theorem upper_24_276 : Upper (oddPrimorial 24) 276 110 :=
  upper_step 23 89 276 110 0
    (by decide) prime_23 upper_23_276 (lower_trivial (oddPrimorial 23) 3)

theorem upper_25_276 : Upper (oddPrimorial 25) 276 110 :=
  upper_step 24 97 276 110 0
    (by decide) prime_24 upper_24_276 (lower_trivial (oddPrimorial 24) 2)

theorem upper_26_276 : Upper (oddPrimorial 26) 276 110 :=
  upper_step 25 101 276 110 0
    (by decide) prime_25 upper_25_276 (lower_trivial (oddPrimorial 25) 2)

theorem upper_27_276 : Upper (oddPrimorial 27) 276 110 :=
  upper_step 26 103 276 110 0
    (by decide) prime_26 upper_26_276 (lower_trivial (oddPrimorial 26) 2)

theorem upper_28_276 : Upper (oddPrimorial 28) 276 110 :=
  upper_step 27 107 276 110 0
    (by decide) prime_27 upper_27_276 (lower_trivial (oddPrimorial 27) 2)

theorem upper_29_276 : Upper (oddPrimorial 29) 276 110 :=
  upper_step 28 109 276 110 0
    (by decide) prime_28 upper_28_276 (lower_trivial (oddPrimorial 28) 2)

theorem upper_30_276 : Upper (oddPrimorial 30) 276 110 :=
  upper_step 29 113 276 110 0
    (by decide) prime_29 upper_29_276 (lower_trivial (oddPrimorial 29) 2)

theorem upper_31_276 : Upper (oddPrimorial 31) 276 110 :=
  upper_step 30 127 276 110 0
    (by decide) prime_30 upper_30_276 (lower_trivial (oddPrimorial 30) 2)

theorem upper_32_276 : Upper (oddPrimorial 32) 276 110 :=
  upper_step 31 131 276 110 0
    (by decide) prime_31 upper_31_276 (lower_trivial (oddPrimorial 31) 2)

theorem upper_33_276 : Upper (oddPrimorial 33) 276 110 :=
  upper_step 32 137 276 110 0
    (by decide) prime_32 upper_32_276 (lower_trivial (oddPrimorial 32) 2)

theorem upper_34_276 : Upper (oddPrimorial 34) 276 110 :=
  upper_step 33 139 276 110 0
    (by decide) prime_33 upper_33_276 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_276 : Upper (oddPrimorial 35) 276 110 :=
  upper_step 34 149 276 110 0
    (by decide) prime_34 upper_34_276 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_276 : Upper (oddPrimorial 36) 276 110 :=
  upper_step 35 151 276 110 0
    (by decide) prime_35 upper_35_276 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_276 : Upper (oddPrimorial 37) 276 110 :=
  upper_step 36 157 276 110 0
    (by decide) prime_36 upper_36_276 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_276 : Upper (oddPrimorial 38) 276 110 :=
  upper_step 37 163 276 110 0
    (by decide) prime_37 upper_37_276 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_276 : Upper (oddPrimorial 39) 276 110 :=
  upper_step 38 167 276 110 0
    (by decide) prime_38 upper_38_276 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_276 : Upper (oddPrimorial 40) 276 110 :=
  upper_step 39 173 276 110 0
    (by decide) prime_39 upper_39_276 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_276 : Upper (oddPrimorial 41) 276 110 :=
  upper_step 40 179 276 110 0
    (by decide) prime_40 upper_40_276 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_276 : Upper (oddPrimorial 42) 276 110 :=
  upper_step 41 181 276 110 0
    (by decide) prime_41 upper_41_276 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_276 : Upper (oddPrimorial 43) 276 110 :=
  upper_step 42 191 276 110 0
    (by decide) prime_42 upper_42_276 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_276 : Upper (oddPrimorial 44) 276 110 :=
  upper_step 43 193 276 110 0
    (by decide) prime_43 upper_43_276 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_276 : Upper (oddPrimorial 45) 276 110 :=
  upper_step 44 197 276 110 0
    (by decide) prime_44 upper_44_276 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_276 : Upper (oddPrimorial 46) 276 110 :=
  upper_step 45 199 276 110 0
    (by decide) prime_45 upper_45_276 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_276 : Upper (oddPrimorial 47) 276 110 :=
  upper_step 46 211 276 110 0
    (by decide) prime_46 upper_46_276 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_276 : Upper (oddPrimorial 48) 276 110 :=
  upper_step 47 223 276 110 0
    (by decide) prime_47 upper_47_276 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_276 : Upper (oddPrimorial 49) 276 110 :=
  upper_step 48 227 276 110 0
    (by decide) prime_48 upper_48_276 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_276 : Upper (oddPrimorial 50) 276 110 :=
  upper_step 49 229 276 110 0
    (by decide) prime_49 upper_49_276 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_276 : Upper (oddPrimorial 51) 276 110 :=
  upper_step 50 233 276 110 0
    (by decide) prime_50 upper_50_276 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_276 : Upper (oddPrimorial 52) 276 110 :=
  upper_step 51 239 276 110 0
    (by decide) prime_51 upper_51_276 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_276 : Upper (oddPrimorial 53) 276 110 :=
  upper_step 52 241 276 110 0
    (by decide) prime_52 upper_52_276 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_276 : Upper (oddPrimorial 54) 276 110 :=
  upper_step 53 251 276 110 0
    (by decide) prime_53 upper_53_276 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_276 : Upper (oddPrimorial 55) 276 110 :=
  upper_step 54 257 276 110 0
    (by decide) prime_54 upper_54_276 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_276 : Upper (oddPrimorial 56) 276 110 :=
  upper_step 55 263 276 110 0
    (by decide) prime_55 upper_55_276 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_276 : Upper (oddPrimorial 57) 276 110 :=
  upper_step 56 269 276 110 0
    (by decide) prime_56 upper_56_276 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_276 : Upper (oddPrimorial 58) 276 110 :=
  upper_step 57 271 276 110 0
    (by decide) prime_57 upper_57_276 (lower_trivial (oddPrimorial 57) 1)

theorem upper_4_271 : Upper (oddPrimorial 4) 271 126 :=
  upper_base 271 30 wheel_upper_61

theorem upper_5_271 : Upper (oddPrimorial 5) 271 117 :=
  upper_step 4 11 271 126 9
    (by decide) prime_4 upper_4_271 lower_4_24

theorem upper_6_271 : Upper (oddPrimorial 6) 271 111 :=
  upper_step 5 13 271 117 6
    (by decide) prime_5 upper_5_271 lower_5_20

theorem upper_7_271 : Upper (oddPrimorial 7) 271 109 :=
  upper_step 6 17 271 111 2
    (by decide) prime_6 upper_6_271 lower_6_15

theorem upper_8_271 : Upper (oddPrimorial 8) 271 109 :=
  upper_step 7 19 271 109 0
    (by decide) prime_7 upper_7_271 (lower_trivial (oddPrimorial 7) 14)

theorem upper_9_271 : Upper (oddPrimorial 9) 271 109 :=
  upper_step 8 23 271 109 0
    (by decide) prime_8 upper_8_271 (lower_trivial (oddPrimorial 8) 11)

theorem upper_10_271 : Upper (oddPrimorial 10) 271 109 :=
  upper_step 9 29 271 109 0
    (by decide) prime_9 upper_9_271 (lower_trivial (oddPrimorial 9) 9)

theorem upper_11_271 : Upper (oddPrimorial 11) 271 109 :=
  upper_step 10 31 271 109 0
    (by decide) prime_10 upper_10_271 (lower_trivial (oddPrimorial 10) 8)

theorem upper_12_271 : Upper (oddPrimorial 12) 271 109 :=
  upper_step 11 37 271 109 0
    (by decide) prime_11 upper_11_271 (lower_trivial (oddPrimorial 11) 7)

theorem upper_13_271 : Upper (oddPrimorial 13) 271 109 :=
  upper_step 12 41 271 109 0
    (by decide) prime_12 upper_12_271 (lower_trivial (oddPrimorial 12) 6)

theorem upper_14_271 : Upper (oddPrimorial 14) 271 109 :=
  upper_step 13 43 271 109 0
    (by decide) prime_13 upper_13_271 (lower_trivial (oddPrimorial 13) 6)

theorem upper_15_271 : Upper (oddPrimorial 15) 271 109 :=
  upper_step 14 47 271 109 0
    (by decide) prime_14 upper_14_271 (lower_trivial (oddPrimorial 14) 5)

theorem upper_16_271 : Upper (oddPrimorial 16) 271 109 :=
  upper_step 15 53 271 109 0
    (by decide) prime_15 upper_15_271 (lower_trivial (oddPrimorial 15) 5)

theorem upper_17_271 : Upper (oddPrimorial 17) 271 109 :=
  upper_step 16 59 271 109 0
    (by decide) prime_16 upper_16_271 (lower_trivial (oddPrimorial 16) 4)

theorem upper_18_271 : Upper (oddPrimorial 18) 271 109 :=
  upper_step 17 61 271 109 0
    (by decide) prime_17 upper_17_271 (lower_trivial (oddPrimorial 17) 4)

theorem upper_19_271 : Upper (oddPrimorial 19) 271 109 :=
  upper_step 18 67 271 109 0
    (by decide) prime_18 upper_18_271 (lower_trivial (oddPrimorial 18) 4)

theorem upper_20_271 : Upper (oddPrimorial 20) 271 109 :=
  upper_step 19 71 271 109 0
    (by decide) prime_19 upper_19_271 (lower_trivial (oddPrimorial 19) 3)

theorem upper_21_271 : Upper (oddPrimorial 21) 271 109 :=
  upper_step 20 73 271 109 0
    (by decide) prime_20 upper_20_271 (lower_trivial (oddPrimorial 20) 3)

theorem upper_22_271 : Upper (oddPrimorial 22) 271 109 :=
  upper_step 21 79 271 109 0
    (by decide) prime_21 upper_21_271 (lower_trivial (oddPrimorial 21) 3)

theorem upper_23_271 : Upper (oddPrimorial 23) 271 109 :=
  upper_step 22 83 271 109 0
    (by decide) prime_22 upper_22_271 (lower_trivial (oddPrimorial 22) 3)

theorem upper_24_271 : Upper (oddPrimorial 24) 271 109 :=
  upper_step 23 89 271 109 0
    (by decide) prime_23 upper_23_271 (lower_trivial (oddPrimorial 23) 3)

theorem upper_25_271 : Upper (oddPrimorial 25) 271 109 :=
  upper_step 24 97 271 109 0
    (by decide) prime_24 upper_24_271 (lower_trivial (oddPrimorial 24) 2)

theorem upper_26_271 : Upper (oddPrimorial 26) 271 109 :=
  upper_step 25 101 271 109 0
    (by decide) prime_25 upper_25_271 (lower_trivial (oddPrimorial 25) 2)

theorem upper_27_271 : Upper (oddPrimorial 27) 271 109 :=
  upper_step 26 103 271 109 0
    (by decide) prime_26 upper_26_271 (lower_trivial (oddPrimorial 26) 2)

theorem upper_28_271 : Upper (oddPrimorial 28) 271 109 :=
  upper_step 27 107 271 109 0
    (by decide) prime_27 upper_27_271 (lower_trivial (oddPrimorial 27) 2)

theorem upper_29_271 : Upper (oddPrimorial 29) 271 109 :=
  upper_step 28 109 271 109 0
    (by decide) prime_28 upper_28_271 (lower_trivial (oddPrimorial 28) 2)

theorem upper_30_271 : Upper (oddPrimorial 30) 271 109 :=
  upper_step 29 113 271 109 0
    (by decide) prime_29 upper_29_271 (lower_trivial (oddPrimorial 29) 2)

theorem upper_31_271 : Upper (oddPrimorial 31) 271 109 :=
  upper_step 30 127 271 109 0
    (by decide) prime_30 upper_30_271 (lower_trivial (oddPrimorial 30) 2)

theorem upper_32_271 : Upper (oddPrimorial 32) 271 109 :=
  upper_step 31 131 271 109 0
    (by decide) prime_31 upper_31_271 (lower_trivial (oddPrimorial 31) 2)

theorem upper_33_271 : Upper (oddPrimorial 33) 271 109 :=
  upper_step 32 137 271 109 0
    (by decide) prime_32 upper_32_271 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_271 : Upper (oddPrimorial 34) 271 109 :=
  upper_step 33 139 271 109 0
    (by decide) prime_33 upper_33_271 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_271 : Upper (oddPrimorial 35) 271 109 :=
  upper_step 34 149 271 109 0
    (by decide) prime_34 upper_34_271 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_271 : Upper (oddPrimorial 36) 271 109 :=
  upper_step 35 151 271 109 0
    (by decide) prime_35 upper_35_271 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_271 : Upper (oddPrimorial 37) 271 109 :=
  upper_step 36 157 271 109 0
    (by decide) prime_36 upper_36_271 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_271 : Upper (oddPrimorial 38) 271 109 :=
  upper_step 37 163 271 109 0
    (by decide) prime_37 upper_37_271 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_271 : Upper (oddPrimorial 39) 271 109 :=
  upper_step 38 167 271 109 0
    (by decide) prime_38 upper_38_271 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_271 : Upper (oddPrimorial 40) 271 109 :=
  upper_step 39 173 271 109 0
    (by decide) prime_39 upper_39_271 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_271 : Upper (oddPrimorial 41) 271 109 :=
  upper_step 40 179 271 109 0
    (by decide) prime_40 upper_40_271 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_271 : Upper (oddPrimorial 42) 271 109 :=
  upper_step 41 181 271 109 0
    (by decide) prime_41 upper_41_271 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_271 : Upper (oddPrimorial 43) 271 109 :=
  upper_step 42 191 271 109 0
    (by decide) prime_42 upper_42_271 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_271 : Upper (oddPrimorial 44) 271 109 :=
  upper_step 43 193 271 109 0
    (by decide) prime_43 upper_43_271 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_271 : Upper (oddPrimorial 45) 271 109 :=
  upper_step 44 197 271 109 0
    (by decide) prime_44 upper_44_271 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_271 : Upper (oddPrimorial 46) 271 109 :=
  upper_step 45 199 271 109 0
    (by decide) prime_45 upper_45_271 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_271 : Upper (oddPrimorial 47) 271 109 :=
  upper_step 46 211 271 109 0
    (by decide) prime_46 upper_46_271 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_271 : Upper (oddPrimorial 48) 271 109 :=
  upper_step 47 223 271 109 0
    (by decide) prime_47 upper_47_271 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_271 : Upper (oddPrimorial 49) 271 109 :=
  upper_step 48 227 271 109 0
    (by decide) prime_48 upper_48_271 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_271 : Upper (oddPrimorial 50) 271 109 :=
  upper_step 49 229 271 109 0
    (by decide) prime_49 upper_49_271 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_271 : Upper (oddPrimorial 51) 271 109 :=
  upper_step 50 233 271 109 0
    (by decide) prime_50 upper_50_271 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_271 : Upper (oddPrimorial 52) 271 109 :=
  upper_step 51 239 271 109 0
    (by decide) prime_51 upper_51_271 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_271 : Upper (oddPrimorial 53) 271 109 :=
  upper_step 52 241 271 109 0
    (by decide) prime_52 upper_52_271 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_271 : Upper (oddPrimorial 54) 271 109 :=
  upper_step 53 251 271 109 0
    (by decide) prime_53 upper_53_271 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_271 : Upper (oddPrimorial 55) 271 109 :=
  upper_step 54 257 271 109 0
    (by decide) prime_54 upper_54_271 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_271 : Upper (oddPrimorial 56) 271 109 :=
  upper_step 55 263 271 109 0
    (by decide) prime_55 upper_55_271 (lower_trivial (oddPrimorial 55) 1)

theorem upper_57_271 : Upper (oddPrimorial 57) 271 109 :=
  upper_step 56 269 271 109 0
    (by decide) prime_56 upper_56_271 (lower_trivial (oddPrimorial 56) 1)

theorem upper_58_271 : Upper (oddPrimorial 58) 271 109 :=
  upper_step 57 271 271 109 0
    (by decide) prime_57 upper_57_271 (lower_trivial (oddPrimorial 57) 1)

theorem upper_4_263 : Upper (oddPrimorial 4) 263 122 :=
  upper_base 263 26 wheel_upper_53

theorem upper_5_263 : Upper (oddPrimorial 5) 263 113 :=
  upper_step 4 11 263 122 9
    (by decide) prime_4 upper_4_263 lower_4_23

theorem upper_6_263 : Upper (oddPrimorial 6) 263 107 :=
  upper_step 5 13 263 113 6
    (by decide) prime_5 upper_5_263 lower_5_20

theorem upper_7_263 : Upper (oddPrimorial 7) 263 105 :=
  upper_step 6 17 263 107 2
    (by decide) prime_6 upper_6_263 lower_6_15

theorem upper_8_263 : Upper (oddPrimorial 8) 263 105 :=
  upper_step 7 19 263 105 0
    (by decide) prime_7 upper_7_263 (lower_trivial (oddPrimorial 7) 13)

theorem upper_9_263 : Upper (oddPrimorial 9) 263 105 :=
  upper_step 8 23 263 105 0
    (by decide) prime_8 upper_8_263 (lower_trivial (oddPrimorial 8) 11)

theorem upper_10_263 : Upper (oddPrimorial 10) 263 105 :=
  upper_step 9 29 263 105 0
    (by decide) prime_9 upper_9_263 (lower_trivial (oddPrimorial 9) 9)

theorem upper_11_263 : Upper (oddPrimorial 11) 263 105 :=
  upper_step 10 31 263 105 0
    (by decide) prime_10 upper_10_263 (lower_trivial (oddPrimorial 10) 8)

theorem upper_12_263 : Upper (oddPrimorial 12) 263 105 :=
  upper_step 11 37 263 105 0
    (by decide) prime_11 upper_11_263 (lower_trivial (oddPrimorial 11) 7)

theorem upper_13_263 : Upper (oddPrimorial 13) 263 105 :=
  upper_step 12 41 263 105 0
    (by decide) prime_12 upper_12_263 (lower_trivial (oddPrimorial 12) 6)

theorem upper_14_263 : Upper (oddPrimorial 14) 263 105 :=
  upper_step 13 43 263 105 0
    (by decide) prime_13 upper_13_263 (lower_trivial (oddPrimorial 13) 6)

theorem upper_15_263 : Upper (oddPrimorial 15) 263 105 :=
  upper_step 14 47 263 105 0
    (by decide) prime_14 upper_14_263 (lower_trivial (oddPrimorial 14) 5)

theorem upper_16_263 : Upper (oddPrimorial 16) 263 105 :=
  upper_step 15 53 263 105 0
    (by decide) prime_15 upper_15_263 (lower_trivial (oddPrimorial 15) 4)

theorem upper_17_263 : Upper (oddPrimorial 17) 263 105 :=
  upper_step 16 59 263 105 0
    (by decide) prime_16 upper_16_263 (lower_trivial (oddPrimorial 16) 4)

theorem upper_18_263 : Upper (oddPrimorial 18) 263 105 :=
  upper_step 17 61 263 105 0
    (by decide) prime_17 upper_17_263 (lower_trivial (oddPrimorial 17) 4)

theorem upper_19_263 : Upper (oddPrimorial 19) 263 105 :=
  upper_step 18 67 263 105 0
    (by decide) prime_18 upper_18_263 (lower_trivial (oddPrimorial 18) 3)

theorem upper_20_263 : Upper (oddPrimorial 20) 263 105 :=
  upper_step 19 71 263 105 0
    (by decide) prime_19 upper_19_263 (lower_trivial (oddPrimorial 19) 3)

theorem upper_21_263 : Upper (oddPrimorial 21) 263 105 :=
  upper_step 20 73 263 105 0
    (by decide) prime_20 upper_20_263 (lower_trivial (oddPrimorial 20) 3)

theorem upper_22_263 : Upper (oddPrimorial 22) 263 105 :=
  upper_step 21 79 263 105 0
    (by decide) prime_21 upper_21_263 (lower_trivial (oddPrimorial 21) 3)

theorem upper_23_263 : Upper (oddPrimorial 23) 263 105 :=
  upper_step 22 83 263 105 0
    (by decide) prime_22 upper_22_263 (lower_trivial (oddPrimorial 22) 3)

theorem upper_24_263 : Upper (oddPrimorial 24) 263 105 :=
  upper_step 23 89 263 105 0
    (by decide) prime_23 upper_23_263 (lower_trivial (oddPrimorial 23) 2)

theorem upper_25_263 : Upper (oddPrimorial 25) 263 105 :=
  upper_step 24 97 263 105 0
    (by decide) prime_24 upper_24_263 (lower_trivial (oddPrimorial 24) 2)

theorem upper_26_263 : Upper (oddPrimorial 26) 263 105 :=
  upper_step 25 101 263 105 0
    (by decide) prime_25 upper_25_263 (lower_trivial (oddPrimorial 25) 2)

theorem upper_27_263 : Upper (oddPrimorial 27) 263 105 :=
  upper_step 26 103 263 105 0
    (by decide) prime_26 upper_26_263 (lower_trivial (oddPrimorial 26) 2)

theorem upper_28_263 : Upper (oddPrimorial 28) 263 105 :=
  upper_step 27 107 263 105 0
    (by decide) prime_27 upper_27_263 (lower_trivial (oddPrimorial 27) 2)

theorem upper_29_263 : Upper (oddPrimorial 29) 263 105 :=
  upper_step 28 109 263 105 0
    (by decide) prime_28 upper_28_263 (lower_trivial (oddPrimorial 28) 2)

theorem upper_30_263 : Upper (oddPrimorial 30) 263 105 :=
  upper_step 29 113 263 105 0
    (by decide) prime_29 upper_29_263 (lower_trivial (oddPrimorial 29) 2)

theorem upper_31_263 : Upper (oddPrimorial 31) 263 105 :=
  upper_step 30 127 263 105 0
    (by decide) prime_30 upper_30_263 (lower_trivial (oddPrimorial 30) 2)

theorem upper_32_263 : Upper (oddPrimorial 32) 263 105 :=
  upper_step 31 131 263 105 0
    (by decide) prime_31 upper_31_263 (lower_trivial (oddPrimorial 31) 2)

theorem upper_33_263 : Upper (oddPrimorial 33) 263 105 :=
  upper_step 32 137 263 105 0
    (by decide) prime_32 upper_32_263 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_263 : Upper (oddPrimorial 34) 263 105 :=
  upper_step 33 139 263 105 0
    (by decide) prime_33 upper_33_263 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_263 : Upper (oddPrimorial 35) 263 105 :=
  upper_step 34 149 263 105 0
    (by decide) prime_34 upper_34_263 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_263 : Upper (oddPrimorial 36) 263 105 :=
  upper_step 35 151 263 105 0
    (by decide) prime_35 upper_35_263 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_263 : Upper (oddPrimorial 37) 263 105 :=
  upper_step 36 157 263 105 0
    (by decide) prime_36 upper_36_263 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_263 : Upper (oddPrimorial 38) 263 105 :=
  upper_step 37 163 263 105 0
    (by decide) prime_37 upper_37_263 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_263 : Upper (oddPrimorial 39) 263 105 :=
  upper_step 38 167 263 105 0
    (by decide) prime_38 upper_38_263 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_263 : Upper (oddPrimorial 40) 263 105 :=
  upper_step 39 173 263 105 0
    (by decide) prime_39 upper_39_263 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_263 : Upper (oddPrimorial 41) 263 105 :=
  upper_step 40 179 263 105 0
    (by decide) prime_40 upper_40_263 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_263 : Upper (oddPrimorial 42) 263 105 :=
  upper_step 41 181 263 105 0
    (by decide) prime_41 upper_41_263 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_263 : Upper (oddPrimorial 43) 263 105 :=
  upper_step 42 191 263 105 0
    (by decide) prime_42 upper_42_263 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_263 : Upper (oddPrimorial 44) 263 105 :=
  upper_step 43 193 263 105 0
    (by decide) prime_43 upper_43_263 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_263 : Upper (oddPrimorial 45) 263 105 :=
  upper_step 44 197 263 105 0
    (by decide) prime_44 upper_44_263 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_263 : Upper (oddPrimorial 46) 263 105 :=
  upper_step 45 199 263 105 0
    (by decide) prime_45 upper_45_263 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_263 : Upper (oddPrimorial 47) 263 105 :=
  upper_step 46 211 263 105 0
    (by decide) prime_46 upper_46_263 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_263 : Upper (oddPrimorial 48) 263 105 :=
  upper_step 47 223 263 105 0
    (by decide) prime_47 upper_47_263 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_263 : Upper (oddPrimorial 49) 263 105 :=
  upper_step 48 227 263 105 0
    (by decide) prime_48 upper_48_263 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_263 : Upper (oddPrimorial 50) 263 105 :=
  upper_step 49 229 263 105 0
    (by decide) prime_49 upper_49_263 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_263 : Upper (oddPrimorial 51) 263 105 :=
  upper_step 50 233 263 105 0
    (by decide) prime_50 upper_50_263 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_263 : Upper (oddPrimorial 52) 263 105 :=
  upper_step 51 239 263 105 0
    (by decide) prime_51 upper_51_263 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_263 : Upper (oddPrimorial 53) 263 105 :=
  upper_step 52 241 263 105 0
    (by decide) prime_52 upper_52_263 (lower_trivial (oddPrimorial 52) 1)

theorem upper_54_263 : Upper (oddPrimorial 54) 263 105 :=
  upper_step 53 251 263 105 0
    (by decide) prime_53 upper_53_263 (lower_trivial (oddPrimorial 53) 1)

theorem upper_55_263 : Upper (oddPrimorial 55) 263 105 :=
  upper_step 54 257 263 105 0
    (by decide) prime_54 upper_54_263 (lower_trivial (oddPrimorial 54) 1)

theorem upper_56_263 : Upper (oddPrimorial 56) 263 105 :=
  upper_step 55 263 263 105 0
    (by decide) prime_55 upper_55_263 (lower_trivial (oddPrimorial 55) 1)

theorem lower_4_244 : Lower (oddPrimorial 4) 244 110 :=
  lower_base 244 14 wheel_lower_34

theorem upper_4_244 : Upper (oddPrimorial 4) 244 113 :=
  upper_base 244 17 wheel_upper_34

theorem upper_5_244 : Upper (oddPrimorial 5) 244 104 :=
  upper_step 4 11 244 113 9
    (by decide) prime_4 upper_4_244 lower_4_22

theorem upper_6_244 : Upper (oddPrimorial 6) 244 99 :=
  upper_step 5 13 244 104 5
    (by decide) prime_5 upper_5_244 lower_5_18

theorem upper_7_244 : Upper (oddPrimorial 7) 244 98 :=
  upper_step 6 17 244 99 1
    (by decide) prime_6 upper_6_244 lower_6_14

theorem upper_8_244 : Upper (oddPrimorial 8) 244 98 :=
  upper_step 7 19 244 98 0
    (by decide) prime_7 upper_7_244 (lower_trivial (oddPrimorial 7) 12)

theorem upper_9_244 : Upper (oddPrimorial 9) 244 98 :=
  upper_step 8 23 244 98 0
    (by decide) prime_8 upper_8_244 (lower_trivial (oddPrimorial 8) 10)

theorem upper_10_244 : Upper (oddPrimorial 10) 244 98 :=
  upper_step 9 29 244 98 0
    (by decide) prime_9 upper_9_244 (lower_trivial (oddPrimorial 9) 8)

theorem upper_11_244 : Upper (oddPrimorial 11) 244 98 :=
  upper_step 10 31 244 98 0
    (by decide) prime_10 upper_10_244 (lower_trivial (oddPrimorial 10) 7)

theorem upper_12_244 : Upper (oddPrimorial 12) 244 98 :=
  upper_step 11 37 244 98 0
    (by decide) prime_11 upper_11_244 (lower_trivial (oddPrimorial 11) 6)

theorem upper_13_244 : Upper (oddPrimorial 13) 244 98 :=
  upper_step 12 41 244 98 0
    (by decide) prime_12 upper_12_244 (lower_trivial (oddPrimorial 12) 5)

theorem upper_14_244 : Upper (oddPrimorial 14) 244 98 :=
  upper_step 13 43 244 98 0
    (by decide) prime_13 upper_13_244 (lower_trivial (oddPrimorial 13) 5)

theorem upper_15_244 : Upper (oddPrimorial 15) 244 98 :=
  upper_step 14 47 244 98 0
    (by decide) prime_14 upper_14_244 (lower_trivial (oddPrimorial 14) 5)

theorem upper_16_244 : Upper (oddPrimorial 16) 244 98 :=
  upper_step 15 53 244 98 0
    (by decide) prime_15 upper_15_244 (lower_trivial (oddPrimorial 15) 4)

theorem upper_17_244 : Upper (oddPrimorial 17) 244 98 :=
  upper_step 16 59 244 98 0
    (by decide) prime_16 upper_16_244 (lower_trivial (oddPrimorial 16) 4)

theorem upper_18_244 : Upper (oddPrimorial 18) 244 98 :=
  upper_step 17 61 244 98 0
    (by decide) prime_17 upper_17_244 (lower_trivial (oddPrimorial 17) 4)

theorem upper_19_244 : Upper (oddPrimorial 19) 244 98 :=
  upper_step 18 67 244 98 0
    (by decide) prime_18 upper_18_244 (lower_trivial (oddPrimorial 18) 3)

theorem upper_20_244 : Upper (oddPrimorial 20) 244 98 :=
  upper_step 19 71 244 98 0
    (by decide) prime_19 upper_19_244 (lower_trivial (oddPrimorial 19) 3)

theorem upper_21_244 : Upper (oddPrimorial 21) 244 98 :=
  upper_step 20 73 244 98 0
    (by decide) prime_20 upper_20_244 (lower_trivial (oddPrimorial 20) 3)

theorem upper_22_244 : Upper (oddPrimorial 22) 244 98 :=
  upper_step 21 79 244 98 0
    (by decide) prime_21 upper_21_244 (lower_trivial (oddPrimorial 21) 3)

theorem upper_23_244 : Upper (oddPrimorial 23) 244 98 :=
  upper_step 22 83 244 98 0
    (by decide) prime_22 upper_22_244 (lower_trivial (oddPrimorial 22) 2)

theorem upper_24_244 : Upper (oddPrimorial 24) 244 98 :=
  upper_step 23 89 244 98 0
    (by decide) prime_23 upper_23_244 (lower_trivial (oddPrimorial 23) 2)

theorem upper_25_244 : Upper (oddPrimorial 25) 244 98 :=
  upper_step 24 97 244 98 0
    (by decide) prime_24 upper_24_244 (lower_trivial (oddPrimorial 24) 2)

theorem upper_26_244 : Upper (oddPrimorial 26) 244 98 :=
  upper_step 25 101 244 98 0
    (by decide) prime_25 upper_25_244 (lower_trivial (oddPrimorial 25) 2)

theorem upper_27_244 : Upper (oddPrimorial 27) 244 98 :=
  upper_step 26 103 244 98 0
    (by decide) prime_26 upper_26_244 (lower_trivial (oddPrimorial 26) 2)

theorem upper_28_244 : Upper (oddPrimorial 28) 244 98 :=
  upper_step 27 107 244 98 0
    (by decide) prime_27 upper_27_244 (lower_trivial (oddPrimorial 27) 2)

theorem upper_29_244 : Upper (oddPrimorial 29) 244 98 :=
  upper_step 28 109 244 98 0
    (by decide) prime_28 upper_28_244 (lower_trivial (oddPrimorial 28) 2)

theorem upper_30_244 : Upper (oddPrimorial 30) 244 98 :=
  upper_step 29 113 244 98 0
    (by decide) prime_29 upper_29_244 (lower_trivial (oddPrimorial 29) 2)

theorem upper_31_244 : Upper (oddPrimorial 31) 244 98 :=
  upper_step 30 127 244 98 0
    (by decide) prime_30 upper_30_244 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_244 : Upper (oddPrimorial 32) 244 98 :=
  upper_step 31 131 244 98 0
    (by decide) prime_31 upper_31_244 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_244 : Upper (oddPrimorial 33) 244 98 :=
  upper_step 32 137 244 98 0
    (by decide) prime_32 upper_32_244 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_244 : Upper (oddPrimorial 34) 244 98 :=
  upper_step 33 139 244 98 0
    (by decide) prime_33 upper_33_244 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_244 : Upper (oddPrimorial 35) 244 98 :=
  upper_step 34 149 244 98 0
    (by decide) prime_34 upper_34_244 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_244 : Upper (oddPrimorial 36) 244 98 :=
  upper_step 35 151 244 98 0
    (by decide) prime_35 upper_35_244 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_244 : Upper (oddPrimorial 37) 244 98 :=
  upper_step 36 157 244 98 0
    (by decide) prime_36 upper_36_244 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_244 : Upper (oddPrimorial 38) 244 98 :=
  upper_step 37 163 244 98 0
    (by decide) prime_37 upper_37_244 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_244 : Upper (oddPrimorial 39) 244 98 :=
  upper_step 38 167 244 98 0
    (by decide) prime_38 upper_38_244 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_244 : Upper (oddPrimorial 40) 244 98 :=
  upper_step 39 173 244 98 0
    (by decide) prime_39 upper_39_244 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_244 : Upper (oddPrimorial 41) 244 98 :=
  upper_step 40 179 244 98 0
    (by decide) prime_40 upper_40_244 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_244 : Upper (oddPrimorial 42) 244 98 :=
  upper_step 41 181 244 98 0
    (by decide) prime_41 upper_41_244 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_244 : Upper (oddPrimorial 43) 244 98 :=
  upper_step 42 191 244 98 0
    (by decide) prime_42 upper_42_244 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_244 : Upper (oddPrimorial 44) 244 98 :=
  upper_step 43 193 244 98 0
    (by decide) prime_43 upper_43_244 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_244 : Upper (oddPrimorial 45) 244 98 :=
  upper_step 44 197 244 98 0
    (by decide) prime_44 upper_44_244 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_244 : Upper (oddPrimorial 46) 244 98 :=
  upper_step 45 199 244 98 0
    (by decide) prime_45 upper_45_244 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_244 : Upper (oddPrimorial 47) 244 98 :=
  upper_step 46 211 244 98 0
    (by decide) prime_46 upper_46_244 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_244 : Upper (oddPrimorial 48) 244 98 :=
  upper_step 47 223 244 98 0
    (by decide) prime_47 upper_47_244 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_244 : Upper (oddPrimorial 49) 244 98 :=
  upper_step 48 227 244 98 0
    (by decide) prime_48 upper_48_244 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_244 : Upper (oddPrimorial 50) 244 98 :=
  upper_step 49 229 244 98 0
    (by decide) prime_49 upper_49_244 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_244 : Upper (oddPrimorial 51) 244 98 :=
  upper_step 50 233 244 98 0
    (by decide) prime_50 upper_50_244 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_244 : Upper (oddPrimorial 52) 244 98 :=
  upper_step 51 239 244 98 0
    (by decide) prime_51 upper_51_244 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_244 : Upper (oddPrimorial 53) 244 98 :=
  upper_step 52 241 244 98 0
    (by decide) prime_52 upper_52_244 (lower_trivial (oddPrimorial 52) 1)

theorem upper_4_870 : Upper (oddPrimorial 4) 870 399 :=
  upper_base 870 15 wheel_upper_30

theorem upper_5_870 : Upper (oddPrimorial 5) 870 365 :=
  upper_step 4 11 870 399 34
    (by decide) prime_4 upper_4_870 lower_4_79

theorem upper_6_870 : Upper (oddPrimorial 6) 870 340 :=
  upper_step 5 13 870 365 25
    (by decide) prime_5 upper_5_870 lower_5_66

theorem upper_7_870 : Upper (oddPrimorial 7) 870 325 :=
  upper_step 6 17 870 340 15
    (by decide) prime_6 upper_6_870 lower_6_51

theorem upper_8_870 : Upper (oddPrimorial 8) 870 315 :=
  upper_step 7 19 870 325 10
    (by decide) prime_7 upper_7_870 lower_7_45

theorem upper_9_870 : Upper (oddPrimorial 9) 870 309 :=
  upper_step 8 23 870 315 6
    (by decide) prime_8 upper_8_870 lower_8_37

theorem upper_10_870 : Upper (oddPrimorial 10) 870 307 :=
  upper_step 9 29 870 309 2
    (by decide) prime_9 upper_9_870 lower_9_30

theorem upper_11_870 : Upper (oddPrimorial 11) 870 307 :=
  upper_step 10 31 870 307 0
    (by decide) prime_10 upper_10_870 (lower_trivial (oddPrimorial 10) 28)

theorem upper_12_870 : Upper (oddPrimorial 12) 870 307 :=
  upper_step 11 37 870 307 0
    (by decide) prime_11 upper_11_870 (lower_trivial (oddPrimorial 11) 23)

theorem upper_13_870 : Upper (oddPrimorial 13) 870 307 :=
  upper_step 12 41 870 307 0
    (by decide) prime_12 upper_12_870 (lower_trivial (oddPrimorial 12) 21)

theorem upper_14_870 : Upper (oddPrimorial 14) 870 307 :=
  upper_step 13 43 870 307 0
    (by decide) prime_13 upper_13_870 (lower_trivial (oddPrimorial 13) 20)

theorem upper_15_870 : Upper (oddPrimorial 15) 870 307 :=
  upper_step 14 47 870 307 0
    (by decide) prime_14 upper_14_870 (lower_trivial (oddPrimorial 14) 18)

theorem upper_16_870 : Upper (oddPrimorial 16) 870 307 :=
  upper_step 15 53 870 307 0
    (by decide) prime_15 upper_15_870 (lower_trivial (oddPrimorial 15) 16)

theorem upper_17_870 : Upper (oddPrimorial 17) 870 307 :=
  upper_step 16 59 870 307 0
    (by decide) prime_16 upper_16_870 (lower_trivial (oddPrimorial 16) 14)

theorem upper_18_870 : Upper (oddPrimorial 18) 870 307 :=
  upper_step 17 61 870 307 0
    (by decide) prime_17 upper_17_870 (lower_trivial (oddPrimorial 17) 14)

theorem upper_19_870 : Upper (oddPrimorial 19) 870 307 :=
  upper_step 18 67 870 307 0
    (by decide) prime_18 upper_18_870 (lower_trivial (oddPrimorial 18) 12)

theorem upper_20_870 : Upper (oddPrimorial 20) 870 307 :=
  upper_step 19 71 870 307 0
    (by decide) prime_19 upper_19_870 (lower_trivial (oddPrimorial 19) 12)

theorem upper_21_870 : Upper (oddPrimorial 21) 870 307 :=
  upper_step 20 73 870 307 0
    (by decide) prime_20 upper_20_870 (lower_trivial (oddPrimorial 20) 11)

theorem upper_22_870 : Upper (oddPrimorial 22) 870 307 :=
  upper_step 21 79 870 307 0
    (by decide) prime_21 upper_21_870 (lower_trivial (oddPrimorial 21) 11)

theorem upper_23_870 : Upper (oddPrimorial 23) 870 307 :=
  upper_step 22 83 870 307 0
    (by decide) prime_22 upper_22_870 (lower_trivial (oddPrimorial 22) 10)

theorem upper_24_870 : Upper (oddPrimorial 24) 870 307 :=
  upper_step 23 89 870 307 0
    (by decide) prime_23 upper_23_870 (lower_trivial (oddPrimorial 23) 9)

theorem upper_25_870 : Upper (oddPrimorial 25) 870 307 :=
  upper_step 24 97 870 307 0
    (by decide) prime_24 upper_24_870 (lower_trivial (oddPrimorial 24) 8)

theorem upper_26_870 : Upper (oddPrimorial 26) 870 307 :=
  upper_step 25 101 870 307 0
    (by decide) prime_25 upper_25_870 (lower_trivial (oddPrimorial 25) 8)

theorem upper_27_870 : Upper (oddPrimorial 27) 870 307 :=
  upper_step 26 103 870 307 0
    (by decide) prime_26 upper_26_870 (lower_trivial (oddPrimorial 26) 8)

theorem upper_28_870 : Upper (oddPrimorial 28) 870 307 :=
  upper_step 27 107 870 307 0
    (by decide) prime_27 upper_27_870 (lower_trivial (oddPrimorial 27) 8)

theorem upper_29_870 : Upper (oddPrimorial 29) 870 307 :=
  upper_step 28 109 870 307 0
    (by decide) prime_28 upper_28_870 (lower_trivial (oddPrimorial 28) 7)

theorem upper_30_870 : Upper (oddPrimorial 30) 870 307 :=
  upper_step 29 113 870 307 0
    (by decide) prime_29 upper_29_870 (lower_trivial (oddPrimorial 29) 7)

theorem upper_31_870 : Upper (oddPrimorial 31) 870 307 :=
  upper_step 30 127 870 307 0
    (by decide) prime_30 upper_30_870 (lower_trivial (oddPrimorial 30) 6)

theorem upper_32_870 : Upper (oddPrimorial 32) 870 307 :=
  upper_step 31 131 870 307 0
    (by decide) prime_31 upper_31_870 (lower_trivial (oddPrimorial 31) 6)

theorem upper_33_870 : Upper (oddPrimorial 33) 870 307 :=
  upper_step 32 137 870 307 0
    (by decide) prime_32 upper_32_870 (lower_trivial (oddPrimorial 32) 6)

theorem upper_34_870 : Upper (oddPrimorial 34) 870 307 :=
  upper_step 33 139 870 307 0
    (by decide) prime_33 upper_33_870 (lower_trivial (oddPrimorial 33) 6)

theorem upper_35_870 : Upper (oddPrimorial 35) 870 307 :=
  upper_step 34 149 870 307 0
    (by decide) prime_34 upper_34_870 (lower_trivial (oddPrimorial 34) 5)

theorem upper_36_870 : Upper (oddPrimorial 36) 870 307 :=
  upper_step 35 151 870 307 0
    (by decide) prime_35 upper_35_870 (lower_trivial (oddPrimorial 35) 5)

theorem upper_37_870 : Upper (oddPrimorial 37) 870 307 :=
  upper_step 36 157 870 307 0
    (by decide) prime_36 upper_36_870 (lower_trivial (oddPrimorial 36) 5)

theorem upper_38_870 : Upper (oddPrimorial 38) 870 307 :=
  upper_step 37 163 870 307 0
    (by decide) prime_37 upper_37_870 (lower_trivial (oddPrimorial 37) 5)

theorem upper_39_870 : Upper (oddPrimorial 39) 870 307 :=
  upper_step 38 167 870 307 0
    (by decide) prime_38 upper_38_870 (lower_trivial (oddPrimorial 38) 5)

theorem upper_40_870 : Upper (oddPrimorial 40) 870 307 :=
  upper_step 39 173 870 307 0
    (by decide) prime_39 upper_39_870 (lower_trivial (oddPrimorial 39) 5)

theorem upper_41_870 : Upper (oddPrimorial 41) 870 307 :=
  upper_step 40 179 870 307 0
    (by decide) prime_40 upper_40_870 (lower_trivial (oddPrimorial 40) 4)

theorem upper_42_870 : Upper (oddPrimorial 42) 870 307 :=
  upper_step 41 181 870 307 0
    (by decide) prime_41 upper_41_870 (lower_trivial (oddPrimorial 41) 4)

theorem upper_43_870 : Upper (oddPrimorial 43) 870 307 :=
  upper_step 42 191 870 307 0
    (by decide) prime_42 upper_42_870 (lower_trivial (oddPrimorial 42) 4)

theorem upper_44_870 : Upper (oddPrimorial 44) 870 307 :=
  upper_step 43 193 870 307 0
    (by decide) prime_43 upper_43_870 (lower_trivial (oddPrimorial 43) 4)

theorem upper_45_870 : Upper (oddPrimorial 45) 870 307 :=
  upper_step 44 197 870 307 0
    (by decide) prime_44 upper_44_870 (lower_trivial (oddPrimorial 44) 4)

theorem upper_46_870 : Upper (oddPrimorial 46) 870 307 :=
  upper_step 45 199 870 307 0
    (by decide) prime_45 upper_45_870 (lower_trivial (oddPrimorial 45) 4)

theorem upper_47_870 : Upper (oddPrimorial 47) 870 307 :=
  upper_step 46 211 870 307 0
    (by decide) prime_46 upper_46_870 (lower_trivial (oddPrimorial 46) 4)

theorem upper_48_870 : Upper (oddPrimorial 48) 870 307 :=
  upper_step 47 223 870 307 0
    (by decide) prime_47 upper_47_870 (lower_trivial (oddPrimorial 47) 3)

theorem upper_49_870 : Upper (oddPrimorial 49) 870 307 :=
  upper_step 48 227 870 307 0
    (by decide) prime_48 upper_48_870 (lower_trivial (oddPrimorial 48) 3)

theorem upper_50_870 : Upper (oddPrimorial 50) 870 307 :=
  upper_step 49 229 870 307 0
    (by decide) prime_49 upper_49_870 (lower_trivial (oddPrimorial 49) 3)

theorem upper_51_870 : Upper (oddPrimorial 51) 870 307 :=
  upper_step 50 233 870 307 0
    (by decide) prime_50 upper_50_870 (lower_trivial (oddPrimorial 50) 3)

theorem upper_52_870 : Upper (oddPrimorial 52) 870 307 :=
  upper_step 51 239 870 307 0
    (by decide) prime_51 upper_51_870 (lower_trivial (oddPrimorial 51) 3)

theorem upper_53_870 : Upper (oddPrimorial 53) 870 307 :=
  upper_step 52 241 870 307 0
    (by decide) prime_52 upper_52_870 (lower_trivial (oddPrimorial 52) 3)

theorem upper_54_870 : Upper (oddPrimorial 54) 870 307 :=
  upper_step 53 251 870 307 0
    (by decide) prime_53 upper_53_870 (lower_trivial (oddPrimorial 53) 3)

theorem lower_4_226 : Lower (oddPrimorial 4) 226 102 :=
  lower_base 226 6 wheel_lower_16

theorem lower_5_226 : Lower (oddPrimorial 5) 226 91 :=
  lower_step 4 11 226 102 11
    (by decide) prime_4 lower_4_226 upper_4_21

theorem lower_6_226 : Lower (oddPrimorial 6) 226 81 :=
  lower_step 5 13 226 91 10
    (by decide) prime_5 lower_5_226 upper_5_18

theorem lower_7_226 : Lower (oddPrimorial 7) 226 73 :=
  lower_step 6 17 226 81 8
    (by decide) prime_6 lower_6_226 upper_6_14

theorem lower_8_226 : Lower (oddPrimorial 8) 226 66 :=
  lower_step 7 19 226 73 7
    (by decide) prime_7 lower_7_226 (upper_divisor_mono (oddPrimorial_dvd (show 5 ≤ 7 by decide)) upper_5_12)

theorem upper_4_226 : Upper (oddPrimorial 4) 226 105 :=
  upper_base 226 9 wheel_upper_16

theorem upper_5_226 : Upper (oddPrimorial 5) 226 97 :=
  upper_step 4 11 226 105 8
    (by decide) prime_4 upper_4_226 lower_4_20

theorem upper_6_226 : Upper (oddPrimorial 6) 226 93 :=
  upper_step 5 13 226 97 4
    (by decide) prime_5 upper_5_226 lower_5_17

theorem upper_7_226 : Upper (oddPrimorial 7) 226 92 :=
  upper_step 6 17 226 93 1
    (by decide) prime_6 upper_6_226 lower_6_13

theorem upper_8_226 : Upper (oddPrimorial 8) 226 92 :=
  upper_step 7 19 226 92 0
    (by decide) prime_7 upper_7_226 (lower_trivial (oddPrimorial 7) 11)

theorem upper_9_226 : Upper (oddPrimorial 9) 226 92 :=
  upper_step 8 23 226 92 0
    (by decide) prime_8 upper_8_226 (lower_trivial (oddPrimorial 8) 9)

theorem upper_10_226 : Upper (oddPrimorial 10) 226 92 :=
  upper_step 9 29 226 92 0
    (by decide) prime_9 upper_9_226 (lower_trivial (oddPrimorial 9) 7)

theorem upper_11_226 : Upper (oddPrimorial 11) 226 92 :=
  upper_step 10 31 226 92 0
    (by decide) prime_10 upper_10_226 (lower_trivial (oddPrimorial 10) 7)

theorem upper_12_226 : Upper (oddPrimorial 12) 226 92 :=
  upper_step 11 37 226 92 0
    (by decide) prime_11 upper_11_226 (lower_trivial (oddPrimorial 11) 6)

theorem upper_13_226 : Upper (oddPrimorial 13) 226 92 :=
  upper_step 12 41 226 92 0
    (by decide) prime_12 upper_12_226 (lower_trivial (oddPrimorial 12) 5)

theorem upper_14_226 : Upper (oddPrimorial 14) 226 92 :=
  upper_step 13 43 226 92 0
    (by decide) prime_13 upper_13_226 (lower_trivial (oddPrimorial 13) 5)

theorem upper_15_226 : Upper (oddPrimorial 15) 226 92 :=
  upper_step 14 47 226 92 0
    (by decide) prime_14 upper_14_226 (lower_trivial (oddPrimorial 14) 4)

theorem upper_16_226 : Upper (oddPrimorial 16) 226 92 :=
  upper_step 15 53 226 92 0
    (by decide) prime_15 upper_15_226 (lower_trivial (oddPrimorial 15) 4)

theorem upper_17_226 : Upper (oddPrimorial 17) 226 92 :=
  upper_step 16 59 226 92 0
    (by decide) prime_16 upper_16_226 (lower_trivial (oddPrimorial 16) 3)

theorem upper_18_226 : Upper (oddPrimorial 18) 226 92 :=
  upper_step 17 61 226 92 0
    (by decide) prime_17 upper_17_226 (lower_trivial (oddPrimorial 17) 3)

theorem upper_19_226 : Upper (oddPrimorial 19) 226 92 :=
  upper_step 18 67 226 92 0
    (by decide) prime_18 upper_18_226 (lower_trivial (oddPrimorial 18) 3)

theorem upper_20_226 : Upper (oddPrimorial 20) 226 92 :=
  upper_step 19 71 226 92 0
    (by decide) prime_19 upper_19_226 (lower_trivial (oddPrimorial 19) 3)

theorem upper_21_226 : Upper (oddPrimorial 21) 226 92 :=
  upper_step 20 73 226 92 0
    (by decide) prime_20 upper_20_226 (lower_trivial (oddPrimorial 20) 3)

theorem upper_22_226 : Upper (oddPrimorial 22) 226 92 :=
  upper_step 21 79 226 92 0
    (by decide) prime_21 upper_21_226 (lower_trivial (oddPrimorial 21) 2)

theorem upper_23_226 : Upper (oddPrimorial 23) 226 92 :=
  upper_step 22 83 226 92 0
    (by decide) prime_22 upper_22_226 (lower_trivial (oddPrimorial 22) 2)

theorem upper_24_226 : Upper (oddPrimorial 24) 226 92 :=
  upper_step 23 89 226 92 0
    (by decide) prime_23 upper_23_226 (lower_trivial (oddPrimorial 23) 2)

theorem upper_25_226 : Upper (oddPrimorial 25) 226 92 :=
  upper_step 24 97 226 92 0
    (by decide) prime_24 upper_24_226 (lower_trivial (oddPrimorial 24) 2)

theorem upper_26_226 : Upper (oddPrimorial 26) 226 92 :=
  upper_step 25 101 226 92 0
    (by decide) prime_25 upper_25_226 (lower_trivial (oddPrimorial 25) 2)

theorem upper_27_226 : Upper (oddPrimorial 27) 226 92 :=
  upper_step 26 103 226 92 0
    (by decide) prime_26 upper_26_226 (lower_trivial (oddPrimorial 26) 2)

theorem upper_28_226 : Upper (oddPrimorial 28) 226 92 :=
  upper_step 27 107 226 92 0
    (by decide) prime_27 upper_27_226 (lower_trivial (oddPrimorial 27) 2)

theorem upper_29_226 : Upper (oddPrimorial 29) 226 92 :=
  upper_step 28 109 226 92 0
    (by decide) prime_28 upper_28_226 (lower_trivial (oddPrimorial 28) 2)

theorem upper_30_226 : Upper (oddPrimorial 30) 226 92 :=
  upper_step 29 113 226 92 0
    (by decide) prime_29 upper_29_226 (lower_trivial (oddPrimorial 29) 2)

theorem upper_31_226 : Upper (oddPrimorial 31) 226 92 :=
  upper_step 30 127 226 92 0
    (by decide) prime_30 upper_30_226 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_226 : Upper (oddPrimorial 32) 226 92 :=
  upper_step 31 131 226 92 0
    (by decide) prime_31 upper_31_226 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_226 : Upper (oddPrimorial 33) 226 92 :=
  upper_step 32 137 226 92 0
    (by decide) prime_32 upper_32_226 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_226 : Upper (oddPrimorial 34) 226 92 :=
  upper_step 33 139 226 92 0
    (by decide) prime_33 upper_33_226 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_226 : Upper (oddPrimorial 35) 226 92 :=
  upper_step 34 149 226 92 0
    (by decide) prime_34 upper_34_226 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_226 : Upper (oddPrimorial 36) 226 92 :=
  upper_step 35 151 226 92 0
    (by decide) prime_35 upper_35_226 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_226 : Upper (oddPrimorial 37) 226 92 :=
  upper_step 36 157 226 92 0
    (by decide) prime_36 upper_36_226 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_226 : Upper (oddPrimorial 38) 226 92 :=
  upper_step 37 163 226 92 0
    (by decide) prime_37 upper_37_226 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_226 : Upper (oddPrimorial 39) 226 92 :=
  upper_step 38 167 226 92 0
    (by decide) prime_38 upper_38_226 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_226 : Upper (oddPrimorial 40) 226 92 :=
  upper_step 39 173 226 92 0
    (by decide) prime_39 upper_39_226 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_226 : Upper (oddPrimorial 41) 226 92 :=
  upper_step 40 179 226 92 0
    (by decide) prime_40 upper_40_226 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_226 : Upper (oddPrimorial 42) 226 92 :=
  upper_step 41 181 226 92 0
    (by decide) prime_41 upper_41_226 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_226 : Upper (oddPrimorial 43) 226 92 :=
  upper_step 42 191 226 92 0
    (by decide) prime_42 upper_42_226 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_226 : Upper (oddPrimorial 44) 226 92 :=
  upper_step 43 193 226 92 0
    (by decide) prime_43 upper_43_226 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_226 : Upper (oddPrimorial 45) 226 92 :=
  upper_step 44 197 226 92 0
    (by decide) prime_44 upper_44_226 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_226 : Upper (oddPrimorial 46) 226 92 :=
  upper_step 45 199 226 92 0
    (by decide) prime_45 upper_45_226 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_226 : Upper (oddPrimorial 47) 226 92 :=
  upper_step 46 211 226 92 0
    (by decide) prime_46 upper_46_226 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_226 : Upper (oddPrimorial 48) 226 92 :=
  upper_step 47 223 226 92 0
    (by decide) prime_47 upper_47_226 (lower_trivial (oddPrimorial 47) 1)

theorem upper_4_246 : Upper (oddPrimorial 4) 246 114 :=
  upper_base 246 18 wheel_upper_36

theorem upper_5_246 : Upper (oddPrimorial 5) 246 105 :=
  upper_step 4 11 246 114 9
    (by decide) prime_4 upper_4_246 lower_4_22

theorem upper_6_246 : Upper (oddPrimorial 6) 246 100 :=
  upper_step 5 13 246 105 5
    (by decide) prime_5 upper_5_246 lower_5_18

theorem upper_7_246 : Upper (oddPrimorial 7) 246 99 :=
  upper_step 6 17 246 100 1
    (by decide) prime_6 upper_6_246 lower_6_14

theorem upper_8_246 : Upper (oddPrimorial 8) 246 99 :=
  upper_step 7 19 246 99 0
    (by decide) prime_7 upper_7_246 (lower_trivial (oddPrimorial 7) 12)

theorem upper_9_246 : Upper (oddPrimorial 9) 246 99 :=
  upper_step 8 23 246 99 0
    (by decide) prime_8 upper_8_246 (lower_trivial (oddPrimorial 8) 10)

theorem upper_10_246 : Upper (oddPrimorial 10) 246 99 :=
  upper_step 9 29 246 99 0
    (by decide) prime_9 upper_9_246 (lower_trivial (oddPrimorial 9) 8)

theorem upper_11_246 : Upper (oddPrimorial 11) 246 99 :=
  upper_step 10 31 246 99 0
    (by decide) prime_10 upper_10_246 (lower_trivial (oddPrimorial 10) 7)

theorem upper_12_246 : Upper (oddPrimorial 12) 246 99 :=
  upper_step 11 37 246 99 0
    (by decide) prime_11 upper_11_246 (lower_trivial (oddPrimorial 11) 6)

theorem upper_13_246 : Upper (oddPrimorial 13) 246 99 :=
  upper_step 12 41 246 99 0
    (by decide) prime_12 upper_12_246 (lower_trivial (oddPrimorial 12) 6)

theorem upper_14_246 : Upper (oddPrimorial 14) 246 99 :=
  upper_step 13 43 246 99 0
    (by decide) prime_13 upper_13_246 (lower_trivial (oddPrimorial 13) 5)

theorem upper_15_246 : Upper (oddPrimorial 15) 246 99 :=
  upper_step 14 47 246 99 0
    (by decide) prime_14 upper_14_246 (lower_trivial (oddPrimorial 14) 5)

theorem upper_16_246 : Upper (oddPrimorial 16) 246 99 :=
  upper_step 15 53 246 99 0
    (by decide) prime_15 upper_15_246 (lower_trivial (oddPrimorial 15) 4)

theorem upper_17_246 : Upper (oddPrimorial 17) 246 99 :=
  upper_step 16 59 246 99 0
    (by decide) prime_16 upper_16_246 (lower_trivial (oddPrimorial 16) 4)

theorem upper_18_246 : Upper (oddPrimorial 18) 246 99 :=
  upper_step 17 61 246 99 0
    (by decide) prime_17 upper_17_246 (lower_trivial (oddPrimorial 17) 4)

theorem upper_19_246 : Upper (oddPrimorial 19) 246 99 :=
  upper_step 18 67 246 99 0
    (by decide) prime_18 upper_18_246 (lower_trivial (oddPrimorial 18) 3)

theorem upper_20_246 : Upper (oddPrimorial 20) 246 99 :=
  upper_step 19 71 246 99 0
    (by decide) prime_19 upper_19_246 (lower_trivial (oddPrimorial 19) 3)

theorem upper_21_246 : Upper (oddPrimorial 21) 246 99 :=
  upper_step 20 73 246 99 0
    (by decide) prime_20 upper_20_246 (lower_trivial (oddPrimorial 20) 3)

theorem upper_22_246 : Upper (oddPrimorial 22) 246 99 :=
  upper_step 21 79 246 99 0
    (by decide) prime_21 upper_21_246 (lower_trivial (oddPrimorial 21) 3)

theorem upper_23_246 : Upper (oddPrimorial 23) 246 99 :=
  upper_step 22 83 246 99 0
    (by decide) prime_22 upper_22_246 (lower_trivial (oddPrimorial 22) 2)

theorem upper_24_246 : Upper (oddPrimorial 24) 246 99 :=
  upper_step 23 89 246 99 0
    (by decide) prime_23 upper_23_246 (lower_trivial (oddPrimorial 23) 2)

theorem upper_25_246 : Upper (oddPrimorial 25) 246 99 :=
  upper_step 24 97 246 99 0
    (by decide) prime_24 upper_24_246 (lower_trivial (oddPrimorial 24) 2)

theorem upper_26_246 : Upper (oddPrimorial 26) 246 99 :=
  upper_step 25 101 246 99 0
    (by decide) prime_25 upper_25_246 (lower_trivial (oddPrimorial 25) 2)

theorem upper_27_246 : Upper (oddPrimorial 27) 246 99 :=
  upper_step 26 103 246 99 0
    (by decide) prime_26 upper_26_246 (lower_trivial (oddPrimorial 26) 2)

theorem upper_28_246 : Upper (oddPrimorial 28) 246 99 :=
  upper_step 27 107 246 99 0
    (by decide) prime_27 upper_27_246 (lower_trivial (oddPrimorial 27) 2)

theorem upper_29_246 : Upper (oddPrimorial 29) 246 99 :=
  upper_step 28 109 246 99 0
    (by decide) prime_28 upper_28_246 (lower_trivial (oddPrimorial 28) 2)

theorem upper_30_246 : Upper (oddPrimorial 30) 246 99 :=
  upper_step 29 113 246 99 0
    (by decide) prime_29 upper_29_246 (lower_trivial (oddPrimorial 29) 2)

theorem upper_31_246 : Upper (oddPrimorial 31) 246 99 :=
  upper_step 30 127 246 99 0
    (by decide) prime_30 upper_30_246 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_246 : Upper (oddPrimorial 32) 246 99 :=
  upper_step 31 131 246 99 0
    (by decide) prime_31 upper_31_246 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_246 : Upper (oddPrimorial 33) 246 99 :=
  upper_step 32 137 246 99 0
    (by decide) prime_32 upper_32_246 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_246 : Upper (oddPrimorial 34) 246 99 :=
  upper_step 33 139 246 99 0
    (by decide) prime_33 upper_33_246 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_246 : Upper (oddPrimorial 35) 246 99 :=
  upper_step 34 149 246 99 0
    (by decide) prime_34 upper_34_246 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_246 : Upper (oddPrimorial 36) 246 99 :=
  upper_step 35 151 246 99 0
    (by decide) prime_35 upper_35_246 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_246 : Upper (oddPrimorial 37) 246 99 :=
  upper_step 36 157 246 99 0
    (by decide) prime_36 upper_36_246 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_246 : Upper (oddPrimorial 38) 246 99 :=
  upper_step 37 163 246 99 0
    (by decide) prime_37 upper_37_246 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_246 : Upper (oddPrimorial 39) 246 99 :=
  upper_step 38 167 246 99 0
    (by decide) prime_38 upper_38_246 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_246 : Upper (oddPrimorial 40) 246 99 :=
  upper_step 39 173 246 99 0
    (by decide) prime_39 upper_39_246 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_246 : Upper (oddPrimorial 41) 246 99 :=
  upper_step 40 179 246 99 0
    (by decide) prime_40 upper_40_246 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_246 : Upper (oddPrimorial 42) 246 99 :=
  upper_step 41 181 246 99 0
    (by decide) prime_41 upper_41_246 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_246 : Upper (oddPrimorial 43) 246 99 :=
  upper_step 42 191 246 99 0
    (by decide) prime_42 upper_42_246 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_246 : Upper (oddPrimorial 44) 246 99 :=
  upper_step 43 193 246 99 0
    (by decide) prime_43 upper_43_246 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_246 : Upper (oddPrimorial 45) 246 99 :=
  upper_step 44 197 246 99 0
    (by decide) prime_44 upper_44_246 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_246 : Upper (oddPrimorial 46) 246 99 :=
  upper_step 45 199 246 99 0
    (by decide) prime_45 upper_45_246 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_246 : Upper (oddPrimorial 47) 246 99 :=
  upper_step 46 211 246 99 0
    (by decide) prime_46 upper_46_246 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_246 : Upper (oddPrimorial 48) 246 99 :=
  upper_step 47 223 246 99 0
    (by decide) prime_47 upper_47_246 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_246 : Upper (oddPrimorial 49) 246 99 :=
  upper_step 48 227 246 99 0
    (by decide) prime_48 upper_48_246 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_246 : Upper (oddPrimorial 50) 246 99 :=
  upper_step 49 229 246 99 0
    (by decide) prime_49 upper_49_246 (lower_trivial (oddPrimorial 49) 1)

theorem upper_51_246 : Upper (oddPrimorial 51) 246 99 :=
  upper_step 50 233 246 99 0
    (by decide) prime_50 upper_50_246 (lower_trivial (oddPrimorial 50) 1)

theorem upper_52_246 : Upper (oddPrimorial 52) 246 99 :=
  upper_step 51 239 246 99 0
    (by decide) prime_51 upper_51_246 (lower_trivial (oddPrimorial 51) 1)

theorem upper_53_246 : Upper (oddPrimorial 53) 246 99 :=
  upper_step 52 241 246 99 0
    (by decide) prime_52 upper_52_246 (lower_trivial (oddPrimorial 52) 1)

theorem lower_4_222 : Lower (oddPrimorial 4) 222 100 :=
  lower_base 222 4 wheel_lower_12

theorem lower_5_222 : Lower (oddPrimorial 5) 222 89 :=
  lower_step 4 11 222 100 11
    (by decide) prime_4 lower_4_222 upper_4_21

theorem lower_6_222 : Lower (oddPrimorial 6) 222 79 :=
  lower_step 5 13 222 89 10
    (by decide) prime_5 lower_5_222 upper_5_18

theorem lower_7_222 : Lower (oddPrimorial 7) 222 71 :=
  lower_step 6 17 222 79 8
    (by decide) prime_6 lower_6_222 upper_6_14

theorem upper_4_222 : Upper (oddPrimorial 4) 222 103 :=
  upper_base 222 7 wheel_upper_12

theorem upper_5_222 : Upper (oddPrimorial 5) 222 95 :=
  upper_step 4 11 222 103 8
    (by decide) prime_4 upper_4_222 lower_4_20

theorem upper_6_222 : Upper (oddPrimorial 6) 222 91 :=
  upper_step 5 13 222 95 4
    (by decide) prime_5 upper_5_222 lower_5_17

theorem upper_7_222 : Upper (oddPrimorial 7) 222 90 :=
  upper_step 6 17 222 91 1
    (by decide) prime_6 upper_6_222 lower_6_13

theorem upper_8_222 : Upper (oddPrimorial 8) 222 90 :=
  upper_step 7 19 222 90 0
    (by decide) prime_7 upper_7_222 (lower_trivial (oddPrimorial 7) 11)

theorem upper_9_222 : Upper (oddPrimorial 9) 222 90 :=
  upper_step 8 23 222 90 0
    (by decide) prime_8 upper_8_222 (lower_trivial (oddPrimorial 8) 9)

theorem upper_10_222 : Upper (oddPrimorial 10) 222 90 :=
  upper_step 9 29 222 90 0
    (by decide) prime_9 upper_9_222 (lower_trivial (oddPrimorial 9) 7)

theorem upper_11_222 : Upper (oddPrimorial 11) 222 90 :=
  upper_step 10 31 222 90 0
    (by decide) prime_10 upper_10_222 (lower_trivial (oddPrimorial 10) 7)

theorem upper_12_222 : Upper (oddPrimorial 12) 222 90 :=
  upper_step 11 37 222 90 0
    (by decide) prime_11 upper_11_222 (lower_trivial (oddPrimorial 11) 6)

theorem upper_13_222 : Upper (oddPrimorial 13) 222 90 :=
  upper_step 12 41 222 90 0
    (by decide) prime_12 upper_12_222 (lower_trivial (oddPrimorial 12) 5)

theorem upper_14_222 : Upper (oddPrimorial 14) 222 90 :=
  upper_step 13 43 222 90 0
    (by decide) prime_13 upper_13_222 (lower_trivial (oddPrimorial 13) 5)

theorem upper_15_222 : Upper (oddPrimorial 15) 222 90 :=
  upper_step 14 47 222 90 0
    (by decide) prime_14 upper_14_222 (lower_trivial (oddPrimorial 14) 4)

theorem upper_16_222 : Upper (oddPrimorial 16) 222 90 :=
  upper_step 15 53 222 90 0
    (by decide) prime_15 upper_15_222 (lower_trivial (oddPrimorial 15) 4)

theorem upper_17_222 : Upper (oddPrimorial 17) 222 90 :=
  upper_step 16 59 222 90 0
    (by decide) prime_16 upper_16_222 (lower_trivial (oddPrimorial 16) 3)

theorem upper_18_222 : Upper (oddPrimorial 18) 222 90 :=
  upper_step 17 61 222 90 0
    (by decide) prime_17 upper_17_222 (lower_trivial (oddPrimorial 17) 3)

theorem upper_19_222 : Upper (oddPrimorial 19) 222 90 :=
  upper_step 18 67 222 90 0
    (by decide) prime_18 upper_18_222 (lower_trivial (oddPrimorial 18) 3)

theorem upper_20_222 : Upper (oddPrimorial 20) 222 90 :=
  upper_step 19 71 222 90 0
    (by decide) prime_19 upper_19_222 (lower_trivial (oddPrimorial 19) 3)

theorem upper_21_222 : Upper (oddPrimorial 21) 222 90 :=
  upper_step 20 73 222 90 0
    (by decide) prime_20 upper_20_222 (lower_trivial (oddPrimorial 20) 3)

theorem upper_22_222 : Upper (oddPrimorial 22) 222 90 :=
  upper_step 21 79 222 90 0
    (by decide) prime_21 upper_21_222 (lower_trivial (oddPrimorial 21) 2)

theorem upper_23_222 : Upper (oddPrimorial 23) 222 90 :=
  upper_step 22 83 222 90 0
    (by decide) prime_22 upper_22_222 (lower_trivial (oddPrimorial 22) 2)

theorem upper_24_222 : Upper (oddPrimorial 24) 222 90 :=
  upper_step 23 89 222 90 0
    (by decide) prime_23 upper_23_222 (lower_trivial (oddPrimorial 23) 2)

theorem upper_25_222 : Upper (oddPrimorial 25) 222 90 :=
  upper_step 24 97 222 90 0
    (by decide) prime_24 upper_24_222 (lower_trivial (oddPrimorial 24) 2)

theorem upper_26_222 : Upper (oddPrimorial 26) 222 90 :=
  upper_step 25 101 222 90 0
    (by decide) prime_25 upper_25_222 (lower_trivial (oddPrimorial 25) 2)

theorem upper_27_222 : Upper (oddPrimorial 27) 222 90 :=
  upper_step 26 103 222 90 0
    (by decide) prime_26 upper_26_222 (lower_trivial (oddPrimorial 26) 2)

theorem upper_28_222 : Upper (oddPrimorial 28) 222 90 :=
  upper_step 27 107 222 90 0
    (by decide) prime_27 upper_27_222 (lower_trivial (oddPrimorial 27) 2)

theorem upper_29_222 : Upper (oddPrimorial 29) 222 90 :=
  upper_step 28 109 222 90 0
    (by decide) prime_28 upper_28_222 (lower_trivial (oddPrimorial 28) 2)

theorem upper_30_222 : Upper (oddPrimorial 30) 222 90 :=
  upper_step 29 113 222 90 0
    (by decide) prime_29 upper_29_222 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_222 : Upper (oddPrimorial 31) 222 90 :=
  upper_step 30 127 222 90 0
    (by decide) prime_30 upper_30_222 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_222 : Upper (oddPrimorial 32) 222 90 :=
  upper_step 31 131 222 90 0
    (by decide) prime_31 upper_31_222 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_222 : Upper (oddPrimorial 33) 222 90 :=
  upper_step 32 137 222 90 0
    (by decide) prime_32 upper_32_222 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_222 : Upper (oddPrimorial 34) 222 90 :=
  upper_step 33 139 222 90 0
    (by decide) prime_33 upper_33_222 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_222 : Upper (oddPrimorial 35) 222 90 :=
  upper_step 34 149 222 90 0
    (by decide) prime_34 upper_34_222 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_222 : Upper (oddPrimorial 36) 222 90 :=
  upper_step 35 151 222 90 0
    (by decide) prime_35 upper_35_222 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_222 : Upper (oddPrimorial 37) 222 90 :=
  upper_step 36 157 222 90 0
    (by decide) prime_36 upper_36_222 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_222 : Upper (oddPrimorial 38) 222 90 :=
  upper_step 37 163 222 90 0
    (by decide) prime_37 upper_37_222 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_222 : Upper (oddPrimorial 39) 222 90 :=
  upper_step 38 167 222 90 0
    (by decide) prime_38 upper_38_222 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_222 : Upper (oddPrimorial 40) 222 90 :=
  upper_step 39 173 222 90 0
    (by decide) prime_39 upper_39_222 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_222 : Upper (oddPrimorial 41) 222 90 :=
  upper_step 40 179 222 90 0
    (by decide) prime_40 upper_40_222 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_222 : Upper (oddPrimorial 42) 222 90 :=
  upper_step 41 181 222 90 0
    (by decide) prime_41 upper_41_222 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_222 : Upper (oddPrimorial 43) 222 90 :=
  upper_step 42 191 222 90 0
    (by decide) prime_42 upper_42_222 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_222 : Upper (oddPrimorial 44) 222 90 :=
  upper_step 43 193 222 90 0
    (by decide) prime_43 upper_43_222 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_222 : Upper (oddPrimorial 45) 222 90 :=
  upper_step 44 197 222 90 0
    (by decide) prime_44 upper_44_222 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_222 : Upper (oddPrimorial 46) 222 90 :=
  upper_step 45 199 222 90 0
    (by decide) prime_45 upper_45_222 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_222 : Upper (oddPrimorial 47) 222 90 :=
  upper_step 46 211 222 90 0
    (by decide) prime_46 upper_46_222 (lower_trivial (oddPrimorial 46) 1)

theorem lower_4_228 : Lower (oddPrimorial 4) 228 103 :=
  lower_base 228 7 wheel_lower_18

theorem upper_4_228 : Upper (oddPrimorial 4) 228 106 :=
  upper_base 228 10 wheel_upper_18

theorem upper_5_228 : Upper (oddPrimorial 5) 228 98 :=
  upper_step 4 11 228 106 8
    (by decide) prime_4 upper_4_228 lower_4_20

theorem upper_6_228 : Upper (oddPrimorial 6) 228 94 :=
  upper_step 5 13 228 98 4
    (by decide) prime_5 upper_5_228 lower_5_17

theorem upper_7_228 : Upper (oddPrimorial 7) 228 93 :=
  upper_step 6 17 228 94 1
    (by decide) prime_6 upper_6_228 lower_6_13

theorem upper_8_228 : Upper (oddPrimorial 8) 228 93 :=
  upper_step 7 19 228 93 0
    (by decide) prime_7 upper_7_228 (lower_trivial (oddPrimorial 7) 12)

theorem upper_9_228 : Upper (oddPrimorial 9) 228 93 :=
  upper_step 8 23 228 93 0
    (by decide) prime_8 upper_8_228 (lower_trivial (oddPrimorial 8) 9)

theorem upper_10_228 : Upper (oddPrimorial 10) 228 93 :=
  upper_step 9 29 228 93 0
    (by decide) prime_9 upper_9_228 (lower_trivial (oddPrimorial 9) 7)

theorem upper_11_228 : Upper (oddPrimorial 11) 228 93 :=
  upper_step 10 31 228 93 0
    (by decide) prime_10 upper_10_228 (lower_trivial (oddPrimorial 10) 7)

theorem upper_12_228 : Upper (oddPrimorial 12) 228 93 :=
  upper_step 11 37 228 93 0
    (by decide) prime_11 upper_11_228 (lower_trivial (oddPrimorial 11) 6)

theorem upper_13_228 : Upper (oddPrimorial 13) 228 93 :=
  upper_step 12 41 228 93 0
    (by decide) prime_12 upper_12_228 (lower_trivial (oddPrimorial 12) 5)

theorem upper_14_228 : Upper (oddPrimorial 14) 228 93 :=
  upper_step 13 43 228 93 0
    (by decide) prime_13 upper_13_228 (lower_trivial (oddPrimorial 13) 5)

theorem upper_15_228 : Upper (oddPrimorial 15) 228 93 :=
  upper_step 14 47 228 93 0
    (by decide) prime_14 upper_14_228 (lower_trivial (oddPrimorial 14) 4)

theorem upper_16_228 : Upper (oddPrimorial 16) 228 93 :=
  upper_step 15 53 228 93 0
    (by decide) prime_15 upper_15_228 (lower_trivial (oddPrimorial 15) 4)

theorem upper_17_228 : Upper (oddPrimorial 17) 228 93 :=
  upper_step 16 59 228 93 0
    (by decide) prime_16 upper_16_228 (lower_trivial (oddPrimorial 16) 3)

theorem upper_18_228 : Upper (oddPrimorial 18) 228 93 :=
  upper_step 17 61 228 93 0
    (by decide) prime_17 upper_17_228 (lower_trivial (oddPrimorial 17) 3)

theorem upper_19_228 : Upper (oddPrimorial 19) 228 93 :=
  upper_step 18 67 228 93 0
    (by decide) prime_18 upper_18_228 (lower_trivial (oddPrimorial 18) 3)

theorem upper_20_228 : Upper (oddPrimorial 20) 228 93 :=
  upper_step 19 71 228 93 0
    (by decide) prime_19 upper_19_228 (lower_trivial (oddPrimorial 19) 3)

theorem upper_21_228 : Upper (oddPrimorial 21) 228 93 :=
  upper_step 20 73 228 93 0
    (by decide) prime_20 upper_20_228 (lower_trivial (oddPrimorial 20) 3)

theorem upper_22_228 : Upper (oddPrimorial 22) 228 93 :=
  upper_step 21 79 228 93 0
    (by decide) prime_21 upper_21_228 (lower_trivial (oddPrimorial 21) 2)

theorem upper_23_228 : Upper (oddPrimorial 23) 228 93 :=
  upper_step 22 83 228 93 0
    (by decide) prime_22 upper_22_228 (lower_trivial (oddPrimorial 22) 2)

theorem upper_24_228 : Upper (oddPrimorial 24) 228 93 :=
  upper_step 23 89 228 93 0
    (by decide) prime_23 upper_23_228 (lower_trivial (oddPrimorial 23) 2)

theorem upper_25_228 : Upper (oddPrimorial 25) 228 93 :=
  upper_step 24 97 228 93 0
    (by decide) prime_24 upper_24_228 (lower_trivial (oddPrimorial 24) 2)

theorem upper_26_228 : Upper (oddPrimorial 26) 228 93 :=
  upper_step 25 101 228 93 0
    (by decide) prime_25 upper_25_228 (lower_trivial (oddPrimorial 25) 2)

theorem upper_27_228 : Upper (oddPrimorial 27) 228 93 :=
  upper_step 26 103 228 93 0
    (by decide) prime_26 upper_26_228 (lower_trivial (oddPrimorial 26) 2)

theorem upper_28_228 : Upper (oddPrimorial 28) 228 93 :=
  upper_step 27 107 228 93 0
    (by decide) prime_27 upper_27_228 (lower_trivial (oddPrimorial 27) 2)

theorem upper_29_228 : Upper (oddPrimorial 29) 228 93 :=
  upper_step 28 109 228 93 0
    (by decide) prime_28 upper_28_228 (lower_trivial (oddPrimorial 28) 2)

theorem upper_30_228 : Upper (oddPrimorial 30) 228 93 :=
  upper_step 29 113 228 93 0
    (by decide) prime_29 upper_29_228 (lower_trivial (oddPrimorial 29) 2)

theorem upper_31_228 : Upper (oddPrimorial 31) 228 93 :=
  upper_step 30 127 228 93 0
    (by decide) prime_30 upper_30_228 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_228 : Upper (oddPrimorial 32) 228 93 :=
  upper_step 31 131 228 93 0
    (by decide) prime_31 upper_31_228 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_228 : Upper (oddPrimorial 33) 228 93 :=
  upper_step 32 137 228 93 0
    (by decide) prime_32 upper_32_228 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_228 : Upper (oddPrimorial 34) 228 93 :=
  upper_step 33 139 228 93 0
    (by decide) prime_33 upper_33_228 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_228 : Upper (oddPrimorial 35) 228 93 :=
  upper_step 34 149 228 93 0
    (by decide) prime_34 upper_34_228 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_228 : Upper (oddPrimorial 36) 228 93 :=
  upper_step 35 151 228 93 0
    (by decide) prime_35 upper_35_228 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_228 : Upper (oddPrimorial 37) 228 93 :=
  upper_step 36 157 228 93 0
    (by decide) prime_36 upper_36_228 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_228 : Upper (oddPrimorial 38) 228 93 :=
  upper_step 37 163 228 93 0
    (by decide) prime_37 upper_37_228 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_228 : Upper (oddPrimorial 39) 228 93 :=
  upper_step 38 167 228 93 0
    (by decide) prime_38 upper_38_228 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_228 : Upper (oddPrimorial 40) 228 93 :=
  upper_step 39 173 228 93 0
    (by decide) prime_39 upper_39_228 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_228 : Upper (oddPrimorial 41) 228 93 :=
  upper_step 40 179 228 93 0
    (by decide) prime_40 upper_40_228 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_228 : Upper (oddPrimorial 42) 228 93 :=
  upper_step 41 181 228 93 0
    (by decide) prime_41 upper_41_228 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_228 : Upper (oddPrimorial 43) 228 93 :=
  upper_step 42 191 228 93 0
    (by decide) prime_42 upper_42_228 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_228 : Upper (oddPrimorial 44) 228 93 :=
  upper_step 43 193 228 93 0
    (by decide) prime_43 upper_43_228 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_228 : Upper (oddPrimorial 45) 228 93 :=
  upper_step 44 197 228 93 0
    (by decide) prime_44 upper_44_228 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_228 : Upper (oddPrimorial 46) 228 93 :=
  upper_step 45 199 228 93 0
    (by decide) prime_45 upper_45_228 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_228 : Upper (oddPrimorial 47) 228 93 :=
  upper_step 46 211 228 93 0
    (by decide) prime_46 upper_46_228 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_228 : Upper (oddPrimorial 48) 228 93 :=
  upper_step 47 223 228 93 0
    (by decide) prime_47 upper_47_228 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_228 : Upper (oddPrimorial 49) 228 93 :=
  upper_step 48 227 228 93 0
    (by decide) prime_48 upper_48_228 (lower_trivial (oddPrimorial 48) 1)

theorem upper_4_231 : Upper (oddPrimorial 4) 231 107 :=
  upper_base 231 11 wheel_upper_21

theorem upper_5_231 : Upper (oddPrimorial 5) 231 99 :=
  upper_step 4 11 231 107 8
    (by decide) prime_4 upper_4_231 lower_4_21

theorem upper_6_231 : Upper (oddPrimorial 6) 231 95 :=
  upper_step 5 13 231 99 4
    (by decide) prime_5 upper_5_231 lower_5_17

theorem upper_7_231 : Upper (oddPrimorial 7) 231 94 :=
  upper_step 6 17 231 95 1
    (by decide) prime_6 upper_6_231 lower_6_13

theorem upper_8_231 : Upper (oddPrimorial 8) 231 94 :=
  upper_step 7 19 231 94 0
    (by decide) prime_7 upper_7_231 (lower_trivial (oddPrimorial 7) 12)

theorem upper_9_231 : Upper (oddPrimorial 9) 231 94 :=
  upper_step 8 23 231 94 0
    (by decide) prime_8 upper_8_231 (lower_trivial (oddPrimorial 8) 10)

theorem upper_10_231 : Upper (oddPrimorial 10) 231 94 :=
  upper_step 9 29 231 94 0
    (by decide) prime_9 upper_9_231 (lower_trivial (oddPrimorial 9) 7)

theorem upper_11_231 : Upper (oddPrimorial 11) 231 94 :=
  upper_step 10 31 231 94 0
    (by decide) prime_10 upper_10_231 (lower_trivial (oddPrimorial 10) 7)

theorem upper_12_231 : Upper (oddPrimorial 12) 231 94 :=
  upper_step 11 37 231 94 0
    (by decide) prime_11 upper_11_231 (lower_trivial (oddPrimorial 11) 6)

theorem upper_13_231 : Upper (oddPrimorial 13) 231 94 :=
  upper_step 12 41 231 94 0
    (by decide) prime_12 upper_12_231 (lower_trivial (oddPrimorial 12) 5)

theorem upper_14_231 : Upper (oddPrimorial 14) 231 94 :=
  upper_step 13 43 231 94 0
    (by decide) prime_13 upper_13_231 (lower_trivial (oddPrimorial 13) 5)

theorem upper_15_231 : Upper (oddPrimorial 15) 231 94 :=
  upper_step 14 47 231 94 0
    (by decide) prime_14 upper_14_231 (lower_trivial (oddPrimorial 14) 4)

theorem upper_16_231 : Upper (oddPrimorial 16) 231 94 :=
  upper_step 15 53 231 94 0
    (by decide) prime_15 upper_15_231 (lower_trivial (oddPrimorial 15) 4)

theorem upper_17_231 : Upper (oddPrimorial 17) 231 94 :=
  upper_step 16 59 231 94 0
    (by decide) prime_16 upper_16_231 (lower_trivial (oddPrimorial 16) 3)

theorem upper_18_231 : Upper (oddPrimorial 18) 231 94 :=
  upper_step 17 61 231 94 0
    (by decide) prime_17 upper_17_231 (lower_trivial (oddPrimorial 17) 3)

theorem upper_19_231 : Upper (oddPrimorial 19) 231 94 :=
  upper_step 18 67 231 94 0
    (by decide) prime_18 upper_18_231 (lower_trivial (oddPrimorial 18) 3)

theorem upper_20_231 : Upper (oddPrimorial 20) 231 94 :=
  upper_step 19 71 231 94 0
    (by decide) prime_19 upper_19_231 (lower_trivial (oddPrimorial 19) 3)

theorem upper_21_231 : Upper (oddPrimorial 21) 231 94 :=
  upper_step 20 73 231 94 0
    (by decide) prime_20 upper_20_231 (lower_trivial (oddPrimorial 20) 3)

theorem upper_22_231 : Upper (oddPrimorial 22) 231 94 :=
  upper_step 21 79 231 94 0
    (by decide) prime_21 upper_21_231 (lower_trivial (oddPrimorial 21) 2)

theorem upper_23_231 : Upper (oddPrimorial 23) 231 94 :=
  upper_step 22 83 231 94 0
    (by decide) prime_22 upper_22_231 (lower_trivial (oddPrimorial 22) 2)

theorem upper_24_231 : Upper (oddPrimorial 24) 231 94 :=
  upper_step 23 89 231 94 0
    (by decide) prime_23 upper_23_231 (lower_trivial (oddPrimorial 23) 2)

theorem upper_25_231 : Upper (oddPrimorial 25) 231 94 :=
  upper_step 24 97 231 94 0
    (by decide) prime_24 upper_24_231 (lower_trivial (oddPrimorial 24) 2)

theorem upper_26_231 : Upper (oddPrimorial 26) 231 94 :=
  upper_step 25 101 231 94 0
    (by decide) prime_25 upper_25_231 (lower_trivial (oddPrimorial 25) 2)

theorem upper_27_231 : Upper (oddPrimorial 27) 231 94 :=
  upper_step 26 103 231 94 0
    (by decide) prime_26 upper_26_231 (lower_trivial (oddPrimorial 26) 2)

theorem upper_28_231 : Upper (oddPrimorial 28) 231 94 :=
  upper_step 27 107 231 94 0
    (by decide) prime_27 upper_27_231 (lower_trivial (oddPrimorial 27) 2)

theorem upper_29_231 : Upper (oddPrimorial 29) 231 94 :=
  upper_step 28 109 231 94 0
    (by decide) prime_28 upper_28_231 (lower_trivial (oddPrimorial 28) 2)

theorem upper_30_231 : Upper (oddPrimorial 30) 231 94 :=
  upper_step 29 113 231 94 0
    (by decide) prime_29 upper_29_231 (lower_trivial (oddPrimorial 29) 2)

theorem upper_31_231 : Upper (oddPrimorial 31) 231 94 :=
  upper_step 30 127 231 94 0
    (by decide) prime_30 upper_30_231 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_231 : Upper (oddPrimorial 32) 231 94 :=
  upper_step 31 131 231 94 0
    (by decide) prime_31 upper_31_231 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_231 : Upper (oddPrimorial 33) 231 94 :=
  upper_step 32 137 231 94 0
    (by decide) prime_32 upper_32_231 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_231 : Upper (oddPrimorial 34) 231 94 :=
  upper_step 33 139 231 94 0
    (by decide) prime_33 upper_33_231 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_231 : Upper (oddPrimorial 35) 231 94 :=
  upper_step 34 149 231 94 0
    (by decide) prime_34 upper_34_231 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_231 : Upper (oddPrimorial 36) 231 94 :=
  upper_step 35 151 231 94 0
    (by decide) prime_35 upper_35_231 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_231 : Upper (oddPrimorial 37) 231 94 :=
  upper_step 36 157 231 94 0
    (by decide) prime_36 upper_36_231 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_231 : Upper (oddPrimorial 38) 231 94 :=
  upper_step 37 163 231 94 0
    (by decide) prime_37 upper_37_231 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_231 : Upper (oddPrimorial 39) 231 94 :=
  upper_step 38 167 231 94 0
    (by decide) prime_38 upper_38_231 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_231 : Upper (oddPrimorial 40) 231 94 :=
  upper_step 39 173 231 94 0
    (by decide) prime_39 upper_39_231 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_231 : Upper (oddPrimorial 41) 231 94 :=
  upper_step 40 179 231 94 0
    (by decide) prime_40 upper_40_231 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_231 : Upper (oddPrimorial 42) 231 94 :=
  upper_step 41 181 231 94 0
    (by decide) prime_41 upper_41_231 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_231 : Upper (oddPrimorial 43) 231 94 :=
  upper_step 42 191 231 94 0
    (by decide) prime_42 upper_42_231 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_231 : Upper (oddPrimorial 44) 231 94 :=
  upper_step 43 193 231 94 0
    (by decide) prime_43 upper_43_231 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_231 : Upper (oddPrimorial 45) 231 94 :=
  upper_step 44 197 231 94 0
    (by decide) prime_44 upper_44_231 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_231 : Upper (oddPrimorial 46) 231 94 :=
  upper_step 45 199 231 94 0
    (by decide) prime_45 upper_45_231 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_231 : Upper (oddPrimorial 47) 231 94 :=
  upper_step 46 211 231 94 0
    (by decide) prime_46 upper_46_231 (lower_trivial (oddPrimorial 46) 1)

theorem upper_48_231 : Upper (oddPrimorial 48) 231 94 :=
  upper_step 47 223 231 94 0
    (by decide) prime_47 upper_47_231 (lower_trivial (oddPrimorial 47) 1)

theorem upper_49_231 : Upper (oddPrimorial 49) 231 94 :=
  upper_step 48 227 231 94 0
    (by decide) prime_48 upper_48_231 (lower_trivial (oddPrimorial 48) 1)

theorem upper_50_231 : Upper (oddPrimorial 50) 231 94 :=
  upper_step 49 229 231 94 0
    (by decide) prime_49 upper_49_231 (lower_trivial (oddPrimorial 49) 1)

theorem upper_4_985 : Upper (oddPrimorial 4) 985 452 :=
  upper_base 985 20 wheel_upper_40

theorem upper_5_985 : Upper (oddPrimorial 5) 985 413 :=
  upper_step 4 11 985 452 39
    (by decide) prime_4 upper_4_985 lower_4_89

theorem upper_6_985 : Upper (oddPrimorial 6) 985 385 :=
  upper_step 5 13 985 413 28
    (by decide) prime_5 upper_5_985 lower_5_75

theorem upper_7_985 : Upper (oddPrimorial 7) 985 369 :=
  upper_step 6 17 985 385 16
    (by decide) prime_6 upper_6_985 lower_6_57

theorem upper_8_985 : Upper (oddPrimorial 8) 985 356 :=
  upper_step 7 19 985 369 13
    (by decide) prime_7 upper_7_985 lower_7_51

theorem upper_9_985 : Upper (oddPrimorial 9) 985 348 :=
  upper_step 8 23 985 356 8
    (by decide) prime_8 upper_8_985 lower_8_42

theorem upper_10_985 : Upper (oddPrimorial 10) 985 344 :=
  upper_step 9 29 985 348 4
    (by decide) prime_9 upper_9_985 lower_9_33

theorem upper_11_985 : Upper (oddPrimorial 11) 985 344 :=
  upper_step 10 31 985 344 0
    (by decide) prime_10 upper_10_985 (lower_trivial (oddPrimorial 10) 31)

theorem upper_12_985 : Upper (oddPrimorial 12) 985 344 :=
  upper_step 11 37 985 344 0
    (by decide) prime_11 upper_11_985 (lower_trivial (oddPrimorial 11) 26)

theorem upper_13_985 : Upper (oddPrimorial 13) 985 344 :=
  upper_step 12 41 985 344 0
    (by decide) prime_12 upper_12_985 (lower_trivial (oddPrimorial 12) 24)

theorem upper_14_985 : Upper (oddPrimorial 14) 985 344 :=
  upper_step 13 43 985 344 0
    (by decide) prime_13 upper_13_985 (lower_trivial (oddPrimorial 13) 22)

theorem upper_15_985 : Upper (oddPrimorial 15) 985 344 :=
  upper_step 14 47 985 344 0
    (by decide) prime_14 upper_14_985 (lower_trivial (oddPrimorial 14) 20)

theorem upper_16_985 : Upper (oddPrimorial 16) 985 344 :=
  upper_step 15 53 985 344 0
    (by decide) prime_15 upper_15_985 (lower_trivial (oddPrimorial 15) 18)

theorem upper_17_985 : Upper (oddPrimorial 17) 985 344 :=
  upper_step 16 59 985 344 0
    (by decide) prime_16 upper_16_985 (lower_trivial (oddPrimorial 16) 16)

theorem upper_18_985 : Upper (oddPrimorial 18) 985 344 :=
  upper_step 17 61 985 344 0
    (by decide) prime_17 upper_17_985 (lower_trivial (oddPrimorial 17) 16)

theorem upper_19_985 : Upper (oddPrimorial 19) 985 344 :=
  upper_step 18 67 985 344 0
    (by decide) prime_18 upper_18_985 (lower_trivial (oddPrimorial 18) 14)

theorem upper_20_985 : Upper (oddPrimorial 20) 985 344 :=
  upper_step 19 71 985 344 0
    (by decide) prime_19 upper_19_985 (lower_trivial (oddPrimorial 19) 13)

theorem upper_21_985 : Upper (oddPrimorial 21) 985 344 :=
  upper_step 20 73 985 344 0
    (by decide) prime_20 upper_20_985 (lower_trivial (oddPrimorial 20) 13)

theorem upper_22_985 : Upper (oddPrimorial 22) 985 344 :=
  upper_step 21 79 985 344 0
    (by decide) prime_21 upper_21_985 (lower_trivial (oddPrimorial 21) 12)

theorem upper_23_985 : Upper (oddPrimorial 23) 985 344 :=
  upper_step 22 83 985 344 0
    (by decide) prime_22 upper_22_985 (lower_trivial (oddPrimorial 22) 11)

theorem upper_24_985 : Upper (oddPrimorial 24) 985 344 :=
  upper_step 23 89 985 344 0
    (by decide) prime_23 upper_23_985 (lower_trivial (oddPrimorial 23) 11)

theorem upper_25_985 : Upper (oddPrimorial 25) 985 344 :=
  upper_step 24 97 985 344 0
    (by decide) prime_24 upper_24_985 (lower_trivial (oddPrimorial 24) 10)

theorem upper_26_985 : Upper (oddPrimorial 26) 985 344 :=
  upper_step 25 101 985 344 0
    (by decide) prime_25 upper_25_985 (lower_trivial (oddPrimorial 25) 9)

theorem upper_27_985 : Upper (oddPrimorial 27) 985 344 :=
  upper_step 26 103 985 344 0
    (by decide) prime_26 upper_26_985 (lower_trivial (oddPrimorial 26) 9)

theorem upper_28_985 : Upper (oddPrimorial 28) 985 344 :=
  upper_step 27 107 985 344 0
    (by decide) prime_27 upper_27_985 (lower_trivial (oddPrimorial 27) 9)

theorem upper_29_985 : Upper (oddPrimorial 29) 985 344 :=
  upper_step 28 109 985 344 0
    (by decide) prime_28 upper_28_985 (lower_trivial (oddPrimorial 28) 9)

theorem upper_30_985 : Upper (oddPrimorial 30) 985 344 :=
  upper_step 29 113 985 344 0
    (by decide) prime_29 upper_29_985 (lower_trivial (oddPrimorial 29) 8)

theorem upper_31_985 : Upper (oddPrimorial 31) 985 344 :=
  upper_step 30 127 985 344 0
    (by decide) prime_30 upper_30_985 (lower_trivial (oddPrimorial 30) 7)

theorem upper_32_985 : Upper (oddPrimorial 32) 985 344 :=
  upper_step 31 131 985 344 0
    (by decide) prime_31 upper_31_985 (lower_trivial (oddPrimorial 31) 7)

theorem upper_33_985 : Upper (oddPrimorial 33) 985 344 :=
  upper_step 32 137 985 344 0
    (by decide) prime_32 upper_32_985 (lower_trivial (oddPrimorial 32) 7)

theorem upper_34_985 : Upper (oddPrimorial 34) 985 344 :=
  upper_step 33 139 985 344 0
    (by decide) prime_33 upper_33_985 (lower_trivial (oddPrimorial 33) 7)

theorem upper_35_985 : Upper (oddPrimorial 35) 985 344 :=
  upper_step 34 149 985 344 0
    (by decide) prime_34 upper_34_985 (lower_trivial (oddPrimorial 34) 6)

theorem upper_36_985 : Upper (oddPrimorial 36) 985 344 :=
  upper_step 35 151 985 344 0
    (by decide) prime_35 upper_35_985 (lower_trivial (oddPrimorial 35) 6)

theorem upper_37_985 : Upper (oddPrimorial 37) 985 344 :=
  upper_step 36 157 985 344 0
    (by decide) prime_36 upper_36_985 (lower_trivial (oddPrimorial 36) 6)

theorem upper_38_985 : Upper (oddPrimorial 38) 985 344 :=
  upper_step 37 163 985 344 0
    (by decide) prime_37 upper_37_985 (lower_trivial (oddPrimorial 37) 6)

theorem upper_39_985 : Upper (oddPrimorial 39) 985 344 :=
  upper_step 38 167 985 344 0
    (by decide) prime_38 upper_38_985 (lower_trivial (oddPrimorial 38) 5)

theorem upper_40_985 : Upper (oddPrimorial 40) 985 344 :=
  upper_step 39 173 985 344 0
    (by decide) prime_39 upper_39_985 (lower_trivial (oddPrimorial 39) 5)

theorem upper_41_985 : Upper (oddPrimorial 41) 985 344 :=
  upper_step 40 179 985 344 0
    (by decide) prime_40 upper_40_985 (lower_trivial (oddPrimorial 40) 5)

theorem upper_42_985 : Upper (oddPrimorial 42) 985 344 :=
  upper_step 41 181 985 344 0
    (by decide) prime_41 upper_41_985 (lower_trivial (oddPrimorial 41) 5)

theorem upper_43_985 : Upper (oddPrimorial 43) 985 344 :=
  upper_step 42 191 985 344 0
    (by decide) prime_42 upper_42_985 (lower_trivial (oddPrimorial 42) 5)

theorem upper_44_985 : Upper (oddPrimorial 44) 985 344 :=
  upper_step 43 193 985 344 0
    (by decide) prime_43 upper_43_985 (lower_trivial (oddPrimorial 43) 5)

theorem upper_45_985 : Upper (oddPrimorial 45) 985 344 :=
  upper_step 44 197 985 344 0
    (by decide) prime_44 upper_44_985 (lower_trivial (oddPrimorial 44) 5)

theorem upper_46_985 : Upper (oddPrimorial 46) 985 344 :=
  upper_step 45 199 985 344 0
    (by decide) prime_45 upper_45_985 (lower_trivial (oddPrimorial 45) 4)

theorem upper_47_985 : Upper (oddPrimorial 47) 985 344 :=
  upper_step 46 211 985 344 0
    (by decide) prime_46 upper_46_985 (lower_trivial (oddPrimorial 46) 4)

theorem upper_48_985 : Upper (oddPrimorial 48) 985 344 :=
  upper_step 47 223 985 344 0
    (by decide) prime_47 upper_47_985 (lower_trivial (oddPrimorial 47) 4)

theorem lower_4_183 : Lower (oddPrimorial 4) 183 82 :=
  lower_base 183 34 wheel_lower_78

theorem lower_5_183 : Lower (oddPrimorial 5) 183 72 :=
  lower_step 4 11 183 82 10
    (by decide) prime_4 lower_4_183 upper_4_17

theorem lower_6_183 : Lower (oddPrimorial 6) 183 64 :=
  lower_step 5 13 183 72 8
    (by decide) prime_5 lower_5_183 upper_5_15

theorem lower_7_183 : Lower (oddPrimorial 7) 183 57 :=
  lower_step 6 17 183 64 7
    (by decide) prime_6 lower_6_183 (upper_divisor_mono (oddPrimorial_dvd (show 5 ≤ 6 by decide)) upper_5_11)

theorem lower_8_183 : Lower (oddPrimorial 8) 183 51 :=
  lower_step 7 19 183 57 6
    (by decide) prime_7 lower_7_183 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_10)

theorem upper_4_183 : Upper (oddPrimorial 4) 183 85 :=
  upper_base 183 37 wheel_upper_78

theorem upper_5_183 : Upper (oddPrimorial 5) 183 79 :=
  upper_step 4 11 183 85 6
    (by decide) prime_4 upper_4_183 lower_4_16

theorem upper_6_183 : Upper (oddPrimorial 6) 183 76 :=
  upper_step 5 13 183 79 3
    (by decide) prime_5 upper_5_183 lower_5_14

theorem upper_7_183 : Upper (oddPrimorial 7) 183 76 :=
  upper_step 6 17 183 76 0
    (by decide) prime_6 upper_6_183 (lower_trivial (oddPrimorial 6) 10)

theorem upper_8_183 : Upper (oddPrimorial 8) 183 76 :=
  upper_step 7 19 183 76 0
    (by decide) prime_7 upper_7_183 (lower_trivial (oddPrimorial 7) 9)

theorem upper_9_183 : Upper (oddPrimorial 9) 183 76 :=
  upper_step 8 23 183 76 0
    (by decide) prime_8 upper_8_183 (lower_trivial (oddPrimorial 8) 7)

theorem upper_10_183 : Upper (oddPrimorial 10) 183 76 :=
  upper_step 9 29 183 76 0
    (by decide) prime_9 upper_9_183 (lower_trivial (oddPrimorial 9) 6)

theorem upper_11_183 : Upper (oddPrimorial 11) 183 76 :=
  upper_step 10 31 183 76 0
    (by decide) prime_10 upper_10_183 (lower_trivial (oddPrimorial 10) 5)

theorem upper_12_183 : Upper (oddPrimorial 12) 183 76 :=
  upper_step 11 37 183 76 0
    (by decide) prime_11 upper_11_183 (lower_trivial (oddPrimorial 11) 4)

theorem upper_13_183 : Upper (oddPrimorial 13) 183 76 :=
  upper_step 12 41 183 76 0
    (by decide) prime_12 upper_12_183 (lower_trivial (oddPrimorial 12) 4)

theorem upper_14_183 : Upper (oddPrimorial 14) 183 76 :=
  upper_step 13 43 183 76 0
    (by decide) prime_13 upper_13_183 (lower_trivial (oddPrimorial 13) 4)

theorem upper_15_183 : Upper (oddPrimorial 15) 183 76 :=
  upper_step 14 47 183 76 0
    (by decide) prime_14 upper_14_183 (lower_trivial (oddPrimorial 14) 3)

theorem upper_16_183 : Upper (oddPrimorial 16) 183 76 :=
  upper_step 15 53 183 76 0
    (by decide) prime_15 upper_15_183 (lower_trivial (oddPrimorial 15) 3)

theorem upper_17_183 : Upper (oddPrimorial 17) 183 76 :=
  upper_step 16 59 183 76 0
    (by decide) prime_16 upper_16_183 (lower_trivial (oddPrimorial 16) 3)

theorem upper_18_183 : Upper (oddPrimorial 18) 183 76 :=
  upper_step 17 61 183 76 0
    (by decide) prime_17 upper_17_183 (lower_trivial (oddPrimorial 17) 3)

theorem upper_19_183 : Upper (oddPrimorial 19) 183 76 :=
  upper_step 18 67 183 76 0
    (by decide) prime_18 upper_18_183 (lower_trivial (oddPrimorial 18) 2)

theorem upper_20_183 : Upper (oddPrimorial 20) 183 76 :=
  upper_step 19 71 183 76 0
    (by decide) prime_19 upper_19_183 (lower_trivial (oddPrimorial 19) 2)

theorem upper_21_183 : Upper (oddPrimorial 21) 183 76 :=
  upper_step 20 73 183 76 0
    (by decide) prime_20 upper_20_183 (lower_trivial (oddPrimorial 20) 2)

theorem upper_22_183 : Upper (oddPrimorial 22) 183 76 :=
  upper_step 21 79 183 76 0
    (by decide) prime_21 upper_21_183 (lower_trivial (oddPrimorial 21) 2)

theorem upper_23_183 : Upper (oddPrimorial 23) 183 76 :=
  upper_step 22 83 183 76 0
    (by decide) prime_22 upper_22_183 (lower_trivial (oddPrimorial 22) 2)

theorem upper_24_183 : Upper (oddPrimorial 24) 183 76 :=
  upper_step 23 89 183 76 0
    (by decide) prime_23 upper_23_183 (lower_trivial (oddPrimorial 23) 2)

theorem upper_25_183 : Upper (oddPrimorial 25) 183 76 :=
  upper_step 24 97 183 76 0
    (by decide) prime_24 upper_24_183 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_183 : Upper (oddPrimorial 26) 183 76 :=
  upper_step 25 101 183 76 0
    (by decide) prime_25 upper_25_183 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_183 : Upper (oddPrimorial 27) 183 76 :=
  upper_step 26 103 183 76 0
    (by decide) prime_26 upper_26_183 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_183 : Upper (oddPrimorial 28) 183 76 :=
  upper_step 27 107 183 76 0
    (by decide) prime_27 upper_27_183 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_183 : Upper (oddPrimorial 29) 183 76 :=
  upper_step 28 109 183 76 0
    (by decide) prime_28 upper_28_183 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_183 : Upper (oddPrimorial 30) 183 76 :=
  upper_step 29 113 183 76 0
    (by decide) prime_29 upper_29_183 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_183 : Upper (oddPrimorial 31) 183 76 :=
  upper_step 30 127 183 76 0
    (by decide) prime_30 upper_30_183 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_183 : Upper (oddPrimorial 32) 183 76 :=
  upper_step 31 131 183 76 0
    (by decide) prime_31 upper_31_183 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_183 : Upper (oddPrimorial 33) 183 76 :=
  upper_step 32 137 183 76 0
    (by decide) prime_32 upper_32_183 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_183 : Upper (oddPrimorial 34) 183 76 :=
  upper_step 33 139 183 76 0
    (by decide) prime_33 upper_33_183 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_183 : Upper (oddPrimorial 35) 183 76 :=
  upper_step 34 149 183 76 0
    (by decide) prime_34 upper_34_183 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_183 : Upper (oddPrimorial 36) 183 76 :=
  upper_step 35 151 183 76 0
    (by decide) prime_35 upper_35_183 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_183 : Upper (oddPrimorial 37) 183 76 :=
  upper_step 36 157 183 76 0
    (by decide) prime_36 upper_36_183 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_183 : Upper (oddPrimorial 38) 183 76 :=
  upper_step 37 163 183 76 0
    (by decide) prime_37 upper_37_183 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_183 : Upper (oddPrimorial 39) 183 76 :=
  upper_step 38 167 183 76 0
    (by decide) prime_38 upper_38_183 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_183 : Upper (oddPrimorial 40) 183 76 :=
  upper_step 39 173 183 76 0
    (by decide) prime_39 upper_39_183 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_183 : Upper (oddPrimorial 41) 183 76 :=
  upper_step 40 179 183 76 0
    (by decide) prime_40 upper_40_183 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_183 : Upper (oddPrimorial 42) 183 76 :=
  upper_step 41 181 183 76 0
    (by decide) prime_41 upper_41_183 (lower_trivial (oddPrimorial 41) 1)

theorem upper_4_220 : Upper (oddPrimorial 4) 220 102 :=
  upper_base 220 6 wheel_upper_10

theorem upper_5_220 : Upper (oddPrimorial 5) 220 94 :=
  upper_step 4 11 220 102 8
    (by decide) prime_4 upper_4_220 lower_4_20

theorem upper_6_220 : Upper (oddPrimorial 6) 220 90 :=
  upper_step 5 13 220 94 4
    (by decide) prime_5 upper_5_220 lower_5_16

theorem upper_7_220 : Upper (oddPrimorial 7) 220 89 :=
  upper_step 6 17 220 90 1
    (by decide) prime_6 upper_6_220 lower_6_12

theorem upper_8_220 : Upper (oddPrimorial 8) 220 89 :=
  upper_step 7 19 220 89 0
    (by decide) prime_7 upper_7_220 (lower_trivial (oddPrimorial 7) 11)

theorem upper_9_220 : Upper (oddPrimorial 9) 220 89 :=
  upper_step 8 23 220 89 0
    (by decide) prime_8 upper_8_220 (lower_trivial (oddPrimorial 8) 9)

theorem upper_10_220 : Upper (oddPrimorial 10) 220 89 :=
  upper_step 9 29 220 89 0
    (by decide) prime_9 upper_9_220 (lower_trivial (oddPrimorial 9) 7)

theorem upper_11_220 : Upper (oddPrimorial 11) 220 89 :=
  upper_step 10 31 220 89 0
    (by decide) prime_10 upper_10_220 (lower_trivial (oddPrimorial 10) 7)

theorem upper_12_220 : Upper (oddPrimorial 12) 220 89 :=
  upper_step 11 37 220 89 0
    (by decide) prime_11 upper_11_220 (lower_trivial (oddPrimorial 11) 5)

theorem upper_13_220 : Upper (oddPrimorial 13) 220 89 :=
  upper_step 12 41 220 89 0
    (by decide) prime_12 upper_12_220 (lower_trivial (oddPrimorial 12) 5)

theorem upper_14_220 : Upper (oddPrimorial 14) 220 89 :=
  upper_step 13 43 220 89 0
    (by decide) prime_13 upper_13_220 (lower_trivial (oddPrimorial 13) 5)

theorem upper_15_220 : Upper (oddPrimorial 15) 220 89 :=
  upper_step 14 47 220 89 0
    (by decide) prime_14 upper_14_220 (lower_trivial (oddPrimorial 14) 4)

theorem upper_16_220 : Upper (oddPrimorial 16) 220 89 :=
  upper_step 15 53 220 89 0
    (by decide) prime_15 upper_15_220 (lower_trivial (oddPrimorial 15) 4)

theorem upper_17_220 : Upper (oddPrimorial 17) 220 89 :=
  upper_step 16 59 220 89 0
    (by decide) prime_16 upper_16_220 (lower_trivial (oddPrimorial 16) 3)

theorem upper_18_220 : Upper (oddPrimorial 18) 220 89 :=
  upper_step 17 61 220 89 0
    (by decide) prime_17 upper_17_220 (lower_trivial (oddPrimorial 17) 3)

theorem upper_19_220 : Upper (oddPrimorial 19) 220 89 :=
  upper_step 18 67 220 89 0
    (by decide) prime_18 upper_18_220 (lower_trivial (oddPrimorial 18) 3)

theorem upper_20_220 : Upper (oddPrimorial 20) 220 89 :=
  upper_step 19 71 220 89 0
    (by decide) prime_19 upper_19_220 (lower_trivial (oddPrimorial 19) 3)

theorem upper_21_220 : Upper (oddPrimorial 21) 220 89 :=
  upper_step 20 73 220 89 0
    (by decide) prime_20 upper_20_220 (lower_trivial (oddPrimorial 20) 3)

theorem upper_22_220 : Upper (oddPrimorial 22) 220 89 :=
  upper_step 21 79 220 89 0
    (by decide) prime_21 upper_21_220 (lower_trivial (oddPrimorial 21) 2)

theorem upper_23_220 : Upper (oddPrimorial 23) 220 89 :=
  upper_step 22 83 220 89 0
    (by decide) prime_22 upper_22_220 (lower_trivial (oddPrimorial 22) 2)

theorem upper_24_220 : Upper (oddPrimorial 24) 220 89 :=
  upper_step 23 89 220 89 0
    (by decide) prime_23 upper_23_220 (lower_trivial (oddPrimorial 23) 2)

theorem upper_25_220 : Upper (oddPrimorial 25) 220 89 :=
  upper_step 24 97 220 89 0
    (by decide) prime_24 upper_24_220 (lower_trivial (oddPrimorial 24) 2)

theorem upper_26_220 : Upper (oddPrimorial 26) 220 89 :=
  upper_step 25 101 220 89 0
    (by decide) prime_25 upper_25_220 (lower_trivial (oddPrimorial 25) 2)

theorem upper_27_220 : Upper (oddPrimorial 27) 220 89 :=
  upper_step 26 103 220 89 0
    (by decide) prime_26 upper_26_220 (lower_trivial (oddPrimorial 26) 2)

theorem upper_28_220 : Upper (oddPrimorial 28) 220 89 :=
  upper_step 27 107 220 89 0
    (by decide) prime_27 upper_27_220 (lower_trivial (oddPrimorial 27) 2)

theorem upper_29_220 : Upper (oddPrimorial 29) 220 89 :=
  upper_step 28 109 220 89 0
    (by decide) prime_28 upper_28_220 (lower_trivial (oddPrimorial 28) 2)

theorem upper_30_220 : Upper (oddPrimorial 30) 220 89 :=
  upper_step 29 113 220 89 0
    (by decide) prime_29 upper_29_220 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_220 : Upper (oddPrimorial 31) 220 89 :=
  upper_step 30 127 220 89 0
    (by decide) prime_30 upper_30_220 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_220 : Upper (oddPrimorial 32) 220 89 :=
  upper_step 31 131 220 89 0
    (by decide) prime_31 upper_31_220 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_220 : Upper (oddPrimorial 33) 220 89 :=
  upper_step 32 137 220 89 0
    (by decide) prime_32 upper_32_220 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_220 : Upper (oddPrimorial 34) 220 89 :=
  upper_step 33 139 220 89 0
    (by decide) prime_33 upper_33_220 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_220 : Upper (oddPrimorial 35) 220 89 :=
  upper_step 34 149 220 89 0
    (by decide) prime_34 upper_34_220 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_220 : Upper (oddPrimorial 36) 220 89 :=
  upper_step 35 151 220 89 0
    (by decide) prime_35 upper_35_220 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_220 : Upper (oddPrimorial 37) 220 89 :=
  upper_step 36 157 220 89 0
    (by decide) prime_36 upper_36_220 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_220 : Upper (oddPrimorial 38) 220 89 :=
  upper_step 37 163 220 89 0
    (by decide) prime_37 upper_37_220 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_220 : Upper (oddPrimorial 39) 220 89 :=
  upper_step 38 167 220 89 0
    (by decide) prime_38 upper_38_220 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_220 : Upper (oddPrimorial 40) 220 89 :=
  upper_step 39 173 220 89 0
    (by decide) prime_39 upper_39_220 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_220 : Upper (oddPrimorial 41) 220 89 :=
  upper_step 40 179 220 89 0
    (by decide) prime_40 upper_40_220 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_220 : Upper (oddPrimorial 42) 220 89 :=
  upper_step 41 181 220 89 0
    (by decide) prime_41 upper_41_220 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_220 : Upper (oddPrimorial 43) 220 89 :=
  upper_step 42 191 220 89 0
    (by decide) prime_42 upper_42_220 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_220 : Upper (oddPrimorial 44) 220 89 :=
  upper_step 43 193 220 89 0
    (by decide) prime_43 upper_43_220 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_220 : Upper (oddPrimorial 45) 220 89 :=
  upper_step 44 197 220 89 0
    (by decide) prime_44 upper_44_220 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_220 : Upper (oddPrimorial 46) 220 89 :=
  upper_step 45 199 220 89 0
    (by decide) prime_45 upper_45_220 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_220 : Upper (oddPrimorial 47) 220 89 :=
  upper_step 46 211 220 89 0
    (by decide) prime_46 upper_46_220 (lower_trivial (oddPrimorial 46) 1)

theorem upper_4_213 : Upper (oddPrimorial 4) 213 98 :=
  upper_base 213 2 wheel_upper_3

theorem upper_5_213 : Upper (oddPrimorial 5) 213 91 :=
  upper_step 4 11 213 98 7
    (by decide) prime_4 upper_4_213 lower_4_19

theorem upper_6_213 : Upper (oddPrimorial 6) 213 87 :=
  upper_step 5 13 213 91 4
    (by decide) prime_5 upper_5_213 lower_5_16

theorem upper_7_213 : Upper (oddPrimorial 7) 213 86 :=
  upper_step 6 17 213 87 1
    (by decide) prime_6 upper_6_213 lower_6_12

theorem upper_8_213 : Upper (oddPrimorial 8) 213 86 :=
  upper_step 7 19 213 86 0
    (by decide) prime_7 upper_7_213 (lower_trivial (oddPrimorial 7) 11)

theorem upper_9_213 : Upper (oddPrimorial 9) 213 86 :=
  upper_step 8 23 213 86 0
    (by decide) prime_8 upper_8_213 (lower_trivial (oddPrimorial 8) 9)

theorem upper_10_213 : Upper (oddPrimorial 10) 213 86 :=
  upper_step 9 29 213 86 0
    (by decide) prime_9 upper_9_213 (lower_trivial (oddPrimorial 9) 7)

theorem upper_11_213 : Upper (oddPrimorial 11) 213 86 :=
  upper_step 10 31 213 86 0
    (by decide) prime_10 upper_10_213 (lower_trivial (oddPrimorial 10) 6)

theorem upper_12_213 : Upper (oddPrimorial 12) 213 86 :=
  upper_step 11 37 213 86 0
    (by decide) prime_11 upper_11_213 (lower_trivial (oddPrimorial 11) 5)

theorem upper_13_213 : Upper (oddPrimorial 13) 213 86 :=
  upper_step 12 41 213 86 0
    (by decide) prime_12 upper_12_213 (lower_trivial (oddPrimorial 12) 5)

theorem upper_14_213 : Upper (oddPrimorial 14) 213 86 :=
  upper_step 13 43 213 86 0
    (by decide) prime_13 upper_13_213 (lower_trivial (oddPrimorial 13) 4)

theorem upper_15_213 : Upper (oddPrimorial 15) 213 86 :=
  upper_step 14 47 213 86 0
    (by decide) prime_14 upper_14_213 (lower_trivial (oddPrimorial 14) 4)

theorem upper_16_213 : Upper (oddPrimorial 16) 213 86 :=
  upper_step 15 53 213 86 0
    (by decide) prime_15 upper_15_213 (lower_trivial (oddPrimorial 15) 4)

theorem upper_17_213 : Upper (oddPrimorial 17) 213 86 :=
  upper_step 16 59 213 86 0
    (by decide) prime_16 upper_16_213 (lower_trivial (oddPrimorial 16) 3)

theorem upper_18_213 : Upper (oddPrimorial 18) 213 86 :=
  upper_step 17 61 213 86 0
    (by decide) prime_17 upper_17_213 (lower_trivial (oddPrimorial 17) 3)

theorem upper_19_213 : Upper (oddPrimorial 19) 213 86 :=
  upper_step 18 67 213 86 0
    (by decide) prime_18 upper_18_213 (lower_trivial (oddPrimorial 18) 3)

theorem upper_20_213 : Upper (oddPrimorial 20) 213 86 :=
  upper_step 19 71 213 86 0
    (by decide) prime_19 upper_19_213 (lower_trivial (oddPrimorial 19) 3)

theorem upper_21_213 : Upper (oddPrimorial 21) 213 86 :=
  upper_step 20 73 213 86 0
    (by decide) prime_20 upper_20_213 (lower_trivial (oddPrimorial 20) 2)

theorem upper_22_213 : Upper (oddPrimorial 22) 213 86 :=
  upper_step 21 79 213 86 0
    (by decide) prime_21 upper_21_213 (lower_trivial (oddPrimorial 21) 2)

theorem upper_23_213 : Upper (oddPrimorial 23) 213 86 :=
  upper_step 22 83 213 86 0
    (by decide) prime_22 upper_22_213 (lower_trivial (oddPrimorial 22) 2)

theorem upper_24_213 : Upper (oddPrimorial 24) 213 86 :=
  upper_step 23 89 213 86 0
    (by decide) prime_23 upper_23_213 (lower_trivial (oddPrimorial 23) 2)

theorem upper_25_213 : Upper (oddPrimorial 25) 213 86 :=
  upper_step 24 97 213 86 0
    (by decide) prime_24 upper_24_213 (lower_trivial (oddPrimorial 24) 2)

theorem upper_26_213 : Upper (oddPrimorial 26) 213 86 :=
  upper_step 25 101 213 86 0
    (by decide) prime_25 upper_25_213 (lower_trivial (oddPrimorial 25) 2)

theorem upper_27_213 : Upper (oddPrimorial 27) 213 86 :=
  upper_step 26 103 213 86 0
    (by decide) prime_26 upper_26_213 (lower_trivial (oddPrimorial 26) 2)

theorem upper_28_213 : Upper (oddPrimorial 28) 213 86 :=
  upper_step 27 107 213 86 0
    (by decide) prime_27 upper_27_213 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_213 : Upper (oddPrimorial 29) 213 86 :=
  upper_step 28 109 213 86 0
    (by decide) prime_28 upper_28_213 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_213 : Upper (oddPrimorial 30) 213 86 :=
  upper_step 29 113 213 86 0
    (by decide) prime_29 upper_29_213 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_213 : Upper (oddPrimorial 31) 213 86 :=
  upper_step 30 127 213 86 0
    (by decide) prime_30 upper_30_213 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_213 : Upper (oddPrimorial 32) 213 86 :=
  upper_step 31 131 213 86 0
    (by decide) prime_31 upper_31_213 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_213 : Upper (oddPrimorial 33) 213 86 :=
  upper_step 32 137 213 86 0
    (by decide) prime_32 upper_32_213 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_213 : Upper (oddPrimorial 34) 213 86 :=
  upper_step 33 139 213 86 0
    (by decide) prime_33 upper_33_213 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_213 : Upper (oddPrimorial 35) 213 86 :=
  upper_step 34 149 213 86 0
    (by decide) prime_34 upper_34_213 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_213 : Upper (oddPrimorial 36) 213 86 :=
  upper_step 35 151 213 86 0
    (by decide) prime_35 upper_35_213 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_213 : Upper (oddPrimorial 37) 213 86 :=
  upper_step 36 157 213 86 0
    (by decide) prime_36 upper_36_213 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_213 : Upper (oddPrimorial 38) 213 86 :=
  upper_step 37 163 213 86 0
    (by decide) prime_37 upper_37_213 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_213 : Upper (oddPrimorial 39) 213 86 :=
  upper_step 38 167 213 86 0
    (by decide) prime_38 upper_38_213 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_213 : Upper (oddPrimorial 40) 213 86 :=
  upper_step 39 173 213 86 0
    (by decide) prime_39 upper_39_213 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_213 : Upper (oddPrimorial 41) 213 86 :=
  upper_step 40 179 213 86 0
    (by decide) prime_40 upper_40_213 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_213 : Upper (oddPrimorial 42) 213 86 :=
  upper_step 41 181 213 86 0
    (by decide) prime_41 upper_41_213 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_213 : Upper (oddPrimorial 43) 213 86 :=
  upper_step 42 191 213 86 0
    (by decide) prime_42 upper_42_213 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_213 : Upper (oddPrimorial 44) 213 86 :=
  upper_step 43 193 213 86 0
    (by decide) prime_43 upper_43_213 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_213 : Upper (oddPrimorial 45) 213 86 :=
  upper_step 44 197 213 86 0
    (by decide) prime_44 upper_44_213 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_213 : Upper (oddPrimorial 46) 213 86 :=
  upper_step 45 199 213 86 0
    (by decide) prime_45 upper_45_213 (lower_trivial (oddPrimorial 45) 1)

theorem upper_47_213 : Upper (oddPrimorial 47) 213 86 :=
  upper_step 46 211 213 86 0
    (by decide) prime_46 upper_46_213 (lower_trivial (oddPrimorial 46) 1)

theorem upper_4_205 : Upper (oddPrimorial 4) 205 95 :=
  upper_base 205 47 wheel_upper_100

theorem upper_5_205 : Upper (oddPrimorial 5) 205 88 :=
  upper_step 4 11 205 95 7
    (by decide) prime_4 upper_4_205 lower_4_18

theorem upper_6_205 : Upper (oddPrimorial 6) 205 84 :=
  upper_step 5 13 205 88 4
    (by decide) prime_5 upper_5_205 lower_5_15

theorem upper_7_205 : Upper (oddPrimorial 7) 205 83 :=
  upper_step 6 17 205 84 1
    (by decide) prime_6 upper_6_205 lower_6_12

theorem upper_8_205 : Upper (oddPrimorial 8) 205 83 :=
  upper_step 7 19 205 83 0
    (by decide) prime_7 upper_7_205 (lower_trivial (oddPrimorial 7) 10)

theorem upper_9_205 : Upper (oddPrimorial 9) 205 83 :=
  upper_step 8 23 205 83 0
    (by decide) prime_8 upper_8_205 (lower_trivial (oddPrimorial 8) 8)

theorem upper_10_205 : Upper (oddPrimorial 10) 205 83 :=
  upper_step 9 29 205 83 0
    (by decide) prime_9 upper_9_205 (lower_trivial (oddPrimorial 9) 7)

theorem upper_11_205 : Upper (oddPrimorial 11) 205 83 :=
  upper_step 10 31 205 83 0
    (by decide) prime_10 upper_10_205 (lower_trivial (oddPrimorial 10) 6)

theorem upper_12_205 : Upper (oddPrimorial 12) 205 83 :=
  upper_step 11 37 205 83 0
    (by decide) prime_11 upper_11_205 (lower_trivial (oddPrimorial 11) 5)

theorem upper_13_205 : Upper (oddPrimorial 13) 205 83 :=
  upper_step 12 41 205 83 0
    (by decide) prime_12 upper_12_205 (lower_trivial (oddPrimorial 12) 5)

theorem upper_14_205 : Upper (oddPrimorial 14) 205 83 :=
  upper_step 13 43 205 83 0
    (by decide) prime_13 upper_13_205 (lower_trivial (oddPrimorial 13) 4)

theorem upper_15_205 : Upper (oddPrimorial 15) 205 83 :=
  upper_step 14 47 205 83 0
    (by decide) prime_14 upper_14_205 (lower_trivial (oddPrimorial 14) 4)

theorem upper_16_205 : Upper (oddPrimorial 16) 205 83 :=
  upper_step 15 53 205 83 0
    (by decide) prime_15 upper_15_205 (lower_trivial (oddPrimorial 15) 3)

theorem upper_17_205 : Upper (oddPrimorial 17) 205 83 :=
  upper_step 16 59 205 83 0
    (by decide) prime_16 upper_16_205 (lower_trivial (oddPrimorial 16) 3)

theorem upper_18_205 : Upper (oddPrimorial 18) 205 83 :=
  upper_step 17 61 205 83 0
    (by decide) prime_17 upper_17_205 (lower_trivial (oddPrimorial 17) 3)

theorem upper_19_205 : Upper (oddPrimorial 19) 205 83 :=
  upper_step 18 67 205 83 0
    (by decide) prime_18 upper_18_205 (lower_trivial (oddPrimorial 18) 3)

theorem upper_20_205 : Upper (oddPrimorial 20) 205 83 :=
  upper_step 19 71 205 83 0
    (by decide) prime_19 upper_19_205 (lower_trivial (oddPrimorial 19) 2)

theorem upper_21_205 : Upper (oddPrimorial 21) 205 83 :=
  upper_step 20 73 205 83 0
    (by decide) prime_20 upper_20_205 (lower_trivial (oddPrimorial 20) 2)

theorem upper_22_205 : Upper (oddPrimorial 22) 205 83 :=
  upper_step 21 79 205 83 0
    (by decide) prime_21 upper_21_205 (lower_trivial (oddPrimorial 21) 2)

theorem upper_23_205 : Upper (oddPrimorial 23) 205 83 :=
  upper_step 22 83 205 83 0
    (by decide) prime_22 upper_22_205 (lower_trivial (oddPrimorial 22) 2)

theorem upper_24_205 : Upper (oddPrimorial 24) 205 83 :=
  upper_step 23 89 205 83 0
    (by decide) prime_23 upper_23_205 (lower_trivial (oddPrimorial 23) 2)

theorem upper_25_205 : Upper (oddPrimorial 25) 205 83 :=
  upper_step 24 97 205 83 0
    (by decide) prime_24 upper_24_205 (lower_trivial (oddPrimorial 24) 2)

theorem upper_26_205 : Upper (oddPrimorial 26) 205 83 :=
  upper_step 25 101 205 83 0
    (by decide) prime_25 upper_25_205 (lower_trivial (oddPrimorial 25) 2)

theorem upper_27_205 : Upper (oddPrimorial 27) 205 83 :=
  upper_step 26 103 205 83 0
    (by decide) prime_26 upper_26_205 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_205 : Upper (oddPrimorial 28) 205 83 :=
  upper_step 27 107 205 83 0
    (by decide) prime_27 upper_27_205 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_205 : Upper (oddPrimorial 29) 205 83 :=
  upper_step 28 109 205 83 0
    (by decide) prime_28 upper_28_205 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_205 : Upper (oddPrimorial 30) 205 83 :=
  upper_step 29 113 205 83 0
    (by decide) prime_29 upper_29_205 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_205 : Upper (oddPrimorial 31) 205 83 :=
  upper_step 30 127 205 83 0
    (by decide) prime_30 upper_30_205 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_205 : Upper (oddPrimorial 32) 205 83 :=
  upper_step 31 131 205 83 0
    (by decide) prime_31 upper_31_205 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_205 : Upper (oddPrimorial 33) 205 83 :=
  upper_step 32 137 205 83 0
    (by decide) prime_32 upper_32_205 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_205 : Upper (oddPrimorial 34) 205 83 :=
  upper_step 33 139 205 83 0
    (by decide) prime_33 upper_33_205 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_205 : Upper (oddPrimorial 35) 205 83 :=
  upper_step 34 149 205 83 0
    (by decide) prime_34 upper_34_205 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_205 : Upper (oddPrimorial 36) 205 83 :=
  upper_step 35 151 205 83 0
    (by decide) prime_35 upper_35_205 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_205 : Upper (oddPrimorial 37) 205 83 :=
  upper_step 36 157 205 83 0
    (by decide) prime_36 upper_36_205 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_205 : Upper (oddPrimorial 38) 205 83 :=
  upper_step 37 163 205 83 0
    (by decide) prime_37 upper_37_205 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_205 : Upper (oddPrimorial 39) 205 83 :=
  upper_step 38 167 205 83 0
    (by decide) prime_38 upper_38_205 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_205 : Upper (oddPrimorial 40) 205 83 :=
  upper_step 39 173 205 83 0
    (by decide) prime_39 upper_39_205 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_205 : Upper (oddPrimorial 41) 205 83 :=
  upper_step 40 179 205 83 0
    (by decide) prime_40 upper_40_205 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_205 : Upper (oddPrimorial 42) 205 83 :=
  upper_step 41 181 205 83 0
    (by decide) prime_41 upper_41_205 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_205 : Upper (oddPrimorial 43) 205 83 :=
  upper_step 42 191 205 83 0
    (by decide) prime_42 upper_42_205 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_205 : Upper (oddPrimorial 44) 205 83 :=
  upper_step 43 193 205 83 0
    (by decide) prime_43 upper_43_205 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_205 : Upper (oddPrimorial 45) 205 83 :=
  upper_step 44 197 205 83 0
    (by decide) prime_44 upper_44_205 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_205 : Upper (oddPrimorial 46) 205 83 :=
  upper_step 45 199 205 83 0
    (by decide) prime_45 upper_45_205 (lower_trivial (oddPrimorial 45) 1)

theorem upper_4_200 : Upper (oddPrimorial 4) 200 94 :=
  upper_base 200 46 wheel_upper_95

theorem upper_5_200 : Upper (oddPrimorial 5) 200 87 :=
  upper_step 4 11 200 94 7
    (by decide) prime_4 upper_4_200 lower_4_18

theorem upper_6_200 : Upper (oddPrimorial 6) 200 83 :=
  upper_step 5 13 200 87 4
    (by decide) prime_5 upper_5_200 lower_5_15

theorem upper_7_200 : Upper (oddPrimorial 7) 200 82 :=
  upper_step 6 17 200 83 1
    (by decide) prime_6 upper_6_200 lower_6_11

theorem upper_8_200 : Upper (oddPrimorial 8) 200 82 :=
  upper_step 7 19 200 82 0
    (by decide) prime_7 upper_7_200 (lower_trivial (oddPrimorial 7) 10)

theorem upper_9_200 : Upper (oddPrimorial 9) 200 82 :=
  upper_step 8 23 200 82 0
    (by decide) prime_8 upper_8_200 (lower_trivial (oddPrimorial 8) 8)

theorem upper_10_200 : Upper (oddPrimorial 10) 200 82 :=
  upper_step 9 29 200 82 0
    (by decide) prime_9 upper_9_200 (lower_trivial (oddPrimorial 9) 6)

theorem upper_11_200 : Upper (oddPrimorial 11) 200 82 :=
  upper_step 10 31 200 82 0
    (by decide) prime_10 upper_10_200 (lower_trivial (oddPrimorial 10) 6)

theorem upper_12_200 : Upper (oddPrimorial 12) 200 82 :=
  upper_step 11 37 200 82 0
    (by decide) prime_11 upper_11_200 (lower_trivial (oddPrimorial 11) 5)

theorem upper_13_200 : Upper (oddPrimorial 13) 200 82 :=
  upper_step 12 41 200 82 0
    (by decide) prime_12 upper_12_200 (lower_trivial (oddPrimorial 12) 4)

theorem upper_14_200 : Upper (oddPrimorial 14) 200 82 :=
  upper_step 13 43 200 82 0
    (by decide) prime_13 upper_13_200 (lower_trivial (oddPrimorial 13) 4)

theorem upper_15_200 : Upper (oddPrimorial 15) 200 82 :=
  upper_step 14 47 200 82 0
    (by decide) prime_14 upper_14_200 (lower_trivial (oddPrimorial 14) 4)

theorem upper_16_200 : Upper (oddPrimorial 16) 200 82 :=
  upper_step 15 53 200 82 0
    (by decide) prime_15 upper_15_200 (lower_trivial (oddPrimorial 15) 3)

theorem upper_17_200 : Upper (oddPrimorial 17) 200 82 :=
  upper_step 16 59 200 82 0
    (by decide) prime_16 upper_16_200 (lower_trivial (oddPrimorial 16) 3)

theorem upper_18_200 : Upper (oddPrimorial 18) 200 82 :=
  upper_step 17 61 200 82 0
    (by decide) prime_17 upper_17_200 (lower_trivial (oddPrimorial 17) 3)

theorem upper_19_200 : Upper (oddPrimorial 19) 200 82 :=
  upper_step 18 67 200 82 0
    (by decide) prime_18 upper_18_200 (lower_trivial (oddPrimorial 18) 2)

theorem upper_20_200 : Upper (oddPrimorial 20) 200 82 :=
  upper_step 19 71 200 82 0
    (by decide) prime_19 upper_19_200 (lower_trivial (oddPrimorial 19) 2)

theorem upper_21_200 : Upper (oddPrimorial 21) 200 82 :=
  upper_step 20 73 200 82 0
    (by decide) prime_20 upper_20_200 (lower_trivial (oddPrimorial 20) 2)

theorem upper_22_200 : Upper (oddPrimorial 22) 200 82 :=
  upper_step 21 79 200 82 0
    (by decide) prime_21 upper_21_200 (lower_trivial (oddPrimorial 21) 2)

theorem upper_23_200 : Upper (oddPrimorial 23) 200 82 :=
  upper_step 22 83 200 82 0
    (by decide) prime_22 upper_22_200 (lower_trivial (oddPrimorial 22) 2)

theorem upper_24_200 : Upper (oddPrimorial 24) 200 82 :=
  upper_step 23 89 200 82 0
    (by decide) prime_23 upper_23_200 (lower_trivial (oddPrimorial 23) 2)

theorem upper_25_200 : Upper (oddPrimorial 25) 200 82 :=
  upper_step 24 97 200 82 0
    (by decide) prime_24 upper_24_200 (lower_trivial (oddPrimorial 24) 2)

theorem upper_26_200 : Upper (oddPrimorial 26) 200 82 :=
  upper_step 25 101 200 82 0
    (by decide) prime_25 upper_25_200 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_200 : Upper (oddPrimorial 27) 200 82 :=
  upper_step 26 103 200 82 0
    (by decide) prime_26 upper_26_200 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_200 : Upper (oddPrimorial 28) 200 82 :=
  upper_step 27 107 200 82 0
    (by decide) prime_27 upper_27_200 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_200 : Upper (oddPrimorial 29) 200 82 :=
  upper_step 28 109 200 82 0
    (by decide) prime_28 upper_28_200 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_200 : Upper (oddPrimorial 30) 200 82 :=
  upper_step 29 113 200 82 0
    (by decide) prime_29 upper_29_200 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_200 : Upper (oddPrimorial 31) 200 82 :=
  upper_step 30 127 200 82 0
    (by decide) prime_30 upper_30_200 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_200 : Upper (oddPrimorial 32) 200 82 :=
  upper_step 31 131 200 82 0
    (by decide) prime_31 upper_31_200 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_200 : Upper (oddPrimorial 33) 200 82 :=
  upper_step 32 137 200 82 0
    (by decide) prime_32 upper_32_200 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_200 : Upper (oddPrimorial 34) 200 82 :=
  upper_step 33 139 200 82 0
    (by decide) prime_33 upper_33_200 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_200 : Upper (oddPrimorial 35) 200 82 :=
  upper_step 34 149 200 82 0
    (by decide) prime_34 upper_34_200 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_200 : Upper (oddPrimorial 36) 200 82 :=
  upper_step 35 151 200 82 0
    (by decide) prime_35 upper_35_200 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_200 : Upper (oddPrimorial 37) 200 82 :=
  upper_step 36 157 200 82 0
    (by decide) prime_36 upper_36_200 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_200 : Upper (oddPrimorial 38) 200 82 :=
  upper_step 37 163 200 82 0
    (by decide) prime_37 upper_37_200 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_200 : Upper (oddPrimorial 39) 200 82 :=
  upper_step 38 167 200 82 0
    (by decide) prime_38 upper_38_200 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_200 : Upper (oddPrimorial 40) 200 82 :=
  upper_step 39 173 200 82 0
    (by decide) prime_39 upper_39_200 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_200 : Upper (oddPrimorial 41) 200 82 :=
  upper_step 40 179 200 82 0
    (by decide) prime_40 upper_40_200 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_200 : Upper (oddPrimorial 42) 200 82 :=
  upper_step 41 181 200 82 0
    (by decide) prime_41 upper_41_200 (lower_trivial (oddPrimorial 41) 1)

theorem upper_43_200 : Upper (oddPrimorial 43) 200 82 :=
  upper_step 42 191 200 82 0
    (by decide) prime_42 upper_42_200 (lower_trivial (oddPrimorial 42) 1)

theorem upper_44_200 : Upper (oddPrimorial 44) 200 82 :=
  upper_step 43 193 200 82 0
    (by decide) prime_43 upper_43_200 (lower_trivial (oddPrimorial 43) 1)

theorem upper_45_200 : Upper (oddPrimorial 45) 200 82 :=
  upper_step 44 197 200 82 0
    (by decide) prime_44 upper_44_200 (lower_trivial (oddPrimorial 44) 1)

theorem upper_46_200 : Upper (oddPrimorial 46) 200 82 :=
  upper_step 45 199 200 82 0
    (by decide) prime_45 upper_45_200 (lower_trivial (oddPrimorial 45) 1)

theorem upper_4_1135 : Upper (oddPrimorial 4) 1135 520 :=
  upper_base 1135 40 wheel_upper_85

theorem upper_5_1135 : Upper (oddPrimorial 5) 1135 474 :=
  upper_step 4 11 1135 520 46
    (by decide) prime_4 upper_4_1135 lower_4_103

theorem upper_6_1135 : Upper (oddPrimorial 6) 1135 441 :=
  upper_step 5 13 1135 474 33
    (by decide) prime_5 upper_5_1135 lower_5_87

theorem upper_7_1135 : Upper (oddPrimorial 7) 1135 420 :=
  upper_step 6 17 1135 441 21
    (by decide) prime_6 upper_6_1135 lower_6_66

theorem upper_8_1135 : Upper (oddPrimorial 8) 1135 406 :=
  upper_step 7 19 1135 420 14
    (by decide) prime_7 upper_7_1135 lower_7_59

theorem upper_9_1135 : Upper (oddPrimorial 9) 1135 396 :=
  upper_step 8 23 1135 406 10
    (by decide) prime_8 upper_8_1135 lower_8_49

theorem upper_10_1135 : Upper (oddPrimorial 10) 1135 391 :=
  upper_step 9 29 1135 396 5
    (by decide) prime_9 upper_9_1135 lower_9_39

theorem upper_11_1135 : Upper (oddPrimorial 11) 1135 389 :=
  upper_step 10 31 1135 391 2
    (by decide) prime_10 upper_10_1135 lower_10_36

theorem upper_12_1135 : Upper (oddPrimorial 12) 1135 389 :=
  upper_step 11 37 1135 389 0
    (by decide) prime_11 upper_11_1135 (lower_trivial (oddPrimorial 11) 30)

theorem upper_13_1135 : Upper (oddPrimorial 13) 1135 389 :=
  upper_step 12 41 1135 389 0
    (by decide) prime_12 upper_12_1135 (lower_trivial (oddPrimorial 12) 27)

theorem upper_14_1135 : Upper (oddPrimorial 14) 1135 389 :=
  upper_step 13 43 1135 389 0
    (by decide) prime_13 upper_13_1135 (lower_trivial (oddPrimorial 13) 26)

theorem upper_15_1135 : Upper (oddPrimorial 15) 1135 389 :=
  upper_step 14 47 1135 389 0
    (by decide) prime_14 upper_14_1135 (lower_trivial (oddPrimorial 14) 24)

theorem upper_16_1135 : Upper (oddPrimorial 16) 1135 389 :=
  upper_step 15 53 1135 389 0
    (by decide) prime_15 upper_15_1135 (lower_trivial (oddPrimorial 15) 21)

theorem upper_17_1135 : Upper (oddPrimorial 17) 1135 389 :=
  upper_step 16 59 1135 389 0
    (by decide) prime_16 upper_16_1135 (lower_trivial (oddPrimorial 16) 19)

theorem upper_18_1135 : Upper (oddPrimorial 18) 1135 389 :=
  upper_step 17 61 1135 389 0
    (by decide) prime_17 upper_17_1135 (lower_trivial (oddPrimorial 17) 18)

theorem upper_19_1135 : Upper (oddPrimorial 19) 1135 389 :=
  upper_step 18 67 1135 389 0
    (by decide) prime_18 upper_18_1135 (lower_trivial (oddPrimorial 18) 16)

theorem upper_20_1135 : Upper (oddPrimorial 20) 1135 389 :=
  upper_step 19 71 1135 389 0
    (by decide) prime_19 upper_19_1135 (lower_trivial (oddPrimorial 19) 15)

theorem upper_21_1135 : Upper (oddPrimorial 21) 1135 389 :=
  upper_step 20 73 1135 389 0
    (by decide) prime_20 upper_20_1135 (lower_trivial (oddPrimorial 20) 15)

theorem upper_22_1135 : Upper (oddPrimorial 22) 1135 389 :=
  upper_step 21 79 1135 389 0
    (by decide) prime_21 upper_21_1135 (lower_trivial (oddPrimorial 21) 14)

theorem upper_23_1135 : Upper (oddPrimorial 23) 1135 389 :=
  upper_step 22 83 1135 389 0
    (by decide) prime_22 upper_22_1135 (lower_trivial (oddPrimorial 22) 13)

theorem upper_24_1135 : Upper (oddPrimorial 24) 1135 389 :=
  upper_step 23 89 1135 389 0
    (by decide) prime_23 upper_23_1135 (lower_trivial (oddPrimorial 23) 12)

theorem upper_25_1135 : Upper (oddPrimorial 25) 1135 389 :=
  upper_step 24 97 1135 389 0
    (by decide) prime_24 upper_24_1135 (lower_trivial (oddPrimorial 24) 11)

theorem upper_26_1135 : Upper (oddPrimorial 26) 1135 389 :=
  upper_step 25 101 1135 389 0
    (by decide) prime_25 upper_25_1135 (lower_trivial (oddPrimorial 25) 11)

theorem upper_27_1135 : Upper (oddPrimorial 27) 1135 389 :=
  upper_step 26 103 1135 389 0
    (by decide) prime_26 upper_26_1135 (lower_trivial (oddPrimorial 26) 11)

theorem upper_28_1135 : Upper (oddPrimorial 28) 1135 389 :=
  upper_step 27 107 1135 389 0
    (by decide) prime_27 upper_27_1135 (lower_trivial (oddPrimorial 27) 10)

theorem upper_29_1135 : Upper (oddPrimorial 29) 1135 389 :=
  upper_step 28 109 1135 389 0
    (by decide) prime_28 upper_28_1135 (lower_trivial (oddPrimorial 28) 10)

theorem upper_30_1135 : Upper (oddPrimorial 30) 1135 389 :=
  upper_step 29 113 1135 389 0
    (by decide) prime_29 upper_29_1135 (lower_trivial (oddPrimorial 29) 10)

theorem upper_31_1135 : Upper (oddPrimorial 31) 1135 389 :=
  upper_step 30 127 1135 389 0
    (by decide) prime_30 upper_30_1135 (lower_trivial (oddPrimorial 30) 8)

theorem upper_32_1135 : Upper (oddPrimorial 32) 1135 389 :=
  upper_step 31 131 1135 389 0
    (by decide) prime_31 upper_31_1135 (lower_trivial (oddPrimorial 31) 8)

theorem upper_33_1135 : Upper (oddPrimorial 33) 1135 389 :=
  upper_step 32 137 1135 389 0
    (by decide) prime_32 upper_32_1135 (lower_trivial (oddPrimorial 32) 8)

theorem upper_34_1135 : Upper (oddPrimorial 34) 1135 389 :=
  upper_step 33 139 1135 389 0
    (by decide) prime_33 upper_33_1135 (lower_trivial (oddPrimorial 33) 8)

theorem upper_35_1135 : Upper (oddPrimorial 35) 1135 389 :=
  upper_step 34 149 1135 389 0
    (by decide) prime_34 upper_34_1135 (lower_trivial (oddPrimorial 34) 7)

theorem upper_36_1135 : Upper (oddPrimorial 36) 1135 389 :=
  upper_step 35 151 1135 389 0
    (by decide) prime_35 upper_35_1135 (lower_trivial (oddPrimorial 35) 7)

theorem upper_37_1135 : Upper (oddPrimorial 37) 1135 389 :=
  upper_step 36 157 1135 389 0
    (by decide) prime_36 upper_36_1135 (lower_trivial (oddPrimorial 36) 7)

theorem upper_38_1135 : Upper (oddPrimorial 38) 1135 389 :=
  upper_step 37 163 1135 389 0
    (by decide) prime_37 upper_37_1135 (lower_trivial (oddPrimorial 37) 6)

theorem upper_39_1135 : Upper (oddPrimorial 39) 1135 389 :=
  upper_step 38 167 1135 389 0
    (by decide) prime_38 upper_38_1135 (lower_trivial (oddPrimorial 38) 6)

theorem upper_40_1135 : Upper (oddPrimorial 40) 1135 389 :=
  upper_step 39 173 1135 389 0
    (by decide) prime_39 upper_39_1135 (lower_trivial (oddPrimorial 39) 6)

theorem upper_41_1135 : Upper (oddPrimorial 41) 1135 389 :=
  upper_step 40 179 1135 389 0
    (by decide) prime_40 upper_40_1135 (lower_trivial (oddPrimorial 40) 6)

theorem upper_42_1135 : Upper (oddPrimorial 42) 1135 389 :=
  upper_step 41 181 1135 389 0
    (by decide) prime_41 upper_41_1135 (lower_trivial (oddPrimorial 41) 6)

theorem upper_43_1135 : Upper (oddPrimorial 43) 1135 389 :=
  upper_step 42 191 1135 389 0
    (by decide) prime_42 upper_42_1135 (lower_trivial (oddPrimorial 42) 5)

theorem upper_44_1135 : Upper (oddPrimorial 44) 1135 389 :=
  upper_step 43 193 1135 389 0
    (by decide) prime_43 upper_43_1135 (lower_trivial (oddPrimorial 43) 5)

theorem upper_4_1159 : Upper (oddPrimorial 4) 1159 531 :=
  upper_base 1159 3 wheel_upper_4

theorem upper_5_1159 : Upper (oddPrimorial 5) 1159 483 :=
  upper_step 4 11 1159 531 48
    (by decide) prime_4 upper_4_1159 lower_4_105

theorem upper_6_1159 : Upper (oddPrimorial 6) 1159 450 :=
  upper_step 5 13 1159 483 33
    (by decide) prime_5 upper_5_1159 lower_5_89

theorem upper_7_1159 : Upper (oddPrimorial 7) 1159 430 :=
  upper_step 6 17 1159 450 20
    (by decide) prime_6 upper_6_1159 lower_6_68

theorem upper_8_1159 : Upper (oddPrimorial 8) 1159 415 :=
  upper_step 7 19 1159 430 15
    (by decide) prime_7 upper_7_1159 lower_7_61

theorem upper_9_1159 : Upper (oddPrimorial 9) 1159 405 :=
  upper_step 8 23 1159 415 10
    (by decide) prime_8 upper_8_1159 lower_8_50

theorem upper_10_1159 : Upper (oddPrimorial 10) 1159 400 :=
  upper_step 9 29 1159 405 5
    (by decide) prime_9 upper_9_1159 lower_9_39

theorem upper_11_1159 : Upper (oddPrimorial 11) 1159 398 :=
  upper_step 10 31 1159 400 2
    (by decide) prime_10 upper_10_1159 lower_10_37

theorem upper_12_1159 : Upper (oddPrimorial 12) 1159 398 :=
  upper_step 11 37 1159 398 0
    (by decide) prime_11 upper_11_1159 (lower_trivial (oddPrimorial 11) 31)

theorem upper_13_1159 : Upper (oddPrimorial 13) 1159 398 :=
  upper_step 12 41 1159 398 0
    (by decide) prime_12 upper_12_1159 (lower_trivial (oddPrimorial 12) 28)

theorem upper_14_1159 : Upper (oddPrimorial 14) 1159 398 :=
  upper_step 13 43 1159 398 0
    (by decide) prime_13 upper_13_1159 (lower_trivial (oddPrimorial 13) 26)

theorem upper_15_1159 : Upper (oddPrimorial 15) 1159 398 :=
  upper_step 14 47 1159 398 0
    (by decide) prime_14 upper_14_1159 (lower_trivial (oddPrimorial 14) 24)

theorem upper_16_1159 : Upper (oddPrimorial 16) 1159 398 :=
  upper_step 15 53 1159 398 0
    (by decide) prime_15 upper_15_1159 (lower_trivial (oddPrimorial 15) 21)

theorem upper_17_1159 : Upper (oddPrimorial 17) 1159 398 :=
  upper_step 16 59 1159 398 0
    (by decide) prime_16 upper_16_1159 (lower_trivial (oddPrimorial 16) 19)

theorem upper_18_1159 : Upper (oddPrimorial 18) 1159 398 :=
  upper_step 17 61 1159 398 0
    (by decide) prime_17 upper_17_1159 (lower_trivial (oddPrimorial 17) 19)

theorem upper_19_1159 : Upper (oddPrimorial 19) 1159 398 :=
  upper_step 18 67 1159 398 0
    (by decide) prime_18 upper_18_1159 (lower_trivial (oddPrimorial 18) 17)

theorem upper_20_1159 : Upper (oddPrimorial 20) 1159 398 :=
  upper_step 19 71 1159 398 0
    (by decide) prime_19 upper_19_1159 (lower_trivial (oddPrimorial 19) 16)

theorem upper_21_1159 : Upper (oddPrimorial 21) 1159 398 :=
  upper_step 20 73 1159 398 0
    (by decide) prime_20 upper_20_1159 (lower_trivial (oddPrimorial 20) 15)

theorem upper_22_1159 : Upper (oddPrimorial 22) 1159 398 :=
  upper_step 21 79 1159 398 0
    (by decide) prime_21 upper_21_1159 (lower_trivial (oddPrimorial 21) 14)

theorem upper_23_1159 : Upper (oddPrimorial 23) 1159 398 :=
  upper_step 22 83 1159 398 0
    (by decide) prime_22 upper_22_1159 (lower_trivial (oddPrimorial 22) 13)

theorem upper_24_1159 : Upper (oddPrimorial 24) 1159 398 :=
  upper_step 23 89 1159 398 0
    (by decide) prime_23 upper_23_1159 (lower_trivial (oddPrimorial 23) 13)

theorem upper_25_1159 : Upper (oddPrimorial 25) 1159 398 :=
  upper_step 24 97 1159 398 0
    (by decide) prime_24 upper_24_1159 (lower_trivial (oddPrimorial 24) 11)

theorem upper_26_1159 : Upper (oddPrimorial 26) 1159 398 :=
  upper_step 25 101 1159 398 0
    (by decide) prime_25 upper_25_1159 (lower_trivial (oddPrimorial 25) 11)

theorem upper_27_1159 : Upper (oddPrimorial 27) 1159 398 :=
  upper_step 26 103 1159 398 0
    (by decide) prime_26 upper_26_1159 (lower_trivial (oddPrimorial 26) 11)

theorem upper_28_1159 : Upper (oddPrimorial 28) 1159 398 :=
  upper_step 27 107 1159 398 0
    (by decide) prime_27 upper_27_1159 (lower_trivial (oddPrimorial 27) 10)

theorem upper_29_1159 : Upper (oddPrimorial 29) 1159 398 :=
  upper_step 28 109 1159 398 0
    (by decide) prime_28 upper_28_1159 (lower_trivial (oddPrimorial 28) 10)

theorem upper_30_1159 : Upper (oddPrimorial 30) 1159 398 :=
  upper_step 29 113 1159 398 0
    (by decide) prime_29 upper_29_1159 (lower_trivial (oddPrimorial 29) 10)

theorem upper_31_1159 : Upper (oddPrimorial 31) 1159 398 :=
  upper_step 30 127 1159 398 0
    (by decide) prime_30 upper_30_1159 (lower_trivial (oddPrimorial 30) 9)

theorem upper_32_1159 : Upper (oddPrimorial 32) 1159 398 :=
  upper_step 31 131 1159 398 0
    (by decide) prime_31 upper_31_1159 (lower_trivial (oddPrimorial 31) 8)

theorem upper_33_1159 : Upper (oddPrimorial 33) 1159 398 :=
  upper_step 32 137 1159 398 0
    (by decide) prime_32 upper_32_1159 (lower_trivial (oddPrimorial 32) 8)

theorem upper_34_1159 : Upper (oddPrimorial 34) 1159 398 :=
  upper_step 33 139 1159 398 0
    (by decide) prime_33 upper_33_1159 (lower_trivial (oddPrimorial 33) 8)

theorem upper_35_1159 : Upper (oddPrimorial 35) 1159 398 :=
  upper_step 34 149 1159 398 0
    (by decide) prime_34 upper_34_1159 (lower_trivial (oddPrimorial 34) 7)

theorem upper_36_1159 : Upper (oddPrimorial 36) 1159 398 :=
  upper_step 35 151 1159 398 0
    (by decide) prime_35 upper_35_1159 (lower_trivial (oddPrimorial 35) 7)

theorem upper_37_1159 : Upper (oddPrimorial 37) 1159 398 :=
  upper_step 36 157 1159 398 0
    (by decide) prime_36 upper_36_1159 (lower_trivial (oddPrimorial 36) 7)

theorem upper_38_1159 : Upper (oddPrimorial 38) 1159 398 :=
  upper_step 37 163 1159 398 0
    (by decide) prime_37 upper_37_1159 (lower_trivial (oddPrimorial 37) 7)

theorem upper_39_1159 : Upper (oddPrimorial 39) 1159 398 :=
  upper_step 38 167 1159 398 0
    (by decide) prime_38 upper_38_1159 (lower_trivial (oddPrimorial 38) 6)

theorem upper_40_1159 : Upper (oddPrimorial 40) 1159 398 :=
  upper_step 39 173 1159 398 0
    (by decide) prime_39 upper_39_1159 (lower_trivial (oddPrimorial 39) 6)

theorem upper_41_1159 : Upper (oddPrimorial 41) 1159 398 :=
  upper_step 40 179 1159 398 0
    (by decide) prime_40 upper_40_1159 (lower_trivial (oddPrimorial 40) 6)

theorem upper_42_1159 : Upper (oddPrimorial 42) 1159 398 :=
  upper_step 41 181 1159 398 0
    (by decide) prime_41 upper_41_1159 (lower_trivial (oddPrimorial 41) 6)

theorem upper_43_1159 : Upper (oddPrimorial 43) 1159 398 :=
  upper_step 42 191 1159 398 0
    (by decide) prime_42 upper_42_1159 (lower_trivial (oddPrimorial 42) 6)

theorem lower_4_140 : Lower (oddPrimorial 4) 140 63 :=
  lower_base 140 15 wheel_lower_35

theorem lower_5_140 : Lower (oddPrimorial 5) 140 56 :=
  lower_step 4 11 140 63 7
    (by decide) prime_4 lower_4_140 upper_4_13

theorem lower_6_140 : Lower (oddPrimorial 6) 140 49 :=
  lower_step 5 13 140 56 7
    (by decide) prime_5 lower_5_140 upper_5_11

theorem lower_7_140 : Lower (oddPrimorial 7) 140 43 :=
  lower_step 6 17 140 49 6
    (by decide) prime_6 lower_6_140 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_9)

theorem lower_8_140 : Lower (oddPrimorial 8) 140 38 :=
  lower_step 7 19 140 43 5
    (by decide) prime_7 lower_7_140 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_8)

theorem lower_9_140 : Lower (oddPrimorial 9) 140 33 :=
  lower_step 8 23 140 38 5
    (by decide) prime_8 lower_8_140 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_7)

theorem lower_10_140 : Lower (oddPrimorial 10) 140 29 :=
  lower_step 9 29 140 33 4
    (by decide) prime_9 lower_9_140 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_5)

theorem lower_11_140 : Lower (oddPrimorial 11) 140 25 :=
  lower_step 10 31 140 29 4
    (by decide) prime_10 lower_10_140 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 10 by decide)) upper_4_5)

theorem upper_4_140 : Upper (oddPrimorial 4) 140 66 :=
  upper_base 140 18 wheel_upper_35

theorem upper_5_140 : Upper (oddPrimorial 5) 140 62 :=
  upper_step 4 11 140 66 4
    (by decide) prime_4 upper_4_140 lower_4_12

theorem upper_6_140 : Upper (oddPrimorial 6) 140 61 :=
  upper_step 5 13 140 62 1
    (by decide) prime_5 upper_5_140 lower_5_10

theorem upper_7_140 : Upper (oddPrimorial 7) 140 61 :=
  upper_step 6 17 140 61 0
    (by decide) prime_6 upper_6_140 (lower_trivial (oddPrimorial 6) 8)

theorem upper_8_140 : Upper (oddPrimorial 8) 140 61 :=
  upper_step 7 19 140 61 0
    (by decide) prime_7 upper_7_140 (lower_trivial (oddPrimorial 7) 7)

theorem upper_9_140 : Upper (oddPrimorial 9) 140 61 :=
  upper_step 8 23 140 61 0
    (by decide) prime_8 upper_8_140 (lower_trivial (oddPrimorial 8) 6)

theorem upper_10_140 : Upper (oddPrimorial 10) 140 61 :=
  upper_step 9 29 140 61 0
    (by decide) prime_9 upper_9_140 (lower_trivial (oddPrimorial 9) 4)

theorem upper_11_140 : Upper (oddPrimorial 11) 140 61 :=
  upper_step 10 31 140 61 0
    (by decide) prime_10 upper_10_140 (lower_trivial (oddPrimorial 10) 4)

theorem upper_12_140 : Upper (oddPrimorial 12) 140 61 :=
  upper_step 11 37 140 61 0
    (by decide) prime_11 upper_11_140 (lower_trivial (oddPrimorial 11) 3)

theorem upper_13_140 : Upper (oddPrimorial 13) 140 61 :=
  upper_step 12 41 140 61 0
    (by decide) prime_12 upper_12_140 (lower_trivial (oddPrimorial 12) 3)

theorem upper_14_140 : Upper (oddPrimorial 14) 140 61 :=
  upper_step 13 43 140 61 0
    (by decide) prime_13 upper_13_140 (lower_trivial (oddPrimorial 13) 3)

theorem upper_15_140 : Upper (oddPrimorial 15) 140 61 :=
  upper_step 14 47 140 61 0
    (by decide) prime_14 upper_14_140 (lower_trivial (oddPrimorial 14) 2)

theorem upper_16_140 : Upper (oddPrimorial 16) 140 61 :=
  upper_step 15 53 140 61 0
    (by decide) prime_15 upper_15_140 (lower_trivial (oddPrimorial 15) 2)

theorem upper_17_140 : Upper (oddPrimorial 17) 140 61 :=
  upper_step 16 59 140 61 0
    (by decide) prime_16 upper_16_140 (lower_trivial (oddPrimorial 16) 2)

theorem upper_18_140 : Upper (oddPrimorial 18) 140 61 :=
  upper_step 17 61 140 61 0
    (by decide) prime_17 upper_17_140 (lower_trivial (oddPrimorial 17) 2)

theorem upper_19_140 : Upper (oddPrimorial 19) 140 61 :=
  upper_step 18 67 140 61 0
    (by decide) prime_18 upper_18_140 (lower_trivial (oddPrimorial 18) 2)

theorem upper_20_140 : Upper (oddPrimorial 20) 140 61 :=
  upper_step 19 71 140 61 0
    (by decide) prime_19 upper_19_140 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_140 : Upper (oddPrimorial 21) 140 61 :=
  upper_step 20 73 140 61 0
    (by decide) prime_20 upper_20_140 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_140 : Upper (oddPrimorial 22) 140 61 :=
  upper_step 21 79 140 61 0
    (by decide) prime_21 upper_21_140 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_140 : Upper (oddPrimorial 23) 140 61 :=
  upper_step 22 83 140 61 0
    (by decide) prime_22 upper_22_140 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_140 : Upper (oddPrimorial 24) 140 61 :=
  upper_step 23 89 140 61 0
    (by decide) prime_23 upper_23_140 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_140 : Upper (oddPrimorial 25) 140 61 :=
  upper_step 24 97 140 61 0
    (by decide) prime_24 upper_24_140 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_140 : Upper (oddPrimorial 26) 140 61 :=
  upper_step 25 101 140 61 0
    (by decide) prime_25 upper_25_140 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_140 : Upper (oddPrimorial 27) 140 61 :=
  upper_step 26 103 140 61 0
    (by decide) prime_26 upper_26_140 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_140 : Upper (oddPrimorial 28) 140 61 :=
  upper_step 27 107 140 61 0
    (by decide) prime_27 upper_27_140 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_140 : Upper (oddPrimorial 29) 140 61 :=
  upper_step 28 109 140 61 0
    (by decide) prime_28 upper_28_140 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_140 : Upper (oddPrimorial 30) 140 61 :=
  upper_step 29 113 140 61 0
    (by decide) prime_29 upper_29_140 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_140 : Upper (oddPrimorial 31) 140 61 :=
  upper_step 30 127 140 61 0
    (by decide) prime_30 upper_30_140 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_140 : Upper (oddPrimorial 32) 140 61 :=
  upper_step 31 131 140 61 0
    (by decide) prime_31 upper_31_140 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_140 : Upper (oddPrimorial 33) 140 61 :=
  upper_step 32 137 140 61 0
    (by decide) prime_32 upper_32_140 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_140 : Upper (oddPrimorial 34) 140 61 :=
  upper_step 33 139 140 61 0
    (by decide) prime_33 upper_33_140 (lower_trivial (oddPrimorial 33) 1)

theorem upper_4_189 : Upper (oddPrimorial 4) 189 88 :=
  upper_base 189 40 wheel_upper_84

theorem upper_5_189 : Upper (oddPrimorial 5) 189 82 :=
  upper_step 4 11 189 88 6
    (by decide) prime_4 upper_4_189 lower_4_17

theorem upper_6_189 : Upper (oddPrimorial 6) 189 79 :=
  upper_step 5 13 189 82 3
    (by decide) prime_5 upper_5_189 lower_5_14

theorem upper_7_189 : Upper (oddPrimorial 7) 189 78 :=
  upper_step 6 17 189 79 1
    (by decide) prime_6 upper_6_189 lower_6_11

theorem upper_8_189 : Upper (oddPrimorial 8) 189 78 :=
  upper_step 7 19 189 78 0
    (by decide) prime_7 upper_7_189 (lower_trivial (oddPrimorial 7) 9)

theorem upper_9_189 : Upper (oddPrimorial 9) 189 78 :=
  upper_step 8 23 189 78 0
    (by decide) prime_8 upper_8_189 (lower_trivial (oddPrimorial 8) 8)

theorem upper_10_189 : Upper (oddPrimorial 10) 189 78 :=
  upper_step 9 29 189 78 0
    (by decide) prime_9 upper_9_189 (lower_trivial (oddPrimorial 9) 6)

theorem upper_11_189 : Upper (oddPrimorial 11) 189 78 :=
  upper_step 10 31 189 78 0
    (by decide) prime_10 upper_10_189 (lower_trivial (oddPrimorial 10) 6)

theorem upper_12_189 : Upper (oddPrimorial 12) 189 78 :=
  upper_step 11 37 189 78 0
    (by decide) prime_11 upper_11_189 (lower_trivial (oddPrimorial 11) 5)

theorem upper_13_189 : Upper (oddPrimorial 13) 189 78 :=
  upper_step 12 41 189 78 0
    (by decide) prime_12 upper_12_189 (lower_trivial (oddPrimorial 12) 4)

theorem upper_14_189 : Upper (oddPrimorial 14) 189 78 :=
  upper_step 13 43 189 78 0
    (by decide) prime_13 upper_13_189 (lower_trivial (oddPrimorial 13) 4)

theorem upper_15_189 : Upper (oddPrimorial 15) 189 78 :=
  upper_step 14 47 189 78 0
    (by decide) prime_14 upper_14_189 (lower_trivial (oddPrimorial 14) 4)

theorem upper_16_189 : Upper (oddPrimorial 16) 189 78 :=
  upper_step 15 53 189 78 0
    (by decide) prime_15 upper_15_189 (lower_trivial (oddPrimorial 15) 3)

theorem upper_17_189 : Upper (oddPrimorial 17) 189 78 :=
  upper_step 16 59 189 78 0
    (by decide) prime_16 upper_16_189 (lower_trivial (oddPrimorial 16) 3)

theorem upper_18_189 : Upper (oddPrimorial 18) 189 78 :=
  upper_step 17 61 189 78 0
    (by decide) prime_17 upper_17_189 (lower_trivial (oddPrimorial 17) 3)

theorem upper_19_189 : Upper (oddPrimorial 19) 189 78 :=
  upper_step 18 67 189 78 0
    (by decide) prime_18 upper_18_189 (lower_trivial (oddPrimorial 18) 2)

theorem upper_20_189 : Upper (oddPrimorial 20) 189 78 :=
  upper_step 19 71 189 78 0
    (by decide) prime_19 upper_19_189 (lower_trivial (oddPrimorial 19) 2)

theorem upper_21_189 : Upper (oddPrimorial 21) 189 78 :=
  upper_step 20 73 189 78 0
    (by decide) prime_20 upper_20_189 (lower_trivial (oddPrimorial 20) 2)

theorem upper_22_189 : Upper (oddPrimorial 22) 189 78 :=
  upper_step 21 79 189 78 0
    (by decide) prime_21 upper_21_189 (lower_trivial (oddPrimorial 21) 2)

theorem upper_23_189 : Upper (oddPrimorial 23) 189 78 :=
  upper_step 22 83 189 78 0
    (by decide) prime_22 upper_22_189 (lower_trivial (oddPrimorial 22) 2)

theorem upper_24_189 : Upper (oddPrimorial 24) 189 78 :=
  upper_step 23 89 189 78 0
    (by decide) prime_23 upper_23_189 (lower_trivial (oddPrimorial 23) 2)

theorem upper_25_189 : Upper (oddPrimorial 25) 189 78 :=
  upper_step 24 97 189 78 0
    (by decide) prime_24 upper_24_189 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_189 : Upper (oddPrimorial 26) 189 78 :=
  upper_step 25 101 189 78 0
    (by decide) prime_25 upper_25_189 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_189 : Upper (oddPrimorial 27) 189 78 :=
  upper_step 26 103 189 78 0
    (by decide) prime_26 upper_26_189 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_189 : Upper (oddPrimorial 28) 189 78 :=
  upper_step 27 107 189 78 0
    (by decide) prime_27 upper_27_189 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_189 : Upper (oddPrimorial 29) 189 78 :=
  upper_step 28 109 189 78 0
    (by decide) prime_28 upper_28_189 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_189 : Upper (oddPrimorial 30) 189 78 :=
  upper_step 29 113 189 78 0
    (by decide) prime_29 upper_29_189 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_189 : Upper (oddPrimorial 31) 189 78 :=
  upper_step 30 127 189 78 0
    (by decide) prime_30 upper_30_189 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_189 : Upper (oddPrimorial 32) 189 78 :=
  upper_step 31 131 189 78 0
    (by decide) prime_31 upper_31_189 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_189 : Upper (oddPrimorial 33) 189 78 :=
  upper_step 32 137 189 78 0
    (by decide) prime_32 upper_32_189 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_189 : Upper (oddPrimorial 34) 189 78 :=
  upper_step 33 139 189 78 0
    (by decide) prime_33 upper_33_189 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_189 : Upper (oddPrimorial 35) 189 78 :=
  upper_step 34 149 189 78 0
    (by decide) prime_34 upper_34_189 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_189 : Upper (oddPrimorial 36) 189 78 :=
  upper_step 35 151 189 78 0
    (by decide) prime_35 upper_35_189 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_189 : Upper (oddPrimorial 37) 189 78 :=
  upper_step 36 157 189 78 0
    (by decide) prime_36 upper_36_189 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_189 : Upper (oddPrimorial 38) 189 78 :=
  upper_step 37 163 189 78 0
    (by decide) prime_37 upper_37_189 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_189 : Upper (oddPrimorial 39) 189 78 :=
  upper_step 38 167 189 78 0
    (by decide) prime_38 upper_38_189 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_189 : Upper (oddPrimorial 40) 189 78 :=
  upper_step 39 173 189 78 0
    (by decide) prime_39 upper_39_189 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_189 : Upper (oddPrimorial 41) 189 78 :=
  upper_step 40 179 189 78 0
    (by decide) prime_40 upper_40_189 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_189 : Upper (oddPrimorial 42) 189 78 :=
  upper_step 41 181 189 78 0
    (by decide) prime_41 upper_41_189 (lower_trivial (oddPrimorial 41) 1)

theorem upper_4_181 : Upper (oddPrimorial 4) 181 84 :=
  upper_base 181 36 wheel_upper_76

theorem upper_5_181 : Upper (oddPrimorial 5) 181 78 :=
  upper_step 4 11 181 84 6
    (by decide) prime_4 upper_4_181 lower_4_16

theorem upper_6_181 : Upper (oddPrimorial 6) 181 76 :=
  upper_step 5 13 181 78 2
    (by decide) prime_5 upper_5_181 lower_5_13

theorem upper_7_181 : Upper (oddPrimorial 7) 181 76 :=
  upper_step 6 17 181 76 0
    (by decide) prime_6 upper_6_181 (lower_trivial (oddPrimorial 6) 10)

theorem upper_8_181 : Upper (oddPrimorial 8) 181 76 :=
  upper_step 7 19 181 76 0
    (by decide) prime_7 upper_7_181 (lower_trivial (oddPrimorial 7) 9)

theorem upper_9_181 : Upper (oddPrimorial 9) 181 76 :=
  upper_step 8 23 181 76 0
    (by decide) prime_8 upper_8_181 (lower_trivial (oddPrimorial 8) 7)

theorem upper_10_181 : Upper (oddPrimorial 10) 181 76 :=
  upper_step 9 29 181 76 0
    (by decide) prime_9 upper_9_181 (lower_trivial (oddPrimorial 9) 6)

theorem upper_11_181 : Upper (oddPrimorial 11) 181 76 :=
  upper_step 10 31 181 76 0
    (by decide) prime_10 upper_10_181 (lower_trivial (oddPrimorial 10) 5)

theorem upper_12_181 : Upper (oddPrimorial 12) 181 76 :=
  upper_step 11 37 181 76 0
    (by decide) prime_11 upper_11_181 (lower_trivial (oddPrimorial 11) 4)

theorem upper_13_181 : Upper (oddPrimorial 13) 181 76 :=
  upper_step 12 41 181 76 0
    (by decide) prime_12 upper_12_181 (lower_trivial (oddPrimorial 12) 4)

theorem upper_14_181 : Upper (oddPrimorial 14) 181 76 :=
  upper_step 13 43 181 76 0
    (by decide) prime_13 upper_13_181 (lower_trivial (oddPrimorial 13) 4)

theorem upper_15_181 : Upper (oddPrimorial 15) 181 76 :=
  upper_step 14 47 181 76 0
    (by decide) prime_14 upper_14_181 (lower_trivial (oddPrimorial 14) 3)

theorem upper_16_181 : Upper (oddPrimorial 16) 181 76 :=
  upper_step 15 53 181 76 0
    (by decide) prime_15 upper_15_181 (lower_trivial (oddPrimorial 15) 3)

theorem upper_17_181 : Upper (oddPrimorial 17) 181 76 :=
  upper_step 16 59 181 76 0
    (by decide) prime_16 upper_16_181 (lower_trivial (oddPrimorial 16) 3)

theorem upper_18_181 : Upper (oddPrimorial 18) 181 76 :=
  upper_step 17 61 181 76 0
    (by decide) prime_17 upper_17_181 (lower_trivial (oddPrimorial 17) 2)

theorem upper_19_181 : Upper (oddPrimorial 19) 181 76 :=
  upper_step 18 67 181 76 0
    (by decide) prime_18 upper_18_181 (lower_trivial (oddPrimorial 18) 2)

theorem upper_20_181 : Upper (oddPrimorial 20) 181 76 :=
  upper_step 19 71 181 76 0
    (by decide) prime_19 upper_19_181 (lower_trivial (oddPrimorial 19) 2)

theorem upper_21_181 : Upper (oddPrimorial 21) 181 76 :=
  upper_step 20 73 181 76 0
    (by decide) prime_20 upper_20_181 (lower_trivial (oddPrimorial 20) 2)

theorem upper_22_181 : Upper (oddPrimorial 22) 181 76 :=
  upper_step 21 79 181 76 0
    (by decide) prime_21 upper_21_181 (lower_trivial (oddPrimorial 21) 2)

theorem upper_23_181 : Upper (oddPrimorial 23) 181 76 :=
  upper_step 22 83 181 76 0
    (by decide) prime_22 upper_22_181 (lower_trivial (oddPrimorial 22) 2)

theorem upper_24_181 : Upper (oddPrimorial 24) 181 76 :=
  upper_step 23 89 181 76 0
    (by decide) prime_23 upper_23_181 (lower_trivial (oddPrimorial 23) 2)

theorem upper_25_181 : Upper (oddPrimorial 25) 181 76 :=
  upper_step 24 97 181 76 0
    (by decide) prime_24 upper_24_181 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_181 : Upper (oddPrimorial 26) 181 76 :=
  upper_step 25 101 181 76 0
    (by decide) prime_25 upper_25_181 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_181 : Upper (oddPrimorial 27) 181 76 :=
  upper_step 26 103 181 76 0
    (by decide) prime_26 upper_26_181 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_181 : Upper (oddPrimorial 28) 181 76 :=
  upper_step 27 107 181 76 0
    (by decide) prime_27 upper_27_181 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_181 : Upper (oddPrimorial 29) 181 76 :=
  upper_step 28 109 181 76 0
    (by decide) prime_28 upper_28_181 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_181 : Upper (oddPrimorial 30) 181 76 :=
  upper_step 29 113 181 76 0
    (by decide) prime_29 upper_29_181 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_181 : Upper (oddPrimorial 31) 181 76 :=
  upper_step 30 127 181 76 0
    (by decide) prime_30 upper_30_181 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_181 : Upper (oddPrimorial 32) 181 76 :=
  upper_step 31 131 181 76 0
    (by decide) prime_31 upper_31_181 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_181 : Upper (oddPrimorial 33) 181 76 :=
  upper_step 32 137 181 76 0
    (by decide) prime_32 upper_32_181 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_181 : Upper (oddPrimorial 34) 181 76 :=
  upper_step 33 139 181 76 0
    (by decide) prime_33 upper_33_181 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_181 : Upper (oddPrimorial 35) 181 76 :=
  upper_step 34 149 181 76 0
    (by decide) prime_34 upper_34_181 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_181 : Upper (oddPrimorial 36) 181 76 :=
  upper_step 35 151 181 76 0
    (by decide) prime_35 upper_35_181 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_181 : Upper (oddPrimorial 37) 181 76 :=
  upper_step 36 157 181 76 0
    (by decide) prime_36 upper_36_181 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_181 : Upper (oddPrimorial 38) 181 76 :=
  upper_step 37 163 181 76 0
    (by decide) prime_37 upper_37_181 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_181 : Upper (oddPrimorial 39) 181 76 :=
  upper_step 38 167 181 76 0
    (by decide) prime_38 upper_38_181 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_181 : Upper (oddPrimorial 40) 181 76 :=
  upper_step 39 173 181 76 0
    (by decide) prime_39 upper_39_181 (lower_trivial (oddPrimorial 39) 1)

theorem upper_41_181 : Upper (oddPrimorial 41) 181 76 :=
  upper_step 40 179 181 76 0
    (by decide) prime_40 upper_40_181 (lower_trivial (oddPrimorial 40) 1)

theorem upper_42_181 : Upper (oddPrimorial 42) 181 76 :=
  upper_step 41 181 181 76 0
    (by decide) prime_41 upper_41_181 (lower_trivial (oddPrimorial 41) 1)

theorem upper_4_178 : Upper (oddPrimorial 4) 178 83 :=
  upper_base 178 35 wheel_upper_73

theorem upper_5_178 : Upper (oddPrimorial 5) 178 77 :=
  upper_step 4 11 178 83 6
    (by decide) prime_4 upper_4_178 lower_4_16

theorem upper_6_178 : Upper (oddPrimorial 6) 178 75 :=
  upper_step 5 13 178 77 2
    (by decide) prime_5 upper_5_178 lower_5_13

theorem upper_7_178 : Upper (oddPrimorial 7) 178 75 :=
  upper_step 6 17 178 75 0
    (by decide) prime_6 upper_6_178 (lower_trivial (oddPrimorial 6) 10)

theorem upper_8_178 : Upper (oddPrimorial 8) 178 75 :=
  upper_step 7 19 178 75 0
    (by decide) prime_7 upper_7_178 (lower_trivial (oddPrimorial 7) 9)

theorem upper_9_178 : Upper (oddPrimorial 9) 178 75 :=
  upper_step 8 23 178 75 0
    (by decide) prime_8 upper_8_178 (lower_trivial (oddPrimorial 8) 7)

theorem upper_10_178 : Upper (oddPrimorial 10) 178 75 :=
  upper_step 9 29 178 75 0
    (by decide) prime_9 upper_9_178 (lower_trivial (oddPrimorial 9) 6)

theorem upper_11_178 : Upper (oddPrimorial 11) 178 75 :=
  upper_step 10 31 178 75 0
    (by decide) prime_10 upper_10_178 (lower_trivial (oddPrimorial 10) 5)

theorem upper_12_178 : Upper (oddPrimorial 12) 178 75 :=
  upper_step 11 37 178 75 0
    (by decide) prime_11 upper_11_178 (lower_trivial (oddPrimorial 11) 4)

theorem upper_13_178 : Upper (oddPrimorial 13) 178 75 :=
  upper_step 12 41 178 75 0
    (by decide) prime_12 upper_12_178 (lower_trivial (oddPrimorial 12) 4)

theorem upper_14_178 : Upper (oddPrimorial 14) 178 75 :=
  upper_step 13 43 178 75 0
    (by decide) prime_13 upper_13_178 (lower_trivial (oddPrimorial 13) 4)

theorem upper_15_178 : Upper (oddPrimorial 15) 178 75 :=
  upper_step 14 47 178 75 0
    (by decide) prime_14 upper_14_178 (lower_trivial (oddPrimorial 14) 3)

theorem upper_16_178 : Upper (oddPrimorial 16) 178 75 :=
  upper_step 15 53 178 75 0
    (by decide) prime_15 upper_15_178 (lower_trivial (oddPrimorial 15) 3)

theorem upper_17_178 : Upper (oddPrimorial 17) 178 75 :=
  upper_step 16 59 178 75 0
    (by decide) prime_16 upper_16_178 (lower_trivial (oddPrimorial 16) 3)

theorem upper_18_178 : Upper (oddPrimorial 18) 178 75 :=
  upper_step 17 61 178 75 0
    (by decide) prime_17 upper_17_178 (lower_trivial (oddPrimorial 17) 2)

theorem upper_19_178 : Upper (oddPrimorial 19) 178 75 :=
  upper_step 18 67 178 75 0
    (by decide) prime_18 upper_18_178 (lower_trivial (oddPrimorial 18) 2)

theorem upper_20_178 : Upper (oddPrimorial 20) 178 75 :=
  upper_step 19 71 178 75 0
    (by decide) prime_19 upper_19_178 (lower_trivial (oddPrimorial 19) 2)

theorem upper_21_178 : Upper (oddPrimorial 21) 178 75 :=
  upper_step 20 73 178 75 0
    (by decide) prime_20 upper_20_178 (lower_trivial (oddPrimorial 20) 2)

theorem upper_22_178 : Upper (oddPrimorial 22) 178 75 :=
  upper_step 21 79 178 75 0
    (by decide) prime_21 upper_21_178 (lower_trivial (oddPrimorial 21) 2)

theorem upper_23_178 : Upper (oddPrimorial 23) 178 75 :=
  upper_step 22 83 178 75 0
    (by decide) prime_22 upper_22_178 (lower_trivial (oddPrimorial 22) 2)

theorem upper_24_178 : Upper (oddPrimorial 24) 178 75 :=
  upper_step 23 89 178 75 0
    (by decide) prime_23 upper_23_178 (lower_trivial (oddPrimorial 23) 2)

theorem upper_25_178 : Upper (oddPrimorial 25) 178 75 :=
  upper_step 24 97 178 75 0
    (by decide) prime_24 upper_24_178 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_178 : Upper (oddPrimorial 26) 178 75 :=
  upper_step 25 101 178 75 0
    (by decide) prime_25 upper_25_178 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_178 : Upper (oddPrimorial 27) 178 75 :=
  upper_step 26 103 178 75 0
    (by decide) prime_26 upper_26_178 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_178 : Upper (oddPrimorial 28) 178 75 :=
  upper_step 27 107 178 75 0
    (by decide) prime_27 upper_27_178 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_178 : Upper (oddPrimorial 29) 178 75 :=
  upper_step 28 109 178 75 0
    (by decide) prime_28 upper_28_178 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_178 : Upper (oddPrimorial 30) 178 75 :=
  upper_step 29 113 178 75 0
    (by decide) prime_29 upper_29_178 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_178 : Upper (oddPrimorial 31) 178 75 :=
  upper_step 30 127 178 75 0
    (by decide) prime_30 upper_30_178 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_178 : Upper (oddPrimorial 32) 178 75 :=
  upper_step 31 131 178 75 0
    (by decide) prime_31 upper_31_178 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_178 : Upper (oddPrimorial 33) 178 75 :=
  upper_step 32 137 178 75 0
    (by decide) prime_32 upper_32_178 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_178 : Upper (oddPrimorial 34) 178 75 :=
  upper_step 33 139 178 75 0
    (by decide) prime_33 upper_33_178 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_178 : Upper (oddPrimorial 35) 178 75 :=
  upper_step 34 149 178 75 0
    (by decide) prime_34 upper_34_178 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_178 : Upper (oddPrimorial 36) 178 75 :=
  upper_step 35 151 178 75 0
    (by decide) prime_35 upper_35_178 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_178 : Upper (oddPrimorial 37) 178 75 :=
  upper_step 36 157 178 75 0
    (by decide) prime_36 upper_36_178 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_178 : Upper (oddPrimorial 38) 178 75 :=
  upper_step 37 163 178 75 0
    (by decide) prime_37 upper_37_178 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_178 : Upper (oddPrimorial 39) 178 75 :=
  upper_step 38 167 178 75 0
    (by decide) prime_38 upper_38_178 (lower_trivial (oddPrimorial 38) 1)

theorem upper_40_178 : Upper (oddPrimorial 40) 178 75 :=
  upper_step 39 173 178 75 0
    (by decide) prime_39 upper_39_178 (lower_trivial (oddPrimorial 39) 1)

theorem lower_4_126 : Lower (oddPrimorial 4) 126 56 :=
  lower_base 126 8 wheel_lower_21

theorem lower_5_126 : Lower (oddPrimorial 5) 126 49 :=
  lower_step 4 11 126 56 7
    (by decide) prime_4 lower_4_126 upper_4_12

theorem lower_6_126 : Lower (oddPrimorial 6) 126 43 :=
  lower_step 5 13 126 49 6
    (by decide) prime_5 lower_5_126 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_10)

theorem lower_7_126 : Lower (oddPrimorial 7) 126 38 :=
  lower_step 6 17 126 43 5
    (by decide) prime_6 lower_6_126 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_8)

theorem lower_8_126 : Lower (oddPrimorial 8) 126 33 :=
  lower_step 7 19 126 38 5
    (by decide) prime_7 lower_7_126 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_7)

theorem lower_9_126 : Lower (oddPrimorial 9) 126 29 :=
  lower_step 8 23 126 33 4
    (by decide) prime_8 lower_8_126 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_6)

theorem lower_10_126 : Lower (oddPrimorial 10) 126 25 :=
  lower_step 9 29 126 29 4
    (by decide) prime_9 lower_9_126 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_5)

theorem lower_11_126 : Lower (oddPrimorial 11) 126 21 :=
  lower_step 10 31 126 25 4
    (by decide) prime_10 lower_10_126 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 10 by decide)) upper_4_5)

theorem lower_12_126 : Lower (oddPrimorial 12) 126 18 :=
  lower_step 11 37 126 21 3
    (by decide) prime_11 lower_11_126 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 11 by decide)) upper_4_4)

theorem upper_4_126 : Upper (oddPrimorial 4) 126 59 :=
  upper_base 126 11 wheel_upper_21

theorem upper_5_126 : Upper (oddPrimorial 5) 126 56 :=
  upper_step 4 11 126 59 3
    (by decide) prime_4 upper_4_126 lower_4_11

theorem upper_6_126 : Upper (oddPrimorial 6) 126 55 :=
  upper_step 5 13 126 56 1
    (by decide) prime_5 upper_5_126 lower_5_9

theorem upper_7_126 : Upper (oddPrimorial 7) 126 55 :=
  upper_step 6 17 126 55 0
    (by decide) prime_6 upper_6_126 (lower_trivial (oddPrimorial 6) 7)

theorem upper_8_126 : Upper (oddPrimorial 8) 126 55 :=
  upper_step 7 19 126 55 0
    (by decide) prime_7 upper_7_126 (lower_trivial (oddPrimorial 7) 6)

theorem upper_9_126 : Upper (oddPrimorial 9) 126 55 :=
  upper_step 8 23 126 55 0
    (by decide) prime_8 upper_8_126 (lower_trivial (oddPrimorial 8) 5)

theorem upper_10_126 : Upper (oddPrimorial 10) 126 55 :=
  upper_step 9 29 126 55 0
    (by decide) prime_9 upper_9_126 (lower_trivial (oddPrimorial 9) 4)

theorem upper_11_126 : Upper (oddPrimorial 11) 126 55 :=
  upper_step 10 31 126 55 0
    (by decide) prime_10 upper_10_126 (lower_trivial (oddPrimorial 10) 4)

theorem upper_12_126 : Upper (oddPrimorial 12) 126 55 :=
  upper_step 11 37 126 55 0
    (by decide) prime_11 upper_11_126 (lower_trivial (oddPrimorial 11) 3)

theorem upper_13_126 : Upper (oddPrimorial 13) 126 55 :=
  upper_step 12 41 126 55 0
    (by decide) prime_12 upper_12_126 (lower_trivial (oddPrimorial 12) 3)

theorem upper_14_126 : Upper (oddPrimorial 14) 126 55 :=
  upper_step 13 43 126 55 0
    (by decide) prime_13 upper_13_126 (lower_trivial (oddPrimorial 13) 2)

theorem upper_15_126 : Upper (oddPrimorial 15) 126 55 :=
  upper_step 14 47 126 55 0
    (by decide) prime_14 upper_14_126 (lower_trivial (oddPrimorial 14) 2)

theorem upper_16_126 : Upper (oddPrimorial 16) 126 55 :=
  upper_step 15 53 126 55 0
    (by decide) prime_15 upper_15_126 (lower_trivial (oddPrimorial 15) 2)

theorem upper_17_126 : Upper (oddPrimorial 17) 126 55 :=
  upper_step 16 59 126 55 0
    (by decide) prime_16 upper_16_126 (lower_trivial (oddPrimorial 16) 2)

theorem upper_18_126 : Upper (oddPrimorial 18) 126 55 :=
  upper_step 17 61 126 55 0
    (by decide) prime_17 upper_17_126 (lower_trivial (oddPrimorial 17) 2)

theorem upper_19_126 : Upper (oddPrimorial 19) 126 55 :=
  upper_step 18 67 126 55 0
    (by decide) prime_18 upper_18_126 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_126 : Upper (oddPrimorial 20) 126 55 :=
  upper_step 19 71 126 55 0
    (by decide) prime_19 upper_19_126 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_126 : Upper (oddPrimorial 21) 126 55 :=
  upper_step 20 73 126 55 0
    (by decide) prime_20 upper_20_126 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_126 : Upper (oddPrimorial 22) 126 55 :=
  upper_step 21 79 126 55 0
    (by decide) prime_21 upper_21_126 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_126 : Upper (oddPrimorial 23) 126 55 :=
  upper_step 22 83 126 55 0
    (by decide) prime_22 upper_22_126 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_126 : Upper (oddPrimorial 24) 126 55 :=
  upper_step 23 89 126 55 0
    (by decide) prime_23 upper_23_126 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_126 : Upper (oddPrimorial 25) 126 55 :=
  upper_step 24 97 126 55 0
    (by decide) prime_24 upper_24_126 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_126 : Upper (oddPrimorial 26) 126 55 :=
  upper_step 25 101 126 55 0
    (by decide) prime_25 upper_25_126 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_126 : Upper (oddPrimorial 27) 126 55 :=
  upper_step 26 103 126 55 0
    (by decide) prime_26 upper_26_126 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_126 : Upper (oddPrimorial 28) 126 55 :=
  upper_step 27 107 126 55 0
    (by decide) prime_27 upper_27_126 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_126 : Upper (oddPrimorial 29) 126 55 :=
  upper_step 28 109 126 55 0
    (by decide) prime_28 upper_28_126 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_126 : Upper (oddPrimorial 30) 126 55 :=
  upper_step 29 113 126 55 0
    (by decide) prime_29 upper_29_126 (lower_trivial (oddPrimorial 29) 1)

theorem lower_4_128 : Lower (oddPrimorial 4) 128 57 :=
  lower_base 128 9 wheel_lower_23

theorem lower_5_128 : Lower (oddPrimorial 5) 128 50 :=
  lower_step 4 11 128 57 7
    (by decide) prime_4 lower_4_128 upper_4_12

theorem lower_6_128 : Lower (oddPrimorial 6) 128 44 :=
  lower_step 5 13 128 50 6
    (by decide) prime_5 lower_5_128 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_10)

theorem lower_7_128 : Lower (oddPrimorial 7) 128 39 :=
  lower_step 6 17 128 44 5
    (by decide) prime_6 lower_6_128 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_8)

theorem lower_8_128 : Lower (oddPrimorial 8) 128 34 :=
  lower_step 7 19 128 39 5
    (by decide) prime_7 lower_7_128 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_7)

theorem lower_9_128 : Lower (oddPrimorial 9) 128 30 :=
  lower_step 8 23 128 34 4
    (by decide) prime_8 lower_8_128 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_6)

theorem lower_10_128 : Lower (oddPrimorial 10) 128 26 :=
  lower_step 9 29 128 30 4
    (by decide) prime_9 lower_9_128 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_5)

theorem lower_11_128 : Lower (oddPrimorial 11) 128 22 :=
  lower_step 10 31 128 26 4
    (by decide) prime_10 lower_10_128 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 10 by decide)) upper_4_5)

theorem upper_4_128 : Upper (oddPrimorial 4) 128 60 :=
  upper_base 128 12 wheel_upper_23

theorem upper_5_128 : Upper (oddPrimorial 5) 128 57 :=
  upper_step 4 11 128 60 3
    (by decide) prime_4 upper_4_128 lower_4_11

theorem upper_6_128 : Upper (oddPrimorial 6) 128 56 :=
  upper_step 5 13 128 57 1
    (by decide) prime_5 upper_5_128 lower_5_9

theorem upper_7_128 : Upper (oddPrimorial 7) 128 56 :=
  upper_step 6 17 128 56 0
    (by decide) prime_6 upper_6_128 (lower_trivial (oddPrimorial 6) 7)

theorem upper_8_128 : Upper (oddPrimorial 8) 128 56 :=
  upper_step 7 19 128 56 0
    (by decide) prime_7 upper_7_128 (lower_trivial (oddPrimorial 7) 6)

theorem upper_9_128 : Upper (oddPrimorial 9) 128 56 :=
  upper_step 8 23 128 56 0
    (by decide) prime_8 upper_8_128 (lower_trivial (oddPrimorial 8) 5)

theorem upper_10_128 : Upper (oddPrimorial 10) 128 56 :=
  upper_step 9 29 128 56 0
    (by decide) prime_9 upper_9_128 (lower_trivial (oddPrimorial 9) 4)

theorem upper_11_128 : Upper (oddPrimorial 11) 128 56 :=
  upper_step 10 31 128 56 0
    (by decide) prime_10 upper_10_128 (lower_trivial (oddPrimorial 10) 4)

theorem upper_12_128 : Upper (oddPrimorial 12) 128 56 :=
  upper_step 11 37 128 56 0
    (by decide) prime_11 upper_11_128 (lower_trivial (oddPrimorial 11) 3)

theorem upper_13_128 : Upper (oddPrimorial 13) 128 56 :=
  upper_step 12 41 128 56 0
    (by decide) prime_12 upper_12_128 (lower_trivial (oddPrimorial 12) 3)

theorem upper_14_128 : Upper (oddPrimorial 14) 128 56 :=
  upper_step 13 43 128 56 0
    (by decide) prime_13 upper_13_128 (lower_trivial (oddPrimorial 13) 2)

theorem upper_15_128 : Upper (oddPrimorial 15) 128 56 :=
  upper_step 14 47 128 56 0
    (by decide) prime_14 upper_14_128 (lower_trivial (oddPrimorial 14) 2)

theorem upper_16_128 : Upper (oddPrimorial 16) 128 56 :=
  upper_step 15 53 128 56 0
    (by decide) prime_15 upper_15_128 (lower_trivial (oddPrimorial 15) 2)

theorem upper_17_128 : Upper (oddPrimorial 17) 128 56 :=
  upper_step 16 59 128 56 0
    (by decide) prime_16 upper_16_128 (lower_trivial (oddPrimorial 16) 2)

theorem upper_18_128 : Upper (oddPrimorial 18) 128 56 :=
  upper_step 17 61 128 56 0
    (by decide) prime_17 upper_17_128 (lower_trivial (oddPrimorial 17) 2)

theorem upper_19_128 : Upper (oddPrimorial 19) 128 56 :=
  upper_step 18 67 128 56 0
    (by decide) prime_18 upper_18_128 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_128 : Upper (oddPrimorial 20) 128 56 :=
  upper_step 19 71 128 56 0
    (by decide) prime_19 upper_19_128 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_128 : Upper (oddPrimorial 21) 128 56 :=
  upper_step 20 73 128 56 0
    (by decide) prime_20 upper_20_128 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_128 : Upper (oddPrimorial 22) 128 56 :=
  upper_step 21 79 128 56 0
    (by decide) prime_21 upper_21_128 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_128 : Upper (oddPrimorial 23) 128 56 :=
  upper_step 22 83 128 56 0
    (by decide) prime_22 upper_22_128 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_128 : Upper (oddPrimorial 24) 128 56 :=
  upper_step 23 89 128 56 0
    (by decide) prime_23 upper_23_128 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_128 : Upper (oddPrimorial 25) 128 56 :=
  upper_step 24 97 128 56 0
    (by decide) prime_24 upper_24_128 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_128 : Upper (oddPrimorial 26) 128 56 :=
  upper_step 25 101 128 56 0
    (by decide) prime_25 upper_25_128 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_128 : Upper (oddPrimorial 27) 128 56 :=
  upper_step 26 103 128 56 0
    (by decide) prime_26 upper_26_128 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_128 : Upper (oddPrimorial 28) 128 56 :=
  upper_step 27 107 128 56 0
    (by decide) prime_27 upper_27_128 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_128 : Upper (oddPrimorial 29) 128 56 :=
  upper_step 28 109 128 56 0
    (by decide) prime_28 upper_28_128 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_128 : Upper (oddPrimorial 30) 128 56 :=
  upper_step 29 113 128 56 0
    (by decide) prime_29 upper_29_128 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_128 : Upper (oddPrimorial 31) 128 56 :=
  upper_step 30 127 128 56 0
    (by decide) prime_30 upper_30_128 (lower_trivial (oddPrimorial 30) 1)

theorem upper_4_172 : Upper (oddPrimorial 4) 172 80 :=
  upper_base 172 32 wheel_upper_67

theorem upper_5_172 : Upper (oddPrimorial 5) 172 74 :=
  upper_step 4 11 172 80 6
    (by decide) prime_4 upper_4_172 lower_4_15

theorem upper_6_172 : Upper (oddPrimorial 6) 172 72 :=
  upper_step 5 13 172 74 2
    (by decide) prime_5 upper_5_172 lower_5_13

theorem upper_7_172 : Upper (oddPrimorial 7) 172 72 :=
  upper_step 6 17 172 72 0
    (by decide) prime_6 upper_6_172 (lower_trivial (oddPrimorial 6) 10)

theorem upper_8_172 : Upper (oddPrimorial 8) 172 72 :=
  upper_step 7 19 172 72 0
    (by decide) prime_7 upper_7_172 (lower_trivial (oddPrimorial 7) 9)

theorem upper_9_172 : Upper (oddPrimorial 9) 172 72 :=
  upper_step 8 23 172 72 0
    (by decide) prime_8 upper_8_172 (lower_trivial (oddPrimorial 8) 7)

theorem upper_10_172 : Upper (oddPrimorial 10) 172 72 :=
  upper_step 9 29 172 72 0
    (by decide) prime_9 upper_9_172 (lower_trivial (oddPrimorial 9) 5)

theorem upper_11_172 : Upper (oddPrimorial 11) 172 72 :=
  upper_step 10 31 172 72 0
    (by decide) prime_10 upper_10_172 (lower_trivial (oddPrimorial 10) 5)

theorem upper_12_172 : Upper (oddPrimorial 12) 172 72 :=
  upper_step 11 37 172 72 0
    (by decide) prime_11 upper_11_172 (lower_trivial (oddPrimorial 11) 4)

theorem upper_13_172 : Upper (oddPrimorial 13) 172 72 :=
  upper_step 12 41 172 72 0
    (by decide) prime_12 upper_12_172 (lower_trivial (oddPrimorial 12) 4)

theorem upper_14_172 : Upper (oddPrimorial 14) 172 72 :=
  upper_step 13 43 172 72 0
    (by decide) prime_13 upper_13_172 (lower_trivial (oddPrimorial 13) 4)

theorem upper_15_172 : Upper (oddPrimorial 15) 172 72 :=
  upper_step 14 47 172 72 0
    (by decide) prime_14 upper_14_172 (lower_trivial (oddPrimorial 14) 3)

theorem upper_16_172 : Upper (oddPrimorial 16) 172 72 :=
  upper_step 15 53 172 72 0
    (by decide) prime_15 upper_15_172 (lower_trivial (oddPrimorial 15) 3)

theorem upper_17_172 : Upper (oddPrimorial 17) 172 72 :=
  upper_step 16 59 172 72 0
    (by decide) prime_16 upper_16_172 (lower_trivial (oddPrimorial 16) 2)

theorem upper_18_172 : Upper (oddPrimorial 18) 172 72 :=
  upper_step 17 61 172 72 0
    (by decide) prime_17 upper_17_172 (lower_trivial (oddPrimorial 17) 2)

theorem upper_19_172 : Upper (oddPrimorial 19) 172 72 :=
  upper_step 18 67 172 72 0
    (by decide) prime_18 upper_18_172 (lower_trivial (oddPrimorial 18) 2)

theorem upper_20_172 : Upper (oddPrimorial 20) 172 72 :=
  upper_step 19 71 172 72 0
    (by decide) prime_19 upper_19_172 (lower_trivial (oddPrimorial 19) 2)

theorem upper_21_172 : Upper (oddPrimorial 21) 172 72 :=
  upper_step 20 73 172 72 0
    (by decide) prime_20 upper_20_172 (lower_trivial (oddPrimorial 20) 2)

theorem upper_22_172 : Upper (oddPrimorial 22) 172 72 :=
  upper_step 21 79 172 72 0
    (by decide) prime_21 upper_21_172 (lower_trivial (oddPrimorial 21) 2)

theorem upper_23_172 : Upper (oddPrimorial 23) 172 72 :=
  upper_step 22 83 172 72 0
    (by decide) prime_22 upper_22_172 (lower_trivial (oddPrimorial 22) 2)

theorem upper_24_172 : Upper (oddPrimorial 24) 172 72 :=
  upper_step 23 89 172 72 0
    (by decide) prime_23 upper_23_172 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_172 : Upper (oddPrimorial 25) 172 72 :=
  upper_step 24 97 172 72 0
    (by decide) prime_24 upper_24_172 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_172 : Upper (oddPrimorial 26) 172 72 :=
  upper_step 25 101 172 72 0
    (by decide) prime_25 upper_25_172 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_172 : Upper (oddPrimorial 27) 172 72 :=
  upper_step 26 103 172 72 0
    (by decide) prime_26 upper_26_172 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_172 : Upper (oddPrimorial 28) 172 72 :=
  upper_step 27 107 172 72 0
    (by decide) prime_27 upper_27_172 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_172 : Upper (oddPrimorial 29) 172 72 :=
  upper_step 28 109 172 72 0
    (by decide) prime_28 upper_28_172 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_172 : Upper (oddPrimorial 30) 172 72 :=
  upper_step 29 113 172 72 0
    (by decide) prime_29 upper_29_172 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_172 : Upper (oddPrimorial 31) 172 72 :=
  upper_step 30 127 172 72 0
    (by decide) prime_30 upper_30_172 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_172 : Upper (oddPrimorial 32) 172 72 :=
  upper_step 31 131 172 72 0
    (by decide) prime_31 upper_31_172 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_172 : Upper (oddPrimorial 33) 172 72 :=
  upper_step 32 137 172 72 0
    (by decide) prime_32 upper_32_172 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_172 : Upper (oddPrimorial 34) 172 72 :=
  upper_step 33 139 172 72 0
    (by decide) prime_33 upper_33_172 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_172 : Upper (oddPrimorial 35) 172 72 :=
  upper_step 34 149 172 72 0
    (by decide) prime_34 upper_34_172 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_172 : Upper (oddPrimorial 36) 172 72 :=
  upper_step 35 151 172 72 0
    (by decide) prime_35 upper_35_172 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_172 : Upper (oddPrimorial 37) 172 72 :=
  upper_step 36 157 172 72 0
    (by decide) prime_36 upper_36_172 (lower_trivial (oddPrimorial 36) 1)

theorem upper_38_172 : Upper (oddPrimorial 38) 172 72 :=
  upper_step 37 163 172 72 0
    (by decide) prime_37 upper_37_172 (lower_trivial (oddPrimorial 37) 1)

theorem upper_39_172 : Upper (oddPrimorial 39) 172 72 :=
  upper_step 38 167 172 72 0
    (by decide) prime_38 upper_38_172 (lower_trivial (oddPrimorial 38) 1)

theorem lower_4_122 : Lower (oddPrimorial 4) 122 54 :=
  lower_base 122 6 wheel_lower_17

theorem lower_5_122 : Lower (oddPrimorial 5) 122 47 :=
  lower_step 4 11 122 54 7
    (by decide) prime_4 lower_4_122 upper_4_12

theorem lower_6_122 : Lower (oddPrimorial 6) 122 41 :=
  lower_step 5 13 122 47 6
    (by decide) prime_5 lower_5_122 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_10)

theorem lower_7_122 : Lower (oddPrimorial 7) 122 36 :=
  lower_step 6 17 122 41 5
    (by decide) prime_6 lower_6_122 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_8)

theorem lower_8_122 : Lower (oddPrimorial 8) 122 31 :=
  lower_step 7 19 122 36 5
    (by decide) prime_7 lower_7_122 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_7)

theorem lower_9_122 : Lower (oddPrimorial 9) 122 27 :=
  lower_step 8 23 122 31 4
    (by decide) prime_8 lower_8_122 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_6)

theorem lower_10_122 : Lower (oddPrimorial 10) 122 23 :=
  lower_step 9 29 122 27 4
    (by decide) prime_9 lower_9_122 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_5)

theorem upper_4_122 : Upper (oddPrimorial 4) 122 58 :=
  upper_base 122 10 wheel_upper_17

theorem upper_5_122 : Upper (oddPrimorial 5) 122 55 :=
  upper_step 4 11 122 58 3
    (by decide) prime_4 upper_4_122 lower_4_11

theorem upper_6_122 : Upper (oddPrimorial 6) 122 54 :=
  upper_step 5 13 122 55 1
    (by decide) prime_5 upper_5_122 lower_5_9

theorem upper_7_122 : Upper (oddPrimorial 7) 122 54 :=
  upper_step 6 17 122 54 0
    (by decide) prime_6 upper_6_122 (lower_trivial (oddPrimorial 6) 7)

theorem upper_8_122 : Upper (oddPrimorial 8) 122 54 :=
  upper_step 7 19 122 54 0
    (by decide) prime_7 upper_7_122 (lower_trivial (oddPrimorial 7) 6)

theorem upper_9_122 : Upper (oddPrimorial 9) 122 54 :=
  upper_step 8 23 122 54 0
    (by decide) prime_8 upper_8_122 (lower_trivial (oddPrimorial 8) 5)

theorem upper_10_122 : Upper (oddPrimorial 10) 122 54 :=
  upper_step 9 29 122 54 0
    (by decide) prime_9 upper_9_122 (lower_trivial (oddPrimorial 9) 4)

theorem upper_11_122 : Upper (oddPrimorial 11) 122 54 :=
  upper_step 10 31 122 54 0
    (by decide) prime_10 upper_10_122 (lower_trivial (oddPrimorial 10) 3)

theorem upper_12_122 : Upper (oddPrimorial 12) 122 54 :=
  upper_step 11 37 122 54 0
    (by decide) prime_11 upper_11_122 (lower_trivial (oddPrimorial 11) 3)

theorem upper_13_122 : Upper (oddPrimorial 13) 122 54 :=
  upper_step 12 41 122 54 0
    (by decide) prime_12 upper_12_122 (lower_trivial (oddPrimorial 12) 2)

theorem upper_14_122 : Upper (oddPrimorial 14) 122 54 :=
  upper_step 13 43 122 54 0
    (by decide) prime_13 upper_13_122 (lower_trivial (oddPrimorial 13) 2)

theorem upper_15_122 : Upper (oddPrimorial 15) 122 54 :=
  upper_step 14 47 122 54 0
    (by decide) prime_14 upper_14_122 (lower_trivial (oddPrimorial 14) 2)

theorem upper_16_122 : Upper (oddPrimorial 16) 122 54 :=
  upper_step 15 53 122 54 0
    (by decide) prime_15 upper_15_122 (lower_trivial (oddPrimorial 15) 2)

theorem upper_17_122 : Upper (oddPrimorial 17) 122 54 :=
  upper_step 16 59 122 54 0
    (by decide) prime_16 upper_16_122 (lower_trivial (oddPrimorial 16) 2)

theorem upper_18_122 : Upper (oddPrimorial 18) 122 54 :=
  upper_step 17 61 122 54 0
    (by decide) prime_17 upper_17_122 (lower_trivial (oddPrimorial 17) 2)

theorem upper_19_122 : Upper (oddPrimorial 19) 122 54 :=
  upper_step 18 67 122 54 0
    (by decide) prime_18 upper_18_122 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_122 : Upper (oddPrimorial 20) 122 54 :=
  upper_step 19 71 122 54 0
    (by decide) prime_19 upper_19_122 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_122 : Upper (oddPrimorial 21) 122 54 :=
  upper_step 20 73 122 54 0
    (by decide) prime_20 upper_20_122 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_122 : Upper (oddPrimorial 22) 122 54 :=
  upper_step 21 79 122 54 0
    (by decide) prime_21 upper_21_122 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_122 : Upper (oddPrimorial 23) 122 54 :=
  upper_step 22 83 122 54 0
    (by decide) prime_22 upper_22_122 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_122 : Upper (oddPrimorial 24) 122 54 :=
  upper_step 23 89 122 54 0
    (by decide) prime_23 upper_23_122 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_122 : Upper (oddPrimorial 25) 122 54 :=
  upper_step 24 97 122 54 0
    (by decide) prime_24 upper_24_122 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_122 : Upper (oddPrimorial 26) 122 54 :=
  upper_step 25 101 122 54 0
    (by decide) prime_25 upper_25_122 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_122 : Upper (oddPrimorial 27) 122 54 :=
  upper_step 26 103 122 54 0
    (by decide) prime_26 upper_26_122 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_122 : Upper (oddPrimorial 28) 122 54 :=
  upper_step 27 107 122 54 0
    (by decide) prime_27 upper_27_122 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_122 : Upper (oddPrimorial 29) 122 54 :=
  upper_step 28 109 122 54 0
    (by decide) prime_28 upper_28_122 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_122 : Upper (oddPrimorial 30) 122 54 :=
  upper_step 29 113 122 54 0
    (by decide) prime_29 upper_29_122 (lower_trivial (oddPrimorial 29) 1)

theorem upper_4_162 : Upper (oddPrimorial 4) 162 75 :=
  upper_base 162 27 wheel_upper_57

theorem upper_5_162 : Upper (oddPrimorial 5) 162 70 :=
  upper_step 4 11 162 75 5
    (by decide) prime_4 upper_4_162 lower_4_14

theorem upper_6_162 : Upper (oddPrimorial 6) 162 68 :=
  upper_step 5 13 162 70 2
    (by decide) prime_5 upper_5_162 lower_5_12

theorem upper_7_162 : Upper (oddPrimorial 7) 162 68 :=
  upper_step 6 17 162 68 0
    (by decide) prime_6 upper_6_162 (lower_trivial (oddPrimorial 6) 9)

theorem upper_8_162 : Upper (oddPrimorial 8) 162 68 :=
  upper_step 7 19 162 68 0
    (by decide) prime_7 upper_7_162 (lower_trivial (oddPrimorial 7) 8)

theorem upper_9_162 : Upper (oddPrimorial 9) 162 68 :=
  upper_step 8 23 162 68 0
    (by decide) prime_8 upper_8_162 (lower_trivial (oddPrimorial 8) 7)

theorem upper_10_162 : Upper (oddPrimorial 10) 162 68 :=
  upper_step 9 29 162 68 0
    (by decide) prime_9 upper_9_162 (lower_trivial (oddPrimorial 9) 5)

theorem upper_11_162 : Upper (oddPrimorial 11) 162 68 :=
  upper_step 10 31 162 68 0
    (by decide) prime_10 upper_10_162 (lower_trivial (oddPrimorial 10) 5)

theorem upper_12_162 : Upper (oddPrimorial 12) 162 68 :=
  upper_step 11 37 162 68 0
    (by decide) prime_11 upper_11_162 (lower_trivial (oddPrimorial 11) 4)

theorem upper_13_162 : Upper (oddPrimorial 13) 162 68 :=
  upper_step 12 41 162 68 0
    (by decide) prime_12 upper_12_162 (lower_trivial (oddPrimorial 12) 3)

theorem upper_14_162 : Upper (oddPrimorial 14) 162 68 :=
  upper_step 13 43 162 68 0
    (by decide) prime_13 upper_13_162 (lower_trivial (oddPrimorial 13) 3)

theorem upper_15_162 : Upper (oddPrimorial 15) 162 68 :=
  upper_step 14 47 162 68 0
    (by decide) prime_14 upper_14_162 (lower_trivial (oddPrimorial 14) 3)

theorem upper_16_162 : Upper (oddPrimorial 16) 162 68 :=
  upper_step 15 53 162 68 0
    (by decide) prime_15 upper_15_162 (lower_trivial (oddPrimorial 15) 3)

theorem upper_17_162 : Upper (oddPrimorial 17) 162 68 :=
  upper_step 16 59 162 68 0
    (by decide) prime_16 upper_16_162 (lower_trivial (oddPrimorial 16) 2)

theorem upper_18_162 : Upper (oddPrimorial 18) 162 68 :=
  upper_step 17 61 162 68 0
    (by decide) prime_17 upper_17_162 (lower_trivial (oddPrimorial 17) 2)

theorem upper_19_162 : Upper (oddPrimorial 19) 162 68 :=
  upper_step 18 67 162 68 0
    (by decide) prime_18 upper_18_162 (lower_trivial (oddPrimorial 18) 2)

theorem upper_20_162 : Upper (oddPrimorial 20) 162 68 :=
  upper_step 19 71 162 68 0
    (by decide) prime_19 upper_19_162 (lower_trivial (oddPrimorial 19) 2)

theorem upper_21_162 : Upper (oddPrimorial 21) 162 68 :=
  upper_step 20 73 162 68 0
    (by decide) prime_20 upper_20_162 (lower_trivial (oddPrimorial 20) 2)

theorem upper_22_162 : Upper (oddPrimorial 22) 162 68 :=
  upper_step 21 79 162 68 0
    (by decide) prime_21 upper_21_162 (lower_trivial (oddPrimorial 21) 2)

theorem upper_23_162 : Upper (oddPrimorial 23) 162 68 :=
  upper_step 22 83 162 68 0
    (by decide) prime_22 upper_22_162 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_162 : Upper (oddPrimorial 24) 162 68 :=
  upper_step 23 89 162 68 0
    (by decide) prime_23 upper_23_162 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_162 : Upper (oddPrimorial 25) 162 68 :=
  upper_step 24 97 162 68 0
    (by decide) prime_24 upper_24_162 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_162 : Upper (oddPrimorial 26) 162 68 :=
  upper_step 25 101 162 68 0
    (by decide) prime_25 upper_25_162 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_162 : Upper (oddPrimorial 27) 162 68 :=
  upper_step 26 103 162 68 0
    (by decide) prime_26 upper_26_162 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_162 : Upper (oddPrimorial 28) 162 68 :=
  upper_step 27 107 162 68 0
    (by decide) prime_27 upper_27_162 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_162 : Upper (oddPrimorial 29) 162 68 :=
  upper_step 28 109 162 68 0
    (by decide) prime_28 upper_28_162 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_162 : Upper (oddPrimorial 30) 162 68 :=
  upper_step 29 113 162 68 0
    (by decide) prime_29 upper_29_162 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_162 : Upper (oddPrimorial 31) 162 68 :=
  upper_step 30 127 162 68 0
    (by decide) prime_30 upper_30_162 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_162 : Upper (oddPrimorial 32) 162 68 :=
  upper_step 31 131 162 68 0
    (by decide) prime_31 upper_31_162 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_162 : Upper (oddPrimorial 33) 162 68 :=
  upper_step 32 137 162 68 0
    (by decide) prime_32 upper_32_162 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_162 : Upper (oddPrimorial 34) 162 68 :=
  upper_step 33 139 162 68 0
    (by decide) prime_33 upper_33_162 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_162 : Upper (oddPrimorial 35) 162 68 :=
  upper_step 34 149 162 68 0
    (by decide) prime_34 upper_34_162 (lower_trivial (oddPrimorial 34) 1)

theorem upper_36_162 : Upper (oddPrimorial 36) 162 68 :=
  upper_step 35 151 162 68 0
    (by decide) prime_35 upper_35_162 (lower_trivial (oddPrimorial 35) 1)

theorem upper_37_162 : Upper (oddPrimorial 37) 162 68 :=
  upper_step 36 157 162 68 0
    (by decide) prime_36 upper_36_162 (lower_trivial (oddPrimorial 36) 1)

theorem lower_4_135 : Lower (oddPrimorial 4) 135 60 :=
  lower_base 135 12 wheel_lower_30

theorem lower_5_135 : Lower (oddPrimorial 5) 135 53 :=
  lower_step 4 11 135 60 7
    (by decide) prime_4 lower_4_135 upper_4_13

theorem lower_6_135 : Lower (oddPrimorial 6) 135 46 :=
  lower_step 5 13 135 53 7
    (by decide) prime_5 lower_5_135 upper_5_11

theorem upper_4_135 : Upper (oddPrimorial 4) 135 63 :=
  upper_base 135 15 wheel_upper_30

theorem upper_5_135 : Upper (oddPrimorial 5) 135 59 :=
  upper_step 4 11 135 63 4
    (by decide) prime_4 upper_4_135 lower_4_12

theorem upper_6_135 : Upper (oddPrimorial 6) 135 58 :=
  upper_step 5 13 135 59 1
    (by decide) prime_5 upper_5_135 lower_5_10

theorem upper_7_135 : Upper (oddPrimorial 7) 135 58 :=
  upper_step 6 17 135 58 0
    (by decide) prime_6 upper_6_135 (lower_trivial (oddPrimorial 6) 7)

theorem upper_8_135 : Upper (oddPrimorial 8) 135 58 :=
  upper_step 7 19 135 58 0
    (by decide) prime_7 upper_7_135 (lower_trivial (oddPrimorial 7) 7)

theorem upper_9_135 : Upper (oddPrimorial 9) 135 58 :=
  upper_step 8 23 135 58 0
    (by decide) prime_8 upper_8_135 (lower_trivial (oddPrimorial 8) 5)

theorem upper_10_135 : Upper (oddPrimorial 10) 135 58 :=
  upper_step 9 29 135 58 0
    (by decide) prime_9 upper_9_135 (lower_trivial (oddPrimorial 9) 4)

theorem upper_11_135 : Upper (oddPrimorial 11) 135 58 :=
  upper_step 10 31 135 58 0
    (by decide) prime_10 upper_10_135 (lower_trivial (oddPrimorial 10) 4)

theorem upper_12_135 : Upper (oddPrimorial 12) 135 58 :=
  upper_step 11 37 135 58 0
    (by decide) prime_11 upper_11_135 (lower_trivial (oddPrimorial 11) 3)

theorem upper_13_135 : Upper (oddPrimorial 13) 135 58 :=
  upper_step 12 41 135 58 0
    (by decide) prime_12 upper_12_135 (lower_trivial (oddPrimorial 12) 3)

theorem upper_14_135 : Upper (oddPrimorial 14) 135 58 :=
  upper_step 13 43 135 58 0
    (by decide) prime_13 upper_13_135 (lower_trivial (oddPrimorial 13) 3)

theorem upper_15_135 : Upper (oddPrimorial 15) 135 58 :=
  upper_step 14 47 135 58 0
    (by decide) prime_14 upper_14_135 (lower_trivial (oddPrimorial 14) 2)

theorem upper_16_135 : Upper (oddPrimorial 16) 135 58 :=
  upper_step 15 53 135 58 0
    (by decide) prime_15 upper_15_135 (lower_trivial (oddPrimorial 15) 2)

theorem upper_17_135 : Upper (oddPrimorial 17) 135 58 :=
  upper_step 16 59 135 58 0
    (by decide) prime_16 upper_16_135 (lower_trivial (oddPrimorial 16) 2)

theorem upper_18_135 : Upper (oddPrimorial 18) 135 58 :=
  upper_step 17 61 135 58 0
    (by decide) prime_17 upper_17_135 (lower_trivial (oddPrimorial 17) 2)

theorem upper_19_135 : Upper (oddPrimorial 19) 135 58 :=
  upper_step 18 67 135 58 0
    (by decide) prime_18 upper_18_135 (lower_trivial (oddPrimorial 18) 2)

theorem upper_20_135 : Upper (oddPrimorial 20) 135 58 :=
  upper_step 19 71 135 58 0
    (by decide) prime_19 upper_19_135 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_135 : Upper (oddPrimorial 21) 135 58 :=
  upper_step 20 73 135 58 0
    (by decide) prime_20 upper_20_135 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_135 : Upper (oddPrimorial 22) 135 58 :=
  upper_step 21 79 135 58 0
    (by decide) prime_21 upper_21_135 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_135 : Upper (oddPrimorial 23) 135 58 :=
  upper_step 22 83 135 58 0
    (by decide) prime_22 upper_22_135 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_135 : Upper (oddPrimorial 24) 135 58 :=
  upper_step 23 89 135 58 0
    (by decide) prime_23 upper_23_135 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_135 : Upper (oddPrimorial 25) 135 58 :=
  upper_step 24 97 135 58 0
    (by decide) prime_24 upper_24_135 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_135 : Upper (oddPrimorial 26) 135 58 :=
  upper_step 25 101 135 58 0
    (by decide) prime_25 upper_25_135 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_135 : Upper (oddPrimorial 27) 135 58 :=
  upper_step 26 103 135 58 0
    (by decide) prime_26 upper_26_135 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_135 : Upper (oddPrimorial 28) 135 58 :=
  upper_step 27 107 135 58 0
    (by decide) prime_27 upper_27_135 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_135 : Upper (oddPrimorial 29) 135 58 :=
  upper_step 28 109 135 58 0
    (by decide) prime_28 upper_28_135 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_135 : Upper (oddPrimorial 30) 135 58 :=
  upper_step 29 113 135 58 0
    (by decide) prime_29 upper_29_135 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_135 : Upper (oddPrimorial 31) 135 58 :=
  upper_step 30 127 135 58 0
    (by decide) prime_30 upper_30_135 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_135 : Upper (oddPrimorial 32) 135 58 :=
  upper_step 31 131 135 58 0
    (by decide) prime_31 upper_31_135 (lower_trivial (oddPrimorial 31) 1)

theorem upper_4_150 : Upper (oddPrimorial 4) 150 70 :=
  upper_base 150 22 wheel_upper_45

theorem upper_5_150 : Upper (oddPrimorial 5) 150 66 :=
  upper_step 4 11 150 70 4
    (by decide) prime_4 upper_4_150 lower_4_13

theorem upper_6_150 : Upper (oddPrimorial 6) 150 64 :=
  upper_step 5 13 150 66 2
    (by decide) prime_5 upper_5_150 lower_5_11

theorem upper_7_150 : Upper (oddPrimorial 7) 150 64 :=
  upper_step 6 17 150 64 0
    (by decide) prime_6 upper_6_150 (lower_trivial (oddPrimorial 6) 8)

theorem upper_8_150 : Upper (oddPrimorial 8) 150 64 :=
  upper_step 7 19 150 64 0
    (by decide) prime_7 upper_7_150 (lower_trivial (oddPrimorial 7) 7)

theorem upper_9_150 : Upper (oddPrimorial 9) 150 64 :=
  upper_step 8 23 150 64 0
    (by decide) prime_8 upper_8_150 (lower_trivial (oddPrimorial 8) 6)

theorem upper_10_150 : Upper (oddPrimorial 10) 150 64 :=
  upper_step 9 29 150 64 0
    (by decide) prime_9 upper_9_150 (lower_trivial (oddPrimorial 9) 5)

theorem upper_11_150 : Upper (oddPrimorial 11) 150 64 :=
  upper_step 10 31 150 64 0
    (by decide) prime_10 upper_10_150 (lower_trivial (oddPrimorial 10) 4)

theorem upper_12_150 : Upper (oddPrimorial 12) 150 64 :=
  upper_step 11 37 150 64 0
    (by decide) prime_11 upper_11_150 (lower_trivial (oddPrimorial 11) 4)

theorem upper_13_150 : Upper (oddPrimorial 13) 150 64 :=
  upper_step 12 41 150 64 0
    (by decide) prime_12 upper_12_150 (lower_trivial (oddPrimorial 12) 3)

theorem upper_14_150 : Upper (oddPrimorial 14) 150 64 :=
  upper_step 13 43 150 64 0
    (by decide) prime_13 upper_13_150 (lower_trivial (oddPrimorial 13) 3)

theorem upper_15_150 : Upper (oddPrimorial 15) 150 64 :=
  upper_step 14 47 150 64 0
    (by decide) prime_14 upper_14_150 (lower_trivial (oddPrimorial 14) 3)

theorem upper_16_150 : Upper (oddPrimorial 16) 150 64 :=
  upper_step 15 53 150 64 0
    (by decide) prime_15 upper_15_150 (lower_trivial (oddPrimorial 15) 2)

theorem upper_17_150 : Upper (oddPrimorial 17) 150 64 :=
  upper_step 16 59 150 64 0
    (by decide) prime_16 upper_16_150 (lower_trivial (oddPrimorial 16) 2)

theorem upper_18_150 : Upper (oddPrimorial 18) 150 64 :=
  upper_step 17 61 150 64 0
    (by decide) prime_17 upper_17_150 (lower_trivial (oddPrimorial 17) 2)

theorem upper_19_150 : Upper (oddPrimorial 19) 150 64 :=
  upper_step 18 67 150 64 0
    (by decide) prime_18 upper_18_150 (lower_trivial (oddPrimorial 18) 2)

theorem upper_20_150 : Upper (oddPrimorial 20) 150 64 :=
  upper_step 19 71 150 64 0
    (by decide) prime_19 upper_19_150 (lower_trivial (oddPrimorial 19) 2)

theorem upper_21_150 : Upper (oddPrimorial 21) 150 64 :=
  upper_step 20 73 150 64 0
    (by decide) prime_20 upper_20_150 (lower_trivial (oddPrimorial 20) 2)

theorem upper_22_150 : Upper (oddPrimorial 22) 150 64 :=
  upper_step 21 79 150 64 0
    (by decide) prime_21 upper_21_150 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_150 : Upper (oddPrimorial 23) 150 64 :=
  upper_step 22 83 150 64 0
    (by decide) prime_22 upper_22_150 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_150 : Upper (oddPrimorial 24) 150 64 :=
  upper_step 23 89 150 64 0
    (by decide) prime_23 upper_23_150 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_150 : Upper (oddPrimorial 25) 150 64 :=
  upper_step 24 97 150 64 0
    (by decide) prime_24 upper_24_150 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_150 : Upper (oddPrimorial 26) 150 64 :=
  upper_step 25 101 150 64 0
    (by decide) prime_25 upper_25_150 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_150 : Upper (oddPrimorial 27) 150 64 :=
  upper_step 26 103 150 64 0
    (by decide) prime_26 upper_26_150 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_150 : Upper (oddPrimorial 28) 150 64 :=
  upper_step 27 107 150 64 0
    (by decide) prime_27 upper_27_150 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_150 : Upper (oddPrimorial 29) 150 64 :=
  upper_step 28 109 150 64 0
    (by decide) prime_28 upper_28_150 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_150 : Upper (oddPrimorial 30) 150 64 :=
  upper_step 29 113 150 64 0
    (by decide) prime_29 upper_29_150 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_150 : Upper (oddPrimorial 31) 150 64 :=
  upper_step 30 127 150 64 0
    (by decide) prime_30 upper_30_150 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_150 : Upper (oddPrimorial 32) 150 64 :=
  upper_step 31 131 150 64 0
    (by decide) prime_31 upper_31_150 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_150 : Upper (oddPrimorial 33) 150 64 :=
  upper_step 32 137 150 64 0
    (by decide) prime_32 upper_32_150 (lower_trivial (oddPrimorial 32) 1)

theorem upper_34_150 : Upper (oddPrimorial 34) 150 64 :=
  upper_step 33 139 150 64 0
    (by decide) prime_33 upper_33_150 (lower_trivial (oddPrimorial 33) 1)

theorem upper_35_150 : Upper (oddPrimorial 35) 150 64 :=
  upper_step 34 149 150 64 0
    (by decide) prime_34 upper_34_150 (lower_trivial (oddPrimorial 34) 1)

theorem lower_4_134 : Lower (oddPrimorial 4) 134 60 :=
  lower_base 134 12 wheel_lower_29

theorem upper_4_134 : Upper (oddPrimorial 4) 134 63 :=
  upper_base 134 15 wheel_upper_29

theorem upper_5_134 : Upper (oddPrimorial 5) 134 59 :=
  upper_step 4 11 134 63 4
    (by decide) prime_4 upper_4_134 lower_4_12

theorem upper_6_134 : Upper (oddPrimorial 6) 134 58 :=
  upper_step 5 13 134 59 1
    (by decide) prime_5 upper_5_134 lower_5_10

theorem upper_7_134 : Upper (oddPrimorial 7) 134 58 :=
  upper_step 6 17 134 58 0
    (by decide) prime_6 upper_6_134 (lower_trivial (oddPrimorial 6) 7)

theorem upper_8_134 : Upper (oddPrimorial 8) 134 58 :=
  upper_step 7 19 134 58 0
    (by decide) prime_7 upper_7_134 (lower_trivial (oddPrimorial 7) 7)

theorem upper_9_134 : Upper (oddPrimorial 9) 134 58 :=
  upper_step 8 23 134 58 0
    (by decide) prime_8 upper_8_134 (lower_trivial (oddPrimorial 8) 5)

theorem upper_10_134 : Upper (oddPrimorial 10) 134 58 :=
  upper_step 9 29 134 58 0
    (by decide) prime_9 upper_9_134 (lower_trivial (oddPrimorial 9) 4)

theorem upper_11_134 : Upper (oddPrimorial 11) 134 58 :=
  upper_step 10 31 134 58 0
    (by decide) prime_10 upper_10_134 (lower_trivial (oddPrimorial 10) 4)

theorem upper_12_134 : Upper (oddPrimorial 12) 134 58 :=
  upper_step 11 37 134 58 0
    (by decide) prime_11 upper_11_134 (lower_trivial (oddPrimorial 11) 3)

theorem upper_13_134 : Upper (oddPrimorial 13) 134 58 :=
  upper_step 12 41 134 58 0
    (by decide) prime_12 upper_12_134 (lower_trivial (oddPrimorial 12) 3)

theorem upper_14_134 : Upper (oddPrimorial 14) 134 58 :=
  upper_step 13 43 134 58 0
    (by decide) prime_13 upper_13_134 (lower_trivial (oddPrimorial 13) 3)

theorem upper_15_134 : Upper (oddPrimorial 15) 134 58 :=
  upper_step 14 47 134 58 0
    (by decide) prime_14 upper_14_134 (lower_trivial (oddPrimorial 14) 2)

theorem upper_16_134 : Upper (oddPrimorial 16) 134 58 :=
  upper_step 15 53 134 58 0
    (by decide) prime_15 upper_15_134 (lower_trivial (oddPrimorial 15) 2)

theorem upper_17_134 : Upper (oddPrimorial 17) 134 58 :=
  upper_step 16 59 134 58 0
    (by decide) prime_16 upper_16_134 (lower_trivial (oddPrimorial 16) 2)

theorem upper_18_134 : Upper (oddPrimorial 18) 134 58 :=
  upper_step 17 61 134 58 0
    (by decide) prime_17 upper_17_134 (lower_trivial (oddPrimorial 17) 2)

theorem upper_19_134 : Upper (oddPrimorial 19) 134 58 :=
  upper_step 18 67 134 58 0
    (by decide) prime_18 upper_18_134 (lower_trivial (oddPrimorial 18) 2)

theorem upper_20_134 : Upper (oddPrimorial 20) 134 58 :=
  upper_step 19 71 134 58 0
    (by decide) prime_19 upper_19_134 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_134 : Upper (oddPrimorial 21) 134 58 :=
  upper_step 20 73 134 58 0
    (by decide) prime_20 upper_20_134 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_134 : Upper (oddPrimorial 22) 134 58 :=
  upper_step 21 79 134 58 0
    (by decide) prime_21 upper_21_134 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_134 : Upper (oddPrimorial 23) 134 58 :=
  upper_step 22 83 134 58 0
    (by decide) prime_22 upper_22_134 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_134 : Upper (oddPrimorial 24) 134 58 :=
  upper_step 23 89 134 58 0
    (by decide) prime_23 upper_23_134 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_134 : Upper (oddPrimorial 25) 134 58 :=
  upper_step 24 97 134 58 0
    (by decide) prime_24 upper_24_134 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_134 : Upper (oddPrimorial 26) 134 58 :=
  upper_step 25 101 134 58 0
    (by decide) prime_25 upper_25_134 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_134 : Upper (oddPrimorial 27) 134 58 :=
  upper_step 26 103 134 58 0
    (by decide) prime_26 upper_26_134 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_134 : Upper (oddPrimorial 28) 134 58 :=
  upper_step 27 107 134 58 0
    (by decide) prime_27 upper_27_134 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_134 : Upper (oddPrimorial 29) 134 58 :=
  upper_step 28 109 134 58 0
    (by decide) prime_28 upper_28_134 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_134 : Upper (oddPrimorial 30) 134 58 :=
  upper_step 29 113 134 58 0
    (by decide) prime_29 upper_29_134 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_134 : Upper (oddPrimorial 31) 134 58 :=
  upper_step 30 127 134 58 0
    (by decide) prime_30 upper_30_134 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_134 : Upper (oddPrimorial 32) 134 58 :=
  upper_step 31 131 134 58 0
    (by decide) prime_31 upper_31_134 (lower_trivial (oddPrimorial 31) 1)

theorem upper_4_138 : Upper (oddPrimorial 4) 138 65 :=
  upper_base 138 17 wheel_upper_33

theorem upper_5_138 : Upper (oddPrimorial 5) 138 61 :=
  upper_step 4 11 138 65 4
    (by decide) prime_4 upper_4_138 lower_4_12

theorem upper_6_138 : Upper (oddPrimorial 6) 138 60 :=
  upper_step 5 13 138 61 1
    (by decide) prime_5 upper_5_138 lower_5_10

theorem upper_7_138 : Upper (oddPrimorial 7) 138 60 :=
  upper_step 6 17 138 60 0
    (by decide) prime_6 upper_6_138 (lower_trivial (oddPrimorial 6) 8)

theorem upper_8_138 : Upper (oddPrimorial 8) 138 60 :=
  upper_step 7 19 138 60 0
    (by decide) prime_7 upper_7_138 (lower_trivial (oddPrimorial 7) 7)

theorem upper_9_138 : Upper (oddPrimorial 9) 138 60 :=
  upper_step 8 23 138 60 0
    (by decide) prime_8 upper_8_138 (lower_trivial (oddPrimorial 8) 6)

theorem upper_10_138 : Upper (oddPrimorial 10) 138 60 :=
  upper_step 9 29 138 60 0
    (by decide) prime_9 upper_9_138 (lower_trivial (oddPrimorial 9) 4)

theorem upper_11_138 : Upper (oddPrimorial 11) 138 60 :=
  upper_step 10 31 138 60 0
    (by decide) prime_10 upper_10_138 (lower_trivial (oddPrimorial 10) 4)

theorem upper_12_138 : Upper (oddPrimorial 12) 138 60 :=
  upper_step 11 37 138 60 0
    (by decide) prime_11 upper_11_138 (lower_trivial (oddPrimorial 11) 3)

theorem upper_13_138 : Upper (oddPrimorial 13) 138 60 :=
  upper_step 12 41 138 60 0
    (by decide) prime_12 upper_12_138 (lower_trivial (oddPrimorial 12) 3)

theorem upper_14_138 : Upper (oddPrimorial 14) 138 60 :=
  upper_step 13 43 138 60 0
    (by decide) prime_13 upper_13_138 (lower_trivial (oddPrimorial 13) 3)

theorem upper_15_138 : Upper (oddPrimorial 15) 138 60 :=
  upper_step 14 47 138 60 0
    (by decide) prime_14 upper_14_138 (lower_trivial (oddPrimorial 14) 2)

theorem upper_16_138 : Upper (oddPrimorial 16) 138 60 :=
  upper_step 15 53 138 60 0
    (by decide) prime_15 upper_15_138 (lower_trivial (oddPrimorial 15) 2)

theorem upper_17_138 : Upper (oddPrimorial 17) 138 60 :=
  upper_step 16 59 138 60 0
    (by decide) prime_16 upper_16_138 (lower_trivial (oddPrimorial 16) 2)

theorem upper_18_138 : Upper (oddPrimorial 18) 138 60 :=
  upper_step 17 61 138 60 0
    (by decide) prime_17 upper_17_138 (lower_trivial (oddPrimorial 17) 2)

theorem upper_19_138 : Upper (oddPrimorial 19) 138 60 :=
  upper_step 18 67 138 60 0
    (by decide) prime_18 upper_18_138 (lower_trivial (oddPrimorial 18) 2)

theorem upper_20_138 : Upper (oddPrimorial 20) 138 60 :=
  upper_step 19 71 138 60 0
    (by decide) prime_19 upper_19_138 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_138 : Upper (oddPrimorial 21) 138 60 :=
  upper_step 20 73 138 60 0
    (by decide) prime_20 upper_20_138 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_138 : Upper (oddPrimorial 22) 138 60 :=
  upper_step 21 79 138 60 0
    (by decide) prime_21 upper_21_138 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_138 : Upper (oddPrimorial 23) 138 60 :=
  upper_step 22 83 138 60 0
    (by decide) prime_22 upper_22_138 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_138 : Upper (oddPrimorial 24) 138 60 :=
  upper_step 23 89 138 60 0
    (by decide) prime_23 upper_23_138 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_138 : Upper (oddPrimorial 25) 138 60 :=
  upper_step 24 97 138 60 0
    (by decide) prime_24 upper_24_138 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_138 : Upper (oddPrimorial 26) 138 60 :=
  upper_step 25 101 138 60 0
    (by decide) prime_25 upper_25_138 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_138 : Upper (oddPrimorial 27) 138 60 :=
  upper_step 26 103 138 60 0
    (by decide) prime_26 upper_26_138 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_138 : Upper (oddPrimorial 28) 138 60 :=
  upper_step 27 107 138 60 0
    (by decide) prime_27 upper_27_138 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_138 : Upper (oddPrimorial 29) 138 60 :=
  upper_step 28 109 138 60 0
    (by decide) prime_28 upper_28_138 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_138 : Upper (oddPrimorial 30) 138 60 :=
  upper_step 29 113 138 60 0
    (by decide) prime_29 upper_29_138 (lower_trivial (oddPrimorial 29) 1)

theorem upper_31_138 : Upper (oddPrimorial 31) 138 60 :=
  upper_step 30 127 138 60 0
    (by decide) prime_30 upper_30_138 (lower_trivial (oddPrimorial 30) 1)

theorem upper_32_138 : Upper (oddPrimorial 32) 138 60 :=
  upper_step 31 131 138 60 0
    (by decide) prime_31 upper_31_138 (lower_trivial (oddPrimorial 31) 1)

theorem upper_33_138 : Upper (oddPrimorial 33) 138 60 :=
  upper_step 32 137 138 60 0
    (by decide) prime_32 upper_32_138 (lower_trivial (oddPrimorial 32) 1)

theorem lower_4_153 : Lower (oddPrimorial 4) 153 69 :=
  lower_base 153 21 wheel_lower_48

theorem lower_5_153 : Lower (oddPrimorial 5) 153 61 :=
  lower_step 4 11 153 69 8
    (by decide) prime_4 lower_4_153 upper_4_14

theorem lower_6_153 : Lower (oddPrimorial 6) 153 54 :=
  lower_step 5 13 153 61 7
    (by decide) prime_5 lower_5_153 upper_5_12

theorem lower_7_153 : Lower (oddPrimorial 7) 153 48 :=
  lower_step 6 17 153 54 6
    (by decide) prime_6 lower_6_153 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_9)

theorem lower_8_153 : Lower (oddPrimorial 8) 153 42 :=
  lower_step 7 19 153 48 6
    (by decide) prime_7 lower_7_153 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_9)

theorem lower_9_153 : Lower (oddPrimorial 9) 153 37 :=
  lower_step 8 23 153 42 5
    (by decide) prime_8 lower_8_153 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_7)

theorem lower_10_153 : Lower (oddPrimorial 10) 153 33 :=
  lower_step 9 29 153 37 4
    (by decide) prime_9 lower_9_153 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_6)

theorem lower_4_208 : Lower (oddPrimorial 4) 208 94 :=
  lower_base 208 46 wheel_lower_103

theorem lower_5_208 : Lower (oddPrimorial 5) 208 83 :=
  lower_step 4 11 208 94 11
    (by decide) prime_4 lower_4_208 upper_4_19

theorem lower_6_208 : Lower (oddPrimorial 6) 208 74 :=
  lower_step 5 13 208 83 9
    (by decide) prime_5 lower_5_208 upper_5_16

theorem lower_7_208 : Lower (oddPrimorial 7) 208 67 :=
  lower_step 6 17 208 74 7
    (by decide) prime_6 lower_6_208 upper_6_13

theorem lower_8_208 : Lower (oddPrimorial 8) 208 60 :=
  lower_step 7 19 208 67 7
    (by decide) prime_7 lower_7_208 (upper_divisor_mono (oddPrimorial_dvd (show 5 ≤ 7 by decide)) upper_5_11)

theorem lower_9_208 : Lower (oddPrimorial 9) 208 54 :=
  lower_step 8 23 208 60 6
    (by decide) prime_8 lower_8_208 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_10)

theorem lower_4_313 : Lower (oddPrimorial 4) 313 142 :=
  lower_base 313 46 wheel_lower_103

theorem lower_5_313 : Lower (oddPrimorial 5) 313 127 :=
  lower_step 4 11 313 142 15
    (by decide) prime_4 lower_4_313 upper_4_29

theorem lower_6_313 : Lower (oddPrimorial 6) 313 114 :=
  lower_step 5 13 313 127 13
    (by decide) prime_5 lower_5_313 upper_5_25

theorem lower_7_313 : Lower (oddPrimorial 7) 313 103 :=
  lower_step 6 17 313 114 11
    (by decide) prime_6 lower_6_313 upper_6_19

theorem lower_8_313 : Lower (oddPrimorial 8) 313 93 :=
  lower_step 7 19 313 103 10
    (by decide) prime_7 lower_7_313 upper_7_17

theorem lower_4_405 : Lower (oddPrimorial 4) 405 184 :=
  lower_base 405 40 wheel_lower_90

theorem lower_5_405 : Lower (oddPrimorial 5) 405 165 :=
  lower_step 4 11 405 184 19
    (by decide) prime_4 lower_4_405 upper_4_37

theorem lower_6_405 : Lower (oddPrimorial 6) 405 148 :=
  lower_step 5 13 405 165 17
    (by decide) prime_5 lower_5_405 upper_5_32

theorem lower_7_405 : Lower (oddPrimorial 7) 405 136 :=
  lower_step 6 17 405 148 12
    (by decide) prime_6 lower_6_405 upper_6_24

theorem lower_4_287 : Lower (oddPrimorial 4) 287 130 :=
  lower_base 287 34 wheel_lower_77

theorem lower_5_287 : Lower (oddPrimorial 5) 287 116 :=
  lower_step 4 11 287 130 14
    (by decide) prime_4 lower_4_287 upper_4_27

theorem lower_6_287 : Lower (oddPrimorial 6) 287 104 :=
  lower_step 5 13 287 116 12
    (by decide) prime_5 lower_5_287 upper_5_23

theorem lower_7_287 : Lower (oddPrimorial 7) 287 94 :=
  lower_step 6 17 287 104 10
    (by decide) prime_6 lower_6_287 upper_6_17

theorem lower_4_161 : Lower (oddPrimorial 4) 161 72 :=
  lower_base 161 24 wheel_lower_56

theorem lower_5_161 : Lower (oddPrimorial 5) 161 64 :=
  lower_step 4 11 161 72 8
    (by decide) prime_4 lower_4_161 upper_4_15

theorem lower_6_161 : Lower (oddPrimorial 6) 161 57 :=
  lower_step 5 13 161 64 7
    (by decide) prime_5 lower_5_161 upper_5_13

theorem lower_7_161 : Lower (oddPrimorial 7) 161 51 :=
  lower_step 6 17 161 57 6
    (by decide) prime_6 lower_6_161 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_10)

theorem lower_4_453 : Lower (oddPrimorial 4) 453 206 :=
  lower_base 453 14 wheel_lower_33

theorem lower_5_453 : Lower (oddPrimorial 5) 453 186 :=
  lower_step 4 11 453 206 20
    (by decide) prime_4 lower_4_453 upper_4_42

theorem lower_6_453 : Lower (oddPrimorial 6) 453 168 :=
  lower_step 5 13 453 186 18
    (by decide) prime_5 lower_5_453 upper_5_35

theorem lower_4_279 : Lower (oddPrimorial 4) 279 126 :=
  lower_base 279 30 wheel_lower_69

theorem lower_5_279 : Lower (oddPrimorial 5) 279 112 :=
  lower_step 4 11 279 126 14
    (by decide) prime_4 lower_4_279 upper_4_26

theorem lower_6_279 : Lower (oddPrimorial 6) 279 100 :=
  lower_step 5 13 279 112 12
    (by decide) prime_5 lower_5_279 upper_5_22

theorem lower_4_127 : Lower (oddPrimorial 4) 127 57 :=
  lower_base 127 9 wheel_lower_22

theorem lower_5_127 : Lower (oddPrimorial 5) 127 50 :=
  lower_step 4 11 127 57 7
    (by decide) prime_4 lower_4_127 upper_4_12

theorem lower_6_127 : Lower (oddPrimorial 6) 127 44 :=
  lower_step 5 13 127 50 6
    (by decide) prime_5 lower_5_127 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_10)

theorem lower_4_464 : Lower (oddPrimorial 4) 464 210 :=
  lower_base 464 18 wheel_lower_44

theorem lower_5_464 : Lower (oddPrimorial 5) 464 189 :=
  lower_step 4 11 464 210 21
    (by decide) prime_4 lower_4_464 upper_4_43

theorem lower_4_282 : Lower (oddPrimorial 4) 282 127 :=
  lower_base 282 31 wheel_lower_72

theorem lower_5_282 : Lower (oddPrimorial 5) 282 113 :=
  lower_step 4 11 282 127 14
    (by decide) prime_4 lower_4_282 upper_4_26

theorem lower_4_177 : Lower (oddPrimorial 4) 177 79 :=
  lower_base 177 31 wheel_lower_72

theorem lower_5_177 : Lower (oddPrimorial 5) 177 69 :=
  lower_step 4 11 177 79 10
    (by decide) prime_4 lower_4_177 upper_4_17

theorem lower_4_700 : Lower (oddPrimorial 4) 700 318 :=
  lower_base 700 30 wheel_lower_70

theorem lower_4_472 : Lower (oddPrimorial 4) 472 214 :=
  lower_base 472 22 wheel_lower_52

theorem lower_4_286 : Lower (oddPrimorial 4) 286 129 :=
  lower_base 286 33 wheel_lower_76

theorem lower_4_197 : Lower (oddPrimorial 4) 197 89 :=
  lower_base 197 41 wheel_lower_92

end JacobsthalH612
