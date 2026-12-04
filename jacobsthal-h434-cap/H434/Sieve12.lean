import H434.Sieve11


namespace JacobsthalH434
open JacobsthalFormal

theorem upper_33_226 : Upper (oddPrimorial 33) 226 91 :=
  upper_step 32 137 226 91 0
    (by decide) prime_32 upper_32_226 lower_32_1

theorem upper_34_226 : Upper (oddPrimorial 34) 226 91 :=
  upper_step 33 139 226 91 0
    (by decide) prime_33 upper_33_226 lower_33_1

theorem upper_35_226 : Upper (oddPrimorial 35) 226 91 :=
  upper_step 34 149 226 91 0
    (by decide) prime_34 upper_34_226 lower_34_1

theorem upper_36_226 : Upper (oddPrimorial 36) 226 91 :=
  upper_step 35 151 226 91 0
    (by decide) prime_35 upper_35_226 lower_35_1

theorem upper_37_226 : Upper (oddPrimorial 37) 226 91 :=
  upper_step 36 157 226 91 0
    (by decide) prime_36 upper_36_226 lower_36_1

theorem upper_38_226 : Upper (oddPrimorial 38) 226 91 :=
  upper_step 37 163 226 91 0
    (by decide) prime_37 upper_37_226 lower_37_1

theorem upper_39_226 : Upper (oddPrimorial 39) 226 91 :=
  upper_step 38 167 226 91 0
    (by decide) prime_38 upper_38_226 lower_38_1

theorem upper_40_226 : Upper (oddPrimorial 40) 226 91 :=
  upper_step 39 173 226 91 0
    (by decide) prime_39 upper_39_226 lower_39_1

theorem upper_41_226 : Upper (oddPrimorial 41) 226 91 :=
  upper_step 40 179 226 91 0
    (by decide) prime_40 upper_40_226 lower_40_1

theorem upper_42_226 : Upper (oddPrimorial 42) 226 91 :=
  upper_step 41 181 226 91 0
    (by decide) prime_41 upper_41_226 lower_41_1

theorem upper_43_226 : Upper (oddPrimorial 43) 226 91 :=
  upper_step 42 191 226 91 0
    (by decide) prime_42 upper_42_226 lower_42_1

theorem upper_44_226 : Upper (oddPrimorial 44) 226 91 :=
  upper_step 43 193 226 91 0
    (by decide) prime_43 upper_43_226 lower_43_1

theorem upper_45_226 : Upper (oddPrimorial 45) 226 91 :=
  upper_step 44 197 226 91 0
    (by decide) prime_44 upper_44_226 lower_44_1

theorem upper_46_226 : Upper (oddPrimorial 46) 226 91 :=
  upper_step 45 199 226 91 0
    (by decide) prime_45 upper_45_226 lower_45_1

theorem upper_47_226 : Upper (oddPrimorial 47) 226 91 :=
  upper_step 46 211 226 91 0
    (by decide) prime_46 upper_46_226 lower_46_1

theorem upper_48_226 : Upper (oddPrimorial 48) 226 91 :=
  upper_step 47 223 226 91 0
    (by decide) prime_47 upper_47_226 lower_47_1

theorem upper_75_226 : Upper (oddPrimorial 75) 226 91 :=
  upper_divisor_mono (oddPrimorial_dvd (show 48 ≤ 75 by decide)) upper_48_226

theorem lower_76_86553 : Lower (oddPrimorial 76) 86553 11351 :=
  lower_step 75 383 86553 11442 91
    (by decide) prime_75 lower_75_86553 upper_75_226

theorem upper_6_223 : Upper (oddPrimorial 6) 223 91 :=
  upper_base 223 91 wheel_upper_223

theorem upper_7_223 : Upper (oddPrimorial 7) 223 89 :=
  upper_step 6 17 223 91 2
    (by decide) prime_6 upper_6_223 lower_6_13

theorem upper_8_223 : Upper (oddPrimorial 8) 223 89 :=
  upper_step 7 19 223 89 0
    (by decide) prime_7 upper_7_223 lower_7_11

theorem upper_9_223 : Upper (oddPrimorial 9) 223 89 :=
  upper_step 8 23 223 89 0
    (by decide) prime_8 upper_8_223 lower_8_9

theorem upper_10_223 : Upper (oddPrimorial 10) 223 89 :=
  upper_step 9 29 223 89 0
    (by decide) prime_9 upper_9_223 lower_9_7

theorem upper_11_223 : Upper (oddPrimorial 11) 223 89 :=
  upper_step 10 31 223 89 0
    (by decide) prime_10 upper_10_223 lower_10_7

theorem upper_12_223 : Upper (oddPrimorial 12) 223 89 :=
  upper_step 11 37 223 89 0
    (by decide) prime_11 upper_11_223 lower_11_6

theorem upper_13_223 : Upper (oddPrimorial 13) 223 89 :=
  upper_step 12 41 223 89 0
    (by decide) prime_12 upper_12_223 lower_12_5

theorem upper_14_223 : Upper (oddPrimorial 14) 223 89 :=
  upper_step 13 43 223 89 0
    (by decide) prime_13 upper_13_223 lower_13_5

theorem upper_15_223 : Upper (oddPrimorial 15) 223 89 :=
  upper_step 14 47 223 89 0
    (by decide) prime_14 upper_14_223 lower_14_4

theorem upper_16_223 : Upper (oddPrimorial 16) 223 89 :=
  upper_step 15 53 223 89 0
    (by decide) prime_15 upper_15_223 lower_15_4

theorem upper_17_223 : Upper (oddPrimorial 17) 223 89 :=
  upper_step 16 59 223 89 0
    (by decide) prime_16 upper_16_223 lower_16_3

theorem upper_18_223 : Upper (oddPrimorial 18) 223 89 :=
  upper_step 17 61 223 89 0
    (by decide) prime_17 upper_17_223 lower_17_3

theorem upper_19_223 : Upper (oddPrimorial 19) 223 89 :=
  upper_step 18 67 223 89 0
    (by decide) prime_18 upper_18_223 lower_18_3

theorem upper_20_223 : Upper (oddPrimorial 20) 223 89 :=
  upper_step 19 71 223 89 0
    (by decide) prime_19 upper_19_223 lower_19_3

theorem upper_21_223 : Upper (oddPrimorial 21) 223 89 :=
  upper_step 20 73 223 89 0
    (by decide) prime_20 upper_20_223 lower_20_3

theorem upper_22_223 : Upper (oddPrimorial 22) 223 89 :=
  upper_step 21 79 223 89 0
    (by decide) prime_21 upper_21_223 lower_21_2

theorem upper_23_223 : Upper (oddPrimorial 23) 223 89 :=
  upper_step 22 83 223 89 0
    (by decide) prime_22 upper_22_223 lower_22_2

theorem upper_24_223 : Upper (oddPrimorial 24) 223 89 :=
  upper_step 23 89 223 89 0
    (by decide) prime_23 upper_23_223 lower_23_2

theorem upper_25_223 : Upper (oddPrimorial 25) 223 89 :=
  upper_step 24 97 223 89 0
    (by decide) prime_24 upper_24_223 lower_24_2

theorem upper_26_223 : Upper (oddPrimorial 26) 223 89 :=
  upper_step 25 101 223 89 0
    (by decide) prime_25 upper_25_223 lower_25_2

theorem upper_27_223 : Upper (oddPrimorial 27) 223 89 :=
  upper_step 26 103 223 89 0
    (by decide) prime_26 upper_26_223 lower_26_2

theorem upper_28_223 : Upper (oddPrimorial 28) 223 89 :=
  upper_step 27 107 223 89 0
    (by decide) prime_27 upper_27_223 lower_27_2

theorem upper_29_223 : Upper (oddPrimorial 29) 223 89 :=
  upper_step 28 109 223 89 0
    (by decide) prime_28 upper_28_223 lower_28_2

theorem lower_29_1 : Lower (oddPrimorial 29) 1 0 :=
  lower_trivial _ _

theorem upper_30_223 : Upper (oddPrimorial 30) 223 89 :=
  upper_step 29 113 223 89 0
    (by decide) prime_29 upper_29_223 lower_29_1

theorem upper_31_223 : Upper (oddPrimorial 31) 223 89 :=
  upper_step 30 127 223 89 0
    (by decide) prime_30 upper_30_223 lower_30_1

theorem upper_32_223 : Upper (oddPrimorial 32) 223 89 :=
  upper_step 31 131 223 89 0
    (by decide) prime_31 upper_31_223 lower_31_1

theorem upper_33_223 : Upper (oddPrimorial 33) 223 89 :=
  upper_step 32 137 223 89 0
    (by decide) prime_32 upper_32_223 lower_32_1

theorem upper_34_223 : Upper (oddPrimorial 34) 223 89 :=
  upper_step 33 139 223 89 0
    (by decide) prime_33 upper_33_223 lower_33_1

theorem upper_35_223 : Upper (oddPrimorial 35) 223 89 :=
  upper_step 34 149 223 89 0
    (by decide) prime_34 upper_34_223 lower_34_1

theorem upper_36_223 : Upper (oddPrimorial 36) 223 89 :=
  upper_step 35 151 223 89 0
    (by decide) prime_35 upper_35_223 lower_35_1

theorem upper_37_223 : Upper (oddPrimorial 37) 223 89 :=
  upper_step 36 157 223 89 0
    (by decide) prime_36 upper_36_223 lower_36_1

theorem upper_38_223 : Upper (oddPrimorial 38) 223 89 :=
  upper_step 37 163 223 89 0
    (by decide) prime_37 upper_37_223 lower_37_1

theorem upper_39_223 : Upper (oddPrimorial 39) 223 89 :=
  upper_step 38 167 223 89 0
    (by decide) prime_38 upper_38_223 lower_38_1

theorem upper_40_223 : Upper (oddPrimorial 40) 223 89 :=
  upper_step 39 173 223 89 0
    (by decide) prime_39 upper_39_223 lower_39_1

theorem upper_41_223 : Upper (oddPrimorial 41) 223 89 :=
  upper_step 40 179 223 89 0
    (by decide) prime_40 upper_40_223 lower_40_1

theorem upper_42_223 : Upper (oddPrimorial 42) 223 89 :=
  upper_step 41 181 223 89 0
    (by decide) prime_41 upper_41_223 lower_41_1

theorem upper_43_223 : Upper (oddPrimorial 43) 223 89 :=
  upper_step 42 191 223 89 0
    (by decide) prime_42 upper_42_223 lower_42_1

theorem upper_44_223 : Upper (oddPrimorial 44) 223 89 :=
  upper_step 43 193 223 89 0
    (by decide) prime_43 upper_43_223 lower_43_1

theorem upper_45_223 : Upper (oddPrimorial 45) 223 89 :=
  upper_step 44 197 223 89 0
    (by decide) prime_44 upper_44_223 lower_44_1

theorem upper_46_223 : Upper (oddPrimorial 46) 223 89 :=
  upper_step 45 199 223 89 0
    (by decide) prime_45 upper_45_223 lower_45_1

theorem upper_47_223 : Upper (oddPrimorial 47) 223 89 :=
  upper_step 46 211 223 89 0
    (by decide) prime_46 upper_46_223 lower_46_1

theorem upper_48_223 : Upper (oddPrimorial 48) 223 89 :=
  upper_step 47 223 223 89 0
    (by decide) prime_47 upper_47_223 lower_47_1

theorem upper_76_223 : Upper (oddPrimorial 76) 223 89 :=
  upper_divisor_mono (oddPrimorial_dvd (show 48 ≤ 76 by decide)) upper_48_223

theorem lower_77_86553 : Lower (oddPrimorial 77) 86553 11262 :=
  lower_step 76 389 86553 11351 89
    (by decide) prime_76 lower_76_86553 upper_76_223

theorem upper_6_219 : Upper (oddPrimorial 6) 219 88 :=
  upper_base 219 88 wheel_upper_219

theorem lower_6_12 : Lower (oddPrimorial 6) 12 1 :=
  lower_base 12 1 wheel_lower_12

theorem upper_7_219 : Upper (oddPrimorial 7) 219 87 :=
  upper_step 6 17 219 88 1
    (by decide) prime_6 upper_6_219 lower_6_12

theorem upper_8_219 : Upper (oddPrimorial 8) 219 87 :=
  upper_step 7 19 219 87 0
    (by decide) prime_7 upper_7_219 lower_7_11

theorem upper_9_219 : Upper (oddPrimorial 9) 219 87 :=
  upper_step 8 23 219 87 0
    (by decide) prime_8 upper_8_219 lower_8_9

theorem upper_10_219 : Upper (oddPrimorial 10) 219 87 :=
  upper_step 9 29 219 87 0
    (by decide) prime_9 upper_9_219 lower_9_7

theorem upper_11_219 : Upper (oddPrimorial 11) 219 87 :=
  upper_step 10 31 219 87 0
    (by decide) prime_10 upper_10_219 lower_10_7

theorem lower_11_5 : Lower (oddPrimorial 11) 5 0 :=
  lower_trivial _ _

theorem upper_12_219 : Upper (oddPrimorial 12) 219 87 :=
  upper_step 11 37 219 87 0
    (by decide) prime_11 upper_11_219 lower_11_5

theorem upper_13_219 : Upper (oddPrimorial 13) 219 87 :=
  upper_step 12 41 219 87 0
    (by decide) prime_12 upper_12_219 lower_12_5

theorem upper_14_219 : Upper (oddPrimorial 14) 219 87 :=
  upper_step 13 43 219 87 0
    (by decide) prime_13 upper_13_219 lower_13_5

theorem upper_15_219 : Upper (oddPrimorial 15) 219 87 :=
  upper_step 14 47 219 87 0
    (by decide) prime_14 upper_14_219 lower_14_4

theorem upper_16_219 : Upper (oddPrimorial 16) 219 87 :=
  upper_step 15 53 219 87 0
    (by decide) prime_15 upper_15_219 lower_15_4

theorem upper_17_219 : Upper (oddPrimorial 17) 219 87 :=
  upper_step 16 59 219 87 0
    (by decide) prime_16 upper_16_219 lower_16_3

theorem upper_18_219 : Upper (oddPrimorial 18) 219 87 :=
  upper_step 17 61 219 87 0
    (by decide) prime_17 upper_17_219 lower_17_3

theorem upper_19_219 : Upper (oddPrimorial 19) 219 87 :=
  upper_step 18 67 219 87 0
    (by decide) prime_18 upper_18_219 lower_18_3

theorem upper_20_219 : Upper (oddPrimorial 20) 219 87 :=
  upper_step 19 71 219 87 0
    (by decide) prime_19 upper_19_219 lower_19_3

theorem upper_21_219 : Upper (oddPrimorial 21) 219 87 :=
  upper_step 20 73 219 87 0
    (by decide) prime_20 upper_20_219 lower_20_3

theorem upper_22_219 : Upper (oddPrimorial 22) 219 87 :=
  upper_step 21 79 219 87 0
    (by decide) prime_21 upper_21_219 lower_21_2

theorem upper_23_219 : Upper (oddPrimorial 23) 219 87 :=
  upper_step 22 83 219 87 0
    (by decide) prime_22 upper_22_219 lower_22_2

theorem upper_24_219 : Upper (oddPrimorial 24) 219 87 :=
  upper_step 23 89 219 87 0
    (by decide) prime_23 upper_23_219 lower_23_2

theorem upper_25_219 : Upper (oddPrimorial 25) 219 87 :=
  upper_step 24 97 219 87 0
    (by decide) prime_24 upper_24_219 lower_24_2

theorem upper_26_219 : Upper (oddPrimorial 26) 219 87 :=
  upper_step 25 101 219 87 0
    (by decide) prime_25 upper_25_219 lower_25_2

theorem upper_27_219 : Upper (oddPrimorial 27) 219 87 :=
  upper_step 26 103 219 87 0
    (by decide) prime_26 upper_26_219 lower_26_2

theorem upper_28_219 : Upper (oddPrimorial 28) 219 87 :=
  upper_step 27 107 219 87 0
    (by decide) prime_27 upper_27_219 lower_27_2

theorem upper_29_219 : Upper (oddPrimorial 29) 219 87 :=
  upper_step 28 109 219 87 0
    (by decide) prime_28 upper_28_219 lower_28_2

theorem upper_30_219 : Upper (oddPrimorial 30) 219 87 :=
  upper_step 29 113 219 87 0
    (by decide) prime_29 upper_29_219 lower_29_1

theorem upper_31_219 : Upper (oddPrimorial 31) 219 87 :=
  upper_step 30 127 219 87 0
    (by decide) prime_30 upper_30_219 lower_30_1

theorem upper_32_219 : Upper (oddPrimorial 32) 219 87 :=
  upper_step 31 131 219 87 0
    (by decide) prime_31 upper_31_219 lower_31_1

theorem upper_33_219 : Upper (oddPrimorial 33) 219 87 :=
  upper_step 32 137 219 87 0
    (by decide) prime_32 upper_32_219 lower_32_1

theorem upper_34_219 : Upper (oddPrimorial 34) 219 87 :=
  upper_step 33 139 219 87 0
    (by decide) prime_33 upper_33_219 lower_33_1

theorem upper_35_219 : Upper (oddPrimorial 35) 219 87 :=
  upper_step 34 149 219 87 0
    (by decide) prime_34 upper_34_219 lower_34_1

theorem upper_36_219 : Upper (oddPrimorial 36) 219 87 :=
  upper_step 35 151 219 87 0
    (by decide) prime_35 upper_35_219 lower_35_1

theorem upper_37_219 : Upper (oddPrimorial 37) 219 87 :=
  upper_step 36 157 219 87 0
    (by decide) prime_36 upper_36_219 lower_36_1

theorem upper_38_219 : Upper (oddPrimorial 38) 219 87 :=
  upper_step 37 163 219 87 0
    (by decide) prime_37 upper_37_219 lower_37_1

theorem upper_39_219 : Upper (oddPrimorial 39) 219 87 :=
  upper_step 38 167 219 87 0
    (by decide) prime_38 upper_38_219 lower_38_1

theorem upper_40_219 : Upper (oddPrimorial 40) 219 87 :=
  upper_step 39 173 219 87 0
    (by decide) prime_39 upper_39_219 lower_39_1

theorem upper_41_219 : Upper (oddPrimorial 41) 219 87 :=
  upper_step 40 179 219 87 0
    (by decide) prime_40 upper_40_219 lower_40_1

theorem upper_42_219 : Upper (oddPrimorial 42) 219 87 :=
  upper_step 41 181 219 87 0
    (by decide) prime_41 upper_41_219 lower_41_1

theorem upper_43_219 : Upper (oddPrimorial 43) 219 87 :=
  upper_step 42 191 219 87 0
    (by decide) prime_42 upper_42_219 lower_42_1

theorem upper_44_219 : Upper (oddPrimorial 44) 219 87 :=
  upper_step 43 193 219 87 0
    (by decide) prime_43 upper_43_219 lower_43_1

theorem upper_45_219 : Upper (oddPrimorial 45) 219 87 :=
  upper_step 44 197 219 87 0
    (by decide) prime_44 upper_44_219 lower_44_1

theorem upper_46_219 : Upper (oddPrimorial 46) 219 87 :=
  upper_step 45 199 219 87 0
    (by decide) prime_45 upper_45_219 lower_45_1

theorem upper_47_219 : Upper (oddPrimorial 47) 219 87 :=
  upper_step 46 211 219 87 0
    (by decide) prime_46 upper_46_219 lower_46_1

theorem upper_77_219 : Upper (oddPrimorial 77) 219 87 :=
  upper_divisor_mono (oddPrimorial_dvd (show 47 ≤ 77 by decide)) upper_47_219

theorem lower_78_86553 : Lower (oddPrimorial 78) 86553 11175 :=
  lower_step 77 397 86553 11262 87
    (by decide) prime_77 lower_77_86553 upper_77_219

theorem upper_6_216 : Upper (oddPrimorial 6) 216 87 :=
  upper_base 216 87 wheel_upper_216

theorem upper_7_216 : Upper (oddPrimorial 7) 216 86 :=
  upper_step 6 17 216 87 1
    (by decide) prime_6 upper_6_216 lower_6_12

theorem upper_8_216 : Upper (oddPrimorial 8) 216 86 :=
  upper_step 7 19 216 86 0
    (by decide) prime_7 upper_7_216 lower_7_11

theorem upper_9_216 : Upper (oddPrimorial 9) 216 86 :=
  upper_step 8 23 216 86 0
    (by decide) prime_8 upper_8_216 lower_8_9

theorem upper_10_216 : Upper (oddPrimorial 10) 216 86 :=
  upper_step 9 29 216 86 0
    (by decide) prime_9 upper_9_216 lower_9_7

theorem lower_10_6 : Lower (oddPrimorial 10) 6 0 :=
  lower_trivial _ _

theorem upper_11_216 : Upper (oddPrimorial 11) 216 86 :=
  upper_step 10 31 216 86 0
    (by decide) prime_10 upper_10_216 lower_10_6

theorem upper_12_216 : Upper (oddPrimorial 12) 216 86 :=
  upper_step 11 37 216 86 0
    (by decide) prime_11 upper_11_216 lower_11_5

theorem upper_13_216 : Upper (oddPrimorial 13) 216 86 :=
  upper_step 12 41 216 86 0
    (by decide) prime_12 upper_12_216 lower_12_5

theorem upper_14_216 : Upper (oddPrimorial 14) 216 86 :=
  upper_step 13 43 216 86 0
    (by decide) prime_13 upper_13_216 lower_13_5

theorem upper_15_216 : Upper (oddPrimorial 15) 216 86 :=
  upper_step 14 47 216 86 0
    (by decide) prime_14 upper_14_216 lower_14_4

theorem upper_16_216 : Upper (oddPrimorial 16) 216 86 :=
  upper_step 15 53 216 86 0
    (by decide) prime_15 upper_15_216 lower_15_4

theorem upper_17_216 : Upper (oddPrimorial 17) 216 86 :=
  upper_step 16 59 216 86 0
    (by decide) prime_16 upper_16_216 lower_16_3

theorem upper_18_216 : Upper (oddPrimorial 18) 216 86 :=
  upper_step 17 61 216 86 0
    (by decide) prime_17 upper_17_216 lower_17_3

theorem upper_19_216 : Upper (oddPrimorial 19) 216 86 :=
  upper_step 18 67 216 86 0
    (by decide) prime_18 upper_18_216 lower_18_3

theorem upper_20_216 : Upper (oddPrimorial 20) 216 86 :=
  upper_step 19 71 216 86 0
    (by decide) prime_19 upper_19_216 lower_19_3

theorem lower_20_2 : Lower (oddPrimorial 20) 2 0 :=
  lower_trivial _ _

theorem upper_21_216 : Upper (oddPrimorial 21) 216 86 :=
  upper_step 20 73 216 86 0
    (by decide) prime_20 upper_20_216 lower_20_2

theorem upper_22_216 : Upper (oddPrimorial 22) 216 86 :=
  upper_step 21 79 216 86 0
    (by decide) prime_21 upper_21_216 lower_21_2

theorem upper_23_216 : Upper (oddPrimorial 23) 216 86 :=
  upper_step 22 83 216 86 0
    (by decide) prime_22 upper_22_216 lower_22_2

theorem upper_24_216 : Upper (oddPrimorial 24) 216 86 :=
  upper_step 23 89 216 86 0
    (by decide) prime_23 upper_23_216 lower_23_2

theorem upper_25_216 : Upper (oddPrimorial 25) 216 86 :=
  upper_step 24 97 216 86 0
    (by decide) prime_24 upper_24_216 lower_24_2

theorem upper_26_216 : Upper (oddPrimorial 26) 216 86 :=
  upper_step 25 101 216 86 0
    (by decide) prime_25 upper_25_216 lower_25_2

theorem upper_27_216 : Upper (oddPrimorial 27) 216 86 :=
  upper_step 26 103 216 86 0
    (by decide) prime_26 upper_26_216 lower_26_2

theorem upper_28_216 : Upper (oddPrimorial 28) 216 86 :=
  upper_step 27 107 216 86 0
    (by decide) prime_27 upper_27_216 lower_27_2

theorem lower_28_1 : Lower (oddPrimorial 28) 1 0 :=
  lower_trivial _ _

theorem upper_29_216 : Upper (oddPrimorial 29) 216 86 :=
  upper_step 28 109 216 86 0
    (by decide) prime_28 upper_28_216 lower_28_1

theorem upper_30_216 : Upper (oddPrimorial 30) 216 86 :=
  upper_step 29 113 216 86 0
    (by decide) prime_29 upper_29_216 lower_29_1

theorem upper_31_216 : Upper (oddPrimorial 31) 216 86 :=
  upper_step 30 127 216 86 0
    (by decide) prime_30 upper_30_216 lower_30_1

theorem upper_32_216 : Upper (oddPrimorial 32) 216 86 :=
  upper_step 31 131 216 86 0
    (by decide) prime_31 upper_31_216 lower_31_1

theorem upper_33_216 : Upper (oddPrimorial 33) 216 86 :=
  upper_step 32 137 216 86 0
    (by decide) prime_32 upper_32_216 lower_32_1

theorem upper_34_216 : Upper (oddPrimorial 34) 216 86 :=
  upper_step 33 139 216 86 0
    (by decide) prime_33 upper_33_216 lower_33_1

theorem upper_35_216 : Upper (oddPrimorial 35) 216 86 :=
  upper_step 34 149 216 86 0
    (by decide) prime_34 upper_34_216 lower_34_1

theorem upper_36_216 : Upper (oddPrimorial 36) 216 86 :=
  upper_step 35 151 216 86 0
    (by decide) prime_35 upper_35_216 lower_35_1

theorem upper_37_216 : Upper (oddPrimorial 37) 216 86 :=
  upper_step 36 157 216 86 0
    (by decide) prime_36 upper_36_216 lower_36_1

theorem upper_38_216 : Upper (oddPrimorial 38) 216 86 :=
  upper_step 37 163 216 86 0
    (by decide) prime_37 upper_37_216 lower_37_1

theorem upper_39_216 : Upper (oddPrimorial 39) 216 86 :=
  upper_step 38 167 216 86 0
    (by decide) prime_38 upper_38_216 lower_38_1

theorem upper_40_216 : Upper (oddPrimorial 40) 216 86 :=
  upper_step 39 173 216 86 0
    (by decide) prime_39 upper_39_216 lower_39_1

theorem upper_41_216 : Upper (oddPrimorial 41) 216 86 :=
  upper_step 40 179 216 86 0
    (by decide) prime_40 upper_40_216 lower_40_1

theorem upper_42_216 : Upper (oddPrimorial 42) 216 86 :=
  upper_step 41 181 216 86 0
    (by decide) prime_41 upper_41_216 lower_41_1

theorem upper_43_216 : Upper (oddPrimorial 43) 216 86 :=
  upper_step 42 191 216 86 0
    (by decide) prime_42 upper_42_216 lower_42_1

theorem upper_44_216 : Upper (oddPrimorial 44) 216 86 :=
  upper_step 43 193 216 86 0
    (by decide) prime_43 upper_43_216 lower_43_1

theorem upper_45_216 : Upper (oddPrimorial 45) 216 86 :=
  upper_step 44 197 216 86 0
    (by decide) prime_44 upper_44_216 lower_44_1

theorem upper_46_216 : Upper (oddPrimorial 46) 216 86 :=
  upper_step 45 199 216 86 0
    (by decide) prime_45 upper_45_216 lower_45_1

theorem upper_47_216 : Upper (oddPrimorial 47) 216 86 :=
  upper_step 46 211 216 86 0
    (by decide) prime_46 upper_46_216 lower_46_1

theorem upper_78_216 : Upper (oddPrimorial 78) 216 86 :=
  upper_divisor_mono (oddPrimorial_dvd (show 47 ≤ 78 by decide)) upper_47_216

theorem lower_79_86553 : Lower (oddPrimorial 79) 86553 11089 :=
  lower_step 78 401 86553 11175 86
    (by decide) prime_78 lower_78_86553 upper_78_216

theorem upper_6_212 : Upper (oddPrimorial 6) 212 85 :=
  upper_base 212 85 wheel_upper_212

theorem upper_7_212 : Upper (oddPrimorial 7) 212 84 :=
  upper_step 6 17 212 85 1
    (by decide) prime_6 upper_6_212 lower_6_12

theorem upper_8_212 : Upper (oddPrimorial 8) 212 84 :=
  upper_step 7 19 212 84 0
    (by decide) prime_7 upper_7_212 lower_7_11

theorem upper_9_212 : Upper (oddPrimorial 9) 212 84 :=
  upper_step 8 23 212 84 0
    (by decide) prime_8 upper_8_212 lower_8_9

theorem upper_10_212 : Upper (oddPrimorial 10) 212 84 :=
  upper_step 9 29 212 84 0
    (by decide) prime_9 upper_9_212 lower_9_7

theorem upper_11_212 : Upper (oddPrimorial 11) 212 84 :=
  upper_step 10 31 212 84 0
    (by decide) prime_10 upper_10_212 lower_10_6

theorem upper_12_212 : Upper (oddPrimorial 12) 212 84 :=
  upper_step 11 37 212 84 0
    (by decide) prime_11 upper_11_212 lower_11_5

theorem upper_13_212 : Upper (oddPrimorial 13) 212 84 :=
  upper_step 12 41 212 84 0
    (by decide) prime_12 upper_12_212 lower_12_5

theorem lower_13_4 : Lower (oddPrimorial 13) 4 0 :=
  lower_trivial _ _

theorem upper_14_212 : Upper (oddPrimorial 14) 212 84 :=
  upper_step 13 43 212 84 0
    (by decide) prime_13 upper_13_212 lower_13_4

theorem upper_15_212 : Upper (oddPrimorial 15) 212 84 :=
  upper_step 14 47 212 84 0
    (by decide) prime_14 upper_14_212 lower_14_4

theorem upper_16_212 : Upper (oddPrimorial 16) 212 84 :=
  upper_step 15 53 212 84 0
    (by decide) prime_15 upper_15_212 lower_15_4

theorem upper_17_212 : Upper (oddPrimorial 17) 212 84 :=
  upper_step 16 59 212 84 0
    (by decide) prime_16 upper_16_212 lower_16_3

theorem upper_18_212 : Upper (oddPrimorial 18) 212 84 :=
  upper_step 17 61 212 84 0
    (by decide) prime_17 upper_17_212 lower_17_3

theorem upper_19_212 : Upper (oddPrimorial 19) 212 84 :=
  upper_step 18 67 212 84 0
    (by decide) prime_18 upper_18_212 lower_18_3

theorem lower_19_2 : Lower (oddPrimorial 19) 2 0 :=
  lower_trivial _ _

theorem upper_20_212 : Upper (oddPrimorial 20) 212 84 :=
  upper_step 19 71 212 84 0
    (by decide) prime_19 upper_19_212 lower_19_2

theorem upper_21_212 : Upper (oddPrimorial 21) 212 84 :=
  upper_step 20 73 212 84 0
    (by decide) prime_20 upper_20_212 lower_20_2

theorem upper_22_212 : Upper (oddPrimorial 22) 212 84 :=
  upper_step 21 79 212 84 0
    (by decide) prime_21 upper_21_212 lower_21_2

theorem upper_23_212 : Upper (oddPrimorial 23) 212 84 :=
  upper_step 22 83 212 84 0
    (by decide) prime_22 upper_22_212 lower_22_2

theorem upper_24_212 : Upper (oddPrimorial 24) 212 84 :=
  upper_step 23 89 212 84 0
    (by decide) prime_23 upper_23_212 lower_23_2

theorem upper_25_212 : Upper (oddPrimorial 25) 212 84 :=
  upper_step 24 97 212 84 0
    (by decide) prime_24 upper_24_212 lower_24_2

theorem upper_26_212 : Upper (oddPrimorial 26) 212 84 :=
  upper_step 25 101 212 84 0
    (by decide) prime_25 upper_25_212 lower_25_2

theorem upper_27_212 : Upper (oddPrimorial 27) 212 84 :=
  upper_step 26 103 212 84 0
    (by decide) prime_26 upper_26_212 lower_26_2

theorem lower_27_1 : Lower (oddPrimorial 27) 1 0 :=
  lower_trivial _ _

theorem upper_28_212 : Upper (oddPrimorial 28) 212 84 :=
  upper_step 27 107 212 84 0
    (by decide) prime_27 upper_27_212 lower_27_1

theorem upper_29_212 : Upper (oddPrimorial 29) 212 84 :=
  upper_step 28 109 212 84 0
    (by decide) prime_28 upper_28_212 lower_28_1

theorem upper_30_212 : Upper (oddPrimorial 30) 212 84 :=
  upper_step 29 113 212 84 0
    (by decide) prime_29 upper_29_212 lower_29_1

theorem upper_31_212 : Upper (oddPrimorial 31) 212 84 :=
  upper_step 30 127 212 84 0
    (by decide) prime_30 upper_30_212 lower_30_1

theorem upper_32_212 : Upper (oddPrimorial 32) 212 84 :=
  upper_step 31 131 212 84 0
    (by decide) prime_31 upper_31_212 lower_31_1

theorem upper_33_212 : Upper (oddPrimorial 33) 212 84 :=
  upper_step 32 137 212 84 0
    (by decide) prime_32 upper_32_212 lower_32_1

theorem upper_34_212 : Upper (oddPrimorial 34) 212 84 :=
  upper_step 33 139 212 84 0
    (by decide) prime_33 upper_33_212 lower_33_1

theorem upper_35_212 : Upper (oddPrimorial 35) 212 84 :=
  upper_step 34 149 212 84 0
    (by decide) prime_34 upper_34_212 lower_34_1

theorem upper_36_212 : Upper (oddPrimorial 36) 212 84 :=
  upper_step 35 151 212 84 0
    (by decide) prime_35 upper_35_212 lower_35_1

theorem upper_37_212 : Upper (oddPrimorial 37) 212 84 :=
  upper_step 36 157 212 84 0
    (by decide) prime_36 upper_36_212 lower_36_1

theorem upper_38_212 : Upper (oddPrimorial 38) 212 84 :=
  upper_step 37 163 212 84 0
    (by decide) prime_37 upper_37_212 lower_37_1

theorem upper_39_212 : Upper (oddPrimorial 39) 212 84 :=
  upper_step 38 167 212 84 0
    (by decide) prime_38 upper_38_212 lower_38_1

theorem upper_40_212 : Upper (oddPrimorial 40) 212 84 :=
  upper_step 39 173 212 84 0
    (by decide) prime_39 upper_39_212 lower_39_1

theorem upper_41_212 : Upper (oddPrimorial 41) 212 84 :=
  upper_step 40 179 212 84 0
    (by decide) prime_40 upper_40_212 lower_40_1

theorem upper_42_212 : Upper (oddPrimorial 42) 212 84 :=
  upper_step 41 181 212 84 0
    (by decide) prime_41 upper_41_212 lower_41_1

theorem upper_43_212 : Upper (oddPrimorial 43) 212 84 :=
  upper_step 42 191 212 84 0
    (by decide) prime_42 upper_42_212 lower_42_1

theorem upper_44_212 : Upper (oddPrimorial 44) 212 84 :=
  upper_step 43 193 212 84 0
    (by decide) prime_43 upper_43_212 lower_43_1

theorem upper_45_212 : Upper (oddPrimorial 45) 212 84 :=
  upper_step 44 197 212 84 0
    (by decide) prime_44 upper_44_212 lower_44_1

theorem upper_46_212 : Upper (oddPrimorial 46) 212 84 :=
  upper_step 45 199 212 84 0
    (by decide) prime_45 upper_45_212 lower_45_1

theorem upper_47_212 : Upper (oddPrimorial 47) 212 84 :=
  upper_step 46 211 212 84 0
    (by decide) prime_46 upper_46_212 lower_46_1

theorem upper_79_212 : Upper (oddPrimorial 79) 212 84 :=
  upper_divisor_mono (oddPrimorial_dvd (show 47 ≤ 79 by decide)) upper_47_212

theorem lower_80_86553 : Lower (oddPrimorial 80) 86553 11005 :=
  lower_step 79 409 86553 11089 84
    (by decide) prime_79 lower_79_86553 upper_79_212

theorem upper_6_207 : Upper (oddPrimorial 6) 207 83 :=
  upper_base 207 83 wheel_upper_207

theorem upper_7_207 : Upper (oddPrimorial 7) 207 82 :=
  upper_step 6 17 207 83 1
    (by decide) prime_6 upper_6_207 lower_6_12

theorem lower_7_10 : Lower (oddPrimorial 7) 10 0 :=
  lower_trivial _ _

theorem upper_8_207 : Upper (oddPrimorial 8) 207 82 :=
  upper_step 7 19 207 82 0
    (by decide) prime_7 upper_7_207 lower_7_10

theorem upper_9_207 : Upper (oddPrimorial 9) 207 82 :=
  upper_step 8 23 207 82 0
    (by decide) prime_8 upper_8_207 lower_8_9

theorem upper_10_207 : Upper (oddPrimorial 10) 207 82 :=
  upper_step 9 29 207 82 0
    (by decide) prime_9 upper_9_207 lower_9_7

theorem upper_11_207 : Upper (oddPrimorial 11) 207 82 :=
  upper_step 10 31 207 82 0
    (by decide) prime_10 upper_10_207 lower_10_6

theorem upper_12_207 : Upper (oddPrimorial 12) 207 82 :=
  upper_step 11 37 207 82 0
    (by decide) prime_11 upper_11_207 lower_11_5

theorem upper_13_207 : Upper (oddPrimorial 13) 207 82 :=
  upper_step 12 41 207 82 0
    (by decide) prime_12 upper_12_207 lower_12_5

theorem upper_14_207 : Upper (oddPrimorial 14) 207 82 :=
  upper_step 13 43 207 82 0
    (by decide) prime_13 upper_13_207 lower_13_4

theorem upper_15_207 : Upper (oddPrimorial 15) 207 82 :=
  upper_step 14 47 207 82 0
    (by decide) prime_14 upper_14_207 lower_14_4

theorem lower_15_3 : Lower (oddPrimorial 15) 3 0 :=
  lower_trivial _ _

theorem upper_16_207 : Upper (oddPrimorial 16) 207 82 :=
  upper_step 15 53 207 82 0
    (by decide) prime_15 upper_15_207 lower_15_3

theorem upper_17_207 : Upper (oddPrimorial 17) 207 82 :=
  upper_step 16 59 207 82 0
    (by decide) prime_16 upper_16_207 lower_16_3

theorem upper_18_207 : Upper (oddPrimorial 18) 207 82 :=
  upper_step 17 61 207 82 0
    (by decide) prime_17 upper_17_207 lower_17_3

theorem upper_19_207 : Upper (oddPrimorial 19) 207 82 :=
  upper_step 18 67 207 82 0
    (by decide) prime_18 upper_18_207 lower_18_3

theorem upper_20_207 : Upper (oddPrimorial 20) 207 82 :=
  upper_step 19 71 207 82 0
    (by decide) prime_19 upper_19_207 lower_19_2

theorem upper_21_207 : Upper (oddPrimorial 21) 207 82 :=
  upper_step 20 73 207 82 0
    (by decide) prime_20 upper_20_207 lower_20_2

theorem upper_22_207 : Upper (oddPrimorial 22) 207 82 :=
  upper_step 21 79 207 82 0
    (by decide) prime_21 upper_21_207 lower_21_2

theorem upper_23_207 : Upper (oddPrimorial 23) 207 82 :=
  upper_step 22 83 207 82 0
    (by decide) prime_22 upper_22_207 lower_22_2

theorem upper_24_207 : Upper (oddPrimorial 24) 207 82 :=
  upper_step 23 89 207 82 0
    (by decide) prime_23 upper_23_207 lower_23_2

theorem upper_25_207 : Upper (oddPrimorial 25) 207 82 :=
  upper_step 24 97 207 82 0
    (by decide) prime_24 upper_24_207 lower_24_2

theorem upper_26_207 : Upper (oddPrimorial 26) 207 82 :=
  upper_step 25 101 207 82 0
    (by decide) prime_25 upper_25_207 lower_25_2

theorem upper_27_207 : Upper (oddPrimorial 27) 207 82 :=
  upper_step 26 103 207 82 0
    (by decide) prime_26 upper_26_207 lower_26_2

theorem upper_28_207 : Upper (oddPrimorial 28) 207 82 :=
  upper_step 27 107 207 82 0
    (by decide) prime_27 upper_27_207 lower_27_1

theorem upper_29_207 : Upper (oddPrimorial 29) 207 82 :=
  upper_step 28 109 207 82 0
    (by decide) prime_28 upper_28_207 lower_28_1

theorem upper_30_207 : Upper (oddPrimorial 30) 207 82 :=
  upper_step 29 113 207 82 0
    (by decide) prime_29 upper_29_207 lower_29_1

theorem upper_31_207 : Upper (oddPrimorial 31) 207 82 :=
  upper_step 30 127 207 82 0
    (by decide) prime_30 upper_30_207 lower_30_1

theorem upper_32_207 : Upper (oddPrimorial 32) 207 82 :=
  upper_step 31 131 207 82 0
    (by decide) prime_31 upper_31_207 lower_31_1

theorem upper_33_207 : Upper (oddPrimorial 33) 207 82 :=
  upper_step 32 137 207 82 0
    (by decide) prime_32 upper_32_207 lower_32_1

theorem upper_34_207 : Upper (oddPrimorial 34) 207 82 :=
  upper_step 33 139 207 82 0
    (by decide) prime_33 upper_33_207 lower_33_1

theorem upper_35_207 : Upper (oddPrimorial 35) 207 82 :=
  upper_step 34 149 207 82 0
    (by decide) prime_34 upper_34_207 lower_34_1

theorem upper_36_207 : Upper (oddPrimorial 36) 207 82 :=
  upper_step 35 151 207 82 0
    (by decide) prime_35 upper_35_207 lower_35_1

theorem upper_37_207 : Upper (oddPrimorial 37) 207 82 :=
  upper_step 36 157 207 82 0
    (by decide) prime_36 upper_36_207 lower_36_1

theorem upper_38_207 : Upper (oddPrimorial 38) 207 82 :=
  upper_step 37 163 207 82 0
    (by decide) prime_37 upper_37_207 lower_37_1

theorem upper_39_207 : Upper (oddPrimorial 39) 207 82 :=
  upper_step 38 167 207 82 0
    (by decide) prime_38 upper_38_207 lower_38_1

theorem upper_40_207 : Upper (oddPrimorial 40) 207 82 :=
  upper_step 39 173 207 82 0
    (by decide) prime_39 upper_39_207 lower_39_1

theorem upper_41_207 : Upper (oddPrimorial 41) 207 82 :=
  upper_step 40 179 207 82 0
    (by decide) prime_40 upper_40_207 lower_40_1

theorem upper_42_207 : Upper (oddPrimorial 42) 207 82 :=
  upper_step 41 181 207 82 0
    (by decide) prime_41 upper_41_207 lower_41_1

theorem upper_43_207 : Upper (oddPrimorial 43) 207 82 :=
  upper_step 42 191 207 82 0
    (by decide) prime_42 upper_42_207 lower_42_1

theorem upper_44_207 : Upper (oddPrimorial 44) 207 82 :=
  upper_step 43 193 207 82 0
    (by decide) prime_43 upper_43_207 lower_43_1

theorem upper_45_207 : Upper (oddPrimorial 45) 207 82 :=
  upper_step 44 197 207 82 0
    (by decide) prime_44 upper_44_207 lower_44_1

theorem upper_46_207 : Upper (oddPrimorial 46) 207 82 :=
  upper_step 45 199 207 82 0
    (by decide) prime_45 upper_45_207 lower_45_1

theorem upper_80_207 : Upper (oddPrimorial 80) 207 82 :=
  upper_divisor_mono (oddPrimorial_dvd (show 46 ≤ 80 by decide)) upper_46_207

theorem lower_81_86553 : Lower (oddPrimorial 81) 86553 10923 :=
  lower_step 80 419 86553 11005 82
    (by decide) prime_80 lower_80_86553 upper_80_207

theorem upper_6_206 : Upper (oddPrimorial 6) 206 84 :=
  upper_base 206 84 wheel_upper_206

end JacobsthalH434
