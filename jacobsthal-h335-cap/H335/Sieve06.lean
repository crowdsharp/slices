import H335.Sieve05


namespace JacobsthalH335
open JacobsthalFormal

theorem upper_34_191 : Upper (oddPrimorial 34) 191 77 :=
  upper_step 33 139 191 77 0
    (by decide) prime_33 upper_33_191 lower_33_1

theorem upper_35_191 : Upper (oddPrimorial 35) 191 77 :=
  upper_step 34 149 191 77 0
    (by decide) prime_34 upper_34_191 lower_34_1

theorem upper_36_191 : Upper (oddPrimorial 36) 191 77 :=
  upper_step 35 151 191 77 0
    (by decide) prime_35 upper_35_191 lower_35_1

theorem upper_37_191 : Upper (oddPrimorial 37) 191 77 :=
  upper_step 36 157 191 77 0
    (by decide) prime_36 upper_36_191 lower_36_1

theorem upper_38_191 : Upper (oddPrimorial 38) 191 77 :=
  upper_step 37 163 191 77 0
    (by decide) prime_37 upper_37_191 lower_37_1

theorem upper_39_191 : Upper (oddPrimorial 39) 191 77 :=
  upper_step 38 167 191 77 0
    (by decide) prime_38 upper_38_191 lower_38_1

theorem upper_40_191 : Upper (oddPrimorial 40) 191 77 :=
  upper_step 39 173 191 77 0
    (by decide) prime_39 upper_39_191 lower_39_1

theorem upper_41_191 : Upper (oddPrimorial 41) 191 77 :=
  upper_step 40 179 191 77 0
    (by decide) prime_40 upper_40_191 lower_40_1

theorem upper_42_191 : Upper (oddPrimorial 42) 191 77 :=
  upper_step 41 181 191 77 0
    (by decide) prime_41 upper_41_191 lower_41_1

theorem upper_43_191 : Upper (oddPrimorial 43) 191 77 :=
  upper_step 42 191 191 77 0
    (by decide) prime_42 upper_42_191 lower_42_1

theorem upper_52_191 : Upper (oddPrimorial 52) 191 77 :=
  upper_divisor_mono (oddPrimorial_dvd (show 43 ≤ 52 by decide)) upper_43_191

theorem lower_53_45831 : Lower (oddPrimorial 53) 45831 6961 :=
  lower_step 52 241 45831 7038 77
    (by decide) prime_52 lower_52_45831 upper_52_191

theorem upper_6_183 : Upper (oddPrimorial 6) 183 74 :=
  upper_base 183 74 wheel_upper_183

theorem lower_6_10 : Lower (oddPrimorial 6) 10 0 :=
  lower_trivial _ _

theorem upper_7_183 : Upper (oddPrimorial 7) 183 74 :=
  upper_step 6 17 183 74 0
    (by decide) prime_6 upper_6_183 lower_6_10

theorem lower_7_9 : Lower (oddPrimorial 7) 9 0 :=
  lower_trivial _ _

theorem upper_8_183 : Upper (oddPrimorial 8) 183 74 :=
  upper_step 7 19 183 74 0
    (by decide) prime_7 upper_7_183 lower_7_9

theorem lower_8_7 : Lower (oddPrimorial 8) 7 0 :=
  lower_trivial _ _

theorem upper_9_183 : Upper (oddPrimorial 9) 183 74 :=
  upper_step 8 23 183 74 0
    (by decide) prime_8 upper_8_183 lower_8_7

theorem upper_10_183 : Upper (oddPrimorial 10) 183 74 :=
  upper_step 9 29 183 74 0
    (by decide) prime_9 upper_9_183 lower_9_6

theorem lower_10_5 : Lower (oddPrimorial 10) 5 0 :=
  lower_trivial _ _

theorem upper_11_183 : Upper (oddPrimorial 11) 183 74 :=
  upper_step 10 31 183 74 0
    (by decide) prime_10 upper_10_183 lower_10_5

theorem lower_11_4 : Lower (oddPrimorial 11) 4 0 :=
  lower_trivial _ _

theorem upper_12_183 : Upper (oddPrimorial 12) 183 74 :=
  upper_step 11 37 183 74 0
    (by decide) prime_11 upper_11_183 lower_11_4

theorem upper_13_183 : Upper (oddPrimorial 13) 183 74 :=
  upper_step 12 41 183 74 0
    (by decide) prime_12 upper_12_183 lower_12_4

theorem upper_14_183 : Upper (oddPrimorial 14) 183 74 :=
  upper_step 13 43 183 74 0
    (by decide) prime_13 upper_13_183 lower_13_4

theorem lower_14_3 : Lower (oddPrimorial 14) 3 0 :=
  lower_trivial _ _

theorem upper_15_183 : Upper (oddPrimorial 15) 183 74 :=
  upper_step 14 47 183 74 0
    (by decide) prime_14 upper_14_183 lower_14_3

theorem upper_16_183 : Upper (oddPrimorial 16) 183 74 :=
  upper_step 15 53 183 74 0
    (by decide) prime_15 upper_15_183 lower_15_3

theorem upper_17_183 : Upper (oddPrimorial 17) 183 74 :=
  upper_step 16 59 183 74 0
    (by decide) prime_16 upper_16_183 lower_16_3

theorem upper_18_183 : Upper (oddPrimorial 18) 183 74 :=
  upper_step 17 61 183 74 0
    (by decide) prime_17 upper_17_183 lower_17_3

theorem upper_19_183 : Upper (oddPrimorial 19) 183 74 :=
  upper_step 18 67 183 74 0
    (by decide) prime_18 upper_18_183 lower_18_2

theorem upper_20_183 : Upper (oddPrimorial 20) 183 74 :=
  upper_step 19 71 183 74 0
    (by decide) prime_19 upper_19_183 lower_19_2

theorem upper_21_183 : Upper (oddPrimorial 21) 183 74 :=
  upper_step 20 73 183 74 0
    (by decide) prime_20 upper_20_183 lower_20_2

theorem upper_22_183 : Upper (oddPrimorial 22) 183 74 :=
  upper_step 21 79 183 74 0
    (by decide) prime_21 upper_21_183 lower_21_2

theorem upper_23_183 : Upper (oddPrimorial 23) 183 74 :=
  upper_step 22 83 183 74 0
    (by decide) prime_22 upper_22_183 lower_22_2

theorem upper_24_183 : Upper (oddPrimorial 24) 183 74 :=
  upper_step 23 89 183 74 0
    (by decide) prime_23 upper_23_183 lower_23_2

theorem upper_25_183 : Upper (oddPrimorial 25) 183 74 :=
  upper_step 24 97 183 74 0
    (by decide) prime_24 upper_24_183 lower_24_1

theorem upper_26_183 : Upper (oddPrimorial 26) 183 74 :=
  upper_step 25 101 183 74 0
    (by decide) prime_25 upper_25_183 lower_25_1

theorem upper_27_183 : Upper (oddPrimorial 27) 183 74 :=
  upper_step 26 103 183 74 0
    (by decide) prime_26 upper_26_183 lower_26_1

theorem upper_28_183 : Upper (oddPrimorial 28) 183 74 :=
  upper_step 27 107 183 74 0
    (by decide) prime_27 upper_27_183 lower_27_1

theorem upper_29_183 : Upper (oddPrimorial 29) 183 74 :=
  upper_step 28 109 183 74 0
    (by decide) prime_28 upper_28_183 lower_28_1

theorem upper_30_183 : Upper (oddPrimorial 30) 183 74 :=
  upper_step 29 113 183 74 0
    (by decide) prime_29 upper_29_183 lower_29_1

theorem upper_31_183 : Upper (oddPrimorial 31) 183 74 :=
  upper_step 30 127 183 74 0
    (by decide) prime_30 upper_30_183 lower_30_1

theorem upper_32_183 : Upper (oddPrimorial 32) 183 74 :=
  upper_step 31 131 183 74 0
    (by decide) prime_31 upper_31_183 lower_31_1

theorem upper_33_183 : Upper (oddPrimorial 33) 183 74 :=
  upper_step 32 137 183 74 0
    (by decide) prime_32 upper_32_183 lower_32_1

theorem upper_34_183 : Upper (oddPrimorial 34) 183 74 :=
  upper_step 33 139 183 74 0
    (by decide) prime_33 upper_33_183 lower_33_1

theorem upper_35_183 : Upper (oddPrimorial 35) 183 74 :=
  upper_step 34 149 183 74 0
    (by decide) prime_34 upper_34_183 lower_34_1

theorem upper_36_183 : Upper (oddPrimorial 36) 183 74 :=
  upper_step 35 151 183 74 0
    (by decide) prime_35 upper_35_183 lower_35_1

theorem upper_37_183 : Upper (oddPrimorial 37) 183 74 :=
  upper_step 36 157 183 74 0
    (by decide) prime_36 upper_36_183 lower_36_1

theorem upper_38_183 : Upper (oddPrimorial 38) 183 74 :=
  upper_step 37 163 183 74 0
    (by decide) prime_37 upper_37_183 lower_37_1

theorem upper_39_183 : Upper (oddPrimorial 39) 183 74 :=
  upper_step 38 167 183 74 0
    (by decide) prime_38 upper_38_183 lower_38_1

theorem upper_40_183 : Upper (oddPrimorial 40) 183 74 :=
  upper_step 39 173 183 74 0
    (by decide) prime_39 upper_39_183 lower_39_1

theorem upper_41_183 : Upper (oddPrimorial 41) 183 74 :=
  upper_step 40 179 183 74 0
    (by decide) prime_40 upper_40_183 lower_40_1

theorem upper_42_183 : Upper (oddPrimorial 42) 183 74 :=
  upper_step 41 181 183 74 0
    (by decide) prime_41 upper_41_183 lower_41_1

theorem upper_53_183 : Upper (oddPrimorial 53) 183 74 :=
  upper_divisor_mono (oddPrimorial_dvd (show 42 ≤ 53 by decide)) upper_42_183

theorem lower_54_45831 : Lower (oddPrimorial 54) 45831 6887 :=
  lower_step 53 251 45831 6961 74
    (by decide) prime_53 lower_53_45831 upper_53_183

theorem upper_6_179 : Upper (oddPrimorial 6) 179 73 :=
  upper_base 179 73 wheel_upper_179

theorem upper_7_179 : Upper (oddPrimorial 7) 179 73 :=
  upper_step 6 17 179 73 0
    (by decide) prime_6 upper_6_179 lower_6_10

theorem upper_8_179 : Upper (oddPrimorial 8) 179 73 :=
  upper_step 7 19 179 73 0
    (by decide) prime_7 upper_7_179 lower_7_9

theorem upper_9_179 : Upper (oddPrimorial 9) 179 73 :=
  upper_step 8 23 179 73 0
    (by decide) prime_8 upper_8_179 lower_8_7

theorem upper_10_179 : Upper (oddPrimorial 10) 179 73 :=
  upper_step 9 29 179 73 0
    (by decide) prime_9 upper_9_179 lower_9_6

theorem upper_11_179 : Upper (oddPrimorial 11) 179 73 :=
  upper_step 10 31 179 73 0
    (by decide) prime_10 upper_10_179 lower_10_5

theorem upper_12_179 : Upper (oddPrimorial 12) 179 73 :=
  upper_step 11 37 179 73 0
    (by decide) prime_11 upper_11_179 lower_11_4

theorem upper_13_179 : Upper (oddPrimorial 13) 179 73 :=
  upper_step 12 41 179 73 0
    (by decide) prime_12 upper_12_179 lower_12_4

theorem upper_14_179 : Upper (oddPrimorial 14) 179 73 :=
  upper_step 13 43 179 73 0
    (by decide) prime_13 upper_13_179 lower_13_4

theorem upper_15_179 : Upper (oddPrimorial 15) 179 73 :=
  upper_step 14 47 179 73 0
    (by decide) prime_14 upper_14_179 lower_14_3

theorem upper_16_179 : Upper (oddPrimorial 16) 179 73 :=
  upper_step 15 53 179 73 0
    (by decide) prime_15 upper_15_179 lower_15_3

theorem upper_17_179 : Upper (oddPrimorial 17) 179 73 :=
  upper_step 16 59 179 73 0
    (by decide) prime_16 upper_16_179 lower_16_3

theorem lower_17_2 : Lower (oddPrimorial 17) 2 0 :=
  lower_trivial _ _

theorem upper_18_179 : Upper (oddPrimorial 18) 179 73 :=
  upper_step 17 61 179 73 0
    (by decide) prime_17 upper_17_179 lower_17_2

theorem upper_19_179 : Upper (oddPrimorial 19) 179 73 :=
  upper_step 18 67 179 73 0
    (by decide) prime_18 upper_18_179 lower_18_2

theorem upper_20_179 : Upper (oddPrimorial 20) 179 73 :=
  upper_step 19 71 179 73 0
    (by decide) prime_19 upper_19_179 lower_19_2

theorem upper_21_179 : Upper (oddPrimorial 21) 179 73 :=
  upper_step 20 73 179 73 0
    (by decide) prime_20 upper_20_179 lower_20_2

theorem upper_22_179 : Upper (oddPrimorial 22) 179 73 :=
  upper_step 21 79 179 73 0
    (by decide) prime_21 upper_21_179 lower_21_2

theorem upper_23_179 : Upper (oddPrimorial 23) 179 73 :=
  upper_step 22 83 179 73 0
    (by decide) prime_22 upper_22_179 lower_22_2

theorem upper_24_179 : Upper (oddPrimorial 24) 179 73 :=
  upper_step 23 89 179 73 0
    (by decide) prime_23 upper_23_179 lower_23_2

theorem upper_25_179 : Upper (oddPrimorial 25) 179 73 :=
  upper_step 24 97 179 73 0
    (by decide) prime_24 upper_24_179 lower_24_1

theorem upper_26_179 : Upper (oddPrimorial 26) 179 73 :=
  upper_step 25 101 179 73 0
    (by decide) prime_25 upper_25_179 lower_25_1

theorem upper_27_179 : Upper (oddPrimorial 27) 179 73 :=
  upper_step 26 103 179 73 0
    (by decide) prime_26 upper_26_179 lower_26_1

theorem upper_28_179 : Upper (oddPrimorial 28) 179 73 :=
  upper_step 27 107 179 73 0
    (by decide) prime_27 upper_27_179 lower_27_1

theorem upper_29_179 : Upper (oddPrimorial 29) 179 73 :=
  upper_step 28 109 179 73 0
    (by decide) prime_28 upper_28_179 lower_28_1

theorem upper_30_179 : Upper (oddPrimorial 30) 179 73 :=
  upper_step 29 113 179 73 0
    (by decide) prime_29 upper_29_179 lower_29_1

theorem upper_31_179 : Upper (oddPrimorial 31) 179 73 :=
  upper_step 30 127 179 73 0
    (by decide) prime_30 upper_30_179 lower_30_1

theorem upper_32_179 : Upper (oddPrimorial 32) 179 73 :=
  upper_step 31 131 179 73 0
    (by decide) prime_31 upper_31_179 lower_31_1

theorem upper_33_179 : Upper (oddPrimorial 33) 179 73 :=
  upper_step 32 137 179 73 0
    (by decide) prime_32 upper_32_179 lower_32_1

theorem upper_34_179 : Upper (oddPrimorial 34) 179 73 :=
  upper_step 33 139 179 73 0
    (by decide) prime_33 upper_33_179 lower_33_1

theorem upper_35_179 : Upper (oddPrimorial 35) 179 73 :=
  upper_step 34 149 179 73 0
    (by decide) prime_34 upper_34_179 lower_34_1

theorem upper_36_179 : Upper (oddPrimorial 36) 179 73 :=
  upper_step 35 151 179 73 0
    (by decide) prime_35 upper_35_179 lower_35_1

theorem upper_37_179 : Upper (oddPrimorial 37) 179 73 :=
  upper_step 36 157 179 73 0
    (by decide) prime_36 upper_36_179 lower_36_1

theorem upper_38_179 : Upper (oddPrimorial 38) 179 73 :=
  upper_step 37 163 179 73 0
    (by decide) prime_37 upper_37_179 lower_37_1

theorem upper_39_179 : Upper (oddPrimorial 39) 179 73 :=
  upper_step 38 167 179 73 0
    (by decide) prime_38 upper_38_179 lower_38_1

theorem upper_40_179 : Upper (oddPrimorial 40) 179 73 :=
  upper_step 39 173 179 73 0
    (by decide) prime_39 upper_39_179 lower_39_1

theorem upper_41_179 : Upper (oddPrimorial 41) 179 73 :=
  upper_step 40 179 179 73 0
    (by decide) prime_40 upper_40_179 lower_40_1

theorem upper_54_179 : Upper (oddPrimorial 54) 179 73 :=
  upper_divisor_mono (oddPrimorial_dvd (show 41 ≤ 54 by decide)) upper_41_179

theorem lower_55_45831 : Lower (oddPrimorial 55) 45831 6814 :=
  lower_step 54 257 45831 6887 73
    (by decide) prime_54 lower_54_45831 upper_54_179

theorem upper_6_175 : Upper (oddPrimorial 6) 175 72 :=
  upper_base 175 72 wheel_upper_175

theorem upper_7_175 : Upper (oddPrimorial 7) 175 72 :=
  upper_step 6 17 175 72 0
    (by decide) prime_6 upper_6_175 lower_6_10

theorem upper_8_175 : Upper (oddPrimorial 8) 175 72 :=
  upper_step 7 19 175 72 0
    (by decide) prime_7 upper_7_175 lower_7_9

theorem upper_9_175 : Upper (oddPrimorial 9) 175 72 :=
  upper_step 8 23 175 72 0
    (by decide) prime_8 upper_8_175 lower_8_7

theorem upper_10_175 : Upper (oddPrimorial 10) 175 72 :=
  upper_step 9 29 175 72 0
    (by decide) prime_9 upper_9_175 lower_9_6

theorem upper_11_175 : Upper (oddPrimorial 11) 175 72 :=
  upper_step 10 31 175 72 0
    (by decide) prime_10 upper_10_175 lower_10_5

theorem upper_12_175 : Upper (oddPrimorial 12) 175 72 :=
  upper_step 11 37 175 72 0
    (by decide) prime_11 upper_11_175 lower_11_4

theorem upper_13_175 : Upper (oddPrimorial 13) 175 72 :=
  upper_step 12 41 175 72 0
    (by decide) prime_12 upper_12_175 lower_12_4

theorem upper_14_175 : Upper (oddPrimorial 14) 175 72 :=
  upper_step 13 43 175 72 0
    (by decide) prime_13 upper_13_175 lower_13_4

theorem upper_15_175 : Upper (oddPrimorial 15) 175 72 :=
  upper_step 14 47 175 72 0
    (by decide) prime_14 upper_14_175 lower_14_3

theorem upper_16_175 : Upper (oddPrimorial 16) 175 72 :=
  upper_step 15 53 175 72 0
    (by decide) prime_15 upper_15_175 lower_15_3

theorem lower_16_2 : Lower (oddPrimorial 16) 2 0 :=
  lower_trivial _ _

theorem upper_17_175 : Upper (oddPrimorial 17) 175 72 :=
  upper_step 16 59 175 72 0
    (by decide) prime_16 upper_16_175 lower_16_2

theorem upper_18_175 : Upper (oddPrimorial 18) 175 72 :=
  upper_step 17 61 175 72 0
    (by decide) prime_17 upper_17_175 lower_17_2

theorem upper_19_175 : Upper (oddPrimorial 19) 175 72 :=
  upper_step 18 67 175 72 0
    (by decide) prime_18 upper_18_175 lower_18_2

theorem upper_20_175 : Upper (oddPrimorial 20) 175 72 :=
  upper_step 19 71 175 72 0
    (by decide) prime_19 upper_19_175 lower_19_2

theorem upper_21_175 : Upper (oddPrimorial 21) 175 72 :=
  upper_step 20 73 175 72 0
    (by decide) prime_20 upper_20_175 lower_20_2

theorem upper_22_175 : Upper (oddPrimorial 22) 175 72 :=
  upper_step 21 79 175 72 0
    (by decide) prime_21 upper_21_175 lower_21_2

theorem upper_23_175 : Upper (oddPrimorial 23) 175 72 :=
  upper_step 22 83 175 72 0
    (by decide) prime_22 upper_22_175 lower_22_2

theorem lower_23_1 : Lower (oddPrimorial 23) 1 0 :=
  lower_trivial _ _

theorem upper_24_175 : Upper (oddPrimorial 24) 175 72 :=
  upper_step 23 89 175 72 0
    (by decide) prime_23 upper_23_175 lower_23_1

theorem upper_25_175 : Upper (oddPrimorial 25) 175 72 :=
  upper_step 24 97 175 72 0
    (by decide) prime_24 upper_24_175 lower_24_1

theorem upper_26_175 : Upper (oddPrimorial 26) 175 72 :=
  upper_step 25 101 175 72 0
    (by decide) prime_25 upper_25_175 lower_25_1

theorem upper_27_175 : Upper (oddPrimorial 27) 175 72 :=
  upper_step 26 103 175 72 0
    (by decide) prime_26 upper_26_175 lower_26_1

theorem upper_28_175 : Upper (oddPrimorial 28) 175 72 :=
  upper_step 27 107 175 72 0
    (by decide) prime_27 upper_27_175 lower_27_1

theorem upper_29_175 : Upper (oddPrimorial 29) 175 72 :=
  upper_step 28 109 175 72 0
    (by decide) prime_28 upper_28_175 lower_28_1

theorem upper_30_175 : Upper (oddPrimorial 30) 175 72 :=
  upper_step 29 113 175 72 0
    (by decide) prime_29 upper_29_175 lower_29_1

theorem upper_31_175 : Upper (oddPrimorial 31) 175 72 :=
  upper_step 30 127 175 72 0
    (by decide) prime_30 upper_30_175 lower_30_1

theorem upper_32_175 : Upper (oddPrimorial 32) 175 72 :=
  upper_step 31 131 175 72 0
    (by decide) prime_31 upper_31_175 lower_31_1

theorem upper_33_175 : Upper (oddPrimorial 33) 175 72 :=
  upper_step 32 137 175 72 0
    (by decide) prime_32 upper_32_175 lower_32_1

theorem upper_34_175 : Upper (oddPrimorial 34) 175 72 :=
  upper_step 33 139 175 72 0
    (by decide) prime_33 upper_33_175 lower_33_1

theorem upper_35_175 : Upper (oddPrimorial 35) 175 72 :=
  upper_step 34 149 175 72 0
    (by decide) prime_34 upper_34_175 lower_34_1

theorem upper_36_175 : Upper (oddPrimorial 36) 175 72 :=
  upper_step 35 151 175 72 0
    (by decide) prime_35 upper_35_175 lower_35_1

theorem upper_37_175 : Upper (oddPrimorial 37) 175 72 :=
  upper_step 36 157 175 72 0
    (by decide) prime_36 upper_36_175 lower_36_1

theorem upper_38_175 : Upper (oddPrimorial 38) 175 72 :=
  upper_step 37 163 175 72 0
    (by decide) prime_37 upper_37_175 lower_37_1

theorem upper_39_175 : Upper (oddPrimorial 39) 175 72 :=
  upper_step 38 167 175 72 0
    (by decide) prime_38 upper_38_175 lower_38_1

theorem upper_40_175 : Upper (oddPrimorial 40) 175 72 :=
  upper_step 39 173 175 72 0
    (by decide) prime_39 upper_39_175 lower_39_1

theorem upper_55_175 : Upper (oddPrimorial 55) 175 72 :=
  upper_divisor_mono (oddPrimorial_dvd (show 40 ≤ 55 by decide)) upper_40_175

theorem lower_56_45831 : Lower (oddPrimorial 56) 45831 6742 :=
  lower_step 55 263 45831 6814 72
    (by decide) prime_55 lower_55_45831 upper_55_175

theorem upper_6_171 : Upper (oddPrimorial 6) 171 71 :=
  upper_base 171 71 wheel_upper_171

theorem upper_7_171 : Upper (oddPrimorial 7) 171 71 :=
  upper_step 6 17 171 71 0
    (by decide) prime_6 upper_6_171 lower_6_10

theorem upper_8_171 : Upper (oddPrimorial 8) 171 71 :=
  upper_step 7 19 171 71 0
    (by decide) prime_7 upper_7_171 lower_7_9

theorem upper_9_171 : Upper (oddPrimorial 9) 171 71 :=
  upper_step 8 23 171 71 0
    (by decide) prime_8 upper_8_171 lower_8_7

theorem lower_9_5 : Lower (oddPrimorial 9) 5 0 :=
  lower_trivial _ _

theorem upper_10_171 : Upper (oddPrimorial 10) 171 71 :=
  upper_step 9 29 171 71 0
    (by decide) prime_9 upper_9_171 lower_9_5

theorem upper_11_171 : Upper (oddPrimorial 11) 171 71 :=
  upper_step 10 31 171 71 0
    (by decide) prime_10 upper_10_171 lower_10_5

theorem upper_12_171 : Upper (oddPrimorial 12) 171 71 :=
  upper_step 11 37 171 71 0
    (by decide) prime_11 upper_11_171 lower_11_4

theorem upper_13_171 : Upper (oddPrimorial 13) 171 71 :=
  upper_step 12 41 171 71 0
    (by decide) prime_12 upper_12_171 lower_12_4

theorem lower_13_3 : Lower (oddPrimorial 13) 3 0 :=
  lower_trivial _ _

theorem upper_14_171 : Upper (oddPrimorial 14) 171 71 :=
  upper_step 13 43 171 71 0
    (by decide) prime_13 upper_13_171 lower_13_3

theorem upper_15_171 : Upper (oddPrimorial 15) 171 71 :=
  upper_step 14 47 171 71 0
    (by decide) prime_14 upper_14_171 lower_14_3

theorem upper_16_171 : Upper (oddPrimorial 16) 171 71 :=
  upper_step 15 53 171 71 0
    (by decide) prime_15 upper_15_171 lower_15_3

theorem upper_17_171 : Upper (oddPrimorial 17) 171 71 :=
  upper_step 16 59 171 71 0
    (by decide) prime_16 upper_16_171 lower_16_2

theorem upper_18_171 : Upper (oddPrimorial 18) 171 71 :=
  upper_step 17 61 171 71 0
    (by decide) prime_17 upper_17_171 lower_17_2

theorem upper_19_171 : Upper (oddPrimorial 19) 171 71 :=
  upper_step 18 67 171 71 0
    (by decide) prime_18 upper_18_171 lower_18_2

theorem upper_20_171 : Upper (oddPrimorial 20) 171 71 :=
  upper_step 19 71 171 71 0
    (by decide) prime_19 upper_19_171 lower_19_2

theorem upper_21_171 : Upper (oddPrimorial 21) 171 71 :=
  upper_step 20 73 171 71 0
    (by decide) prime_20 upper_20_171 lower_20_2

theorem upper_22_171 : Upper (oddPrimorial 22) 171 71 :=
  upper_step 21 79 171 71 0
    (by decide) prime_21 upper_21_171 lower_21_2

theorem upper_23_171 : Upper (oddPrimorial 23) 171 71 :=
  upper_step 22 83 171 71 0
    (by decide) prime_22 upper_22_171 lower_22_2

theorem upper_24_171 : Upper (oddPrimorial 24) 171 71 :=
  upper_step 23 89 171 71 0
    (by decide) prime_23 upper_23_171 lower_23_1

theorem upper_25_171 : Upper (oddPrimorial 25) 171 71 :=
  upper_step 24 97 171 71 0
    (by decide) prime_24 upper_24_171 lower_24_1

theorem upper_26_171 : Upper (oddPrimorial 26) 171 71 :=
  upper_step 25 101 171 71 0
    (by decide) prime_25 upper_25_171 lower_25_1

theorem upper_27_171 : Upper (oddPrimorial 27) 171 71 :=
  upper_step 26 103 171 71 0
    (by decide) prime_26 upper_26_171 lower_26_1

theorem upper_28_171 : Upper (oddPrimorial 28) 171 71 :=
  upper_step 27 107 171 71 0
    (by decide) prime_27 upper_27_171 lower_27_1

theorem upper_29_171 : Upper (oddPrimorial 29) 171 71 :=
  upper_step 28 109 171 71 0
    (by decide) prime_28 upper_28_171 lower_28_1

theorem upper_30_171 : Upper (oddPrimorial 30) 171 71 :=
  upper_step 29 113 171 71 0
    (by decide) prime_29 upper_29_171 lower_29_1

theorem upper_31_171 : Upper (oddPrimorial 31) 171 71 :=
  upper_step 30 127 171 71 0
    (by decide) prime_30 upper_30_171 lower_30_1

theorem upper_32_171 : Upper (oddPrimorial 32) 171 71 :=
  upper_step 31 131 171 71 0
    (by decide) prime_31 upper_31_171 lower_31_1

theorem upper_33_171 : Upper (oddPrimorial 33) 171 71 :=
  upper_step 32 137 171 71 0
    (by decide) prime_32 upper_32_171 lower_32_1

theorem upper_34_171 : Upper (oddPrimorial 34) 171 71 :=
  upper_step 33 139 171 71 0
    (by decide) prime_33 upper_33_171 lower_33_1

theorem upper_35_171 : Upper (oddPrimorial 35) 171 71 :=
  upper_step 34 149 171 71 0
    (by decide) prime_34 upper_34_171 lower_34_1

theorem upper_36_171 : Upper (oddPrimorial 36) 171 71 :=
  upper_step 35 151 171 71 0
    (by decide) prime_35 upper_35_171 lower_35_1

theorem upper_37_171 : Upper (oddPrimorial 37) 171 71 :=
  upper_step 36 157 171 71 0
    (by decide) prime_36 upper_36_171 lower_36_1

theorem upper_38_171 : Upper (oddPrimorial 38) 171 71 :=
  upper_step 37 163 171 71 0
    (by decide) prime_37 upper_37_171 lower_37_1

theorem upper_39_171 : Upper (oddPrimorial 39) 171 71 :=
  upper_step 38 167 171 71 0
    (by decide) prime_38 upper_38_171 lower_38_1

theorem upper_56_171 : Upper (oddPrimorial 56) 171 71 :=
  upper_divisor_mono (oddPrimorial_dvd (show 39 ≤ 56 by decide)) upper_39_171

theorem lower_57_45831 : Lower (oddPrimorial 57) 45831 6671 :=
  lower_step 56 269 45831 6742 71
    (by decide) prime_56 lower_56_45831 upper_56_171

theorem upper_6_170 : Upper (oddPrimorial 6) 170 70 :=
  upper_base 170 70 wheel_upper_170

theorem upper_7_170 : Upper (oddPrimorial 7) 170 70 :=
  upper_step 6 17 170 70 0
    (by decide) prime_6 upper_6_170 lower_6_10

theorem lower_7_8 : Lower (oddPrimorial 7) 8 0 :=
  lower_trivial _ _

theorem upper_8_170 : Upper (oddPrimorial 8) 170 70 :=
  upper_step 7 19 170 70 0
    (by decide) prime_7 upper_7_170 lower_7_8

theorem upper_9_170 : Upper (oddPrimorial 9) 170 70 :=
  upper_step 8 23 170 70 0
    (by decide) prime_8 upper_8_170 lower_8_7

theorem upper_10_170 : Upper (oddPrimorial 10) 170 70 :=
  upper_step 9 29 170 70 0
    (by decide) prime_9 upper_9_170 lower_9_5

theorem upper_11_170 : Upper (oddPrimorial 11) 170 70 :=
  upper_step 10 31 170 70 0
    (by decide) prime_10 upper_10_170 lower_10_5

theorem upper_12_170 : Upper (oddPrimorial 12) 170 70 :=
  upper_step 11 37 170 70 0
    (by decide) prime_11 upper_11_170 lower_11_4

theorem upper_13_170 : Upper (oddPrimorial 13) 170 70 :=
  upper_step 12 41 170 70 0
    (by decide) prime_12 upper_12_170 lower_12_4

theorem upper_14_170 : Upper (oddPrimorial 14) 170 70 :=
  upper_step 13 43 170 70 0
    (by decide) prime_13 upper_13_170 lower_13_3

theorem upper_15_170 : Upper (oddPrimorial 15) 170 70 :=
  upper_step 14 47 170 70 0
    (by decide) prime_14 upper_14_170 lower_14_3

theorem upper_16_170 : Upper (oddPrimorial 16) 170 70 :=
  upper_step 15 53 170 70 0
    (by decide) prime_15 upper_15_170 lower_15_3

theorem upper_17_170 : Upper (oddPrimorial 17) 170 70 :=
  upper_step 16 59 170 70 0
    (by decide) prime_16 upper_16_170 lower_16_2

theorem upper_18_170 : Upper (oddPrimorial 18) 170 70 :=
  upper_step 17 61 170 70 0
    (by decide) prime_17 upper_17_170 lower_17_2

theorem upper_19_170 : Upper (oddPrimorial 19) 170 70 :=
  upper_step 18 67 170 70 0
    (by decide) prime_18 upper_18_170 lower_18_2

theorem upper_20_170 : Upper (oddPrimorial 20) 170 70 :=
  upper_step 19 71 170 70 0
    (by decide) prime_19 upper_19_170 lower_19_2

theorem upper_21_170 : Upper (oddPrimorial 21) 170 70 :=
  upper_step 20 73 170 70 0
    (by decide) prime_20 upper_20_170 lower_20_2

theorem upper_22_170 : Upper (oddPrimorial 22) 170 70 :=
  upper_step 21 79 170 70 0
    (by decide) prime_21 upper_21_170 lower_21_2

theorem upper_23_170 : Upper (oddPrimorial 23) 170 70 :=
  upper_step 22 83 170 70 0
    (by decide) prime_22 upper_22_170 lower_22_2

theorem upper_24_170 : Upper (oddPrimorial 24) 170 70 :=
  upper_step 23 89 170 70 0
    (by decide) prime_23 upper_23_170 lower_23_1

theorem upper_25_170 : Upper (oddPrimorial 25) 170 70 :=
  upper_step 24 97 170 70 0
    (by decide) prime_24 upper_24_170 lower_24_1

theorem upper_26_170 : Upper (oddPrimorial 26) 170 70 :=
  upper_step 25 101 170 70 0
    (by decide) prime_25 upper_25_170 lower_25_1

theorem upper_27_170 : Upper (oddPrimorial 27) 170 70 :=
  upper_step 26 103 170 70 0
    (by decide) prime_26 upper_26_170 lower_26_1

theorem upper_28_170 : Upper (oddPrimorial 28) 170 70 :=
  upper_step 27 107 170 70 0
    (by decide) prime_27 upper_27_170 lower_27_1

theorem upper_29_170 : Upper (oddPrimorial 29) 170 70 :=
  upper_step 28 109 170 70 0
    (by decide) prime_28 upper_28_170 lower_28_1

theorem upper_30_170 : Upper (oddPrimorial 30) 170 70 :=
  upper_step 29 113 170 70 0
    (by decide) prime_29 upper_29_170 lower_29_1

theorem upper_31_170 : Upper (oddPrimorial 31) 170 70 :=
  upper_step 30 127 170 70 0
    (by decide) prime_30 upper_30_170 lower_30_1

theorem upper_32_170 : Upper (oddPrimorial 32) 170 70 :=
  upper_step 31 131 170 70 0
    (by decide) prime_31 upper_31_170 lower_31_1

theorem upper_33_170 : Upper (oddPrimorial 33) 170 70 :=
  upper_step 32 137 170 70 0
    (by decide) prime_32 upper_32_170 lower_32_1

theorem upper_34_170 : Upper (oddPrimorial 34) 170 70 :=
  upper_step 33 139 170 70 0
    (by decide) prime_33 upper_33_170 lower_33_1

theorem upper_35_170 : Upper (oddPrimorial 35) 170 70 :=
  upper_step 34 149 170 70 0
    (by decide) prime_34 upper_34_170 lower_34_1

theorem upper_36_170 : Upper (oddPrimorial 36) 170 70 :=
  upper_step 35 151 170 70 0
    (by decide) prime_35 upper_35_170 lower_35_1

theorem upper_37_170 : Upper (oddPrimorial 37) 170 70 :=
  upper_step 36 157 170 70 0
    (by decide) prime_36 upper_36_170 lower_36_1

theorem upper_38_170 : Upper (oddPrimorial 38) 170 70 :=
  upper_step 37 163 170 70 0
    (by decide) prime_37 upper_37_170 lower_37_1

theorem upper_39_170 : Upper (oddPrimorial 39) 170 70 :=
  upper_step 38 167 170 70 0
    (by decide) prime_38 upper_38_170 lower_38_1

theorem upper_57_170 : Upper (oddPrimorial 57) 170 70 :=
  upper_divisor_mono (oddPrimorial_dvd (show 39 ≤ 57 by decide)) upper_39_170

theorem lower_58_45831 : Lower (oddPrimorial 58) 45831 6601 :=
  lower_step 57 271 45831 6671 70
    (by decide) prime_57 lower_57_45831 upper_57_170

theorem upper_6_166 : Upper (oddPrimorial 6) 166 69 :=
  upper_base 166 69 wheel_upper_166

theorem lower_6_9 : Lower (oddPrimorial 6) 9 0 :=
  lower_trivial _ _

theorem upper_7_166 : Upper (oddPrimorial 7) 166 69 :=
  upper_step 6 17 166 69 0
    (by decide) prime_6 upper_6_166 lower_6_9

theorem upper_8_166 : Upper (oddPrimorial 8) 166 69 :=
  upper_step 7 19 166 69 0
    (by decide) prime_7 upper_7_166 lower_7_8

theorem upper_9_166 : Upper (oddPrimorial 9) 166 69 :=
  upper_step 8 23 166 69 0
    (by decide) prime_8 upper_8_166 lower_8_7

theorem upper_10_166 : Upper (oddPrimorial 10) 166 69 :=
  upper_step 9 29 166 69 0
    (by decide) prime_9 upper_9_166 lower_9_5

theorem upper_11_166 : Upper (oddPrimorial 11) 166 69 :=
  upper_step 10 31 166 69 0
    (by decide) prime_10 upper_10_166 lower_10_5

theorem upper_12_166 : Upper (oddPrimorial 12) 166 69 :=
  upper_step 11 37 166 69 0
    (by decide) prime_11 upper_11_166 lower_11_4

theorem upper_13_166 : Upper (oddPrimorial 13) 166 69 :=
  upper_step 12 41 166 69 0
    (by decide) prime_12 upper_12_166 lower_12_4

theorem upper_14_166 : Upper (oddPrimorial 14) 166 69 :=
  upper_step 13 43 166 69 0
    (by decide) prime_13 upper_13_166 lower_13_3

theorem upper_15_166 : Upper (oddPrimorial 15) 166 69 :=
  upper_step 14 47 166 69 0
    (by decide) prime_14 upper_14_166 lower_14_3

theorem upper_16_166 : Upper (oddPrimorial 16) 166 69 :=
  upper_step 15 53 166 69 0
    (by decide) prime_15 upper_15_166 lower_15_3

theorem upper_17_166 : Upper (oddPrimorial 17) 166 69 :=
  upper_step 16 59 166 69 0
    (by decide) prime_16 upper_16_166 lower_16_2

theorem upper_18_166 : Upper (oddPrimorial 18) 166 69 :=
  upper_step 17 61 166 69 0
    (by decide) prime_17 upper_17_166 lower_17_2

theorem upper_19_166 : Upper (oddPrimorial 19) 166 69 :=
  upper_step 18 67 166 69 0
    (by decide) prime_18 upper_18_166 lower_18_2

theorem upper_20_166 : Upper (oddPrimorial 20) 166 69 :=
  upper_step 19 71 166 69 0
    (by decide) prime_19 upper_19_166 lower_19_2

theorem upper_21_166 : Upper (oddPrimorial 21) 166 69 :=
  upper_step 20 73 166 69 0
    (by decide) prime_20 upper_20_166 lower_20_2

theorem upper_22_166 : Upper (oddPrimorial 22) 166 69 :=
  upper_step 21 79 166 69 0
    (by decide) prime_21 upper_21_166 lower_21_2

theorem upper_23_166 : Upper (oddPrimorial 23) 166 69 :=
  upper_step 22 83 166 69 0
    (by decide) prime_22 upper_22_166 lower_22_2

theorem upper_24_166 : Upper (oddPrimorial 24) 166 69 :=
  upper_step 23 89 166 69 0
    (by decide) prime_23 upper_23_166 lower_23_1

theorem upper_25_166 : Upper (oddPrimorial 25) 166 69 :=
  upper_step 24 97 166 69 0
    (by decide) prime_24 upper_24_166 lower_24_1

theorem upper_26_166 : Upper (oddPrimorial 26) 166 69 :=
  upper_step 25 101 166 69 0
    (by decide) prime_25 upper_25_166 lower_25_1

theorem upper_27_166 : Upper (oddPrimorial 27) 166 69 :=
  upper_step 26 103 166 69 0
    (by decide) prime_26 upper_26_166 lower_26_1

theorem upper_28_166 : Upper (oddPrimorial 28) 166 69 :=
  upper_step 27 107 166 69 0
    (by decide) prime_27 upper_27_166 lower_27_1

theorem upper_29_166 : Upper (oddPrimorial 29) 166 69 :=
  upper_step 28 109 166 69 0
    (by decide) prime_28 upper_28_166 lower_28_1

theorem upper_30_166 : Upper (oddPrimorial 30) 166 69 :=
  upper_step 29 113 166 69 0
    (by decide) prime_29 upper_29_166 lower_29_1

theorem upper_31_166 : Upper (oddPrimorial 31) 166 69 :=
  upper_step 30 127 166 69 0
    (by decide) prime_30 upper_30_166 lower_30_1

theorem upper_32_166 : Upper (oddPrimorial 32) 166 69 :=
  upper_step 31 131 166 69 0
    (by decide) prime_31 upper_31_166 lower_31_1

theorem upper_33_166 : Upper (oddPrimorial 33) 166 69 :=
  upper_step 32 137 166 69 0
    (by decide) prime_32 upper_32_166 lower_32_1

theorem upper_34_166 : Upper (oddPrimorial 34) 166 69 :=
  upper_step 33 139 166 69 0
    (by decide) prime_33 upper_33_166 lower_33_1

theorem upper_35_166 : Upper (oddPrimorial 35) 166 69 :=
  upper_step 34 149 166 69 0
    (by decide) prime_34 upper_34_166 lower_34_1

theorem upper_36_166 : Upper (oddPrimorial 36) 166 69 :=
  upper_step 35 151 166 69 0
    (by decide) prime_35 upper_35_166 lower_35_1

theorem upper_37_166 : Upper (oddPrimorial 37) 166 69 :=
  upper_step 36 157 166 69 0
    (by decide) prime_36 upper_36_166 lower_36_1

theorem upper_38_166 : Upper (oddPrimorial 38) 166 69 :=
  upper_step 37 163 166 69 0
    (by decide) prime_37 upper_37_166 lower_37_1

theorem upper_58_166 : Upper (oddPrimorial 58) 166 69 :=
  upper_divisor_mono (oddPrimorial_dvd (show 38 ≤ 58 by decide)) upper_38_166

theorem lower_59_45831 : Lower (oddPrimorial 59) 45831 6532 :=
  lower_step 58 277 45831 6601 69
    (by decide) prime_58 lower_58_45831 upper_58_166

theorem upper_6_164 : Upper (oddPrimorial 6) 164 68 :=
  upper_base 164 68 wheel_upper_164

theorem upper_7_164 : Upper (oddPrimorial 7) 164 68 :=
  upper_step 6 17 164 68 0
    (by decide) prime_6 upper_6_164 lower_6_9

theorem upper_8_164 : Upper (oddPrimorial 8) 164 68 :=
  upper_step 7 19 164 68 0
    (by decide) prime_7 upper_7_164 lower_7_8

theorem upper_9_164 : Upper (oddPrimorial 9) 164 68 :=
  upper_step 8 23 164 68 0
    (by decide) prime_8 upper_8_164 lower_8_7

end JacobsthalH335
