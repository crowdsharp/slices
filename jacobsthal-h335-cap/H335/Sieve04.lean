import H335.Sieve03


namespace JacobsthalH335
open JacobsthalFormal

theorem upper_20_254 : Upper (oddPrimorial 20) 254 100 :=
  upper_step 19 71 254 100 0
    (by decide) prime_19 upper_19_254 lower_19_3

theorem upper_21_254 : Upper (oddPrimorial 21) 254 100 :=
  upper_step 20 73 254 100 0
    (by decide) prime_20 upper_20_254 lower_20_3

theorem upper_22_254 : Upper (oddPrimorial 22) 254 100 :=
  upper_step 21 79 254 100 0
    (by decide) prime_21 upper_21_254 lower_21_3

theorem upper_23_254 : Upper (oddPrimorial 23) 254 100 :=
  upper_step 22 83 254 100 0
    (by decide) prime_22 upper_22_254 lower_22_3

theorem upper_24_254 : Upper (oddPrimorial 24) 254 100 :=
  upper_step 23 89 254 100 0
    (by decide) prime_23 upper_23_254 lower_23_2

theorem upper_25_254 : Upper (oddPrimorial 25) 254 100 :=
  upper_step 24 97 254 100 0
    (by decide) prime_24 upper_24_254 lower_24_2

theorem upper_26_254 : Upper (oddPrimorial 26) 254 100 :=
  upper_step 25 101 254 100 0
    (by decide) prime_25 upper_25_254 lower_25_2

theorem upper_27_254 : Upper (oddPrimorial 27) 254 100 :=
  upper_step 26 103 254 100 0
    (by decide) prime_26 upper_26_254 lower_26_2

theorem upper_28_254 : Upper (oddPrimorial 28) 254 100 :=
  upper_step 27 107 254 100 0
    (by decide) prime_27 upper_27_254 lower_27_2

theorem upper_29_254 : Upper (oddPrimorial 29) 254 100 :=
  upper_step 28 109 254 100 0
    (by decide) prime_28 upper_28_254 lower_28_2

theorem upper_30_254 : Upper (oddPrimorial 30) 254 100 :=
  upper_step 29 113 254 100 0
    (by decide) prime_29 upper_29_254 lower_29_2

theorem upper_31_254 : Upper (oddPrimorial 31) 254 100 :=
  upper_step 30 127 254 100 0
    (by decide) prime_30 upper_30_254 lower_30_2

theorem upper_32_254 : Upper (oddPrimorial 32) 254 100 :=
  upper_step 31 131 254 100 0
    (by decide) prime_31 upper_31_254 lower_31_1

theorem upper_33_254 : Upper (oddPrimorial 33) 254 100 :=
  upper_step 32 137 254 100 0
    (by decide) prime_32 upper_32_254 lower_32_1

theorem upper_34_254 : Upper (oddPrimorial 34) 254 100 :=
  upper_step 33 139 254 100 0
    (by decide) prime_33 upper_33_254 lower_33_1

theorem upper_35_254 : Upper (oddPrimorial 35) 254 100 :=
  upper_step 34 149 254 100 0
    (by decide) prime_34 upper_34_254 lower_34_1

theorem upper_36_254 : Upper (oddPrimorial 36) 254 100 :=
  upper_step 35 151 254 100 0
    (by decide) prime_35 upper_35_254 lower_35_1

theorem upper_37_254 : Upper (oddPrimorial 37) 254 100 :=
  upper_step 36 157 254 100 0
    (by decide) prime_36 upper_36_254 lower_36_1

theorem upper_38_254 : Upper (oddPrimorial 38) 254 100 :=
  upper_step 37 163 254 100 0
    (by decide) prime_37 upper_37_254 lower_37_1

theorem upper_39_254 : Upper (oddPrimorial 39) 254 100 :=
  upper_step 38 167 254 100 0
    (by decide) prime_38 upper_38_254 lower_38_1

theorem upper_40_254 : Upper (oddPrimorial 40) 254 100 :=
  upper_step 39 173 254 100 0
    (by decide) prime_39 upper_39_254 lower_39_1

theorem lower_40_1 : Lower (oddPrimorial 40) 1 0 :=
  lower_trivial _ _

theorem upper_41_254 : Upper (oddPrimorial 41) 254 100 :=
  upper_step 40 179 254 100 0
    (by decide) prime_40 upper_40_254 lower_40_1

theorem lower_42_45831 : Lower (oddPrimorial 42) 45831 7897 :=
  lower_step 41 181 45831 7997 100
    (by decide) prime_41 lower_41_45831 upper_41_254

theorem upper_6_240 : Upper (oddPrimorial 6) 240 97 :=
  upper_base 240 97 wheel_upper_240

theorem upper_7_240 : Upper (oddPrimorial 7) 240 95 :=
  upper_step 6 17 240 97 2
    (by decide) prime_6 upper_6_240 lower_6_14

theorem lower_7_12 : Lower (oddPrimorial 7) 12 0 :=
  lower_trivial _ _

theorem upper_8_240 : Upper (oddPrimorial 8) 240 95 :=
  upper_step 7 19 240 95 0
    (by decide) prime_7 upper_7_240 lower_7_12

theorem lower_8_10 : Lower (oddPrimorial 8) 10 0 :=
  lower_trivial _ _

theorem upper_9_240 : Upper (oddPrimorial 9) 240 95 :=
  upper_step 8 23 240 95 0
    (by decide) prime_8 upper_8_240 lower_8_10

theorem upper_10_240 : Upper (oddPrimorial 10) 240 95 :=
  upper_step 9 29 240 95 0
    (by decide) prime_9 upper_9_240 lower_9_8

theorem lower_10_7 : Lower (oddPrimorial 10) 7 0 :=
  lower_trivial _ _

theorem upper_11_240 : Upper (oddPrimorial 11) 240 95 :=
  upper_step 10 31 240 95 0
    (by decide) prime_10 upper_10_240 lower_10_7

theorem upper_12_240 : Upper (oddPrimorial 12) 240 95 :=
  upper_step 11 37 240 95 0
    (by decide) prime_11 upper_11_240 lower_11_6

theorem lower_12_5 : Lower (oddPrimorial 12) 5 0 :=
  lower_trivial _ _

theorem upper_13_240 : Upper (oddPrimorial 13) 240 95 :=
  upper_step 12 41 240 95 0
    (by decide) prime_12 upper_12_240 lower_12_5

theorem upper_14_240 : Upper (oddPrimorial 14) 240 95 :=
  upper_step 13 43 240 95 0
    (by decide) prime_13 upper_13_240 lower_13_5

theorem upper_15_240 : Upper (oddPrimorial 15) 240 95 :=
  upper_step 14 47 240 95 0
    (by decide) prime_14 upper_14_240 lower_14_5

theorem upper_16_240 : Upper (oddPrimorial 16) 240 95 :=
  upper_step 15 53 240 95 0
    (by decide) prime_15 upper_15_240 lower_15_4

theorem upper_17_240 : Upper (oddPrimorial 17) 240 95 :=
  upper_step 16 59 240 95 0
    (by decide) prime_16 upper_16_240 lower_16_4

theorem lower_17_3 : Lower (oddPrimorial 17) 3 0 :=
  lower_trivial _ _

theorem upper_18_240 : Upper (oddPrimorial 18) 240 95 :=
  upper_step 17 61 240 95 0
    (by decide) prime_17 upper_17_240 lower_17_3

theorem upper_19_240 : Upper (oddPrimorial 19) 240 95 :=
  upper_step 18 67 240 95 0
    (by decide) prime_18 upper_18_240 lower_18_3

theorem upper_20_240 : Upper (oddPrimorial 20) 240 95 :=
  upper_step 19 71 240 95 0
    (by decide) prime_19 upper_19_240 lower_19_3

theorem upper_21_240 : Upper (oddPrimorial 21) 240 95 :=
  upper_step 20 73 240 95 0
    (by decide) prime_20 upper_20_240 lower_20_3

theorem upper_22_240 : Upper (oddPrimorial 22) 240 95 :=
  upper_step 21 79 240 95 0
    (by decide) prime_21 upper_21_240 lower_21_3

theorem lower_22_2 : Lower (oddPrimorial 22) 2 0 :=
  lower_trivial _ _

theorem upper_23_240 : Upper (oddPrimorial 23) 240 95 :=
  upper_step 22 83 240 95 0
    (by decide) prime_22 upper_22_240 lower_22_2

theorem upper_24_240 : Upper (oddPrimorial 24) 240 95 :=
  upper_step 23 89 240 95 0
    (by decide) prime_23 upper_23_240 lower_23_2

theorem upper_25_240 : Upper (oddPrimorial 25) 240 95 :=
  upper_step 24 97 240 95 0
    (by decide) prime_24 upper_24_240 lower_24_2

theorem upper_26_240 : Upper (oddPrimorial 26) 240 95 :=
  upper_step 25 101 240 95 0
    (by decide) prime_25 upper_25_240 lower_25_2

theorem upper_27_240 : Upper (oddPrimorial 27) 240 95 :=
  upper_step 26 103 240 95 0
    (by decide) prime_26 upper_26_240 lower_26_2

theorem upper_28_240 : Upper (oddPrimorial 28) 240 95 :=
  upper_step 27 107 240 95 0
    (by decide) prime_27 upper_27_240 lower_27_2

theorem upper_29_240 : Upper (oddPrimorial 29) 240 95 :=
  upper_step 28 109 240 95 0
    (by decide) prime_28 upper_28_240 lower_28_2

theorem upper_30_240 : Upper (oddPrimorial 30) 240 95 :=
  upper_step 29 113 240 95 0
    (by decide) prime_29 upper_29_240 lower_29_2

theorem lower_30_1 : Lower (oddPrimorial 30) 1 0 :=
  lower_trivial _ _

theorem upper_31_240 : Upper (oddPrimorial 31) 240 95 :=
  upper_step 30 127 240 95 0
    (by decide) prime_30 upper_30_240 lower_30_1

theorem upper_32_240 : Upper (oddPrimorial 32) 240 95 :=
  upper_step 31 131 240 95 0
    (by decide) prime_31 upper_31_240 lower_31_1

theorem upper_33_240 : Upper (oddPrimorial 33) 240 95 :=
  upper_step 32 137 240 95 0
    (by decide) prime_32 upper_32_240 lower_32_1

theorem upper_34_240 : Upper (oddPrimorial 34) 240 95 :=
  upper_step 33 139 240 95 0
    (by decide) prime_33 upper_33_240 lower_33_1

theorem upper_35_240 : Upper (oddPrimorial 35) 240 95 :=
  upper_step 34 149 240 95 0
    (by decide) prime_34 upper_34_240 lower_34_1

theorem upper_36_240 : Upper (oddPrimorial 36) 240 95 :=
  upper_step 35 151 240 95 0
    (by decide) prime_35 upper_35_240 lower_35_1

theorem upper_37_240 : Upper (oddPrimorial 37) 240 95 :=
  upper_step 36 157 240 95 0
    (by decide) prime_36 upper_36_240 lower_36_1

theorem upper_38_240 : Upper (oddPrimorial 38) 240 95 :=
  upper_step 37 163 240 95 0
    (by decide) prime_37 upper_37_240 lower_37_1

theorem upper_39_240 : Upper (oddPrimorial 39) 240 95 :=
  upper_step 38 167 240 95 0
    (by decide) prime_38 upper_38_240 lower_38_1

theorem upper_40_240 : Upper (oddPrimorial 40) 240 95 :=
  upper_step 39 173 240 95 0
    (by decide) prime_39 upper_39_240 lower_39_1

theorem upper_41_240 : Upper (oddPrimorial 41) 240 95 :=
  upper_step 40 179 240 95 0
    (by decide) prime_40 upper_40_240 lower_40_1

theorem lower_41_1 : Lower (oddPrimorial 41) 1 0 :=
  lower_trivial _ _

theorem upper_42_240 : Upper (oddPrimorial 42) 240 95 :=
  upper_step 41 181 240 95 0
    (by decide) prime_41 upper_41_240 lower_41_1

theorem lower_43_45831 : Lower (oddPrimorial 43) 45831 7802 :=
  lower_step 42 191 45831 7897 95
    (by decide) prime_42 lower_42_45831 upper_42_240

theorem upper_6_238 : Upper (oddPrimorial 6) 238 96 :=
  upper_base 238 96 wheel_upper_238

theorem upper_7_238 : Upper (oddPrimorial 7) 238 94 :=
  upper_step 6 17 238 96 2
    (by decide) prime_6 upper_6_238 lower_6_14

theorem upper_8_238 : Upper (oddPrimorial 8) 238 94 :=
  upper_step 7 19 238 94 0
    (by decide) prime_7 upper_7_238 lower_7_12

theorem upper_9_238 : Upper (oddPrimorial 9) 238 94 :=
  upper_step 8 23 238 94 0
    (by decide) prime_8 upper_8_238 lower_8_10

theorem upper_10_238 : Upper (oddPrimorial 10) 238 94 :=
  upper_step 9 29 238 94 0
    (by decide) prime_9 upper_9_238 lower_9_8

theorem upper_11_238 : Upper (oddPrimorial 11) 238 94 :=
  upper_step 10 31 238 94 0
    (by decide) prime_10 upper_10_238 lower_10_7

theorem upper_12_238 : Upper (oddPrimorial 12) 238 94 :=
  upper_step 11 37 238 94 0
    (by decide) prime_11 upper_11_238 lower_11_6

theorem upper_13_238 : Upper (oddPrimorial 13) 238 94 :=
  upper_step 12 41 238 94 0
    (by decide) prime_12 upper_12_238 lower_12_5

theorem upper_14_238 : Upper (oddPrimorial 14) 238 94 :=
  upper_step 13 43 238 94 0
    (by decide) prime_13 upper_13_238 lower_13_5

theorem upper_15_238 : Upper (oddPrimorial 15) 238 94 :=
  upper_step 14 47 238 94 0
    (by decide) prime_14 upper_14_238 lower_14_5

theorem upper_16_238 : Upper (oddPrimorial 16) 238 94 :=
  upper_step 15 53 238 94 0
    (by decide) prime_15 upper_15_238 lower_15_4

theorem upper_17_238 : Upper (oddPrimorial 17) 238 94 :=
  upper_step 16 59 238 94 0
    (by decide) prime_16 upper_16_238 lower_16_4

theorem upper_18_238 : Upper (oddPrimorial 18) 238 94 :=
  upper_step 17 61 238 94 0
    (by decide) prime_17 upper_17_238 lower_17_3

theorem upper_19_238 : Upper (oddPrimorial 19) 238 94 :=
  upper_step 18 67 238 94 0
    (by decide) prime_18 upper_18_238 lower_18_3

theorem upper_20_238 : Upper (oddPrimorial 20) 238 94 :=
  upper_step 19 71 238 94 0
    (by decide) prime_19 upper_19_238 lower_19_3

theorem upper_21_238 : Upper (oddPrimorial 21) 238 94 :=
  upper_step 20 73 238 94 0
    (by decide) prime_20 upper_20_238 lower_20_3

theorem upper_22_238 : Upper (oddPrimorial 22) 238 94 :=
  upper_step 21 79 238 94 0
    (by decide) prime_21 upper_21_238 lower_21_3

theorem upper_23_238 : Upper (oddPrimorial 23) 238 94 :=
  upper_step 22 83 238 94 0
    (by decide) prime_22 upper_22_238 lower_22_2

theorem upper_24_238 : Upper (oddPrimorial 24) 238 94 :=
  upper_step 23 89 238 94 0
    (by decide) prime_23 upper_23_238 lower_23_2

theorem upper_25_238 : Upper (oddPrimorial 25) 238 94 :=
  upper_step 24 97 238 94 0
    (by decide) prime_24 upper_24_238 lower_24_2

theorem upper_26_238 : Upper (oddPrimorial 26) 238 94 :=
  upper_step 25 101 238 94 0
    (by decide) prime_25 upper_25_238 lower_25_2

theorem upper_27_238 : Upper (oddPrimorial 27) 238 94 :=
  upper_step 26 103 238 94 0
    (by decide) prime_26 upper_26_238 lower_26_2

theorem upper_28_238 : Upper (oddPrimorial 28) 238 94 :=
  upper_step 27 107 238 94 0
    (by decide) prime_27 upper_27_238 lower_27_2

theorem upper_29_238 : Upper (oddPrimorial 29) 238 94 :=
  upper_step 28 109 238 94 0
    (by decide) prime_28 upper_28_238 lower_28_2

theorem upper_30_238 : Upper (oddPrimorial 30) 238 94 :=
  upper_step 29 113 238 94 0
    (by decide) prime_29 upper_29_238 lower_29_2

theorem upper_31_238 : Upper (oddPrimorial 31) 238 94 :=
  upper_step 30 127 238 94 0
    (by decide) prime_30 upper_30_238 lower_30_1

theorem upper_32_238 : Upper (oddPrimorial 32) 238 94 :=
  upper_step 31 131 238 94 0
    (by decide) prime_31 upper_31_238 lower_31_1

theorem upper_33_238 : Upper (oddPrimorial 33) 238 94 :=
  upper_step 32 137 238 94 0
    (by decide) prime_32 upper_32_238 lower_32_1

theorem upper_34_238 : Upper (oddPrimorial 34) 238 94 :=
  upper_step 33 139 238 94 0
    (by decide) prime_33 upper_33_238 lower_33_1

theorem upper_35_238 : Upper (oddPrimorial 35) 238 94 :=
  upper_step 34 149 238 94 0
    (by decide) prime_34 upper_34_238 lower_34_1

theorem upper_36_238 : Upper (oddPrimorial 36) 238 94 :=
  upper_step 35 151 238 94 0
    (by decide) prime_35 upper_35_238 lower_35_1

theorem upper_37_238 : Upper (oddPrimorial 37) 238 94 :=
  upper_step 36 157 238 94 0
    (by decide) prime_36 upper_36_238 lower_36_1

theorem upper_38_238 : Upper (oddPrimorial 38) 238 94 :=
  upper_step 37 163 238 94 0
    (by decide) prime_37 upper_37_238 lower_37_1

theorem upper_39_238 : Upper (oddPrimorial 39) 238 94 :=
  upper_step 38 167 238 94 0
    (by decide) prime_38 upper_38_238 lower_38_1

theorem upper_40_238 : Upper (oddPrimorial 40) 238 94 :=
  upper_step 39 173 238 94 0
    (by decide) prime_39 upper_39_238 lower_39_1

theorem upper_41_238 : Upper (oddPrimorial 41) 238 94 :=
  upper_step 40 179 238 94 0
    (by decide) prime_40 upper_40_238 lower_40_1

theorem upper_42_238 : Upper (oddPrimorial 42) 238 94 :=
  upper_step 41 181 238 94 0
    (by decide) prime_41 upper_41_238 lower_41_1

theorem lower_42_1 : Lower (oddPrimorial 42) 1 0 :=
  lower_trivial _ _

theorem upper_43_238 : Upper (oddPrimorial 43) 238 94 :=
  upper_step 42 191 238 94 0
    (by decide) prime_42 upper_42_238 lower_42_1

theorem lower_44_45831 : Lower (oddPrimorial 44) 45831 7708 :=
  lower_step 43 193 45831 7802 94
    (by decide) prime_43 lower_43_45831 upper_43_238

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

theorem lower_21_2 : Lower (oddPrimorial 21) 2 0 :=
  lower_trivial _ _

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

theorem lower_43_1 : Lower (oddPrimorial 43) 1 0 :=
  lower_trivial _ _

theorem upper_44_233 : Upper (oddPrimorial 44) 233 92 :=
  upper_step 43 193 233 92 0
    (by decide) prime_43 upper_43_233 lower_43_1

theorem lower_45_45831 : Lower (oddPrimorial 45) 45831 7616 :=
  lower_step 44 197 45831 7708 92
    (by decide) prime_44 lower_44_45831 upper_44_233

theorem upper_6_231 : Upper (oddPrimorial 6) 231 93 :=
  upper_base 231 93 wheel_upper_231

theorem upper_7_231 : Upper (oddPrimorial 7) 231 91 :=
  upper_step 6 17 231 93 2
    (by decide) prime_6 upper_6_231 lower_6_13

theorem upper_8_231 : Upper (oddPrimorial 8) 231 91 :=
  upper_step 7 19 231 91 0
    (by decide) prime_7 upper_7_231 lower_7_12

theorem upper_9_231 : Upper (oddPrimorial 9) 231 91 :=
  upper_step 8 23 231 91 0
    (by decide) prime_8 upper_8_231 lower_8_10

theorem lower_9_7 : Lower (oddPrimorial 9) 7 0 :=
  lower_trivial _ _

theorem upper_10_231 : Upper (oddPrimorial 10) 231 91 :=
  upper_step 9 29 231 91 0
    (by decide) prime_9 upper_9_231 lower_9_7

theorem upper_11_231 : Upper (oddPrimorial 11) 231 91 :=
  upper_step 10 31 231 91 0
    (by decide) prime_10 upper_10_231 lower_10_7

theorem upper_12_231 : Upper (oddPrimorial 12) 231 91 :=
  upper_step 11 37 231 91 0
    (by decide) prime_11 upper_11_231 lower_11_6

theorem upper_13_231 : Upper (oddPrimorial 13) 231 91 :=
  upper_step 12 41 231 91 0
    (by decide) prime_12 upper_12_231 lower_12_5

theorem upper_14_231 : Upper (oddPrimorial 14) 231 91 :=
  upper_step 13 43 231 91 0
    (by decide) prime_13 upper_13_231 lower_13_5

theorem upper_15_231 : Upper (oddPrimorial 15) 231 91 :=
  upper_step 14 47 231 91 0
    (by decide) prime_14 upper_14_231 lower_14_4

theorem upper_16_231 : Upper (oddPrimorial 16) 231 91 :=
  upper_step 15 53 231 91 0
    (by decide) prime_15 upper_15_231 lower_15_4

theorem upper_17_231 : Upper (oddPrimorial 17) 231 91 :=
  upper_step 16 59 231 91 0
    (by decide) prime_16 upper_16_231 lower_16_3

theorem upper_18_231 : Upper (oddPrimorial 18) 231 91 :=
  upper_step 17 61 231 91 0
    (by decide) prime_17 upper_17_231 lower_17_3

theorem upper_19_231 : Upper (oddPrimorial 19) 231 91 :=
  upper_step 18 67 231 91 0
    (by decide) prime_18 upper_18_231 lower_18_3

theorem upper_20_231 : Upper (oddPrimorial 20) 231 91 :=
  upper_step 19 71 231 91 0
    (by decide) prime_19 upper_19_231 lower_19_3

theorem upper_21_231 : Upper (oddPrimorial 21) 231 91 :=
  upper_step 20 73 231 91 0
    (by decide) prime_20 upper_20_231 lower_20_3

theorem upper_22_231 : Upper (oddPrimorial 22) 231 91 :=
  upper_step 21 79 231 91 0
    (by decide) prime_21 upper_21_231 lower_21_2

theorem upper_23_231 : Upper (oddPrimorial 23) 231 91 :=
  upper_step 22 83 231 91 0
    (by decide) prime_22 upper_22_231 lower_22_2

theorem upper_24_231 : Upper (oddPrimorial 24) 231 91 :=
  upper_step 23 89 231 91 0
    (by decide) prime_23 upper_23_231 lower_23_2

theorem upper_25_231 : Upper (oddPrimorial 25) 231 91 :=
  upper_step 24 97 231 91 0
    (by decide) prime_24 upper_24_231 lower_24_2

theorem upper_26_231 : Upper (oddPrimorial 26) 231 91 :=
  upper_step 25 101 231 91 0
    (by decide) prime_25 upper_25_231 lower_25_2

theorem upper_27_231 : Upper (oddPrimorial 27) 231 91 :=
  upper_step 26 103 231 91 0
    (by decide) prime_26 upper_26_231 lower_26_2

theorem upper_28_231 : Upper (oddPrimorial 28) 231 91 :=
  upper_step 27 107 231 91 0
    (by decide) prime_27 upper_27_231 lower_27_2

theorem upper_29_231 : Upper (oddPrimorial 29) 231 91 :=
  upper_step 28 109 231 91 0
    (by decide) prime_28 upper_28_231 lower_28_2

theorem upper_30_231 : Upper (oddPrimorial 30) 231 91 :=
  upper_step 29 113 231 91 0
    (by decide) prime_29 upper_29_231 lower_29_2

theorem upper_31_231 : Upper (oddPrimorial 31) 231 91 :=
  upper_step 30 127 231 91 0
    (by decide) prime_30 upper_30_231 lower_30_1

theorem upper_32_231 : Upper (oddPrimorial 32) 231 91 :=
  upper_step 31 131 231 91 0
    (by decide) prime_31 upper_31_231 lower_31_1

theorem upper_33_231 : Upper (oddPrimorial 33) 231 91 :=
  upper_step 32 137 231 91 0
    (by decide) prime_32 upper_32_231 lower_32_1

theorem upper_34_231 : Upper (oddPrimorial 34) 231 91 :=
  upper_step 33 139 231 91 0
    (by decide) prime_33 upper_33_231 lower_33_1

theorem upper_35_231 : Upper (oddPrimorial 35) 231 91 :=
  upper_step 34 149 231 91 0
    (by decide) prime_34 upper_34_231 lower_34_1

theorem upper_36_231 : Upper (oddPrimorial 36) 231 91 :=
  upper_step 35 151 231 91 0
    (by decide) prime_35 upper_35_231 lower_35_1

theorem upper_37_231 : Upper (oddPrimorial 37) 231 91 :=
  upper_step 36 157 231 91 0
    (by decide) prime_36 upper_36_231 lower_36_1

theorem upper_38_231 : Upper (oddPrimorial 38) 231 91 :=
  upper_step 37 163 231 91 0
    (by decide) prime_37 upper_37_231 lower_37_1

theorem upper_39_231 : Upper (oddPrimorial 39) 231 91 :=
  upper_step 38 167 231 91 0
    (by decide) prime_38 upper_38_231 lower_38_1

theorem upper_40_231 : Upper (oddPrimorial 40) 231 91 :=
  upper_step 39 173 231 91 0
    (by decide) prime_39 upper_39_231 lower_39_1

theorem upper_41_231 : Upper (oddPrimorial 41) 231 91 :=
  upper_step 40 179 231 91 0
    (by decide) prime_40 upper_40_231 lower_40_1

theorem upper_42_231 : Upper (oddPrimorial 42) 231 91 :=
  upper_step 41 181 231 91 0
    (by decide) prime_41 upper_41_231 lower_41_1

theorem upper_43_231 : Upper (oddPrimorial 43) 231 91 :=
  upper_step 42 191 231 91 0
    (by decide) prime_42 upper_42_231 lower_42_1

theorem upper_44_231 : Upper (oddPrimorial 44) 231 91 :=
  upper_step 43 193 231 91 0
    (by decide) prime_43 upper_43_231 lower_43_1

theorem lower_44_1 : Lower (oddPrimorial 44) 1 0 :=
  lower_trivial _ _

theorem upper_45_231 : Upper (oddPrimorial 45) 231 91 :=
  upper_step 44 197 231 91 0
    (by decide) prime_44 upper_44_231 lower_44_1

theorem lower_46_45831 : Lower (oddPrimorial 46) 45831 7525 :=
  lower_step 45 199 45831 7616 91
    (by decide) prime_45 lower_45_45831 upper_45_231

theorem upper_6_218 : Upper (oddPrimorial 6) 218 88 :=
  upper_base 218 88 wheel_upper_218

theorem lower_6_12 : Lower (oddPrimorial 6) 12 1 :=
  lower_base 12 1 wheel_lower_12

theorem upper_7_218 : Upper (oddPrimorial 7) 218 87 :=
  upper_step 6 17 218 88 1
    (by decide) prime_6 upper_6_218 lower_6_12

theorem lower_7_11 : Lower (oddPrimorial 7) 11 0 :=
  lower_trivial _ _

theorem upper_8_218 : Upper (oddPrimorial 8) 218 87 :=
  upper_step 7 19 218 87 0
    (by decide) prime_7 upper_7_218 lower_7_11

theorem lower_8_9 : Lower (oddPrimorial 8) 9 0 :=
  lower_trivial _ _

theorem upper_9_218 : Upper (oddPrimorial 9) 218 87 :=
  upper_step 8 23 218 87 0
    (by decide) prime_8 upper_8_218 lower_8_9

theorem upper_10_218 : Upper (oddPrimorial 10) 218 87 :=
  upper_step 9 29 218 87 0
    (by decide) prime_9 upper_9_218 lower_9_7

theorem upper_11_218 : Upper (oddPrimorial 11) 218 87 :=
  upper_step 10 31 218 87 0
    (by decide) prime_10 upper_10_218 lower_10_7

theorem lower_11_5 : Lower (oddPrimorial 11) 5 0 :=
  lower_trivial _ _

theorem upper_12_218 : Upper (oddPrimorial 12) 218 87 :=
  upper_step 11 37 218 87 0
    (by decide) prime_11 upper_11_218 lower_11_5

theorem upper_13_218 : Upper (oddPrimorial 13) 218 87 :=
  upper_step 12 41 218 87 0
    (by decide) prime_12 upper_12_218 lower_12_5

theorem upper_14_218 : Upper (oddPrimorial 14) 218 87 :=
  upper_step 13 43 218 87 0
    (by decide) prime_13 upper_13_218 lower_13_5

theorem upper_15_218 : Upper (oddPrimorial 15) 218 87 :=
  upper_step 14 47 218 87 0
    (by decide) prime_14 upper_14_218 lower_14_4

theorem upper_16_218 : Upper (oddPrimorial 16) 218 87 :=
  upper_step 15 53 218 87 0
    (by decide) prime_15 upper_15_218 lower_15_4

theorem upper_17_218 : Upper (oddPrimorial 17) 218 87 :=
  upper_step 16 59 218 87 0
    (by decide) prime_16 upper_16_218 lower_16_3

theorem upper_18_218 : Upper (oddPrimorial 18) 218 87 :=
  upper_step 17 61 218 87 0
    (by decide) prime_17 upper_17_218 lower_17_3

theorem upper_19_218 : Upper (oddPrimorial 19) 218 87 :=
  upper_step 18 67 218 87 0
    (by decide) prime_18 upper_18_218 lower_18_3

theorem upper_20_218 : Upper (oddPrimorial 20) 218 87 :=
  upper_step 19 71 218 87 0
    (by decide) prime_19 upper_19_218 lower_19_3

theorem lower_20_2 : Lower (oddPrimorial 20) 2 0 :=
  lower_trivial _ _

theorem upper_21_218 : Upper (oddPrimorial 21) 218 87 :=
  upper_step 20 73 218 87 0
    (by decide) prime_20 upper_20_218 lower_20_2

theorem upper_22_218 : Upper (oddPrimorial 22) 218 87 :=
  upper_step 21 79 218 87 0
    (by decide) prime_21 upper_21_218 lower_21_2

theorem upper_23_218 : Upper (oddPrimorial 23) 218 87 :=
  upper_step 22 83 218 87 0
    (by decide) prime_22 upper_22_218 lower_22_2

theorem upper_24_218 : Upper (oddPrimorial 24) 218 87 :=
  upper_step 23 89 218 87 0
    (by decide) prime_23 upper_23_218 lower_23_2

theorem upper_25_218 : Upper (oddPrimorial 25) 218 87 :=
  upper_step 24 97 218 87 0
    (by decide) prime_24 upper_24_218 lower_24_2

theorem upper_26_218 : Upper (oddPrimorial 26) 218 87 :=
  upper_step 25 101 218 87 0
    (by decide) prime_25 upper_25_218 lower_25_2

theorem upper_27_218 : Upper (oddPrimorial 27) 218 87 :=
  upper_step 26 103 218 87 0
    (by decide) prime_26 upper_26_218 lower_26_2

theorem upper_28_218 : Upper (oddPrimorial 28) 218 87 :=
  upper_step 27 107 218 87 0
    (by decide) prime_27 upper_27_218 lower_27_2

theorem upper_29_218 : Upper (oddPrimorial 29) 218 87 :=
  upper_step 28 109 218 87 0
    (by decide) prime_28 upper_28_218 lower_28_2

theorem lower_29_1 : Lower (oddPrimorial 29) 1 0 :=
  lower_trivial _ _

theorem upper_30_218 : Upper (oddPrimorial 30) 218 87 :=
  upper_step 29 113 218 87 0
    (by decide) prime_29 upper_29_218 lower_29_1

theorem upper_31_218 : Upper (oddPrimorial 31) 218 87 :=
  upper_step 30 127 218 87 0
    (by decide) prime_30 upper_30_218 lower_30_1

theorem upper_32_218 : Upper (oddPrimorial 32) 218 87 :=
  upper_step 31 131 218 87 0
    (by decide) prime_31 upper_31_218 lower_31_1

theorem upper_33_218 : Upper (oddPrimorial 33) 218 87 :=
  upper_step 32 137 218 87 0
    (by decide) prime_32 upper_32_218 lower_32_1

theorem upper_34_218 : Upper (oddPrimorial 34) 218 87 :=
  upper_step 33 139 218 87 0
    (by decide) prime_33 upper_33_218 lower_33_1

theorem upper_35_218 : Upper (oddPrimorial 35) 218 87 :=
  upper_step 34 149 218 87 0
    (by decide) prime_34 upper_34_218 lower_34_1

theorem upper_36_218 : Upper (oddPrimorial 36) 218 87 :=
  upper_step 35 151 218 87 0
    (by decide) prime_35 upper_35_218 lower_35_1

theorem upper_37_218 : Upper (oddPrimorial 37) 218 87 :=
  upper_step 36 157 218 87 0
    (by decide) prime_36 upper_36_218 lower_36_1

theorem upper_38_218 : Upper (oddPrimorial 38) 218 87 :=
  upper_step 37 163 218 87 0
    (by decide) prime_37 upper_37_218 lower_37_1

theorem upper_39_218 : Upper (oddPrimorial 39) 218 87 :=
  upper_step 38 167 218 87 0
    (by decide) prime_38 upper_38_218 lower_38_1

theorem upper_40_218 : Upper (oddPrimorial 40) 218 87 :=
  upper_step 39 173 218 87 0
    (by decide) prime_39 upper_39_218 lower_39_1

theorem upper_41_218 : Upper (oddPrimorial 41) 218 87 :=
  upper_step 40 179 218 87 0
    (by decide) prime_40 upper_40_218 lower_40_1

theorem upper_42_218 : Upper (oddPrimorial 42) 218 87 :=
  upper_step 41 181 218 87 0
    (by decide) prime_41 upper_41_218 lower_41_1

theorem upper_43_218 : Upper (oddPrimorial 43) 218 87 :=
  upper_step 42 191 218 87 0
    (by decide) prime_42 upper_42_218 lower_42_1

theorem upper_44_218 : Upper (oddPrimorial 44) 218 87 :=
  upper_step 43 193 218 87 0
    (by decide) prime_43 upper_43_218 lower_43_1

theorem upper_45_218 : Upper (oddPrimorial 45) 218 87 :=
  upper_step 44 197 218 87 0
    (by decide) prime_44 upper_44_218 lower_44_1

theorem lower_45_1 : Lower (oddPrimorial 45) 1 0 :=
  lower_trivial _ _

theorem upper_46_218 : Upper (oddPrimorial 46) 218 87 :=
  upper_step 45 199 218 87 0
    (by decide) prime_45 upper_45_218 lower_45_1

theorem lower_47_45831 : Lower (oddPrimorial 47) 45831 7438 :=
  lower_step 46 211 45831 7525 87
    (by decide) prime_46 lower_46_45831 upper_46_218

theorem upper_6_206 : Upper (oddPrimorial 6) 206 83 :=
  upper_base 206 83 wheel_upper_206

theorem upper_7_206 : Upper (oddPrimorial 7) 206 82 :=
  upper_step 6 17 206 83 1
    (by decide) prime_6 upper_6_206 lower_6_12

theorem lower_7_10 : Lower (oddPrimorial 7) 10 0 :=
  lower_trivial _ _

theorem upper_8_206 : Upper (oddPrimorial 8) 206 82 :=
  upper_step 7 19 206 82 0
    (by decide) prime_7 upper_7_206 lower_7_10

end JacobsthalH335
