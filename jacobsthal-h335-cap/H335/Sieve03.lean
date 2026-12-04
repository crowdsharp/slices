import H335.Sieve02


namespace JacobsthalH335
open JacobsthalFormal

theorem upper_7_304 : Upper (oddPrimorial 7) 304 119 :=
  upper_step 6 17 304 122 3
    (by decide) prime_6 upper_6_304 lower_6_17

theorem upper_8_304 : Upper (oddPrimorial 8) 304 118 :=
  upper_step 7 19 304 119 1
    (by decide) prime_7 upper_7_304 lower_7_16

theorem upper_9_304 : Upper (oddPrimorial 9) 304 118 :=
  upper_step 8 23 304 118 0
    (by decide) prime_8 upper_8_304 lower_8_13

theorem upper_10_304 : Upper (oddPrimorial 10) 304 118 :=
  upper_step 9 29 304 118 0
    (by decide) prime_9 upper_9_304 lower_9_10

theorem upper_11_304 : Upper (oddPrimorial 11) 304 118 :=
  upper_step 10 31 304 118 0
    (by decide) prime_10 upper_10_304 lower_10_9

theorem upper_12_304 : Upper (oddPrimorial 12) 304 118 :=
  upper_step 11 37 304 118 0
    (by decide) prime_11 upper_11_304 lower_11_8

theorem upper_13_304 : Upper (oddPrimorial 13) 304 118 :=
  upper_step 12 41 304 118 0
    (by decide) prime_12 upper_12_304 lower_12_7

theorem upper_14_304 : Upper (oddPrimorial 14) 304 118 :=
  upper_step 13 43 304 118 0
    (by decide) prime_13 upper_13_304 lower_13_7

theorem upper_15_304 : Upper (oddPrimorial 15) 304 118 :=
  upper_step 14 47 304 118 0
    (by decide) prime_14 upper_14_304 lower_14_6

theorem upper_16_304 : Upper (oddPrimorial 16) 304 118 :=
  upper_step 15 53 304 118 0
    (by decide) prime_15 upper_15_304 lower_15_5

theorem upper_17_304 : Upper (oddPrimorial 17) 304 118 :=
  upper_step 16 59 304 118 0
    (by decide) prime_16 upper_16_304 lower_16_5

theorem lower_17_4 : Lower (oddPrimorial 17) 4 0 :=
  lower_trivial _ _

theorem upper_18_304 : Upper (oddPrimorial 18) 304 118 :=
  upper_step 17 61 304 118 0
    (by decide) prime_17 upper_17_304 lower_17_4

theorem upper_19_304 : Upper (oddPrimorial 19) 304 118 :=
  upper_step 18 67 304 118 0
    (by decide) prime_18 upper_18_304 lower_18_4

theorem upper_20_304 : Upper (oddPrimorial 20) 304 118 :=
  upper_step 19 71 304 118 0
    (by decide) prime_19 upper_19_304 lower_19_4

theorem upper_21_304 : Upper (oddPrimorial 21) 304 118 :=
  upper_step 20 73 304 118 0
    (by decide) prime_20 upper_20_304 lower_20_4

theorem upper_22_304 : Upper (oddPrimorial 22) 304 118 :=
  upper_step 21 79 304 118 0
    (by decide) prime_21 upper_21_304 lower_21_3

theorem upper_23_304 : Upper (oddPrimorial 23) 304 118 :=
  upper_step 22 83 304 118 0
    (by decide) prime_22 upper_22_304 lower_22_3

theorem upper_24_304 : Upper (oddPrimorial 24) 304 118 :=
  upper_step 23 89 304 118 0
    (by decide) prime_23 upper_23_304 lower_23_3

theorem upper_25_304 : Upper (oddPrimorial 25) 304 118 :=
  upper_step 24 97 304 118 0
    (by decide) prime_24 upper_24_304 lower_24_3

theorem upper_26_304 : Upper (oddPrimorial 26) 304 118 :=
  upper_step 25 101 304 118 0
    (by decide) prime_25 upper_25_304 lower_25_3

theorem upper_27_304 : Upper (oddPrimorial 27) 304 118 :=
  upper_step 26 103 304 118 0
    (by decide) prime_26 upper_26_304 lower_26_2

theorem upper_28_304 : Upper (oddPrimorial 28) 304 118 :=
  upper_step 27 107 304 118 0
    (by decide) prime_27 upper_27_304 lower_27_2

theorem upper_29_304 : Upper (oddPrimorial 29) 304 118 :=
  upper_step 28 109 304 118 0
    (by decide) prime_28 upper_28_304 lower_28_2

theorem upper_30_304 : Upper (oddPrimorial 30) 304 118 :=
  upper_step 29 113 304 118 0
    (by decide) prime_29 upper_29_304 lower_29_2

theorem upper_31_304 : Upper (oddPrimorial 31) 304 118 :=
  upper_step 30 127 304 118 0
    (by decide) prime_30 upper_30_304 lower_30_2

theorem upper_32_304 : Upper (oddPrimorial 32) 304 118 :=
  upper_step 31 131 304 118 0
    (by decide) prime_31 upper_31_304 lower_31_2

theorem upper_33_304 : Upper (oddPrimorial 33) 304 118 :=
  upper_step 32 137 304 118 0
    (by decide) prime_32 upper_32_304 lower_32_2

theorem upper_34_304 : Upper (oddPrimorial 34) 304 118 :=
  upper_step 33 139 304 118 0
    (by decide) prime_33 upper_33_304 lower_33_2

theorem lower_34_2 : Lower (oddPrimorial 34) 2 0 :=
  lower_trivial _ _

theorem upper_35_304 : Upper (oddPrimorial 35) 304 118 :=
  upper_step 34 149 304 118 0
    (by decide) prime_34 upper_34_304 lower_34_2

theorem lower_36_45831 : Lower (oddPrimorial 36) 45831 8533 :=
  lower_step 35 151 45831 8651 118
    (by decide) prime_35 lower_35_45831 upper_35_304

theorem upper_6_292 : Upper (oddPrimorial 6) 292 117 :=
  upper_base 292 117 wheel_upper_292

theorem upper_7_292 : Upper (oddPrimorial 7) 292 114 :=
  upper_step 6 17 292 117 3
    (by decide) prime_6 upper_6_292 lower_6_17

theorem lower_6_15 : Lower (oddPrimorial 6) 15 2 :=
  lower_base 15 2 wheel_lower_15

theorem lower_7_15 : Lower (oddPrimorial 7) 15 1 :=
  lower_step 6 17 15 2 1
    (by decide) prime_6 lower_6_15 upper_6_1

theorem upper_8_292 : Upper (oddPrimorial 8) 292 113 :=
  upper_step 7 19 292 114 1
    (by decide) prime_7 upper_7_292 lower_7_15

theorem lower_8_12 : Lower (oddPrimorial 8) 12 0 :=
  lower_trivial _ _

theorem upper_9_292 : Upper (oddPrimorial 9) 292 113 :=
  upper_step 8 23 292 113 0
    (by decide) prime_8 upper_8_292 lower_8_12

theorem upper_10_292 : Upper (oddPrimorial 10) 292 113 :=
  upper_step 9 29 292 113 0
    (by decide) prime_9 upper_9_292 lower_9_10

theorem upper_11_292 : Upper (oddPrimorial 11) 292 113 :=
  upper_step 10 31 292 113 0
    (by decide) prime_10 upper_10_292 lower_10_9

theorem lower_11_7 : Lower (oddPrimorial 11) 7 0 :=
  lower_trivial _ _

theorem upper_12_292 : Upper (oddPrimorial 12) 292 113 :=
  upper_step 11 37 292 113 0
    (by decide) prime_11 upper_11_292 lower_11_7

theorem upper_13_292 : Upper (oddPrimorial 13) 292 113 :=
  upper_step 12 41 292 113 0
    (by decide) prime_12 upper_12_292 lower_12_7

theorem lower_13_6 : Lower (oddPrimorial 13) 6 0 :=
  lower_trivial _ _

theorem upper_14_292 : Upper (oddPrimorial 14) 292 113 :=
  upper_step 13 43 292 113 0
    (by decide) prime_13 upper_13_292 lower_13_6

theorem upper_15_292 : Upper (oddPrimorial 15) 292 113 :=
  upper_step 14 47 292 113 0
    (by decide) prime_14 upper_14_292 lower_14_6

theorem upper_16_292 : Upper (oddPrimorial 16) 292 113 :=
  upper_step 15 53 292 113 0
    (by decide) prime_15 upper_15_292 lower_15_5

theorem lower_16_4 : Lower (oddPrimorial 16) 4 0 :=
  lower_trivial _ _

theorem upper_17_292 : Upper (oddPrimorial 17) 292 113 :=
  upper_step 16 59 292 113 0
    (by decide) prime_16 upper_16_292 lower_16_4

theorem upper_18_292 : Upper (oddPrimorial 18) 292 113 :=
  upper_step 17 61 292 113 0
    (by decide) prime_17 upper_17_292 lower_17_4

theorem upper_19_292 : Upper (oddPrimorial 19) 292 113 :=
  upper_step 18 67 292 113 0
    (by decide) prime_18 upper_18_292 lower_18_4

theorem upper_20_292 : Upper (oddPrimorial 20) 292 113 :=
  upper_step 19 71 292 113 0
    (by decide) prime_19 upper_19_292 lower_19_4

theorem upper_21_292 : Upper (oddPrimorial 21) 292 113 :=
  upper_step 20 73 292 113 0
    (by decide) prime_20 upper_20_292 lower_20_4

theorem upper_22_292 : Upper (oddPrimorial 22) 292 113 :=
  upper_step 21 79 292 113 0
    (by decide) prime_21 upper_21_292 lower_21_3

theorem upper_23_292 : Upper (oddPrimorial 23) 292 113 :=
  upper_step 22 83 292 113 0
    (by decide) prime_22 upper_22_292 lower_22_3

theorem upper_24_292 : Upper (oddPrimorial 24) 292 113 :=
  upper_step 23 89 292 113 0
    (by decide) prime_23 upper_23_292 lower_23_3

theorem upper_25_292 : Upper (oddPrimorial 25) 292 113 :=
  upper_step 24 97 292 113 0
    (by decide) prime_24 upper_24_292 lower_24_3

theorem lower_25_2 : Lower (oddPrimorial 25) 2 0 :=
  lower_trivial _ _

theorem upper_26_292 : Upper (oddPrimorial 26) 292 113 :=
  upper_step 25 101 292 113 0
    (by decide) prime_25 upper_25_292 lower_25_2

theorem upper_27_292 : Upper (oddPrimorial 27) 292 113 :=
  upper_step 26 103 292 113 0
    (by decide) prime_26 upper_26_292 lower_26_2

theorem upper_28_292 : Upper (oddPrimorial 28) 292 113 :=
  upper_step 27 107 292 113 0
    (by decide) prime_27 upper_27_292 lower_27_2

theorem upper_29_292 : Upper (oddPrimorial 29) 292 113 :=
  upper_step 28 109 292 113 0
    (by decide) prime_28 upper_28_292 lower_28_2

theorem upper_30_292 : Upper (oddPrimorial 30) 292 113 :=
  upper_step 29 113 292 113 0
    (by decide) prime_29 upper_29_292 lower_29_2

theorem upper_31_292 : Upper (oddPrimorial 31) 292 113 :=
  upper_step 30 127 292 113 0
    (by decide) prime_30 upper_30_292 lower_30_2

theorem upper_32_292 : Upper (oddPrimorial 32) 292 113 :=
  upper_step 31 131 292 113 0
    (by decide) prime_31 upper_31_292 lower_31_2

theorem upper_33_292 : Upper (oddPrimorial 33) 292 113 :=
  upper_step 32 137 292 113 0
    (by decide) prime_32 upper_32_292 lower_32_2

theorem upper_34_292 : Upper (oddPrimorial 34) 292 113 :=
  upper_step 33 139 292 113 0
    (by decide) prime_33 upper_33_292 lower_33_2

theorem lower_34_1 : Lower (oddPrimorial 34) 1 0 :=
  lower_trivial _ _

theorem upper_35_292 : Upper (oddPrimorial 35) 292 113 :=
  upper_step 34 149 292 113 0
    (by decide) prime_34 upper_34_292 lower_34_1

theorem lower_35_1 : Lower (oddPrimorial 35) 1 0 :=
  lower_trivial _ _

theorem upper_36_292 : Upper (oddPrimorial 36) 292 113 :=
  upper_step 35 151 292 113 0
    (by decide) prime_35 upper_35_292 lower_35_1

theorem lower_37_45831 : Lower (oddPrimorial 37) 45831 8420 :=
  lower_step 36 157 45831 8533 113
    (by decide) prime_36 lower_36_45831 upper_36_292

theorem upper_6_282 : Upper (oddPrimorial 6) 282 113 :=
  upper_base 282 113 wheel_upper_282

theorem upper_7_282 : Upper (oddPrimorial 7) 282 111 :=
  upper_step 6 17 282 113 2
    (by decide) prime_6 upper_6_282 lower_6_16

theorem lower_6_14 : Lower (oddPrimorial 6) 14 2 :=
  lower_base 14 2 wheel_lower_14

theorem lower_7_14 : Lower (oddPrimorial 7) 14 1 :=
  lower_step 6 17 14 2 1
    (by decide) prime_6 lower_6_14 upper_6_1

theorem upper_8_282 : Upper (oddPrimorial 8) 282 110 :=
  upper_step 7 19 282 111 1
    (by decide) prime_7 upper_7_282 lower_7_14

theorem upper_9_282 : Upper (oddPrimorial 9) 282 110 :=
  upper_step 8 23 282 110 0
    (by decide) prime_8 upper_8_282 lower_8_12

theorem lower_9_9 : Lower (oddPrimorial 9) 9 0 :=
  lower_trivial _ _

theorem upper_10_282 : Upper (oddPrimorial 10) 282 110 :=
  upper_step 9 29 282 110 0
    (by decide) prime_9 upper_9_282 lower_9_9

theorem upper_11_282 : Upper (oddPrimorial 11) 282 110 :=
  upper_step 10 31 282 110 0
    (by decide) prime_10 upper_10_282 lower_10_9

theorem upper_12_282 : Upper (oddPrimorial 12) 282 110 :=
  upper_step 11 37 282 110 0
    (by decide) prime_11 upper_11_282 lower_11_7

theorem lower_12_6 : Lower (oddPrimorial 12) 6 0 :=
  lower_trivial _ _

theorem upper_13_282 : Upper (oddPrimorial 13) 282 110 :=
  upper_step 12 41 282 110 0
    (by decide) prime_12 upper_12_282 lower_12_6

theorem upper_14_282 : Upper (oddPrimorial 14) 282 110 :=
  upper_step 13 43 282 110 0
    (by decide) prime_13 upper_13_282 lower_13_6

theorem upper_15_282 : Upper (oddPrimorial 15) 282 110 :=
  upper_step 14 47 282 110 0
    (by decide) prime_14 upper_14_282 lower_14_6

theorem upper_16_282 : Upper (oddPrimorial 16) 282 110 :=
  upper_step 15 53 282 110 0
    (by decide) prime_15 upper_15_282 lower_15_5

theorem upper_17_282 : Upper (oddPrimorial 17) 282 110 :=
  upper_step 16 59 282 110 0
    (by decide) prime_16 upper_16_282 lower_16_4

theorem upper_18_282 : Upper (oddPrimorial 18) 282 110 :=
  upper_step 17 61 282 110 0
    (by decide) prime_17 upper_17_282 lower_17_4

theorem upper_19_282 : Upper (oddPrimorial 19) 282 110 :=
  upper_step 18 67 282 110 0
    (by decide) prime_18 upper_18_282 lower_18_4

theorem lower_19_3 : Lower (oddPrimorial 19) 3 0 :=
  lower_trivial _ _

theorem upper_20_282 : Upper (oddPrimorial 20) 282 110 :=
  upper_step 19 71 282 110 0
    (by decide) prime_19 upper_19_282 lower_19_3

theorem lower_20_3 : Lower (oddPrimorial 20) 3 0 :=
  lower_trivial _ _

theorem upper_21_282 : Upper (oddPrimorial 21) 282 110 :=
  upper_step 20 73 282 110 0
    (by decide) prime_20 upper_20_282 lower_20_3

theorem upper_22_282 : Upper (oddPrimorial 22) 282 110 :=
  upper_step 21 79 282 110 0
    (by decide) prime_21 upper_21_282 lower_21_3

theorem upper_23_282 : Upper (oddPrimorial 23) 282 110 :=
  upper_step 22 83 282 110 0
    (by decide) prime_22 upper_22_282 lower_22_3

theorem upper_24_282 : Upper (oddPrimorial 24) 282 110 :=
  upper_step 23 89 282 110 0
    (by decide) prime_23 upper_23_282 lower_23_3

theorem lower_24_2 : Lower (oddPrimorial 24) 2 0 :=
  lower_trivial _ _

theorem upper_25_282 : Upper (oddPrimorial 25) 282 110 :=
  upper_step 24 97 282 110 0
    (by decide) prime_24 upper_24_282 lower_24_2

theorem upper_26_282 : Upper (oddPrimorial 26) 282 110 :=
  upper_step 25 101 282 110 0
    (by decide) prime_25 upper_25_282 lower_25_2

theorem upper_27_282 : Upper (oddPrimorial 27) 282 110 :=
  upper_step 26 103 282 110 0
    (by decide) prime_26 upper_26_282 lower_26_2

theorem upper_28_282 : Upper (oddPrimorial 28) 282 110 :=
  upper_step 27 107 282 110 0
    (by decide) prime_27 upper_27_282 lower_27_2

theorem upper_29_282 : Upper (oddPrimorial 29) 282 110 :=
  upper_step 28 109 282 110 0
    (by decide) prime_28 upper_28_282 lower_28_2

theorem upper_30_282 : Upper (oddPrimorial 30) 282 110 :=
  upper_step 29 113 282 110 0
    (by decide) prime_29 upper_29_282 lower_29_2

theorem upper_31_282 : Upper (oddPrimorial 31) 282 110 :=
  upper_step 30 127 282 110 0
    (by decide) prime_30 upper_30_282 lower_30_2

theorem upper_32_282 : Upper (oddPrimorial 32) 282 110 :=
  upper_step 31 131 282 110 0
    (by decide) prime_31 upper_31_282 lower_31_2

theorem upper_33_282 : Upper (oddPrimorial 33) 282 110 :=
  upper_step 32 137 282 110 0
    (by decide) prime_32 upper_32_282 lower_32_2

theorem upper_34_282 : Upper (oddPrimorial 34) 282 110 :=
  upper_step 33 139 282 110 0
    (by decide) prime_33 upper_33_282 lower_33_2

theorem upper_35_282 : Upper (oddPrimorial 35) 282 110 :=
  upper_step 34 149 282 110 0
    (by decide) prime_34 upper_34_282 lower_34_1

theorem upper_36_282 : Upper (oddPrimorial 36) 282 110 :=
  upper_step 35 151 282 110 0
    (by decide) prime_35 upper_35_282 lower_35_1

theorem lower_36_1 : Lower (oddPrimorial 36) 1 0 :=
  lower_trivial _ _

theorem upper_37_282 : Upper (oddPrimorial 37) 282 110 :=
  upper_step 36 157 282 110 0
    (by decide) prime_36 upper_36_282 lower_36_1

theorem lower_38_45831 : Lower (oddPrimorial 38) 45831 8310 :=
  lower_step 37 163 45831 8420 110
    (by decide) prime_37 lower_37_45831 upper_37_282

theorem upper_6_275 : Upper (oddPrimorial 6) 275 111 :=
  upper_base 275 111 wheel_upper_275

theorem upper_7_275 : Upper (oddPrimorial 7) 275 109 :=
  upper_step 6 17 275 111 2
    (by decide) prime_6 upper_6_275 lower_6_16

theorem upper_8_275 : Upper (oddPrimorial 8) 275 108 :=
  upper_step 7 19 275 109 1
    (by decide) prime_7 upper_7_275 lower_7_14

theorem lower_8_11 : Lower (oddPrimorial 8) 11 0 :=
  lower_trivial _ _

theorem upper_9_275 : Upper (oddPrimorial 9) 275 108 :=
  upper_step 8 23 275 108 0
    (by decide) prime_8 upper_8_275 lower_8_11

theorem upper_10_275 : Upper (oddPrimorial 10) 275 108 :=
  upper_step 9 29 275 108 0
    (by decide) prime_9 upper_9_275 lower_9_9

theorem lower_10_8 : Lower (oddPrimorial 10) 8 0 :=
  lower_trivial _ _

theorem upper_11_275 : Upper (oddPrimorial 11) 275 108 :=
  upper_step 10 31 275 108 0
    (by decide) prime_10 upper_10_275 lower_10_8

theorem upper_12_275 : Upper (oddPrimorial 12) 275 108 :=
  upper_step 11 37 275 108 0
    (by decide) prime_11 upper_11_275 lower_11_7

theorem upper_13_275 : Upper (oddPrimorial 13) 275 108 :=
  upper_step 12 41 275 108 0
    (by decide) prime_12 upper_12_275 lower_12_6

theorem upper_14_275 : Upper (oddPrimorial 14) 275 108 :=
  upper_step 13 43 275 108 0
    (by decide) prime_13 upper_13_275 lower_13_6

theorem lower_14_5 : Lower (oddPrimorial 14) 5 0 :=
  lower_trivial _ _

theorem upper_15_275 : Upper (oddPrimorial 15) 275 108 :=
  upper_step 14 47 275 108 0
    (by decide) prime_14 upper_14_275 lower_14_5

theorem upper_16_275 : Upper (oddPrimorial 16) 275 108 :=
  upper_step 15 53 275 108 0
    (by decide) prime_15 upper_15_275 lower_15_5

theorem upper_17_275 : Upper (oddPrimorial 17) 275 108 :=
  upper_step 16 59 275 108 0
    (by decide) prime_16 upper_16_275 lower_16_4

theorem upper_18_275 : Upper (oddPrimorial 18) 275 108 :=
  upper_step 17 61 275 108 0
    (by decide) prime_17 upper_17_275 lower_17_4

theorem upper_19_275 : Upper (oddPrimorial 19) 275 108 :=
  upper_step 18 67 275 108 0
    (by decide) prime_18 upper_18_275 lower_18_4

theorem upper_20_275 : Upper (oddPrimorial 20) 275 108 :=
  upper_step 19 71 275 108 0
    (by decide) prime_19 upper_19_275 lower_19_3

theorem upper_21_275 : Upper (oddPrimorial 21) 275 108 :=
  upper_step 20 73 275 108 0
    (by decide) prime_20 upper_20_275 lower_20_3

theorem upper_22_275 : Upper (oddPrimorial 22) 275 108 :=
  upper_step 21 79 275 108 0
    (by decide) prime_21 upper_21_275 lower_21_3

theorem upper_23_275 : Upper (oddPrimorial 23) 275 108 :=
  upper_step 22 83 275 108 0
    (by decide) prime_22 upper_22_275 lower_22_3

theorem upper_24_275 : Upper (oddPrimorial 24) 275 108 :=
  upper_step 23 89 275 108 0
    (by decide) prime_23 upper_23_275 lower_23_3

theorem upper_25_275 : Upper (oddPrimorial 25) 275 108 :=
  upper_step 24 97 275 108 0
    (by decide) prime_24 upper_24_275 lower_24_2

theorem upper_26_275 : Upper (oddPrimorial 26) 275 108 :=
  upper_step 25 101 275 108 0
    (by decide) prime_25 upper_25_275 lower_25_2

theorem upper_27_275 : Upper (oddPrimorial 27) 275 108 :=
  upper_step 26 103 275 108 0
    (by decide) prime_26 upper_26_275 lower_26_2

theorem upper_28_275 : Upper (oddPrimorial 28) 275 108 :=
  upper_step 27 107 275 108 0
    (by decide) prime_27 upper_27_275 lower_27_2

theorem upper_29_275 : Upper (oddPrimorial 29) 275 108 :=
  upper_step 28 109 275 108 0
    (by decide) prime_28 upper_28_275 lower_28_2

theorem upper_30_275 : Upper (oddPrimorial 30) 275 108 :=
  upper_step 29 113 275 108 0
    (by decide) prime_29 upper_29_275 lower_29_2

theorem upper_31_275 : Upper (oddPrimorial 31) 275 108 :=
  upper_step 30 127 275 108 0
    (by decide) prime_30 upper_30_275 lower_30_2

theorem upper_32_275 : Upper (oddPrimorial 32) 275 108 :=
  upper_step 31 131 275 108 0
    (by decide) prime_31 upper_31_275 lower_31_2

theorem upper_33_275 : Upper (oddPrimorial 33) 275 108 :=
  upper_step 32 137 275 108 0
    (by decide) prime_32 upper_32_275 lower_32_2

theorem lower_33_1 : Lower (oddPrimorial 33) 1 0 :=
  lower_trivial _ _

theorem upper_34_275 : Upper (oddPrimorial 34) 275 108 :=
  upper_step 33 139 275 108 0
    (by decide) prime_33 upper_33_275 lower_33_1

theorem upper_35_275 : Upper (oddPrimorial 35) 275 108 :=
  upper_step 34 149 275 108 0
    (by decide) prime_34 upper_34_275 lower_34_1

theorem upper_36_275 : Upper (oddPrimorial 36) 275 108 :=
  upper_step 35 151 275 108 0
    (by decide) prime_35 upper_35_275 lower_35_1

theorem upper_37_275 : Upper (oddPrimorial 37) 275 108 :=
  upper_step 36 157 275 108 0
    (by decide) prime_36 upper_36_275 lower_36_1

theorem lower_37_1 : Lower (oddPrimorial 37) 1 0 :=
  lower_trivial _ _

theorem upper_38_275 : Upper (oddPrimorial 38) 275 108 :=
  upper_step 37 163 275 108 0
    (by decide) prime_37 upper_37_275 lower_37_1

theorem lower_39_45831 : Lower (oddPrimorial 39) 45831 8202 :=
  lower_step 38 167 45831 8310 108
    (by decide) prime_38 lower_38_45831 upper_38_275

theorem upper_6_265 : Upper (oddPrimorial 6) 265 107 :=
  upper_base 265 107 wheel_upper_265

theorem upper_7_265 : Upper (oddPrimorial 7) 265 105 :=
  upper_step 6 17 265 107 2
    (by decide) prime_6 upper_6_265 lower_6_15

theorem lower_6_13 : Lower (oddPrimorial 6) 13 2 :=
  lower_base 13 2 wheel_lower_13

theorem lower_7_13 : Lower (oddPrimorial 7) 13 1 :=
  lower_step 6 17 13 2 1
    (by decide) prime_6 lower_6_13 upper_6_1

theorem upper_8_265 : Upper (oddPrimorial 8) 265 104 :=
  upper_step 7 19 265 105 1
    (by decide) prime_7 upper_7_265 lower_7_13

theorem upper_9_265 : Upper (oddPrimorial 9) 265 104 :=
  upper_step 8 23 265 104 0
    (by decide) prime_8 upper_8_265 lower_8_11

theorem upper_10_265 : Upper (oddPrimorial 10) 265 104 :=
  upper_step 9 29 265 104 0
    (by decide) prime_9 upper_9_265 lower_9_9

theorem upper_11_265 : Upper (oddPrimorial 11) 265 104 :=
  upper_step 10 31 265 104 0
    (by decide) prime_10 upper_10_265 lower_10_8

theorem upper_12_265 : Upper (oddPrimorial 12) 265 104 :=
  upper_step 11 37 265 104 0
    (by decide) prime_11 upper_11_265 lower_11_7

theorem upper_13_265 : Upper (oddPrimorial 13) 265 104 :=
  upper_step 12 41 265 104 0
    (by decide) prime_12 upper_12_265 lower_12_6

theorem upper_14_265 : Upper (oddPrimorial 14) 265 104 :=
  upper_step 13 43 265 104 0
    (by decide) prime_13 upper_13_265 lower_13_6

theorem upper_15_265 : Upper (oddPrimorial 15) 265 104 :=
  upper_step 14 47 265 104 0
    (by decide) prime_14 upper_14_265 lower_14_5

theorem upper_16_265 : Upper (oddPrimorial 16) 265 104 :=
  upper_step 15 53 265 104 0
    (by decide) prime_15 upper_15_265 lower_15_5

theorem upper_17_265 : Upper (oddPrimorial 17) 265 104 :=
  upper_step 16 59 265 104 0
    (by decide) prime_16 upper_16_265 lower_16_4

theorem upper_18_265 : Upper (oddPrimorial 18) 265 104 :=
  upper_step 17 61 265 104 0
    (by decide) prime_17 upper_17_265 lower_17_4

theorem lower_18_3 : Lower (oddPrimorial 18) 3 0 :=
  lower_trivial _ _

theorem upper_19_265 : Upper (oddPrimorial 19) 265 104 :=
  upper_step 18 67 265 104 0
    (by decide) prime_18 upper_18_265 lower_18_3

theorem upper_20_265 : Upper (oddPrimorial 20) 265 104 :=
  upper_step 19 71 265 104 0
    (by decide) prime_19 upper_19_265 lower_19_3

theorem upper_21_265 : Upper (oddPrimorial 21) 265 104 :=
  upper_step 20 73 265 104 0
    (by decide) prime_20 upper_20_265 lower_20_3

theorem upper_22_265 : Upper (oddPrimorial 22) 265 104 :=
  upper_step 21 79 265 104 0
    (by decide) prime_21 upper_21_265 lower_21_3

theorem upper_23_265 : Upper (oddPrimorial 23) 265 104 :=
  upper_step 22 83 265 104 0
    (by decide) prime_22 upper_22_265 lower_22_3

theorem lower_23_2 : Lower (oddPrimorial 23) 2 0 :=
  lower_trivial _ _

theorem upper_24_265 : Upper (oddPrimorial 24) 265 104 :=
  upper_step 23 89 265 104 0
    (by decide) prime_23 upper_23_265 lower_23_2

theorem upper_25_265 : Upper (oddPrimorial 25) 265 104 :=
  upper_step 24 97 265 104 0
    (by decide) prime_24 upper_24_265 lower_24_2

theorem upper_26_265 : Upper (oddPrimorial 26) 265 104 :=
  upper_step 25 101 265 104 0
    (by decide) prime_25 upper_25_265 lower_25_2

theorem upper_27_265 : Upper (oddPrimorial 27) 265 104 :=
  upper_step 26 103 265 104 0
    (by decide) prime_26 upper_26_265 lower_26_2

theorem upper_28_265 : Upper (oddPrimorial 28) 265 104 :=
  upper_step 27 107 265 104 0
    (by decide) prime_27 upper_27_265 lower_27_2

theorem upper_29_265 : Upper (oddPrimorial 29) 265 104 :=
  upper_step 28 109 265 104 0
    (by decide) prime_28 upper_28_265 lower_28_2

theorem upper_30_265 : Upper (oddPrimorial 30) 265 104 :=
  upper_step 29 113 265 104 0
    (by decide) prime_29 upper_29_265 lower_29_2

theorem upper_31_265 : Upper (oddPrimorial 31) 265 104 :=
  upper_step 30 127 265 104 0
    (by decide) prime_30 upper_30_265 lower_30_2

theorem upper_32_265 : Upper (oddPrimorial 32) 265 104 :=
  upper_step 31 131 265 104 0
    (by decide) prime_31 upper_31_265 lower_31_2

theorem lower_32_1 : Lower (oddPrimorial 32) 1 0 :=
  lower_trivial _ _

theorem upper_33_265 : Upper (oddPrimorial 33) 265 104 :=
  upper_step 32 137 265 104 0
    (by decide) prime_32 upper_32_265 lower_32_1

theorem upper_34_265 : Upper (oddPrimorial 34) 265 104 :=
  upper_step 33 139 265 104 0
    (by decide) prime_33 upper_33_265 lower_33_1

theorem upper_35_265 : Upper (oddPrimorial 35) 265 104 :=
  upper_step 34 149 265 104 0
    (by decide) prime_34 upper_34_265 lower_34_1

theorem upper_36_265 : Upper (oddPrimorial 36) 265 104 :=
  upper_step 35 151 265 104 0
    (by decide) prime_35 upper_35_265 lower_35_1

theorem upper_37_265 : Upper (oddPrimorial 37) 265 104 :=
  upper_step 36 157 265 104 0
    (by decide) prime_36 upper_36_265 lower_36_1

theorem upper_38_265 : Upper (oddPrimorial 38) 265 104 :=
  upper_step 37 163 265 104 0
    (by decide) prime_37 upper_37_265 lower_37_1

theorem lower_38_1 : Lower (oddPrimorial 38) 1 0 :=
  lower_trivial _ _

theorem upper_39_265 : Upper (oddPrimorial 39) 265 104 :=
  upper_step 38 167 265 104 0
    (by decide) prime_38 upper_38_265 lower_38_1

theorem lower_40_45831 : Lower (oddPrimorial 40) 45831 8098 :=
  lower_step 39 173 45831 8202 104
    (by decide) prime_39 lower_39_45831 upper_39_265

theorem upper_6_257 : Upper (oddPrimorial 6) 257 104 :=
  upper_base 257 104 wheel_upper_257

theorem upper_7_257 : Upper (oddPrimorial 7) 257 102 :=
  upper_step 6 17 257 104 2
    (by decide) prime_6 upper_6_257 lower_6_15

theorem upper_8_257 : Upper (oddPrimorial 8) 257 101 :=
  upper_step 7 19 257 102 1
    (by decide) prime_7 upper_7_257 lower_7_13

theorem upper_9_257 : Upper (oddPrimorial 9) 257 101 :=
  upper_step 8 23 257 101 0
    (by decide) prime_8 upper_8_257 lower_8_11

theorem lower_9_8 : Lower (oddPrimorial 9) 8 0 :=
  lower_trivial _ _

theorem upper_10_257 : Upper (oddPrimorial 10) 257 101 :=
  upper_step 9 29 257 101 0
    (by decide) prime_9 upper_9_257 lower_9_8

theorem upper_11_257 : Upper (oddPrimorial 11) 257 101 :=
  upper_step 10 31 257 101 0
    (by decide) prime_10 upper_10_257 lower_10_8

theorem lower_11_6 : Lower (oddPrimorial 11) 6 0 :=
  lower_trivial _ _

theorem upper_12_257 : Upper (oddPrimorial 12) 257 101 :=
  upper_step 11 37 257 101 0
    (by decide) prime_11 upper_11_257 lower_11_6

theorem upper_13_257 : Upper (oddPrimorial 13) 257 101 :=
  upper_step 12 41 257 101 0
    (by decide) prime_12 upper_12_257 lower_12_6

theorem lower_13_5 : Lower (oddPrimorial 13) 5 0 :=
  lower_trivial _ _

theorem upper_14_257 : Upper (oddPrimorial 14) 257 101 :=
  upper_step 13 43 257 101 0
    (by decide) prime_13 upper_13_257 lower_13_5

theorem upper_15_257 : Upper (oddPrimorial 15) 257 101 :=
  upper_step 14 47 257 101 0
    (by decide) prime_14 upper_14_257 lower_14_5

theorem lower_15_4 : Lower (oddPrimorial 15) 4 0 :=
  lower_trivial _ _

theorem upper_16_257 : Upper (oddPrimorial 16) 257 101 :=
  upper_step 15 53 257 101 0
    (by decide) prime_15 upper_15_257 lower_15_4

theorem upper_17_257 : Upper (oddPrimorial 17) 257 101 :=
  upper_step 16 59 257 101 0
    (by decide) prime_16 upper_16_257 lower_16_4

theorem upper_18_257 : Upper (oddPrimorial 18) 257 101 :=
  upper_step 17 61 257 101 0
    (by decide) prime_17 upper_17_257 lower_17_4

theorem upper_19_257 : Upper (oddPrimorial 19) 257 101 :=
  upper_step 18 67 257 101 0
    (by decide) prime_18 upper_18_257 lower_18_3

theorem upper_20_257 : Upper (oddPrimorial 20) 257 101 :=
  upper_step 19 71 257 101 0
    (by decide) prime_19 upper_19_257 lower_19_3

theorem upper_21_257 : Upper (oddPrimorial 21) 257 101 :=
  upper_step 20 73 257 101 0
    (by decide) prime_20 upper_20_257 lower_20_3

theorem upper_22_257 : Upper (oddPrimorial 22) 257 101 :=
  upper_step 21 79 257 101 0
    (by decide) prime_21 upper_21_257 lower_21_3

theorem upper_23_257 : Upper (oddPrimorial 23) 257 101 :=
  upper_step 22 83 257 101 0
    (by decide) prime_22 upper_22_257 lower_22_3

theorem upper_24_257 : Upper (oddPrimorial 24) 257 101 :=
  upper_step 23 89 257 101 0
    (by decide) prime_23 upper_23_257 lower_23_2

theorem upper_25_257 : Upper (oddPrimorial 25) 257 101 :=
  upper_step 24 97 257 101 0
    (by decide) prime_24 upper_24_257 lower_24_2

theorem upper_26_257 : Upper (oddPrimorial 26) 257 101 :=
  upper_step 25 101 257 101 0
    (by decide) prime_25 upper_25_257 lower_25_2

theorem upper_27_257 : Upper (oddPrimorial 27) 257 101 :=
  upper_step 26 103 257 101 0
    (by decide) prime_26 upper_26_257 lower_26_2

theorem upper_28_257 : Upper (oddPrimorial 28) 257 101 :=
  upper_step 27 107 257 101 0
    (by decide) prime_27 upper_27_257 lower_27_2

theorem upper_29_257 : Upper (oddPrimorial 29) 257 101 :=
  upper_step 28 109 257 101 0
    (by decide) prime_28 upper_28_257 lower_28_2

theorem upper_30_257 : Upper (oddPrimorial 30) 257 101 :=
  upper_step 29 113 257 101 0
    (by decide) prime_29 upper_29_257 lower_29_2

theorem upper_31_257 : Upper (oddPrimorial 31) 257 101 :=
  upper_step 30 127 257 101 0
    (by decide) prime_30 upper_30_257 lower_30_2

theorem lower_31_1 : Lower (oddPrimorial 31) 1 0 :=
  lower_trivial _ _

theorem upper_32_257 : Upper (oddPrimorial 32) 257 101 :=
  upper_step 31 131 257 101 0
    (by decide) prime_31 upper_31_257 lower_31_1

theorem upper_33_257 : Upper (oddPrimorial 33) 257 101 :=
  upper_step 32 137 257 101 0
    (by decide) prime_32 upper_32_257 lower_32_1

theorem upper_34_257 : Upper (oddPrimorial 34) 257 101 :=
  upper_step 33 139 257 101 0
    (by decide) prime_33 upper_33_257 lower_33_1

theorem upper_35_257 : Upper (oddPrimorial 35) 257 101 :=
  upper_step 34 149 257 101 0
    (by decide) prime_34 upper_34_257 lower_34_1

theorem upper_36_257 : Upper (oddPrimorial 36) 257 101 :=
  upper_step 35 151 257 101 0
    (by decide) prime_35 upper_35_257 lower_35_1

theorem upper_37_257 : Upper (oddPrimorial 37) 257 101 :=
  upper_step 36 157 257 101 0
    (by decide) prime_36 upper_36_257 lower_36_1

theorem upper_38_257 : Upper (oddPrimorial 38) 257 101 :=
  upper_step 37 163 257 101 0
    (by decide) prime_37 upper_37_257 lower_37_1

theorem upper_39_257 : Upper (oddPrimorial 39) 257 101 :=
  upper_step 38 167 257 101 0
    (by decide) prime_38 upper_38_257 lower_38_1

theorem lower_39_1 : Lower (oddPrimorial 39) 1 0 :=
  lower_trivial _ _

theorem upper_40_257 : Upper (oddPrimorial 40) 257 101 :=
  upper_step 39 173 257 101 0
    (by decide) prime_39 upper_39_257 lower_39_1

theorem lower_41_45831 : Lower (oddPrimorial 41) 45831 7997 :=
  lower_step 40 179 45831 8098 101
    (by decide) prime_40 lower_40_45831 upper_40_257

theorem upper_6_254 : Upper (oddPrimorial 6) 254 103 :=
  upper_base 254 103 wheel_upper_254

theorem upper_7_254 : Upper (oddPrimorial 7) 254 101 :=
  upper_step 6 17 254 103 2
    (by decide) prime_6 upper_6_254 lower_6_14

theorem upper_8_254 : Upper (oddPrimorial 8) 254 100 :=
  upper_step 7 19 254 101 1
    (by decide) prime_7 upper_7_254 lower_7_13

theorem upper_9_254 : Upper (oddPrimorial 9) 254 100 :=
  upper_step 8 23 254 100 0
    (by decide) prime_8 upper_8_254 lower_8_11

theorem upper_10_254 : Upper (oddPrimorial 10) 254 100 :=
  upper_step 9 29 254 100 0
    (by decide) prime_9 upper_9_254 lower_9_8

theorem upper_11_254 : Upper (oddPrimorial 11) 254 100 :=
  upper_step 10 31 254 100 0
    (by decide) prime_10 upper_10_254 lower_10_8

theorem upper_12_254 : Upper (oddPrimorial 12) 254 100 :=
  upper_step 11 37 254 100 0
    (by decide) prime_11 upper_11_254 lower_11_6

theorem upper_13_254 : Upper (oddPrimorial 13) 254 100 :=
  upper_step 12 41 254 100 0
    (by decide) prime_12 upper_12_254 lower_12_6

theorem upper_14_254 : Upper (oddPrimorial 14) 254 100 :=
  upper_step 13 43 254 100 0
    (by decide) prime_13 upper_13_254 lower_13_5

theorem upper_15_254 : Upper (oddPrimorial 15) 254 100 :=
  upper_step 14 47 254 100 0
    (by decide) prime_14 upper_14_254 lower_14_5

theorem upper_16_254 : Upper (oddPrimorial 16) 254 100 :=
  upper_step 15 53 254 100 0
    (by decide) prime_15 upper_15_254 lower_15_4

theorem upper_17_254 : Upper (oddPrimorial 17) 254 100 :=
  upper_step 16 59 254 100 0
    (by decide) prime_16 upper_16_254 lower_16_4

theorem upper_18_254 : Upper (oddPrimorial 18) 254 100 :=
  upper_step 17 61 254 100 0
    (by decide) prime_17 upper_17_254 lower_17_4

theorem upper_19_254 : Upper (oddPrimorial 19) 254 100 :=
  upper_step 18 67 254 100 0
    (by decide) prime_18 upper_18_254 lower_18_3

end JacobsthalH335
