import H335.Sieve01


namespace JacobsthalH335
open JacobsthalFormal

theorem upper_11_421 : Upper (oddPrimorial 11) 421 157 :=
  upper_step 10 31 421 157 0
    (by decide) prime_10 upper_10_421 lower_10_13

theorem upper_12_421 : Upper (oddPrimorial 12) 421 157 :=
  upper_step 11 37 421 157 0
    (by decide) prime_11 upper_11_421 lower_11_11

theorem upper_13_421 : Upper (oddPrimorial 13) 421 157 :=
  upper_step 12 41 421 157 0
    (by decide) prime_12 upper_12_421 lower_12_10

theorem upper_14_421 : Upper (oddPrimorial 14) 421 157 :=
  upper_step 13 43 421 157 0
    (by decide) prime_13 upper_13_421 lower_13_9

theorem lower_14_8 : Lower (oddPrimorial 14) 8 0 :=
  lower_trivial _ _

theorem upper_15_421 : Upper (oddPrimorial 15) 421 157 :=
  upper_step 14 47 421 157 0
    (by decide) prime_14 upper_14_421 lower_14_8

theorem lower_15_7 : Lower (oddPrimorial 15) 7 0 :=
  lower_trivial _ _

theorem upper_16_421 : Upper (oddPrimorial 16) 421 157 :=
  upper_step 15 53 421 157 0
    (by decide) prime_15 upper_15_421 lower_15_7

theorem upper_17_421 : Upper (oddPrimorial 17) 421 157 :=
  upper_step 16 59 421 157 0
    (by decide) prime_16 upper_16_421 lower_16_7

theorem lower_17_6 : Lower (oddPrimorial 17) 6 0 :=
  lower_trivial _ _

theorem upper_18_421 : Upper (oddPrimorial 18) 421 157 :=
  upper_step 17 61 421 157 0
    (by decide) prime_17 upper_17_421 lower_17_6

theorem upper_19_421 : Upper (oddPrimorial 19) 421 157 :=
  upper_step 18 67 421 157 0
    (by decide) prime_18 upper_18_421 lower_18_6

theorem lower_19_5 : Lower (oddPrimorial 19) 5 0 :=
  lower_trivial _ _

theorem upper_20_421 : Upper (oddPrimorial 20) 421 157 :=
  upper_step 19 71 421 157 0
    (by decide) prime_19 upper_19_421 lower_19_5

theorem upper_21_421 : Upper (oddPrimorial 21) 421 157 :=
  upper_step 20 73 421 157 0
    (by decide) prime_20 upper_20_421 lower_20_5

theorem upper_22_421 : Upper (oddPrimorial 22) 421 157 :=
  upper_step 21 79 421 157 0
    (by decide) prime_21 upper_21_421 lower_21_5

theorem upper_23_421 : Upper (oddPrimorial 23) 421 157 :=
  upper_step 22 83 421 157 0
    (by decide) prime_22 upper_22_421 lower_22_5

theorem upper_24_421 : Upper (oddPrimorial 24) 421 157 :=
  upper_step 23 89 421 157 0
    (by decide) prime_23 upper_23_421 lower_23_4

theorem upper_25_421 : Upper (oddPrimorial 25) 421 157 :=
  upper_step 24 97 421 157 0
    (by decide) prime_24 upper_24_421 lower_24_4

theorem upper_26_421 : Upper (oddPrimorial 26) 421 157 :=
  upper_step 25 101 421 157 0
    (by decide) prime_25 upper_25_421 lower_25_4

theorem upper_27_421 : Upper (oddPrimorial 27) 421 157 :=
  upper_step 26 103 421 157 0
    (by decide) prime_26 upper_26_421 lower_26_4

theorem lower_27_3 : Lower (oddPrimorial 27) 3 0 :=
  lower_trivial _ _

theorem upper_28_421 : Upper (oddPrimorial 28) 421 157 :=
  upper_step 27 107 421 157 0
    (by decide) prime_27 upper_27_421 lower_27_3

theorem lower_29_45831 : Lower (oddPrimorial 29) 45831 9448 :=
  lower_step 28 109 45831 9605 157
    (by decide) prime_28 lower_28_45831 upper_28_421

theorem upper_6_406 : Upper (oddPrimorial 6) 406 160 :=
  upper_base 406 160 wheel_upper_406

theorem upper_7_406 : Upper (oddPrimorial 7) 406 155 :=
  upper_step 6 17 406 160 5
    (by decide) prime_6 upper_6_406 lower_6_23

theorem lower_6_21 : Lower (oddPrimorial 6) 21 5 :=
  lower_base 21 5 wheel_lower_21

theorem lower_7_21 : Lower (oddPrimorial 7) 21 3 :=
  lower_step 6 17 21 5 2
    (by decide) prime_6 lower_6_21 upper_6_2

theorem upper_8_406 : Upper (oddPrimorial 8) 406 152 :=
  upper_step 7 19 406 155 3
    (by decide) prime_7 upper_7_406 lower_7_21

theorem lower_6_17 : Lower (oddPrimorial 6) 17 3 :=
  lower_base 17 3 wheel_lower_17

theorem upper_6_1 : Upper (oddPrimorial 6) 1 1 :=
  upper_trivial _ _

theorem lower_7_17 : Lower (oddPrimorial 7) 17 2 :=
  lower_step 6 17 17 3 1
    (by decide) prime_6 lower_6_17 upper_6_1

theorem upper_7_1 : Upper (oddPrimorial 7) 1 1 :=
  upper_trivial _ _

theorem lower_8_17 : Lower (oddPrimorial 8) 17 1 :=
  lower_step 7 19 17 2 1
    (by decide) prime_7 lower_7_17 upper_7_1

theorem upper_9_406 : Upper (oddPrimorial 9) 406 151 :=
  upper_step 8 23 406 152 1
    (by decide) prime_8 upper_8_406 lower_8_17

theorem upper_10_406 : Upper (oddPrimorial 10) 406 151 :=
  upper_step 9 29 406 151 0
    (by decide) prime_9 upper_9_406 lower_9_14

theorem upper_11_406 : Upper (oddPrimorial 11) 406 151 :=
  upper_step 10 31 406 151 0
    (by decide) prime_10 upper_10_406 lower_10_13

theorem lower_11_10 : Lower (oddPrimorial 11) 10 0 :=
  lower_trivial _ _

theorem upper_12_406 : Upper (oddPrimorial 12) 406 151 :=
  upper_step 11 37 406 151 0
    (by decide) prime_11 upper_11_406 lower_11_10

theorem lower_12_9 : Lower (oddPrimorial 12) 9 0 :=
  lower_trivial _ _

theorem upper_13_406 : Upper (oddPrimorial 13) 406 151 :=
  upper_step 12 41 406 151 0
    (by decide) prime_12 upper_12_406 lower_12_9

theorem upper_14_406 : Upper (oddPrimorial 14) 406 151 :=
  upper_step 13 43 406 151 0
    (by decide) prime_13 upper_13_406 lower_13_9

theorem upper_15_406 : Upper (oddPrimorial 15) 406 151 :=
  upper_step 14 47 406 151 0
    (by decide) prime_14 upper_14_406 lower_14_8

theorem upper_16_406 : Upper (oddPrimorial 16) 406 151 :=
  upper_step 15 53 406 151 0
    (by decide) prime_15 upper_15_406 lower_15_7

theorem lower_16_6 : Lower (oddPrimorial 16) 6 0 :=
  lower_trivial _ _

theorem upper_17_406 : Upper (oddPrimorial 17) 406 151 :=
  upper_step 16 59 406 151 0
    (by decide) prime_16 upper_16_406 lower_16_6

theorem upper_18_406 : Upper (oddPrimorial 18) 406 151 :=
  upper_step 17 61 406 151 0
    (by decide) prime_17 upper_17_406 lower_17_6

theorem upper_19_406 : Upper (oddPrimorial 19) 406 151 :=
  upper_step 18 67 406 151 0
    (by decide) prime_18 upper_18_406 lower_18_6

theorem upper_20_406 : Upper (oddPrimorial 20) 406 151 :=
  upper_step 19 71 406 151 0
    (by decide) prime_19 upper_19_406 lower_19_5

theorem upper_21_406 : Upper (oddPrimorial 21) 406 151 :=
  upper_step 20 73 406 151 0
    (by decide) prime_20 upper_20_406 lower_20_5

theorem upper_22_406 : Upper (oddPrimorial 22) 406 151 :=
  upper_step 21 79 406 151 0
    (by decide) prime_21 upper_21_406 lower_21_5

theorem lower_22_4 : Lower (oddPrimorial 22) 4 0 :=
  lower_trivial _ _

theorem upper_23_406 : Upper (oddPrimorial 23) 406 151 :=
  upper_step 22 83 406 151 0
    (by decide) prime_22 upper_22_406 lower_22_4

theorem upper_24_406 : Upper (oddPrimorial 24) 406 151 :=
  upper_step 23 89 406 151 0
    (by decide) prime_23 upper_23_406 lower_23_4

theorem upper_25_406 : Upper (oddPrimorial 25) 406 151 :=
  upper_step 24 97 406 151 0
    (by decide) prime_24 upper_24_406 lower_24_4

theorem upper_26_406 : Upper (oddPrimorial 26) 406 151 :=
  upper_step 25 101 406 151 0
    (by decide) prime_25 upper_25_406 lower_25_4

theorem lower_26_3 : Lower (oddPrimorial 26) 3 0 :=
  lower_trivial _ _

theorem upper_27_406 : Upper (oddPrimorial 27) 406 151 :=
  upper_step 26 103 406 151 0
    (by decide) prime_26 upper_26_406 lower_26_3

theorem upper_28_406 : Upper (oddPrimorial 28) 406 151 :=
  upper_step 27 107 406 151 0
    (by decide) prime_27 upper_27_406 lower_27_3

theorem lower_28_3 : Lower (oddPrimorial 28) 3 0 :=
  lower_trivial _ _

theorem upper_29_406 : Upper (oddPrimorial 29) 406 151 :=
  upper_step 28 109 406 151 0
    (by decide) prime_28 upper_28_406 lower_28_3

theorem lower_30_45831 : Lower (oddPrimorial 30) 45831 9297 :=
  lower_step 29 113 45831 9448 151
    (by decide) prime_29 lower_29_45831 upper_29_406

theorem upper_6_361 : Upper (oddPrimorial 6) 361 144 :=
  upper_base 361 144 wheel_upper_361

theorem upper_7_361 : Upper (oddPrimorial 7) 361 139 :=
  upper_step 6 17 361 144 5
    (by decide) prime_6 upper_6_361 lower_6_21

theorem lower_6_19 : Lower (oddPrimorial 6) 19 3 :=
  lower_base 19 3 wheel_lower_19

theorem lower_7_19 : Lower (oddPrimorial 7) 19 1 :=
  lower_step 6 17 19 3 2
    (by decide) prime_6 lower_6_19 upper_6_2

theorem upper_8_361 : Upper (oddPrimorial 8) 361 138 :=
  upper_step 7 19 361 139 1
    (by decide) prime_7 upper_7_361 lower_7_19

theorem lower_8_15 : Lower (oddPrimorial 8) 15 0 :=
  lower_trivial _ _

theorem upper_9_361 : Upper (oddPrimorial 9) 361 138 :=
  upper_step 8 23 361 138 0
    (by decide) prime_8 upper_8_361 lower_8_15

theorem lower_9_12 : Lower (oddPrimorial 9) 12 0 :=
  lower_trivial _ _

theorem upper_10_361 : Upper (oddPrimorial 10) 361 138 :=
  upper_step 9 29 361 138 0
    (by decide) prime_9 upper_9_361 lower_9_12

theorem lower_10_11 : Lower (oddPrimorial 10) 11 0 :=
  lower_trivial _ _

theorem upper_11_361 : Upper (oddPrimorial 11) 361 138 :=
  upper_step 10 31 361 138 0
    (by decide) prime_10 upper_10_361 lower_10_11

theorem lower_11_9 : Lower (oddPrimorial 11) 9 0 :=
  lower_trivial _ _

theorem upper_12_361 : Upper (oddPrimorial 12) 361 138 :=
  upper_step 11 37 361 138 0
    (by decide) prime_11 upper_11_361 lower_11_9

theorem lower_12_8 : Lower (oddPrimorial 12) 8 0 :=
  lower_trivial _ _

theorem upper_13_361 : Upper (oddPrimorial 13) 361 138 :=
  upper_step 12 41 361 138 0
    (by decide) prime_12 upper_12_361 lower_12_8

theorem lower_13_8 : Lower (oddPrimorial 13) 8 0 :=
  lower_trivial _ _

theorem upper_14_361 : Upper (oddPrimorial 14) 361 138 :=
  upper_step 13 43 361 138 0
    (by decide) prime_13 upper_13_361 lower_13_8

theorem lower_14_7 : Lower (oddPrimorial 14) 7 0 :=
  lower_trivial _ _

theorem upper_15_361 : Upper (oddPrimorial 15) 361 138 :=
  upper_step 14 47 361 138 0
    (by decide) prime_14 upper_14_361 lower_14_7

theorem lower_15_6 : Lower (oddPrimorial 15) 6 0 :=
  lower_trivial _ _

theorem upper_16_361 : Upper (oddPrimorial 16) 361 138 :=
  upper_step 15 53 361 138 0
    (by decide) prime_15 upper_15_361 lower_15_6

theorem upper_17_361 : Upper (oddPrimorial 17) 361 138 :=
  upper_step 16 59 361 138 0
    (by decide) prime_16 upper_16_361 lower_16_6

theorem lower_17_5 : Lower (oddPrimorial 17) 5 0 :=
  lower_trivial _ _

theorem upper_18_361 : Upper (oddPrimorial 18) 361 138 :=
  upper_step 17 61 361 138 0
    (by decide) prime_17 upper_17_361 lower_17_5

theorem lower_18_5 : Lower (oddPrimorial 18) 5 0 :=
  lower_trivial _ _

theorem upper_19_361 : Upper (oddPrimorial 19) 361 138 :=
  upper_step 18 67 361 138 0
    (by decide) prime_18 upper_18_361 lower_18_5

theorem upper_20_361 : Upper (oddPrimorial 20) 361 138 :=
  upper_step 19 71 361 138 0
    (by decide) prime_19 upper_19_361 lower_19_5

theorem lower_20_4 : Lower (oddPrimorial 20) 4 0 :=
  lower_trivial _ _

theorem upper_21_361 : Upper (oddPrimorial 21) 361 138 :=
  upper_step 20 73 361 138 0
    (by decide) prime_20 upper_20_361 lower_20_4

theorem lower_21_4 : Lower (oddPrimorial 21) 4 0 :=
  lower_trivial _ _

theorem upper_22_361 : Upper (oddPrimorial 22) 361 138 :=
  upper_step 21 79 361 138 0
    (by decide) prime_21 upper_21_361 lower_21_4

theorem upper_23_361 : Upper (oddPrimorial 23) 361 138 :=
  upper_step 22 83 361 138 0
    (by decide) prime_22 upper_22_361 lower_22_4

theorem upper_24_361 : Upper (oddPrimorial 24) 361 138 :=
  upper_step 23 89 361 138 0
    (by decide) prime_23 upper_23_361 lower_23_4

theorem lower_24_3 : Lower (oddPrimorial 24) 3 0 :=
  lower_trivial _ _

theorem upper_25_361 : Upper (oddPrimorial 25) 361 138 :=
  upper_step 24 97 361 138 0
    (by decide) prime_24 upper_24_361 lower_24_3

theorem lower_25_3 : Lower (oddPrimorial 25) 3 0 :=
  lower_trivial _ _

theorem upper_26_361 : Upper (oddPrimorial 26) 361 138 :=
  upper_step 25 101 361 138 0
    (by decide) prime_25 upper_25_361 lower_25_3

theorem upper_27_361 : Upper (oddPrimorial 27) 361 138 :=
  upper_step 26 103 361 138 0
    (by decide) prime_26 upper_26_361 lower_26_3

theorem upper_28_361 : Upper (oddPrimorial 28) 361 138 :=
  upper_step 27 107 361 138 0
    (by decide) prime_27 upper_27_361 lower_27_3

theorem upper_29_361 : Upper (oddPrimorial 29) 361 138 :=
  upper_step 28 109 361 138 0
    (by decide) prime_28 upper_28_361 lower_28_3

theorem lower_29_3 : Lower (oddPrimorial 29) 3 0 :=
  lower_trivial _ _

theorem upper_30_361 : Upper (oddPrimorial 30) 361 138 :=
  upper_step 29 113 361 138 0
    (by decide) prime_29 upper_29_361 lower_29_3

theorem lower_31_45831 : Lower (oddPrimorial 31) 45831 9159 :=
  lower_step 30 127 45831 9297 138
    (by decide) prime_30 lower_30_45831 upper_30_361

theorem upper_6_350 : Upper (oddPrimorial 6) 350 139 :=
  upper_base 350 139 wheel_upper_350

theorem lower_6_20 : Lower (oddPrimorial 6) 20 4 :=
  lower_base 20 4 wheel_lower_20

theorem upper_7_350 : Upper (oddPrimorial 7) 350 135 :=
  upper_step 6 17 350 139 4
    (by decide) prime_6 upper_6_350 lower_6_20

theorem lower_6_18 : Lower (oddPrimorial 6) 18 3 :=
  lower_base 18 3 wheel_lower_18

theorem lower_7_18 : Lower (oddPrimorial 7) 18 1 :=
  lower_step 6 17 18 3 2
    (by decide) prime_6 lower_6_18 upper_6_2

theorem upper_8_350 : Upper (oddPrimorial 8) 350 134 :=
  upper_step 7 19 350 135 1
    (by decide) prime_7 upper_7_350 lower_7_18

theorem upper_9_350 : Upper (oddPrimorial 9) 350 134 :=
  upper_step 8 23 350 134 0
    (by decide) prime_8 upper_8_350 lower_8_15

theorem upper_10_350 : Upper (oddPrimorial 10) 350 134 :=
  upper_step 9 29 350 134 0
    (by decide) prime_9 upper_9_350 lower_9_12

theorem upper_11_350 : Upper (oddPrimorial 11) 350 134 :=
  upper_step 10 31 350 134 0
    (by decide) prime_10 upper_10_350 lower_10_11

theorem upper_12_350 : Upper (oddPrimorial 12) 350 134 :=
  upper_step 11 37 350 134 0
    (by decide) prime_11 upper_11_350 lower_11_9

theorem upper_13_350 : Upper (oddPrimorial 13) 350 134 :=
  upper_step 12 41 350 134 0
    (by decide) prime_12 upper_12_350 lower_12_8

theorem upper_14_350 : Upper (oddPrimorial 14) 350 134 :=
  upper_step 13 43 350 134 0
    (by decide) prime_13 upper_13_350 lower_13_8

theorem upper_15_350 : Upper (oddPrimorial 15) 350 134 :=
  upper_step 14 47 350 134 0
    (by decide) prime_14 upper_14_350 lower_14_7

theorem upper_16_350 : Upper (oddPrimorial 16) 350 134 :=
  upper_step 15 53 350 134 0
    (by decide) prime_15 upper_15_350 lower_15_6

theorem lower_16_5 : Lower (oddPrimorial 16) 5 0 :=
  lower_trivial _ _

theorem upper_17_350 : Upper (oddPrimorial 17) 350 134 :=
  upper_step 16 59 350 134 0
    (by decide) prime_16 upper_16_350 lower_16_5

theorem upper_18_350 : Upper (oddPrimorial 18) 350 134 :=
  upper_step 17 61 350 134 0
    (by decide) prime_17 upper_17_350 lower_17_5

theorem upper_19_350 : Upper (oddPrimorial 19) 350 134 :=
  upper_step 18 67 350 134 0
    (by decide) prime_18 upper_18_350 lower_18_5

theorem lower_19_4 : Lower (oddPrimorial 19) 4 0 :=
  lower_trivial _ _

theorem upper_20_350 : Upper (oddPrimorial 20) 350 134 :=
  upper_step 19 71 350 134 0
    (by decide) prime_19 upper_19_350 lower_19_4

theorem upper_21_350 : Upper (oddPrimorial 21) 350 134 :=
  upper_step 20 73 350 134 0
    (by decide) prime_20 upper_20_350 lower_20_4

theorem upper_22_350 : Upper (oddPrimorial 22) 350 134 :=
  upper_step 21 79 350 134 0
    (by decide) prime_21 upper_21_350 lower_21_4

theorem upper_23_350 : Upper (oddPrimorial 23) 350 134 :=
  upper_step 22 83 350 134 0
    (by decide) prime_22 upper_22_350 lower_22_4

theorem lower_23_3 : Lower (oddPrimorial 23) 3 0 :=
  lower_trivial _ _

theorem upper_24_350 : Upper (oddPrimorial 24) 350 134 :=
  upper_step 23 89 350 134 0
    (by decide) prime_23 upper_23_350 lower_23_3

theorem upper_25_350 : Upper (oddPrimorial 25) 350 134 :=
  upper_step 24 97 350 134 0
    (by decide) prime_24 upper_24_350 lower_24_3

theorem upper_26_350 : Upper (oddPrimorial 26) 350 134 :=
  upper_step 25 101 350 134 0
    (by decide) prime_25 upper_25_350 lower_25_3

theorem upper_27_350 : Upper (oddPrimorial 27) 350 134 :=
  upper_step 26 103 350 134 0
    (by decide) prime_26 upper_26_350 lower_26_3

theorem upper_28_350 : Upper (oddPrimorial 28) 350 134 :=
  upper_step 27 107 350 134 0
    (by decide) prime_27 upper_27_350 lower_27_3

theorem upper_29_350 : Upper (oddPrimorial 29) 350 134 :=
  upper_step 28 109 350 134 0
    (by decide) prime_28 upper_28_350 lower_28_3

theorem upper_30_350 : Upper (oddPrimorial 30) 350 134 :=
  upper_step 29 113 350 134 0
    (by decide) prime_29 upper_29_350 lower_29_3

theorem lower_30_2 : Lower (oddPrimorial 30) 2 0 :=
  lower_trivial _ _

theorem upper_31_350 : Upper (oddPrimorial 31) 350 134 :=
  upper_step 30 127 350 134 0
    (by decide) prime_30 upper_30_350 lower_30_2

theorem lower_32_45831 : Lower (oddPrimorial 32) 45831 9025 :=
  lower_step 31 131 45831 9159 134
    (by decide) prime_31 lower_31_45831 upper_31_350

theorem upper_6_335 : Upper (oddPrimorial 6) 335 134 :=
  upper_base 335 134 wheel_upper_335

theorem upper_7_335 : Upper (oddPrimorial 7) 335 131 :=
  upper_step 6 17 335 134 3
    (by decide) prime_6 upper_6_335 lower_6_19

theorem upper_8_335 : Upper (oddPrimorial 8) 335 129 :=
  upper_step 7 19 335 131 2
    (by decide) prime_7 upper_7_335 lower_7_17

theorem lower_8_14 : Lower (oddPrimorial 8) 14 0 :=
  lower_trivial _ _

theorem upper_9_335 : Upper (oddPrimorial 9) 335 129 :=
  upper_step 8 23 335 129 0
    (by decide) prime_8 upper_8_335 lower_8_14

theorem lower_9_11 : Lower (oddPrimorial 9) 11 0 :=
  lower_trivial _ _

theorem upper_10_335 : Upper (oddPrimorial 10) 335 129 :=
  upper_step 9 29 335 129 0
    (by decide) prime_9 upper_9_335 lower_9_11

theorem lower_10_10 : Lower (oddPrimorial 10) 10 0 :=
  lower_trivial _ _

theorem upper_11_335 : Upper (oddPrimorial 11) 335 129 :=
  upper_step 10 31 335 129 0
    (by decide) prime_10 upper_10_335 lower_10_10

theorem upper_12_335 : Upper (oddPrimorial 12) 335 129 :=
  upper_step 11 37 335 129 0
    (by decide) prime_11 upper_11_335 lower_11_9

theorem upper_13_335 : Upper (oddPrimorial 13) 335 129 :=
  upper_step 12 41 335 129 0
    (by decide) prime_12 upper_12_335 lower_12_8

theorem lower_13_7 : Lower (oddPrimorial 13) 7 0 :=
  lower_trivial _ _

theorem upper_14_335 : Upper (oddPrimorial 14) 335 129 :=
  upper_step 13 43 335 129 0
    (by decide) prime_13 upper_13_335 lower_13_7

theorem upper_15_335 : Upper (oddPrimorial 15) 335 129 :=
  upper_step 14 47 335 129 0
    (by decide) prime_14 upper_14_335 lower_14_7

theorem upper_16_335 : Upper (oddPrimorial 16) 335 129 :=
  upper_step 15 53 335 129 0
    (by decide) prime_15 upper_15_335 lower_15_6

theorem upper_17_335 : Upper (oddPrimorial 17) 335 129 :=
  upper_step 16 59 335 129 0
    (by decide) prime_16 upper_16_335 lower_16_5

theorem upper_18_335 : Upper (oddPrimorial 18) 335 129 :=
  upper_step 17 61 335 129 0
    (by decide) prime_17 upper_17_335 lower_17_5

theorem upper_19_335 : Upper (oddPrimorial 19) 335 129 :=
  upper_step 18 67 335 129 0
    (by decide) prime_18 upper_18_335 lower_18_5

theorem upper_20_335 : Upper (oddPrimorial 20) 335 129 :=
  upper_step 19 71 335 129 0
    (by decide) prime_19 upper_19_335 lower_19_4

theorem upper_21_335 : Upper (oddPrimorial 21) 335 129 :=
  upper_step 20 73 335 129 0
    (by decide) prime_20 upper_20_335 lower_20_4

theorem upper_22_335 : Upper (oddPrimorial 22) 335 129 :=
  upper_step 21 79 335 129 0
    (by decide) prime_21 upper_21_335 lower_21_4

theorem upper_23_335 : Upper (oddPrimorial 23) 335 129 :=
  upper_step 22 83 335 129 0
    (by decide) prime_22 upper_22_335 lower_22_4

theorem upper_24_335 : Upper (oddPrimorial 24) 335 129 :=
  upper_step 23 89 335 129 0
    (by decide) prime_23 upper_23_335 lower_23_3

theorem upper_25_335 : Upper (oddPrimorial 25) 335 129 :=
  upper_step 24 97 335 129 0
    (by decide) prime_24 upper_24_335 lower_24_3

theorem upper_26_335 : Upper (oddPrimorial 26) 335 129 :=
  upper_step 25 101 335 129 0
    (by decide) prime_25 upper_25_335 lower_25_3

theorem upper_27_335 : Upper (oddPrimorial 27) 335 129 :=
  upper_step 26 103 335 129 0
    (by decide) prime_26 upper_26_335 lower_26_3

theorem upper_28_335 : Upper (oddPrimorial 28) 335 129 :=
  upper_step 27 107 335 129 0
    (by decide) prime_27 upper_27_335 lower_27_3

theorem upper_29_335 : Upper (oddPrimorial 29) 335 129 :=
  upper_step 28 109 335 129 0
    (by decide) prime_28 upper_28_335 lower_28_3

theorem lower_29_2 : Lower (oddPrimorial 29) 2 0 :=
  lower_trivial _ _

theorem upper_30_335 : Upper (oddPrimorial 30) 335 129 :=
  upper_step 29 113 335 129 0
    (by decide) prime_29 upper_29_335 lower_29_2

theorem upper_31_335 : Upper (oddPrimorial 31) 335 129 :=
  upper_step 30 127 335 129 0
    (by decide) prime_30 upper_30_335 lower_30_2

theorem lower_31_2 : Lower (oddPrimorial 31) 2 0 :=
  lower_trivial _ _

theorem upper_32_335 : Upper (oddPrimorial 32) 335 129 :=
  upper_step 31 131 335 129 0
    (by decide) prime_31 upper_31_335 lower_31_2

theorem lower_33_45831 : Lower (oddPrimorial 33) 45831 8896 :=
  lower_step 32 137 45831 9025 129
    (by decide) prime_32 lower_32_45831 upper_32_335

theorem upper_6_330 : Upper (oddPrimorial 6) 330 131 :=
  upper_base 330 131 wheel_upper_330

theorem upper_7_330 : Upper (oddPrimorial 7) 330 128 :=
  upper_step 6 17 330 131 3
    (by decide) prime_6 upper_6_330 lower_6_19

theorem upper_8_330 : Upper (oddPrimorial 8) 330 126 :=
  upper_step 7 19 330 128 2
    (by decide) prime_7 upper_7_330 lower_7_17

theorem upper_9_330 : Upper (oddPrimorial 9) 330 126 :=
  upper_step 8 23 330 126 0
    (by decide) prime_8 upper_8_330 lower_8_14

theorem upper_10_330 : Upper (oddPrimorial 10) 330 126 :=
  upper_step 9 29 330 126 0
    (by decide) prime_9 upper_9_330 lower_9_11

theorem upper_11_330 : Upper (oddPrimorial 11) 330 126 :=
  upper_step 10 31 330 126 0
    (by decide) prime_10 upper_10_330 lower_10_10

theorem lower_11_8 : Lower (oddPrimorial 11) 8 0 :=
  lower_trivial _ _

theorem upper_12_330 : Upper (oddPrimorial 12) 330 126 :=
  upper_step 11 37 330 126 0
    (by decide) prime_11 upper_11_330 lower_11_8

theorem upper_13_330 : Upper (oddPrimorial 13) 330 126 :=
  upper_step 12 41 330 126 0
    (by decide) prime_12 upper_12_330 lower_12_8

theorem upper_14_330 : Upper (oddPrimorial 14) 330 126 :=
  upper_step 13 43 330 126 0
    (by decide) prime_13 upper_13_330 lower_13_7

theorem upper_15_330 : Upper (oddPrimorial 15) 330 126 :=
  upper_step 14 47 330 126 0
    (by decide) prime_14 upper_14_330 lower_14_7

theorem upper_16_330 : Upper (oddPrimorial 16) 330 126 :=
  upper_step 15 53 330 126 0
    (by decide) prime_15 upper_15_330 lower_15_6

theorem upper_17_330 : Upper (oddPrimorial 17) 330 126 :=
  upper_step 16 59 330 126 0
    (by decide) prime_16 upper_16_330 lower_16_5

theorem upper_18_330 : Upper (oddPrimorial 18) 330 126 :=
  upper_step 17 61 330 126 0
    (by decide) prime_17 upper_17_330 lower_17_5

theorem lower_18_4 : Lower (oddPrimorial 18) 4 0 :=
  lower_trivial _ _

theorem upper_19_330 : Upper (oddPrimorial 19) 330 126 :=
  upper_step 18 67 330 126 0
    (by decide) prime_18 upper_18_330 lower_18_4

theorem upper_20_330 : Upper (oddPrimorial 20) 330 126 :=
  upper_step 19 71 330 126 0
    (by decide) prime_19 upper_19_330 lower_19_4

theorem upper_21_330 : Upper (oddPrimorial 21) 330 126 :=
  upper_step 20 73 330 126 0
    (by decide) prime_20 upper_20_330 lower_20_4

theorem upper_22_330 : Upper (oddPrimorial 22) 330 126 :=
  upper_step 21 79 330 126 0
    (by decide) prime_21 upper_21_330 lower_21_4

theorem lower_22_3 : Lower (oddPrimorial 22) 3 0 :=
  lower_trivial _ _

theorem upper_23_330 : Upper (oddPrimorial 23) 330 126 :=
  upper_step 22 83 330 126 0
    (by decide) prime_22 upper_22_330 lower_22_3

theorem upper_24_330 : Upper (oddPrimorial 24) 330 126 :=
  upper_step 23 89 330 126 0
    (by decide) prime_23 upper_23_330 lower_23_3

theorem upper_25_330 : Upper (oddPrimorial 25) 330 126 :=
  upper_step 24 97 330 126 0
    (by decide) prime_24 upper_24_330 lower_24_3

theorem upper_26_330 : Upper (oddPrimorial 26) 330 126 :=
  upper_step 25 101 330 126 0
    (by decide) prime_25 upper_25_330 lower_25_3

theorem upper_27_330 : Upper (oddPrimorial 27) 330 126 :=
  upper_step 26 103 330 126 0
    (by decide) prime_26 upper_26_330 lower_26_3

theorem upper_28_330 : Upper (oddPrimorial 28) 330 126 :=
  upper_step 27 107 330 126 0
    (by decide) prime_27 upper_27_330 lower_27_3

theorem upper_29_330 : Upper (oddPrimorial 29) 330 126 :=
  upper_step 28 109 330 126 0
    (by decide) prime_28 upper_28_330 lower_28_3

theorem upper_30_330 : Upper (oddPrimorial 30) 330 126 :=
  upper_step 29 113 330 126 0
    (by decide) prime_29 upper_29_330 lower_29_2

theorem upper_31_330 : Upper (oddPrimorial 31) 330 126 :=
  upper_step 30 127 330 126 0
    (by decide) prime_30 upper_30_330 lower_30_2

theorem upper_32_330 : Upper (oddPrimorial 32) 330 126 :=
  upper_step 31 131 330 126 0
    (by decide) prime_31 upper_31_330 lower_31_2

theorem lower_32_2 : Lower (oddPrimorial 32) 2 0 :=
  lower_trivial _ _

theorem upper_33_330 : Upper (oddPrimorial 33) 330 126 :=
  upper_step 32 137 330 126 0
    (by decide) prime_32 upper_32_330 lower_32_2

theorem lower_34_45831 : Lower (oddPrimorial 34) 45831 8770 :=
  lower_step 33 139 45831 8896 126
    (by decide) prime_33 lower_33_45831 upper_33_330

theorem upper_6_308 : Upper (oddPrimorial 6) 308 123 :=
  upper_base 308 123 wheel_upper_308

theorem upper_7_308 : Upper (oddPrimorial 7) 308 120 :=
  upper_step 6 17 308 123 3
    (by decide) prime_6 upper_6_308 lower_6_18

theorem lower_6_16 : Lower (oddPrimorial 6) 16 2 :=
  lower_base 16 2 wheel_lower_16

theorem lower_7_16 : Lower (oddPrimorial 7) 16 1 :=
  lower_step 6 17 16 2 1
    (by decide) prime_6 lower_6_16 upper_6_1

theorem upper_8_308 : Upper (oddPrimorial 8) 308 119 :=
  upper_step 7 19 308 120 1
    (by decide) prime_7 upper_7_308 lower_7_16

theorem lower_8_13 : Lower (oddPrimorial 8) 13 0 :=
  lower_trivial _ _

theorem upper_9_308 : Upper (oddPrimorial 9) 308 119 :=
  upper_step 8 23 308 119 0
    (by decide) prime_8 upper_8_308 lower_8_13

theorem lower_9_10 : Lower (oddPrimorial 9) 10 0 :=
  lower_trivial _ _

theorem upper_10_308 : Upper (oddPrimorial 10) 308 119 :=
  upper_step 9 29 308 119 0
    (by decide) prime_9 upper_9_308 lower_9_10

theorem lower_10_9 : Lower (oddPrimorial 10) 9 0 :=
  lower_trivial _ _

theorem upper_11_308 : Upper (oddPrimorial 11) 308 119 :=
  upper_step 10 31 308 119 0
    (by decide) prime_10 upper_10_308 lower_10_9

theorem upper_12_308 : Upper (oddPrimorial 12) 308 119 :=
  upper_step 11 37 308 119 0
    (by decide) prime_11 upper_11_308 lower_11_8

theorem lower_12_7 : Lower (oddPrimorial 12) 7 0 :=
  lower_trivial _ _

theorem upper_13_308 : Upper (oddPrimorial 13) 308 119 :=
  upper_step 12 41 308 119 0
    (by decide) prime_12 upper_12_308 lower_12_7

theorem upper_14_308 : Upper (oddPrimorial 14) 308 119 :=
  upper_step 13 43 308 119 0
    (by decide) prime_13 upper_13_308 lower_13_7

theorem lower_14_6 : Lower (oddPrimorial 14) 6 0 :=
  lower_trivial _ _

theorem upper_15_308 : Upper (oddPrimorial 15) 308 119 :=
  upper_step 14 47 308 119 0
    (by decide) prime_14 upper_14_308 lower_14_6

theorem lower_15_5 : Lower (oddPrimorial 15) 5 0 :=
  lower_trivial _ _

theorem upper_16_308 : Upper (oddPrimorial 16) 308 119 :=
  upper_step 15 53 308 119 0
    (by decide) prime_15 upper_15_308 lower_15_5

theorem upper_17_308 : Upper (oddPrimorial 17) 308 119 :=
  upper_step 16 59 308 119 0
    (by decide) prime_16 upper_16_308 lower_16_5

theorem upper_18_308 : Upper (oddPrimorial 18) 308 119 :=
  upper_step 17 61 308 119 0
    (by decide) prime_17 upper_17_308 lower_17_5

theorem upper_19_308 : Upper (oddPrimorial 19) 308 119 :=
  upper_step 18 67 308 119 0
    (by decide) prime_18 upper_18_308 lower_18_4

theorem upper_20_308 : Upper (oddPrimorial 20) 308 119 :=
  upper_step 19 71 308 119 0
    (by decide) prime_19 upper_19_308 lower_19_4

theorem upper_21_308 : Upper (oddPrimorial 21) 308 119 :=
  upper_step 20 73 308 119 0
    (by decide) prime_20 upper_20_308 lower_20_4

theorem lower_21_3 : Lower (oddPrimorial 21) 3 0 :=
  lower_trivial _ _

theorem upper_22_308 : Upper (oddPrimorial 22) 308 119 :=
  upper_step 21 79 308 119 0
    (by decide) prime_21 upper_21_308 lower_21_3

theorem upper_23_308 : Upper (oddPrimorial 23) 308 119 :=
  upper_step 22 83 308 119 0
    (by decide) prime_22 upper_22_308 lower_22_3

theorem upper_24_308 : Upper (oddPrimorial 24) 308 119 :=
  upper_step 23 89 308 119 0
    (by decide) prime_23 upper_23_308 lower_23_3

theorem upper_25_308 : Upper (oddPrimorial 25) 308 119 :=
  upper_step 24 97 308 119 0
    (by decide) prime_24 upper_24_308 lower_24_3

theorem upper_26_308 : Upper (oddPrimorial 26) 308 119 :=
  upper_step 25 101 308 119 0
    (by decide) prime_25 upper_25_308 lower_25_3

theorem lower_26_2 : Lower (oddPrimorial 26) 2 0 :=
  lower_trivial _ _

theorem upper_27_308 : Upper (oddPrimorial 27) 308 119 :=
  upper_step 26 103 308 119 0
    (by decide) prime_26 upper_26_308 lower_26_2

theorem lower_27_2 : Lower (oddPrimorial 27) 2 0 :=
  lower_trivial _ _

theorem upper_28_308 : Upper (oddPrimorial 28) 308 119 :=
  upper_step 27 107 308 119 0
    (by decide) prime_27 upper_27_308 lower_27_2

theorem lower_28_2 : Lower (oddPrimorial 28) 2 0 :=
  lower_trivial _ _

theorem upper_29_308 : Upper (oddPrimorial 29) 308 119 :=
  upper_step 28 109 308 119 0
    (by decide) prime_28 upper_28_308 lower_28_2

theorem upper_30_308 : Upper (oddPrimorial 30) 308 119 :=
  upper_step 29 113 308 119 0
    (by decide) prime_29 upper_29_308 lower_29_2

theorem upper_31_308 : Upper (oddPrimorial 31) 308 119 :=
  upper_step 30 127 308 119 0
    (by decide) prime_30 upper_30_308 lower_30_2

theorem upper_32_308 : Upper (oddPrimorial 32) 308 119 :=
  upper_step 31 131 308 119 0
    (by decide) prime_31 upper_31_308 lower_31_2

theorem upper_33_308 : Upper (oddPrimorial 33) 308 119 :=
  upper_step 32 137 308 119 0
    (by decide) prime_32 upper_32_308 lower_32_2

theorem lower_33_2 : Lower (oddPrimorial 33) 2 0 :=
  lower_trivial _ _

theorem upper_34_308 : Upper (oddPrimorial 34) 308 119 :=
  upper_step 33 139 308 119 0
    (by decide) prime_33 upper_33_308 lower_33_2

theorem lower_35_45831 : Lower (oddPrimorial 35) 45831 8651 :=
  lower_step 34 149 45831 8770 119
    (by decide) prime_34 lower_34_45831 upper_34_308

theorem upper_6_304 : Upper (oddPrimorial 6) 304 122 :=
  upper_base 304 122 wheel_upper_304

end JacobsthalH335
