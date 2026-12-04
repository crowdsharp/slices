import H434.Sieve03


namespace JacobsthalH434
open JacobsthalFormal

theorem lower_27_4 : Lower (oddPrimorial 27) 4 0 :=
  lower_trivial _ _

theorem upper_28_531 : Upper (oddPrimorial 28) 531 195 :=
  upper_step 27 107 531 195 0
    (by decide) prime_27 upper_27_531 lower_27_4

theorem lower_28_4 : Lower (oddPrimorial 28) 4 0 :=
  lower_trivial _ _

theorem upper_29_531 : Upper (oddPrimorial 29) 531 195 :=
  upper_step 28 109 531 195 0
    (by decide) prime_28 upper_28_531 lower_28_4

theorem upper_30_531 : Upper (oddPrimorial 30) 531 195 :=
  upper_step 29 113 531 195 0
    (by decide) prime_29 upper_29_531 lower_29_4

theorem upper_31_531 : Upper (oddPrimorial 31) 531 195 :=
  upper_step 30 127 531 195 0
    (by decide) prime_30 upper_30_531 lower_30_4

theorem upper_32_531 : Upper (oddPrimorial 32) 531 195 :=
  upper_step 31 131 531 195 0
    (by decide) prime_31 upper_31_531 lower_31_4

theorem lower_32_3 : Lower (oddPrimorial 32) 3 0 :=
  lower_trivial _ _

theorem upper_33_531 : Upper (oddPrimorial 33) 531 195 :=
  upper_step 32 137 531 195 0
    (by decide) prime_32 upper_32_531 lower_32_3

theorem upper_34_531 : Upper (oddPrimorial 34) 531 195 :=
  upper_step 33 139 531 195 0
    (by decide) prime_33 upper_33_531 lower_33_3

theorem upper_35_531 : Upper (oddPrimorial 35) 531 195 :=
  upper_step 34 149 531 195 0
    (by decide) prime_34 upper_34_531 lower_34_3

theorem upper_36_531 : Upper (oddPrimorial 36) 531 195 :=
  upper_step 35 151 531 195 0
    (by decide) prime_35 upper_35_531 lower_35_3

theorem lower_36_3 : Lower (oddPrimorial 36) 3 0 :=
  lower_trivial _ _

theorem upper_37_531 : Upper (oddPrimorial 37) 531 195 :=
  upper_step 36 157 531 195 0
    (by decide) prime_36 upper_36_531 lower_36_3

theorem lower_38_86553 : Lower (oddPrimorial 38) 86553 16295 :=
  lower_step 37 163 86553 16490 195
    (by decide) prime_37 lower_37_86553 upper_37_531

theorem upper_6_519 : Upper (oddPrimorial 6) 519 204 :=
  upper_base 519 204 wheel_upper_519

theorem upper_7_519 : Upper (oddPrimorial 7) 519 196 :=
  upper_step 6 17 519 204 8
    (by decide) prime_6 upper_6_519 lower_6_30

theorem upper_8_519 : Upper (oddPrimorial 8) 519 191 :=
  upper_step 7 19 519 196 5
    (by decide) prime_7 upper_7_519 lower_7_27

theorem lower_6_22 : Lower (oddPrimorial 6) 22 5 :=
  lower_base 22 5 wheel_lower_22

theorem lower_7_22 : Lower (oddPrimorial 7) 22 3 :=
  lower_step 6 17 22 5 2
    (by decide) prime_6 lower_6_22 upper_6_2

theorem lower_8_22 : Lower (oddPrimorial 8) 22 1 :=
  lower_step 7 19 22 3 2
    (by decide) prime_7 lower_7_22 upper_7_2

theorem upper_9_519 : Upper (oddPrimorial 9) 519 190 :=
  upper_step 8 23 519 191 1
    (by decide) prime_8 upper_8_519 lower_8_22

theorem lower_9_17 : Lower (oddPrimorial 9) 17 0 :=
  lower_trivial _ _

theorem upper_10_519 : Upper (oddPrimorial 10) 519 190 :=
  upper_step 9 29 519 190 0
    (by decide) prime_9 upper_9_519 lower_9_17

theorem lower_10_16 : Lower (oddPrimorial 10) 16 0 :=
  lower_trivial _ _

theorem upper_11_519 : Upper (oddPrimorial 11) 519 190 :=
  upper_step 10 31 519 190 0
    (by decide) prime_10 upper_10_519 lower_10_16

theorem upper_12_519 : Upper (oddPrimorial 12) 519 190 :=
  upper_step 11 37 519 190 0
    (by decide) prime_11 upper_11_519 lower_11_14

theorem upper_13_519 : Upper (oddPrimorial 13) 519 190 :=
  upper_step 12 41 519 190 0
    (by decide) prime_12 upper_12_519 lower_12_12

theorem upper_14_519 : Upper (oddPrimorial 14) 519 190 :=
  upper_step 13 43 519 190 0
    (by decide) prime_13 upper_13_519 lower_13_12

theorem upper_15_519 : Upper (oddPrimorial 15) 519 190 :=
  upper_step 14 47 519 190 0
    (by decide) prime_14 upper_14_519 lower_14_11

theorem lower_15_9 : Lower (oddPrimorial 15) 9 0 :=
  lower_trivial _ _

theorem upper_16_519 : Upper (oddPrimorial 16) 519 190 :=
  upper_step 15 53 519 190 0
    (by decide) prime_15 upper_15_519 lower_15_9

theorem lower_16_8 : Lower (oddPrimorial 16) 8 0 :=
  lower_trivial _ _

theorem upper_17_519 : Upper (oddPrimorial 17) 519 190 :=
  upper_step 16 59 519 190 0
    (by decide) prime_16 upper_16_519 lower_16_8

theorem upper_18_519 : Upper (oddPrimorial 18) 519 190 :=
  upper_step 17 61 519 190 0
    (by decide) prime_17 upper_17_519 lower_17_8

theorem upper_19_519 : Upper (oddPrimorial 19) 519 190 :=
  upper_step 18 67 519 190 0
    (by decide) prime_18 upper_18_519 lower_18_7

theorem upper_20_519 : Upper (oddPrimorial 20) 519 190 :=
  upper_step 19 71 519 190 0
    (by decide) prime_19 upper_19_519 lower_19_7

theorem upper_21_519 : Upper (oddPrimorial 21) 519 190 :=
  upper_step 20 73 519 190 0
    (by decide) prime_20 upper_20_519 lower_20_7

theorem upper_22_519 : Upper (oddPrimorial 22) 519 190 :=
  upper_step 21 79 519 190 0
    (by decide) prime_21 upper_21_519 lower_21_6

theorem upper_23_519 : Upper (oddPrimorial 23) 519 190 :=
  upper_step 22 83 519 190 0
    (by decide) prime_22 upper_22_519 lower_22_6

theorem upper_24_519 : Upper (oddPrimorial 24) 519 190 :=
  upper_step 23 89 519 190 0
    (by decide) prime_23 upper_23_519 lower_23_5

theorem upper_25_519 : Upper (oddPrimorial 25) 519 190 :=
  upper_step 24 97 519 190 0
    (by decide) prime_24 upper_24_519 lower_24_5

theorem upper_26_519 : Upper (oddPrimorial 26) 519 190 :=
  upper_step 25 101 519 190 0
    (by decide) prime_25 upper_25_519 lower_25_5

theorem upper_27_519 : Upper (oddPrimorial 27) 519 190 :=
  upper_step 26 103 519 190 0
    (by decide) prime_26 upper_26_519 lower_26_5

theorem upper_28_519 : Upper (oddPrimorial 28) 519 190 :=
  upper_step 27 107 519 190 0
    (by decide) prime_27 upper_27_519 lower_27_4

theorem upper_29_519 : Upper (oddPrimorial 29) 519 190 :=
  upper_step 28 109 519 190 0
    (by decide) prime_28 upper_28_519 lower_28_4

theorem upper_30_519 : Upper (oddPrimorial 30) 519 190 :=
  upper_step 29 113 519 190 0
    (by decide) prime_29 upper_29_519 lower_29_4

theorem upper_31_519 : Upper (oddPrimorial 31) 519 190 :=
  upper_step 30 127 519 190 0
    (by decide) prime_30 upper_30_519 lower_30_4

theorem lower_31_3 : Lower (oddPrimorial 31) 3 0 :=
  lower_trivial _ _

theorem upper_32_519 : Upper (oddPrimorial 32) 519 190 :=
  upper_step 31 131 519 190 0
    (by decide) prime_31 upper_31_519 lower_31_3

theorem upper_33_519 : Upper (oddPrimorial 33) 519 190 :=
  upper_step 32 137 519 190 0
    (by decide) prime_32 upper_32_519 lower_32_3

theorem upper_34_519 : Upper (oddPrimorial 34) 519 190 :=
  upper_step 33 139 519 190 0
    (by decide) prime_33 upper_33_519 lower_33_3

theorem upper_35_519 : Upper (oddPrimorial 35) 519 190 :=
  upper_step 34 149 519 190 0
    (by decide) prime_34 upper_34_519 lower_34_3

theorem upper_36_519 : Upper (oddPrimorial 36) 519 190 :=
  upper_step 35 151 519 190 0
    (by decide) prime_35 upper_35_519 lower_35_3

theorem upper_37_519 : Upper (oddPrimorial 37) 519 190 :=
  upper_step 36 157 519 190 0
    (by decide) prime_36 upper_36_519 lower_36_3

theorem lower_37_3 : Lower (oddPrimorial 37) 3 0 :=
  lower_trivial _ _

theorem upper_38_519 : Upper (oddPrimorial 38) 519 190 :=
  upper_step 37 163 519 190 0
    (by decide) prime_37 upper_37_519 lower_37_3

theorem lower_39_86553 : Lower (oddPrimorial 39) 86553 16105 :=
  lower_step 38 167 86553 16295 190
    (by decide) prime_38 lower_38_86553 upper_38_519

theorem upper_6_501 : Upper (oddPrimorial 6) 501 198 :=
  upper_base 501 198 wheel_upper_501

theorem upper_7_501 : Upper (oddPrimorial 7) 501 190 :=
  upper_step 6 17 501 198 8
    (by decide) prime_6 upper_6_501 lower_6_29

theorem lower_6_26 : Lower (oddPrimorial 6) 26 6 :=
  lower_base 26 6 wheel_lower_26

theorem lower_7_26 : Lower (oddPrimorial 7) 26 4 :=
  lower_step 6 17 26 6 2
    (by decide) prime_6 lower_6_26 upper_6_2

theorem upper_8_501 : Upper (oddPrimorial 8) 501 186 :=
  upper_step 7 19 501 190 4
    (by decide) prime_7 upper_7_501 lower_7_26

theorem lower_8_21 : Lower (oddPrimorial 8) 21 0 :=
  lower_trivial _ _

theorem upper_9_501 : Upper (oddPrimorial 9) 501 186 :=
  upper_step 8 23 501 186 0
    (by decide) prime_8 upper_8_501 lower_8_21

theorem upper_10_501 : Upper (oddPrimorial 10) 501 186 :=
  upper_step 9 29 501 186 0
    (by decide) prime_9 upper_9_501 lower_9_17

theorem upper_11_501 : Upper (oddPrimorial 11) 501 186 :=
  upper_step 10 31 501 186 0
    (by decide) prime_10 upper_10_501 lower_10_16

theorem lower_11_13 : Lower (oddPrimorial 11) 13 0 :=
  lower_trivial _ _

theorem upper_12_501 : Upper (oddPrimorial 12) 501 186 :=
  upper_step 11 37 501 186 0
    (by decide) prime_11 upper_11_501 lower_11_13

theorem upper_13_501 : Upper (oddPrimorial 13) 501 186 :=
  upper_step 12 41 501 186 0
    (by decide) prime_12 upper_12_501 lower_12_12

theorem lower_13_11 : Lower (oddPrimorial 13) 11 0 :=
  lower_trivial _ _

theorem upper_14_501 : Upper (oddPrimorial 14) 501 186 :=
  upper_step 13 43 501 186 0
    (by decide) prime_13 upper_13_501 lower_13_11

theorem lower_14_10 : Lower (oddPrimorial 14) 10 0 :=
  lower_trivial _ _

theorem upper_15_501 : Upper (oddPrimorial 15) 501 186 :=
  upper_step 14 47 501 186 0
    (by decide) prime_14 upper_14_501 lower_14_10

theorem upper_16_501 : Upper (oddPrimorial 16) 501 186 :=
  upper_step 15 53 501 186 0
    (by decide) prime_15 upper_15_501 lower_15_9

theorem upper_17_501 : Upper (oddPrimorial 17) 501 186 :=
  upper_step 16 59 501 186 0
    (by decide) prime_16 upper_16_501 lower_16_8

theorem upper_18_501 : Upper (oddPrimorial 18) 501 186 :=
  upper_step 17 61 501 186 0
    (by decide) prime_17 upper_17_501 lower_17_8

theorem upper_19_501 : Upper (oddPrimorial 19) 501 186 :=
  upper_step 18 67 501 186 0
    (by decide) prime_18 upper_18_501 lower_18_7

theorem upper_20_501 : Upper (oddPrimorial 20) 501 186 :=
  upper_step 19 71 501 186 0
    (by decide) prime_19 upper_19_501 lower_19_7

theorem lower_20_6 : Lower (oddPrimorial 20) 6 0 :=
  lower_trivial _ _

theorem upper_21_501 : Upper (oddPrimorial 21) 501 186 :=
  upper_step 20 73 501 186 0
    (by decide) prime_20 upper_20_501 lower_20_6

theorem upper_22_501 : Upper (oddPrimorial 22) 501 186 :=
  upper_step 21 79 501 186 0
    (by decide) prime_21 upper_21_501 lower_21_6

theorem upper_23_501 : Upper (oddPrimorial 23) 501 186 :=
  upper_step 22 83 501 186 0
    (by decide) prime_22 upper_22_501 lower_22_6

theorem upper_24_501 : Upper (oddPrimorial 24) 501 186 :=
  upper_step 23 89 501 186 0
    (by decide) prime_23 upper_23_501 lower_23_5

theorem upper_25_501 : Upper (oddPrimorial 25) 501 186 :=
  upper_step 24 97 501 186 0
    (by decide) prime_24 upper_24_501 lower_24_5

theorem lower_25_4 : Lower (oddPrimorial 25) 4 0 :=
  lower_trivial _ _

theorem upper_26_501 : Upper (oddPrimorial 26) 501 186 :=
  upper_step 25 101 501 186 0
    (by decide) prime_25 upper_25_501 lower_25_4

theorem lower_26_4 : Lower (oddPrimorial 26) 4 0 :=
  lower_trivial _ _

theorem upper_27_501 : Upper (oddPrimorial 27) 501 186 :=
  upper_step 26 103 501 186 0
    (by decide) prime_26 upper_26_501 lower_26_4

theorem upper_28_501 : Upper (oddPrimorial 28) 501 186 :=
  upper_step 27 107 501 186 0
    (by decide) prime_27 upper_27_501 lower_27_4

theorem upper_29_501 : Upper (oddPrimorial 29) 501 186 :=
  upper_step 28 109 501 186 0
    (by decide) prime_28 upper_28_501 lower_28_4

theorem upper_30_501 : Upper (oddPrimorial 30) 501 186 :=
  upper_step 29 113 501 186 0
    (by decide) prime_29 upper_29_501 lower_29_4

theorem lower_30_3 : Lower (oddPrimorial 30) 3 0 :=
  lower_trivial _ _

theorem upper_31_501 : Upper (oddPrimorial 31) 501 186 :=
  upper_step 30 127 501 186 0
    (by decide) prime_30 upper_30_501 lower_30_3

theorem upper_32_501 : Upper (oddPrimorial 32) 501 186 :=
  upper_step 31 131 501 186 0
    (by decide) prime_31 upper_31_501 lower_31_3

theorem upper_33_501 : Upper (oddPrimorial 33) 501 186 :=
  upper_step 32 137 501 186 0
    (by decide) prime_32 upper_32_501 lower_32_3

theorem upper_34_501 : Upper (oddPrimorial 34) 501 186 :=
  upper_step 33 139 501 186 0
    (by decide) prime_33 upper_33_501 lower_33_3

theorem upper_35_501 : Upper (oddPrimorial 35) 501 186 :=
  upper_step 34 149 501 186 0
    (by decide) prime_34 upper_34_501 lower_34_3

theorem upper_36_501 : Upper (oddPrimorial 36) 501 186 :=
  upper_step 35 151 501 186 0
    (by decide) prime_35 upper_35_501 lower_35_3

theorem upper_37_501 : Upper (oddPrimorial 37) 501 186 :=
  upper_step 36 157 501 186 0
    (by decide) prime_36 upper_36_501 lower_36_3

theorem upper_38_501 : Upper (oddPrimorial 38) 501 186 :=
  upper_step 37 163 501 186 0
    (by decide) prime_37 upper_37_501 lower_37_3

theorem lower_38_3 : Lower (oddPrimorial 38) 3 0 :=
  lower_trivial _ _

theorem upper_39_501 : Upper (oddPrimorial 39) 501 186 :=
  upper_step 38 167 501 186 0
    (by decide) prime_38 upper_38_501 lower_38_3

theorem lower_40_86553 : Lower (oddPrimorial 40) 86553 15919 :=
  lower_step 39 173 86553 16105 186
    (by decide) prime_39 lower_39_86553 upper_39_501

theorem upper_6_484 : Upper (oddPrimorial 6) 484 191 :=
  upper_base 484 191 wheel_upper_484

theorem upper_7_484 : Upper (oddPrimorial 7) 484 184 :=
  upper_step 6 17 484 191 7
    (by decide) prime_6 upper_6_484 lower_6_28

theorem upper_8_484 : Upper (oddPrimorial 8) 484 180 :=
  upper_step 7 19 484 184 4
    (by decide) prime_7 upper_7_484 lower_7_25

theorem upper_9_484 : Upper (oddPrimorial 9) 484 180 :=
  upper_step 8 23 484 180 0
    (by decide) prime_8 upper_8_484 lower_8_21

theorem lower_9_16 : Lower (oddPrimorial 9) 16 0 :=
  lower_trivial _ _

theorem upper_10_484 : Upper (oddPrimorial 10) 484 180 :=
  upper_step 9 29 484 180 0
    (by decide) prime_9 upper_9_484 lower_9_16

theorem lower_10_15 : Lower (oddPrimorial 10) 15 0 :=
  lower_trivial _ _

theorem upper_11_484 : Upper (oddPrimorial 11) 484 180 :=
  upper_step 10 31 484 180 0
    (by decide) prime_10 upper_10_484 lower_10_15

theorem upper_12_484 : Upper (oddPrimorial 12) 484 180 :=
  upper_step 11 37 484 180 0
    (by decide) prime_11 upper_11_484 lower_11_13

theorem lower_12_11 : Lower (oddPrimorial 12) 11 0 :=
  lower_trivial _ _

theorem upper_13_484 : Upper (oddPrimorial 13) 484 180 :=
  upper_step 12 41 484 180 0
    (by decide) prime_12 upper_12_484 lower_12_11

theorem upper_14_484 : Upper (oddPrimorial 14) 484 180 :=
  upper_step 13 43 484 180 0
    (by decide) prime_13 upper_13_484 lower_13_11

theorem upper_15_484 : Upper (oddPrimorial 15) 484 180 :=
  upper_step 14 47 484 180 0
    (by decide) prime_14 upper_14_484 lower_14_10

theorem upper_16_484 : Upper (oddPrimorial 16) 484 180 :=
  upper_step 15 53 484 180 0
    (by decide) prime_15 upper_15_484 lower_15_9

theorem upper_17_484 : Upper (oddPrimorial 17) 484 180 :=
  upper_step 16 59 484 180 0
    (by decide) prime_16 upper_16_484 lower_16_8

theorem lower_17_7 : Lower (oddPrimorial 17) 7 0 :=
  lower_trivial _ _

theorem upper_18_484 : Upper (oddPrimorial 18) 484 180 :=
  upper_step 17 61 484 180 0
    (by decide) prime_17 upper_17_484 lower_17_7

theorem upper_19_484 : Upper (oddPrimorial 19) 484 180 :=
  upper_step 18 67 484 180 0
    (by decide) prime_18 upper_18_484 lower_18_7

theorem lower_19_6 : Lower (oddPrimorial 19) 6 0 :=
  lower_trivial _ _

theorem upper_20_484 : Upper (oddPrimorial 20) 484 180 :=
  upper_step 19 71 484 180 0
    (by decide) prime_19 upper_19_484 lower_19_6

theorem upper_21_484 : Upper (oddPrimorial 21) 484 180 :=
  upper_step 20 73 484 180 0
    (by decide) prime_20 upper_20_484 lower_20_6

theorem upper_22_484 : Upper (oddPrimorial 22) 484 180 :=
  upper_step 21 79 484 180 0
    (by decide) prime_21 upper_21_484 lower_21_6

theorem lower_22_5 : Lower (oddPrimorial 22) 5 0 :=
  lower_trivial _ _

theorem upper_23_484 : Upper (oddPrimorial 23) 484 180 :=
  upper_step 22 83 484 180 0
    (by decide) prime_22 upper_22_484 lower_22_5

theorem upper_24_484 : Upper (oddPrimorial 24) 484 180 :=
  upper_step 23 89 484 180 0
    (by decide) prime_23 upper_23_484 lower_23_5

theorem lower_24_4 : Lower (oddPrimorial 24) 4 0 :=
  lower_trivial _ _

theorem upper_25_484 : Upper (oddPrimorial 25) 484 180 :=
  upper_step 24 97 484 180 0
    (by decide) prime_24 upper_24_484 lower_24_4

theorem upper_26_484 : Upper (oddPrimorial 26) 484 180 :=
  upper_step 25 101 484 180 0
    (by decide) prime_25 upper_25_484 lower_25_4

theorem upper_27_484 : Upper (oddPrimorial 27) 484 180 :=
  upper_step 26 103 484 180 0
    (by decide) prime_26 upper_26_484 lower_26_4

theorem upper_28_484 : Upper (oddPrimorial 28) 484 180 :=
  upper_step 27 107 484 180 0
    (by decide) prime_27 upper_27_484 lower_27_4

theorem upper_29_484 : Upper (oddPrimorial 29) 484 180 :=
  upper_step 28 109 484 180 0
    (by decide) prime_28 upper_28_484 lower_28_4

theorem upper_30_484 : Upper (oddPrimorial 30) 484 180 :=
  upper_step 29 113 484 180 0
    (by decide) prime_29 upper_29_484 lower_29_4

theorem upper_31_484 : Upper (oddPrimorial 31) 484 180 :=
  upper_step 30 127 484 180 0
    (by decide) prime_30 upper_30_484 lower_30_3

theorem upper_32_484 : Upper (oddPrimorial 32) 484 180 :=
  upper_step 31 131 484 180 0
    (by decide) prime_31 upper_31_484 lower_31_3

theorem upper_33_484 : Upper (oddPrimorial 33) 484 180 :=
  upper_step 32 137 484 180 0
    (by decide) prime_32 upper_32_484 lower_32_3

theorem upper_34_484 : Upper (oddPrimorial 34) 484 180 :=
  upper_step 33 139 484 180 0
    (by decide) prime_33 upper_33_484 lower_33_3

theorem upper_35_484 : Upper (oddPrimorial 35) 484 180 :=
  upper_step 34 149 484 180 0
    (by decide) prime_34 upper_34_484 lower_34_3

theorem upper_36_484 : Upper (oddPrimorial 36) 484 180 :=
  upper_step 35 151 484 180 0
    (by decide) prime_35 upper_35_484 lower_35_3

theorem upper_37_484 : Upper (oddPrimorial 37) 484 180 :=
  upper_step 36 157 484 180 0
    (by decide) prime_36 upper_36_484 lower_36_3

theorem lower_37_2 : Lower (oddPrimorial 37) 2 0 :=
  lower_trivial _ _

theorem upper_38_484 : Upper (oddPrimorial 38) 484 180 :=
  upper_step 37 163 484 180 0
    (by decide) prime_37 upper_37_484 lower_37_2

theorem lower_38_2 : Lower (oddPrimorial 38) 2 0 :=
  lower_trivial _ _

theorem upper_39_484 : Upper (oddPrimorial 39) 484 180 :=
  upper_step 38 167 484 180 0
    (by decide) prime_38 upper_38_484 lower_38_2

theorem lower_39_2 : Lower (oddPrimorial 39) 2 0 :=
  lower_trivial _ _

theorem upper_40_484 : Upper (oddPrimorial 40) 484 180 :=
  upper_step 39 173 484 180 0
    (by decide) prime_39 upper_39_484 lower_39_2

theorem lower_41_86553 : Lower (oddPrimorial 41) 86553 15739 :=
  lower_step 40 179 86553 15919 180
    (by decide) prime_40 lower_40_86553 upper_40_484

theorem upper_6_479 : Upper (oddPrimorial 6) 479 189 :=
  upper_base 479 189 wheel_upper_479

theorem upper_7_479 : Upper (oddPrimorial 7) 479 182 :=
  upper_step 6 17 479 189 7
    (by decide) prime_6 upper_6_479 lower_6_28

theorem upper_8_479 : Upper (oddPrimorial 8) 479 178 :=
  upper_step 7 19 479 182 4
    (by decide) prime_7 upper_7_479 lower_7_25

theorem lower_8_20 : Lower (oddPrimorial 8) 20 0 :=
  lower_trivial _ _

theorem upper_9_479 : Upper (oddPrimorial 9) 479 178 :=
  upper_step 8 23 479 178 0
    (by decide) prime_8 upper_8_479 lower_8_20

theorem upper_10_479 : Upper (oddPrimorial 10) 479 178 :=
  upper_step 9 29 479 178 0
    (by decide) prime_9 upper_9_479 lower_9_16

theorem upper_11_479 : Upper (oddPrimorial 11) 479 178 :=
  upper_step 10 31 479 178 0
    (by decide) prime_10 upper_10_479 lower_10_15

theorem lower_11_12 : Lower (oddPrimorial 11) 12 0 :=
  lower_trivial _ _

theorem upper_12_479 : Upper (oddPrimorial 12) 479 178 :=
  upper_step 11 37 479 178 0
    (by decide) prime_11 upper_11_479 lower_11_12

theorem upper_13_479 : Upper (oddPrimorial 13) 479 178 :=
  upper_step 12 41 479 178 0
    (by decide) prime_12 upper_12_479 lower_12_11

theorem upper_14_479 : Upper (oddPrimorial 14) 479 178 :=
  upper_step 13 43 479 178 0
    (by decide) prime_13 upper_13_479 lower_13_11

theorem upper_15_479 : Upper (oddPrimorial 15) 479 178 :=
  upper_step 14 47 479 178 0
    (by decide) prime_14 upper_14_479 lower_14_10

theorem upper_16_479 : Upper (oddPrimorial 16) 479 178 :=
  upper_step 15 53 479 178 0
    (by decide) prime_15 upper_15_479 lower_15_9

theorem upper_17_479 : Upper (oddPrimorial 17) 479 178 :=
  upper_step 16 59 479 178 0
    (by decide) prime_16 upper_16_479 lower_16_8

theorem upper_18_479 : Upper (oddPrimorial 18) 479 178 :=
  upper_step 17 61 479 178 0
    (by decide) prime_17 upper_17_479 lower_17_7

theorem upper_19_479 : Upper (oddPrimorial 19) 479 178 :=
  upper_step 18 67 479 178 0
    (by decide) prime_18 upper_18_479 lower_18_7

theorem upper_20_479 : Upper (oddPrimorial 20) 479 178 :=
  upper_step 19 71 479 178 0
    (by decide) prime_19 upper_19_479 lower_19_6

theorem upper_21_479 : Upper (oddPrimorial 21) 479 178 :=
  upper_step 20 73 479 178 0
    (by decide) prime_20 upper_20_479 lower_20_6

theorem upper_22_479 : Upper (oddPrimorial 22) 479 178 :=
  upper_step 21 79 479 178 0
    (by decide) prime_21 upper_21_479 lower_21_6

theorem upper_23_479 : Upper (oddPrimorial 23) 479 178 :=
  upper_step 22 83 479 178 0
    (by decide) prime_22 upper_22_479 lower_22_5

theorem upper_24_479 : Upper (oddPrimorial 24) 479 178 :=
  upper_step 23 89 479 178 0
    (by decide) prime_23 upper_23_479 lower_23_5

theorem upper_25_479 : Upper (oddPrimorial 25) 479 178 :=
  upper_step 24 97 479 178 0
    (by decide) prime_24 upper_24_479 lower_24_4

theorem upper_26_479 : Upper (oddPrimorial 26) 479 178 :=
  upper_step 25 101 479 178 0
    (by decide) prime_25 upper_25_479 lower_25_4

theorem upper_27_479 : Upper (oddPrimorial 27) 479 178 :=
  upper_step 26 103 479 178 0
    (by decide) prime_26 upper_26_479 lower_26_4

theorem upper_28_479 : Upper (oddPrimorial 28) 479 178 :=
  upper_step 27 107 479 178 0
    (by decide) prime_27 upper_27_479 lower_27_4

theorem upper_29_479 : Upper (oddPrimorial 29) 479 178 :=
  upper_step 28 109 479 178 0
    (by decide) prime_28 upper_28_479 lower_28_4

theorem upper_30_479 : Upper (oddPrimorial 30) 479 178 :=
  upper_step 29 113 479 178 0
    (by decide) prime_29 upper_29_479 lower_29_4

theorem upper_31_479 : Upper (oddPrimorial 31) 479 178 :=
  upper_step 30 127 479 178 0
    (by decide) prime_30 upper_30_479 lower_30_3

theorem upper_32_479 : Upper (oddPrimorial 32) 479 178 :=
  upper_step 31 131 479 178 0
    (by decide) prime_31 upper_31_479 lower_31_3

theorem upper_33_479 : Upper (oddPrimorial 33) 479 178 :=
  upper_step 32 137 479 178 0
    (by decide) prime_32 upper_32_479 lower_32_3

theorem upper_34_479 : Upper (oddPrimorial 34) 479 178 :=
  upper_step 33 139 479 178 0
    (by decide) prime_33 upper_33_479 lower_33_3

theorem upper_35_479 : Upper (oddPrimorial 35) 479 178 :=
  upper_step 34 149 479 178 0
    (by decide) prime_34 upper_34_479 lower_34_3

theorem upper_36_479 : Upper (oddPrimorial 36) 479 178 :=
  upper_step 35 151 479 178 0
    (by decide) prime_35 upper_35_479 lower_35_3

theorem upper_37_479 : Upper (oddPrimorial 37) 479 178 :=
  upper_step 36 157 479 178 0
    (by decide) prime_36 upper_36_479 lower_36_3

theorem upper_38_479 : Upper (oddPrimorial 38) 479 178 :=
  upper_step 37 163 479 178 0
    (by decide) prime_37 upper_37_479 lower_37_2

theorem upper_39_479 : Upper (oddPrimorial 39) 479 178 :=
  upper_step 38 167 479 178 0
    (by decide) prime_38 upper_38_479 lower_38_2

theorem upper_40_479 : Upper (oddPrimorial 40) 479 178 :=
  upper_step 39 173 479 178 0
    (by decide) prime_39 upper_39_479 lower_39_2

theorem lower_40_2 : Lower (oddPrimorial 40) 2 0 :=
  lower_trivial _ _

theorem upper_41_479 : Upper (oddPrimorial 41) 479 178 :=
  upper_step 40 179 479 178 0
    (by decide) prime_40 upper_40_479 lower_40_2

theorem lower_42_86553 : Lower (oddPrimorial 42) 86553 15561 :=
  lower_step 41 181 86553 15739 178
    (by decide) prime_41 lower_41_86553 upper_41_479

theorem upper_6_454 : Upper (oddPrimorial 6) 454 180 :=
  upper_base 454 180 wheel_upper_454

theorem upper_7_454 : Upper (oddPrimorial 7) 454 174 :=
  upper_step 6 17 454 180 6
    (by decide) prime_6 upper_6_454 lower_6_26

theorem upper_8_454 : Upper (oddPrimorial 8) 454 171 :=
  upper_step 7 19 454 174 3
    (by decide) prime_7 upper_7_454 lower_7_23

theorem lower_8_19 : Lower (oddPrimorial 8) 19 0 :=
  lower_trivial _ _

theorem upper_9_454 : Upper (oddPrimorial 9) 454 171 :=
  upper_step 8 23 454 171 0
    (by decide) prime_8 upper_8_454 lower_8_19

theorem lower_9_15 : Lower (oddPrimorial 9) 15 0 :=
  lower_trivial _ _

theorem upper_10_454 : Upper (oddPrimorial 10) 454 171 :=
  upper_step 9 29 454 171 0
    (by decide) prime_9 upper_9_454 lower_9_15

theorem lower_10_14 : Lower (oddPrimorial 10) 14 0 :=
  lower_trivial _ _

theorem upper_11_454 : Upper (oddPrimorial 11) 454 171 :=
  upper_step 10 31 454 171 0
    (by decide) prime_10 upper_10_454 lower_10_14

theorem upper_12_454 : Upper (oddPrimorial 12) 454 171 :=
  upper_step 11 37 454 171 0
    (by decide) prime_11 upper_11_454 lower_11_12

theorem upper_13_454 : Upper (oddPrimorial 13) 454 171 :=
  upper_step 12 41 454 171 0
    (by decide) prime_12 upper_12_454 lower_12_11

theorem lower_13_10 : Lower (oddPrimorial 13) 10 0 :=
  lower_trivial _ _

theorem upper_14_454 : Upper (oddPrimorial 14) 454 171 :=
  upper_step 13 43 454 171 0
    (by decide) prime_13 upper_13_454 lower_13_10

theorem lower_14_9 : Lower (oddPrimorial 14) 9 0 :=
  lower_trivial _ _

theorem upper_15_454 : Upper (oddPrimorial 15) 454 171 :=
  upper_step 14 47 454 171 0
    (by decide) prime_14 upper_14_454 lower_14_9

theorem lower_15_8 : Lower (oddPrimorial 15) 8 0 :=
  lower_trivial _ _

theorem upper_16_454 : Upper (oddPrimorial 16) 454 171 :=
  upper_step 15 53 454 171 0
    (by decide) prime_15 upper_15_454 lower_15_8

theorem lower_16_7 : Lower (oddPrimorial 16) 7 0 :=
  lower_trivial _ _

theorem upper_17_454 : Upper (oddPrimorial 17) 454 171 :=
  upper_step 16 59 454 171 0
    (by decide) prime_16 upper_16_454 lower_16_7

theorem upper_18_454 : Upper (oddPrimorial 18) 454 171 :=
  upper_step 17 61 454 171 0
    (by decide) prime_17 upper_17_454 lower_17_7

theorem lower_18_6 : Lower (oddPrimorial 18) 6 0 :=
  lower_trivial _ _

theorem upper_19_454 : Upper (oddPrimorial 19) 454 171 :=
  upper_step 18 67 454 171 0
    (by decide) prime_18 upper_18_454 lower_18_6

theorem upper_20_454 : Upper (oddPrimorial 20) 454 171 :=
  upper_step 19 71 454 171 0
    (by decide) prime_19 upper_19_454 lower_19_6

theorem upper_21_454 : Upper (oddPrimorial 21) 454 171 :=
  upper_step 20 73 454 171 0
    (by decide) prime_20 upper_20_454 lower_20_6

theorem lower_21_5 : Lower (oddPrimorial 21) 5 0 :=
  lower_trivial _ _

theorem upper_22_454 : Upper (oddPrimorial 22) 454 171 :=
  upper_step 21 79 454 171 0
    (by decide) prime_21 upper_21_454 lower_21_5

theorem upper_23_454 : Upper (oddPrimorial 23) 454 171 :=
  upper_step 22 83 454 171 0
    (by decide) prime_22 upper_22_454 lower_22_5

theorem upper_24_454 : Upper (oddPrimorial 24) 454 171 :=
  upper_step 23 89 454 171 0
    (by decide) prime_23 upper_23_454 lower_23_5

theorem upper_25_454 : Upper (oddPrimorial 25) 454 171 :=
  upper_step 24 97 454 171 0
    (by decide) prime_24 upper_24_454 lower_24_4

theorem upper_26_454 : Upper (oddPrimorial 26) 454 171 :=
  upper_step 25 101 454 171 0
    (by decide) prime_25 upper_25_454 lower_25_4

theorem upper_27_454 : Upper (oddPrimorial 27) 454 171 :=
  upper_step 26 103 454 171 0
    (by decide) prime_26 upper_26_454 lower_26_4

theorem upper_28_454 : Upper (oddPrimorial 28) 454 171 :=
  upper_step 27 107 454 171 0
    (by decide) prime_27 upper_27_454 lower_27_4

theorem upper_29_454 : Upper (oddPrimorial 29) 454 171 :=
  upper_step 28 109 454 171 0
    (by decide) prime_28 upper_28_454 lower_28_4

theorem upper_30_454 : Upper (oddPrimorial 30) 454 171 :=
  upper_step 29 113 454 171 0
    (by decide) prime_29 upper_29_454 lower_29_4

theorem upper_31_454 : Upper (oddPrimorial 31) 454 171 :=
  upper_step 30 127 454 171 0
    (by decide) prime_30 upper_30_454 lower_30_3

theorem upper_32_454 : Upper (oddPrimorial 32) 454 171 :=
  upper_step 31 131 454 171 0
    (by decide) prime_31 upper_31_454 lower_31_3

theorem upper_33_454 : Upper (oddPrimorial 33) 454 171 :=
  upper_step 32 137 454 171 0
    (by decide) prime_32 upper_32_454 lower_32_3

theorem upper_34_454 : Upper (oddPrimorial 34) 454 171 :=
  upper_step 33 139 454 171 0
    (by decide) prime_33 upper_33_454 lower_33_3

theorem upper_35_454 : Upper (oddPrimorial 35) 454 171 :=
  upper_step 34 149 454 171 0
    (by decide) prime_34 upper_34_454 lower_34_3

theorem upper_36_454 : Upper (oddPrimorial 36) 454 171 :=
  upper_step 35 151 454 171 0
    (by decide) prime_35 upper_35_454 lower_35_3

theorem lower_36_2 : Lower (oddPrimorial 36) 2 0 :=
  lower_trivial _ _

theorem upper_37_454 : Upper (oddPrimorial 37) 454 171 :=
  upper_step 36 157 454 171 0
    (by decide) prime_36 upper_36_454 lower_36_2

theorem upper_38_454 : Upper (oddPrimorial 38) 454 171 :=
  upper_step 37 163 454 171 0
    (by decide) prime_37 upper_37_454 lower_37_2

theorem upper_39_454 : Upper (oddPrimorial 39) 454 171 :=
  upper_step 38 167 454 171 0
    (by decide) prime_38 upper_38_454 lower_38_2

theorem upper_40_454 : Upper (oddPrimorial 40) 454 171 :=
  upper_step 39 173 454 171 0
    (by decide) prime_39 upper_39_454 lower_39_2

theorem upper_41_454 : Upper (oddPrimorial 41) 454 171 :=
  upper_step 40 179 454 171 0
    (by decide) prime_40 upper_40_454 lower_40_2

theorem lower_41_2 : Lower (oddPrimorial 41) 2 0 :=
  lower_trivial _ _

theorem upper_42_454 : Upper (oddPrimorial 42) 454 171 :=
  upper_step 41 181 454 171 0
    (by decide) prime_41 upper_41_454 lower_41_2

theorem lower_43_86553 : Lower (oddPrimorial 43) 86553 15390 :=
  lower_step 42 191 86553 15561 171
    (by decide) prime_42 lower_42_86553 upper_42_454

theorem upper_6_449 : Upper (oddPrimorial 6) 449 177 :=
  upper_base 449 177 wheel_upper_449

theorem upper_7_449 : Upper (oddPrimorial 7) 449 171 :=
  upper_step 6 17 449 177 6
    (by decide) prime_6 upper_6_449 lower_6_26

theorem upper_8_449 : Upper (oddPrimorial 8) 449 168 :=
  upper_step 7 19 449 171 3
    (by decide) prime_7 upper_7_449 lower_7_23

theorem upper_9_449 : Upper (oddPrimorial 9) 449 168 :=
  upper_step 8 23 449 168 0
    (by decide) prime_8 upper_8_449 lower_8_19

theorem upper_10_449 : Upper (oddPrimorial 10) 449 168 :=
  upper_step 9 29 449 168 0
    (by decide) prime_9 upper_9_449 lower_9_15

theorem upper_11_449 : Upper (oddPrimorial 11) 449 168 :=
  upper_step 10 31 449 168 0
    (by decide) prime_10 upper_10_449 lower_10_14

theorem upper_12_449 : Upper (oddPrimorial 12) 449 168 :=
  upper_step 11 37 449 168 0
    (by decide) prime_11 upper_11_449 lower_11_12

theorem lower_12_10 : Lower (oddPrimorial 12) 10 0 :=
  lower_trivial _ _

theorem upper_13_449 : Upper (oddPrimorial 13) 449 168 :=
  upper_step 12 41 449 168 0
    (by decide) prime_12 upper_12_449 lower_12_10

theorem upper_14_449 : Upper (oddPrimorial 14) 449 168 :=
  upper_step 13 43 449 168 0
    (by decide) prime_13 upper_13_449 lower_13_10

theorem upper_15_449 : Upper (oddPrimorial 15) 449 168 :=
  upper_step 14 47 449 168 0
    (by decide) prime_14 upper_14_449 lower_14_9

end JacobsthalH434
