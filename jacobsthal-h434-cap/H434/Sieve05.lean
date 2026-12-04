import H434.Sieve04


namespace JacobsthalH434
open JacobsthalFormal

theorem upper_16_449 : Upper (oddPrimorial 16) 449 168 :=
  upper_step 15 53 449 168 0
    (by decide) prime_15 upper_15_449 lower_15_8

theorem upper_17_449 : Upper (oddPrimorial 17) 449 168 :=
  upper_step 16 59 449 168 0
    (by decide) prime_16 upper_16_449 lower_16_7

theorem upper_18_449 : Upper (oddPrimorial 18) 449 168 :=
  upper_step 17 61 449 168 0
    (by decide) prime_17 upper_17_449 lower_17_7

theorem upper_19_449 : Upper (oddPrimorial 19) 449 168 :=
  upper_step 18 67 449 168 0
    (by decide) prime_18 upper_18_449 lower_18_6

theorem upper_20_449 : Upper (oddPrimorial 20) 449 168 :=
  upper_step 19 71 449 168 0
    (by decide) prime_19 upper_19_449 lower_19_6

theorem upper_21_449 : Upper (oddPrimorial 21) 449 168 :=
  upper_step 20 73 449 168 0
    (by decide) prime_20 upper_20_449 lower_20_6

theorem upper_22_449 : Upper (oddPrimorial 22) 449 168 :=
  upper_step 21 79 449 168 0
    (by decide) prime_21 upper_21_449 lower_21_5

theorem upper_23_449 : Upper (oddPrimorial 23) 449 168 :=
  upper_step 22 83 449 168 0
    (by decide) prime_22 upper_22_449 lower_22_5

theorem upper_24_449 : Upper (oddPrimorial 24) 449 168 :=
  upper_step 23 89 449 168 0
    (by decide) prime_23 upper_23_449 lower_23_5

theorem upper_25_449 : Upper (oddPrimorial 25) 449 168 :=
  upper_step 24 97 449 168 0
    (by decide) prime_24 upper_24_449 lower_24_4

theorem upper_26_449 : Upper (oddPrimorial 26) 449 168 :=
  upper_step 25 101 449 168 0
    (by decide) prime_25 upper_25_449 lower_25_4

theorem upper_27_449 : Upper (oddPrimorial 27) 449 168 :=
  upper_step 26 103 449 168 0
    (by decide) prime_26 upper_26_449 lower_26_4

theorem upper_28_449 : Upper (oddPrimorial 28) 449 168 :=
  upper_step 27 107 449 168 0
    (by decide) prime_27 upper_27_449 lower_27_4

theorem upper_29_449 : Upper (oddPrimorial 29) 449 168 :=
  upper_step 28 109 449 168 0
    (by decide) prime_28 upper_28_449 lower_28_4

theorem lower_29_3 : Lower (oddPrimorial 29) 3 0 :=
  lower_trivial _ _

theorem upper_30_449 : Upper (oddPrimorial 30) 449 168 :=
  upper_step 29 113 449 168 0
    (by decide) prime_29 upper_29_449 lower_29_3

theorem upper_31_449 : Upper (oddPrimorial 31) 449 168 :=
  upper_step 30 127 449 168 0
    (by decide) prime_30 upper_30_449 lower_30_3

theorem upper_32_449 : Upper (oddPrimorial 32) 449 168 :=
  upper_step 31 131 449 168 0
    (by decide) prime_31 upper_31_449 lower_31_3

theorem upper_33_449 : Upper (oddPrimorial 33) 449 168 :=
  upper_step 32 137 449 168 0
    (by decide) prime_32 upper_32_449 lower_32_3

theorem upper_34_449 : Upper (oddPrimorial 34) 449 168 :=
  upper_step 33 139 449 168 0
    (by decide) prime_33 upper_33_449 lower_33_3

theorem upper_35_449 : Upper (oddPrimorial 35) 449 168 :=
  upper_step 34 149 449 168 0
    (by decide) prime_34 upper_34_449 lower_34_3

theorem lower_35_2 : Lower (oddPrimorial 35) 2 0 :=
  lower_trivial _ _

theorem upper_36_449 : Upper (oddPrimorial 36) 449 168 :=
  upper_step 35 151 449 168 0
    (by decide) prime_35 upper_35_449 lower_35_2

theorem upper_37_449 : Upper (oddPrimorial 37) 449 168 :=
  upper_step 36 157 449 168 0
    (by decide) prime_36 upper_36_449 lower_36_2

theorem upper_38_449 : Upper (oddPrimorial 38) 449 168 :=
  upper_step 37 163 449 168 0
    (by decide) prime_37 upper_37_449 lower_37_2

theorem upper_39_449 : Upper (oddPrimorial 39) 449 168 :=
  upper_step 38 167 449 168 0
    (by decide) prime_38 upper_38_449 lower_38_2

theorem upper_40_449 : Upper (oddPrimorial 40) 449 168 :=
  upper_step 39 173 449 168 0
    (by decide) prime_39 upper_39_449 lower_39_2

theorem upper_41_449 : Upper (oddPrimorial 41) 449 168 :=
  upper_step 40 179 449 168 0
    (by decide) prime_40 upper_40_449 lower_40_2

theorem upper_42_449 : Upper (oddPrimorial 42) 449 168 :=
  upper_step 41 181 449 168 0
    (by decide) prime_41 upper_41_449 lower_41_2

theorem lower_42_2 : Lower (oddPrimorial 42) 2 0 :=
  lower_trivial _ _

theorem upper_43_449 : Upper (oddPrimorial 43) 449 168 :=
  upper_step 42 191 449 168 0
    (by decide) prime_42 upper_42_449 lower_42_2

theorem lower_44_86553 : Lower (oddPrimorial 44) 86553 15222 :=
  lower_step 43 193 86553 15390 168
    (by decide) prime_43 lower_43_86553 upper_43_449

theorem upper_6_440 : Upper (oddPrimorial 6) 440 174 :=
  upper_base 440 174 wheel_upper_440

theorem upper_7_440 : Upper (oddPrimorial 7) 440 168 :=
  upper_step 6 17 440 174 6
    (by decide) prime_6 upper_6_440 lower_6_25

theorem upper_8_440 : Upper (oddPrimorial 8) 440 165 :=
  upper_step 7 19 440 168 3
    (by decide) prime_7 upper_7_440 lower_7_23

theorem upper_9_440 : Upper (oddPrimorial 9) 440 165 :=
  upper_step 8 23 440 165 0
    (by decide) prime_8 upper_8_440 lower_8_19

theorem upper_10_440 : Upper (oddPrimorial 10) 440 165 :=
  upper_step 9 29 440 165 0
    (by decide) prime_9 upper_9_440 lower_9_15

theorem upper_11_440 : Upper (oddPrimorial 11) 440 165 :=
  upper_step 10 31 440 165 0
    (by decide) prime_10 upper_10_440 lower_10_14

theorem lower_11_11 : Lower (oddPrimorial 11) 11 0 :=
  lower_trivial _ _

theorem upper_12_440 : Upper (oddPrimorial 12) 440 165 :=
  upper_step 11 37 440 165 0
    (by decide) prime_11 upper_11_440 lower_11_11

theorem upper_13_440 : Upper (oddPrimorial 13) 440 165 :=
  upper_step 12 41 440 165 0
    (by decide) prime_12 upper_12_440 lower_12_10

theorem upper_14_440 : Upper (oddPrimorial 14) 440 165 :=
  upper_step 13 43 440 165 0
    (by decide) prime_13 upper_13_440 lower_13_10

theorem upper_15_440 : Upper (oddPrimorial 15) 440 165 :=
  upper_step 14 47 440 165 0
    (by decide) prime_14 upper_14_440 lower_14_9

theorem upper_16_440 : Upper (oddPrimorial 16) 440 165 :=
  upper_step 15 53 440 165 0
    (by decide) prime_15 upper_15_440 lower_15_8

theorem upper_17_440 : Upper (oddPrimorial 17) 440 165 :=
  upper_step 16 59 440 165 0
    (by decide) prime_16 upper_16_440 lower_16_7

theorem upper_18_440 : Upper (oddPrimorial 18) 440 165 :=
  upper_step 17 61 440 165 0
    (by decide) prime_17 upper_17_440 lower_17_7

theorem upper_19_440 : Upper (oddPrimorial 19) 440 165 :=
  upper_step 18 67 440 165 0
    (by decide) prime_18 upper_18_440 lower_18_6

theorem upper_20_440 : Upper (oddPrimorial 20) 440 165 :=
  upper_step 19 71 440 165 0
    (by decide) prime_19 upper_19_440 lower_19_6

theorem upper_21_440 : Upper (oddPrimorial 21) 440 165 :=
  upper_step 20 73 440 165 0
    (by decide) prime_20 upper_20_440 lower_20_6

theorem upper_22_440 : Upper (oddPrimorial 22) 440 165 :=
  upper_step 21 79 440 165 0
    (by decide) prime_21 upper_21_440 lower_21_5

theorem upper_23_440 : Upper (oddPrimorial 23) 440 165 :=
  upper_step 22 83 440 165 0
    (by decide) prime_22 upper_22_440 lower_22_5

theorem lower_23_4 : Lower (oddPrimorial 23) 4 0 :=
  lower_trivial _ _

theorem upper_24_440 : Upper (oddPrimorial 24) 440 165 :=
  upper_step 23 89 440 165 0
    (by decide) prime_23 upper_23_440 lower_23_4

theorem upper_25_440 : Upper (oddPrimorial 25) 440 165 :=
  upper_step 24 97 440 165 0
    (by decide) prime_24 upper_24_440 lower_24_4

theorem upper_26_440 : Upper (oddPrimorial 26) 440 165 :=
  upper_step 25 101 440 165 0
    (by decide) prime_25 upper_25_440 lower_25_4

theorem upper_27_440 : Upper (oddPrimorial 27) 440 165 :=
  upper_step 26 103 440 165 0
    (by decide) prime_26 upper_26_440 lower_26_4

theorem upper_28_440 : Upper (oddPrimorial 28) 440 165 :=
  upper_step 27 107 440 165 0
    (by decide) prime_27 upper_27_440 lower_27_4

theorem upper_29_440 : Upper (oddPrimorial 29) 440 165 :=
  upper_step 28 109 440 165 0
    (by decide) prime_28 upper_28_440 lower_28_4

theorem upper_30_440 : Upper (oddPrimorial 30) 440 165 :=
  upper_step 29 113 440 165 0
    (by decide) prime_29 upper_29_440 lower_29_3

theorem upper_31_440 : Upper (oddPrimorial 31) 440 165 :=
  upper_step 30 127 440 165 0
    (by decide) prime_30 upper_30_440 lower_30_3

theorem upper_32_440 : Upper (oddPrimorial 32) 440 165 :=
  upper_step 31 131 440 165 0
    (by decide) prime_31 upper_31_440 lower_31_3

theorem upper_33_440 : Upper (oddPrimorial 33) 440 165 :=
  upper_step 32 137 440 165 0
    (by decide) prime_32 upper_32_440 lower_32_3

theorem upper_34_440 : Upper (oddPrimorial 34) 440 165 :=
  upper_step 33 139 440 165 0
    (by decide) prime_33 upper_33_440 lower_33_3

theorem lower_34_2 : Lower (oddPrimorial 34) 2 0 :=
  lower_trivial _ _

theorem upper_35_440 : Upper (oddPrimorial 35) 440 165 :=
  upper_step 34 149 440 165 0
    (by decide) prime_34 upper_34_440 lower_34_2

theorem upper_36_440 : Upper (oddPrimorial 36) 440 165 :=
  upper_step 35 151 440 165 0
    (by decide) prime_35 upper_35_440 lower_35_2

theorem upper_37_440 : Upper (oddPrimorial 37) 440 165 :=
  upper_step 36 157 440 165 0
    (by decide) prime_36 upper_36_440 lower_36_2

theorem upper_38_440 : Upper (oddPrimorial 38) 440 165 :=
  upper_step 37 163 440 165 0
    (by decide) prime_37 upper_37_440 lower_37_2

theorem upper_39_440 : Upper (oddPrimorial 39) 440 165 :=
  upper_step 38 167 440 165 0
    (by decide) prime_38 upper_38_440 lower_38_2

theorem upper_40_440 : Upper (oddPrimorial 40) 440 165 :=
  upper_step 39 173 440 165 0
    (by decide) prime_39 upper_39_440 lower_39_2

theorem upper_41_440 : Upper (oddPrimorial 41) 440 165 :=
  upper_step 40 179 440 165 0
    (by decide) prime_40 upper_40_440 lower_40_2

theorem upper_42_440 : Upper (oddPrimorial 42) 440 165 :=
  upper_step 41 181 440 165 0
    (by decide) prime_41 upper_41_440 lower_41_2

theorem upper_43_440 : Upper (oddPrimorial 43) 440 165 :=
  upper_step 42 191 440 165 0
    (by decide) prime_42 upper_42_440 lower_42_2

theorem lower_43_2 : Lower (oddPrimorial 43) 2 0 :=
  lower_trivial _ _

theorem upper_44_440 : Upper (oddPrimorial 44) 440 165 :=
  upper_step 43 193 440 165 0
    (by decide) prime_43 upper_43_440 lower_43_2

theorem lower_45_86553 : Lower (oddPrimorial 45) 86553 15057 :=
  lower_step 44 197 86553 15222 165
    (by decide) prime_44 lower_44_86553 upper_44_440

theorem upper_6_435 : Upper (oddPrimorial 6) 435 171 :=
  upper_base 435 171 wheel_upper_435

theorem upper_7_435 : Upper (oddPrimorial 7) 435 165 :=
  upper_step 6 17 435 171 6
    (by decide) prime_6 upper_6_435 lower_6_25

theorem upper_8_435 : Upper (oddPrimorial 8) 435 162 :=
  upper_step 7 19 435 165 3
    (by decide) prime_7 upper_7_435 lower_7_22

theorem lower_8_18 : Lower (oddPrimorial 8) 18 0 :=
  lower_trivial _ _

theorem upper_9_435 : Upper (oddPrimorial 9) 435 162 :=
  upper_step 8 23 435 162 0
    (by decide) prime_8 upper_8_435 lower_8_18

theorem upper_10_435 : Upper (oddPrimorial 10) 435 162 :=
  upper_step 9 29 435 162 0
    (by decide) prime_9 upper_9_435 lower_9_15

theorem upper_11_435 : Upper (oddPrimorial 11) 435 162 :=
  upper_step 10 31 435 162 0
    (by decide) prime_10 upper_10_435 lower_10_14

theorem upper_12_435 : Upper (oddPrimorial 12) 435 162 :=
  upper_step 11 37 435 162 0
    (by decide) prime_11 upper_11_435 lower_11_11

theorem upper_13_435 : Upper (oddPrimorial 13) 435 162 :=
  upper_step 12 41 435 162 0
    (by decide) prime_12 upper_12_435 lower_12_10

theorem upper_14_435 : Upper (oddPrimorial 14) 435 162 :=
  upper_step 13 43 435 162 0
    (by decide) prime_13 upper_13_435 lower_13_10

theorem upper_15_435 : Upper (oddPrimorial 15) 435 162 :=
  upper_step 14 47 435 162 0
    (by decide) prime_14 upper_14_435 lower_14_9

theorem upper_16_435 : Upper (oddPrimorial 16) 435 162 :=
  upper_step 15 53 435 162 0
    (by decide) prime_15 upper_15_435 lower_15_8

theorem upper_17_435 : Upper (oddPrimorial 17) 435 162 :=
  upper_step 16 59 435 162 0
    (by decide) prime_16 upper_16_435 lower_16_7

theorem upper_18_435 : Upper (oddPrimorial 18) 435 162 :=
  upper_step 17 61 435 162 0
    (by decide) prime_17 upper_17_435 lower_17_7

theorem upper_19_435 : Upper (oddPrimorial 19) 435 162 :=
  upper_step 18 67 435 162 0
    (by decide) prime_18 upper_18_435 lower_18_6

theorem upper_20_435 : Upper (oddPrimorial 20) 435 162 :=
  upper_step 19 71 435 162 0
    (by decide) prime_19 upper_19_435 lower_19_6

theorem lower_20_5 : Lower (oddPrimorial 20) 5 0 :=
  lower_trivial _ _

theorem upper_21_435 : Upper (oddPrimorial 21) 435 162 :=
  upper_step 20 73 435 162 0
    (by decide) prime_20 upper_20_435 lower_20_5

theorem upper_22_435 : Upper (oddPrimorial 22) 435 162 :=
  upper_step 21 79 435 162 0
    (by decide) prime_21 upper_21_435 lower_21_5

theorem upper_23_435 : Upper (oddPrimorial 23) 435 162 :=
  upper_step 22 83 435 162 0
    (by decide) prime_22 upper_22_435 lower_22_5

theorem upper_24_435 : Upper (oddPrimorial 24) 435 162 :=
  upper_step 23 89 435 162 0
    (by decide) prime_23 upper_23_435 lower_23_4

theorem upper_25_435 : Upper (oddPrimorial 25) 435 162 :=
  upper_step 24 97 435 162 0
    (by decide) prime_24 upper_24_435 lower_24_4

theorem upper_26_435 : Upper (oddPrimorial 26) 435 162 :=
  upper_step 25 101 435 162 0
    (by decide) prime_25 upper_25_435 lower_25_4

theorem upper_27_435 : Upper (oddPrimorial 27) 435 162 :=
  upper_step 26 103 435 162 0
    (by decide) prime_26 upper_26_435 lower_26_4

theorem upper_28_435 : Upper (oddPrimorial 28) 435 162 :=
  upper_step 27 107 435 162 0
    (by decide) prime_27 upper_27_435 lower_27_4

theorem lower_28_3 : Lower (oddPrimorial 28) 3 0 :=
  lower_trivial _ _

theorem upper_29_435 : Upper (oddPrimorial 29) 435 162 :=
  upper_step 28 109 435 162 0
    (by decide) prime_28 upper_28_435 lower_28_3

theorem upper_30_435 : Upper (oddPrimorial 30) 435 162 :=
  upper_step 29 113 435 162 0
    (by decide) prime_29 upper_29_435 lower_29_3

theorem upper_31_435 : Upper (oddPrimorial 31) 435 162 :=
  upper_step 30 127 435 162 0
    (by decide) prime_30 upper_30_435 lower_30_3

theorem upper_32_435 : Upper (oddPrimorial 32) 435 162 :=
  upper_step 31 131 435 162 0
    (by decide) prime_31 upper_31_435 lower_31_3

theorem upper_33_435 : Upper (oddPrimorial 33) 435 162 :=
  upper_step 32 137 435 162 0
    (by decide) prime_32 upper_32_435 lower_32_3

theorem upper_34_435 : Upper (oddPrimorial 34) 435 162 :=
  upper_step 33 139 435 162 0
    (by decide) prime_33 upper_33_435 lower_33_3

theorem upper_35_435 : Upper (oddPrimorial 35) 435 162 :=
  upper_step 34 149 435 162 0
    (by decide) prime_34 upper_34_435 lower_34_2

theorem upper_36_435 : Upper (oddPrimorial 36) 435 162 :=
  upper_step 35 151 435 162 0
    (by decide) prime_35 upper_35_435 lower_35_2

theorem upper_37_435 : Upper (oddPrimorial 37) 435 162 :=
  upper_step 36 157 435 162 0
    (by decide) prime_36 upper_36_435 lower_36_2

theorem upper_38_435 : Upper (oddPrimorial 38) 435 162 :=
  upper_step 37 163 435 162 0
    (by decide) prime_37 upper_37_435 lower_37_2

theorem upper_39_435 : Upper (oddPrimorial 39) 435 162 :=
  upper_step 38 167 435 162 0
    (by decide) prime_38 upper_38_435 lower_38_2

theorem upper_40_435 : Upper (oddPrimorial 40) 435 162 :=
  upper_step 39 173 435 162 0
    (by decide) prime_39 upper_39_435 lower_39_2

theorem upper_41_435 : Upper (oddPrimorial 41) 435 162 :=
  upper_step 40 179 435 162 0
    (by decide) prime_40 upper_40_435 lower_40_2

theorem upper_42_435 : Upper (oddPrimorial 42) 435 162 :=
  upper_step 41 181 435 162 0
    (by decide) prime_41 upper_41_435 lower_41_2

theorem upper_43_435 : Upper (oddPrimorial 43) 435 162 :=
  upper_step 42 191 435 162 0
    (by decide) prime_42 upper_42_435 lower_42_2

theorem upper_44_435 : Upper (oddPrimorial 44) 435 162 :=
  upper_step 43 193 435 162 0
    (by decide) prime_43 upper_43_435 lower_43_2

theorem lower_44_2 : Lower (oddPrimorial 44) 2 0 :=
  lower_trivial _ _

theorem upper_45_435 : Upper (oddPrimorial 45) 435 162 :=
  upper_step 44 197 435 162 0
    (by decide) prime_44 upper_44_435 lower_44_2

theorem lower_46_86553 : Lower (oddPrimorial 46) 86553 14895 :=
  lower_step 45 199 86553 15057 162
    (by decide) prime_45 lower_45_86553 upper_45_435

theorem upper_6_411 : Upper (oddPrimorial 6) 411 164 :=
  upper_base 411 164 wheel_upper_411

theorem upper_7_411 : Upper (oddPrimorial 7) 411 159 :=
  upper_step 6 17 411 164 5
    (by decide) prime_6 upper_6_411 lower_6_24

theorem lower_6_21 : Lower (oddPrimorial 6) 21 4 :=
  lower_base 21 4 wheel_lower_21

theorem lower_7_21 : Lower (oddPrimorial 7) 21 2 :=
  lower_step 6 17 21 4 2
    (by decide) prime_6 lower_6_21 upper_6_2

theorem upper_8_411 : Upper (oddPrimorial 8) 411 157 :=
  upper_step 7 19 411 159 2
    (by decide) prime_7 upper_7_411 lower_7_21

theorem lower_8_17 : Lower (oddPrimorial 8) 17 0 :=
  lower_trivial _ _

theorem upper_9_411 : Upper (oddPrimorial 9) 411 157 :=
  upper_step 8 23 411 157 0
    (by decide) prime_8 upper_8_411 lower_8_17

theorem lower_9_14 : Lower (oddPrimorial 9) 14 0 :=
  lower_trivial _ _

theorem upper_10_411 : Upper (oddPrimorial 10) 411 157 :=
  upper_step 9 29 411 157 0
    (by decide) prime_9 upper_9_411 lower_9_14

theorem lower_10_13 : Lower (oddPrimorial 10) 13 0 :=
  lower_trivial _ _

theorem upper_11_411 : Upper (oddPrimorial 11) 411 157 :=
  upper_step 10 31 411 157 0
    (by decide) prime_10 upper_10_411 lower_10_13

theorem upper_12_411 : Upper (oddPrimorial 12) 411 157 :=
  upper_step 11 37 411 157 0
    (by decide) prime_11 upper_11_411 lower_11_11

theorem upper_13_411 : Upper (oddPrimorial 13) 411 157 :=
  upper_step 12 41 411 157 0
    (by decide) prime_12 upper_12_411 lower_12_10

theorem lower_13_9 : Lower (oddPrimorial 13) 9 0 :=
  lower_trivial _ _

theorem upper_14_411 : Upper (oddPrimorial 14) 411 157 :=
  upper_step 13 43 411 157 0
    (by decide) prime_13 upper_13_411 lower_13_9

theorem lower_14_8 : Lower (oddPrimorial 14) 8 0 :=
  lower_trivial _ _

theorem upper_15_411 : Upper (oddPrimorial 15) 411 157 :=
  upper_step 14 47 411 157 0
    (by decide) prime_14 upper_14_411 lower_14_8

theorem lower_15_7 : Lower (oddPrimorial 15) 7 0 :=
  lower_trivial _ _

theorem upper_16_411 : Upper (oddPrimorial 16) 411 157 :=
  upper_step 15 53 411 157 0
    (by decide) prime_15 upper_15_411 lower_15_7

theorem lower_16_6 : Lower (oddPrimorial 16) 6 0 :=
  lower_trivial _ _

theorem upper_17_411 : Upper (oddPrimorial 17) 411 157 :=
  upper_step 16 59 411 157 0
    (by decide) prime_16 upper_16_411 lower_16_6

theorem lower_17_6 : Lower (oddPrimorial 17) 6 0 :=
  lower_trivial _ _

theorem upper_18_411 : Upper (oddPrimorial 18) 411 157 :=
  upper_step 17 61 411 157 0
    (by decide) prime_17 upper_17_411 lower_17_6

theorem upper_19_411 : Upper (oddPrimorial 19) 411 157 :=
  upper_step 18 67 411 157 0
    (by decide) prime_18 upper_18_411 lower_18_6

theorem lower_19_5 : Lower (oddPrimorial 19) 5 0 :=
  lower_trivial _ _

theorem upper_20_411 : Upper (oddPrimorial 20) 411 157 :=
  upper_step 19 71 411 157 0
    (by decide) prime_19 upper_19_411 lower_19_5

theorem upper_21_411 : Upper (oddPrimorial 21) 411 157 :=
  upper_step 20 73 411 157 0
    (by decide) prime_20 upper_20_411 lower_20_5

theorem upper_22_411 : Upper (oddPrimorial 22) 411 157 :=
  upper_step 21 79 411 157 0
    (by decide) prime_21 upper_21_411 lower_21_5

theorem lower_22_4 : Lower (oddPrimorial 22) 4 0 :=
  lower_trivial _ _

theorem upper_23_411 : Upper (oddPrimorial 23) 411 157 :=
  upper_step 22 83 411 157 0
    (by decide) prime_22 upper_22_411 lower_22_4

theorem upper_24_411 : Upper (oddPrimorial 24) 411 157 :=
  upper_step 23 89 411 157 0
    (by decide) prime_23 upper_23_411 lower_23_4

theorem upper_25_411 : Upper (oddPrimorial 25) 411 157 :=
  upper_step 24 97 411 157 0
    (by decide) prime_24 upper_24_411 lower_24_4

theorem upper_26_411 : Upper (oddPrimorial 26) 411 157 :=
  upper_step 25 101 411 157 0
    (by decide) prime_25 upper_25_411 lower_25_4

theorem lower_26_3 : Lower (oddPrimorial 26) 3 0 :=
  lower_trivial _ _

theorem upper_27_411 : Upper (oddPrimorial 27) 411 157 :=
  upper_step 26 103 411 157 0
    (by decide) prime_26 upper_26_411 lower_26_3

theorem lower_27_3 : Lower (oddPrimorial 27) 3 0 :=
  lower_trivial _ _

theorem upper_28_411 : Upper (oddPrimorial 28) 411 157 :=
  upper_step 27 107 411 157 0
    (by decide) prime_27 upper_27_411 lower_27_3

theorem upper_29_411 : Upper (oddPrimorial 29) 411 157 :=
  upper_step 28 109 411 157 0
    (by decide) prime_28 upper_28_411 lower_28_3

theorem upper_30_411 : Upper (oddPrimorial 30) 411 157 :=
  upper_step 29 113 411 157 0
    (by decide) prime_29 upper_29_411 lower_29_3

theorem upper_31_411 : Upper (oddPrimorial 31) 411 157 :=
  upper_step 30 127 411 157 0
    (by decide) prime_30 upper_30_411 lower_30_3

theorem upper_32_411 : Upper (oddPrimorial 32) 411 157 :=
  upper_step 31 131 411 157 0
    (by decide) prime_31 upper_31_411 lower_31_3

theorem upper_33_411 : Upper (oddPrimorial 33) 411 157 :=
  upper_step 32 137 411 157 0
    (by decide) prime_32 upper_32_411 lower_32_3

theorem lower_33_2 : Lower (oddPrimorial 33) 2 0 :=
  lower_trivial _ _

theorem upper_34_411 : Upper (oddPrimorial 34) 411 157 :=
  upper_step 33 139 411 157 0
    (by decide) prime_33 upper_33_411 lower_33_2

theorem upper_35_411 : Upper (oddPrimorial 35) 411 157 :=
  upper_step 34 149 411 157 0
    (by decide) prime_34 upper_34_411 lower_34_2

theorem upper_36_411 : Upper (oddPrimorial 36) 411 157 :=
  upper_step 35 151 411 157 0
    (by decide) prime_35 upper_35_411 lower_35_2

theorem upper_37_411 : Upper (oddPrimorial 37) 411 157 :=
  upper_step 36 157 411 157 0
    (by decide) prime_36 upper_36_411 lower_36_2

theorem upper_38_411 : Upper (oddPrimorial 38) 411 157 :=
  upper_step 37 163 411 157 0
    (by decide) prime_37 upper_37_411 lower_37_2

theorem upper_39_411 : Upper (oddPrimorial 39) 411 157 :=
  upper_step 38 167 411 157 0
    (by decide) prime_38 upper_38_411 lower_38_2

theorem upper_40_411 : Upper (oddPrimorial 40) 411 157 :=
  upper_step 39 173 411 157 0
    (by decide) prime_39 upper_39_411 lower_39_2

theorem upper_41_411 : Upper (oddPrimorial 41) 411 157 :=
  upper_step 40 179 411 157 0
    (by decide) prime_40 upper_40_411 lower_40_2

theorem upper_42_411 : Upper (oddPrimorial 42) 411 157 :=
  upper_step 41 181 411 157 0
    (by decide) prime_41 upper_41_411 lower_41_2

theorem upper_43_411 : Upper (oddPrimorial 43) 411 157 :=
  upper_step 42 191 411 157 0
    (by decide) prime_42 upper_42_411 lower_42_2

theorem upper_44_411 : Upper (oddPrimorial 44) 411 157 :=
  upper_step 43 193 411 157 0
    (by decide) prime_43 upper_43_411 lower_43_2

theorem upper_45_411 : Upper (oddPrimorial 45) 411 157 :=
  upper_step 44 197 411 157 0
    (by decide) prime_44 upper_44_411 lower_44_2

theorem lower_45_2 : Lower (oddPrimorial 45) 2 0 :=
  lower_trivial _ _

theorem upper_46_411 : Upper (oddPrimorial 46) 411 157 :=
  upper_step 45 199 411 157 0
    (by decide) prime_45 upper_45_411 lower_45_2

theorem lower_47_86553 : Lower (oddPrimorial 47) 86553 14738 :=
  lower_step 46 211 86553 14895 157
    (by decide) prime_46 lower_46_86553 upper_46_411

theorem upper_6_389 : Upper (oddPrimorial 6) 389 155 :=
  upper_base 389 155 wheel_upper_389

theorem upper_7_389 : Upper (oddPrimorial 7) 389 150 :=
  upper_step 6 17 389 155 5
    (by decide) prime_6 upper_6_389 lower_6_22

theorem lower_6_20 : Lower (oddPrimorial 6) 20 4 :=
  lower_base 20 4 wheel_lower_20

theorem lower_7_20 : Lower (oddPrimorial 7) 20 2 :=
  lower_step 6 17 20 4 2
    (by decide) prime_6 lower_6_20 upper_6_2

theorem upper_8_389 : Upper (oddPrimorial 8) 389 148 :=
  upper_step 7 19 389 150 2
    (by decide) prime_7 upper_7_389 lower_7_20

theorem lower_8_16 : Lower (oddPrimorial 8) 16 0 :=
  lower_trivial _ _

theorem upper_9_389 : Upper (oddPrimorial 9) 389 148 :=
  upper_step 8 23 389 148 0
    (by decide) prime_8 upper_8_389 lower_8_16

theorem lower_9_13 : Lower (oddPrimorial 9) 13 0 :=
  lower_trivial _ _

theorem upper_10_389 : Upper (oddPrimorial 10) 389 148 :=
  upper_step 9 29 389 148 0
    (by decide) prime_9 upper_9_389 lower_9_13

theorem lower_10_12 : Lower (oddPrimorial 10) 12 0 :=
  lower_trivial _ _

theorem upper_11_389 : Upper (oddPrimorial 11) 389 148 :=
  upper_step 10 31 389 148 0
    (by decide) prime_10 upper_10_389 lower_10_12

theorem lower_11_10 : Lower (oddPrimorial 11) 10 0 :=
  lower_trivial _ _

theorem upper_12_389 : Upper (oddPrimorial 12) 389 148 :=
  upper_step 11 37 389 148 0
    (by decide) prime_11 upper_11_389 lower_11_10

theorem lower_12_9 : Lower (oddPrimorial 12) 9 0 :=
  lower_trivial _ _

theorem upper_13_389 : Upper (oddPrimorial 13) 389 148 :=
  upper_step 12 41 389 148 0
    (by decide) prime_12 upper_12_389 lower_12_9

theorem upper_14_389 : Upper (oddPrimorial 14) 389 148 :=
  upper_step 13 43 389 148 0
    (by decide) prime_13 upper_13_389 lower_13_9

theorem upper_15_389 : Upper (oddPrimorial 15) 389 148 :=
  upper_step 14 47 389 148 0
    (by decide) prime_14 upper_14_389 lower_14_8

theorem upper_16_389 : Upper (oddPrimorial 16) 389 148 :=
  upper_step 15 53 389 148 0
    (by decide) prime_15 upper_15_389 lower_15_7

theorem upper_17_389 : Upper (oddPrimorial 17) 389 148 :=
  upper_step 16 59 389 148 0
    (by decide) prime_16 upper_16_389 lower_16_6

theorem upper_18_389 : Upper (oddPrimorial 18) 389 148 :=
  upper_step 17 61 389 148 0
    (by decide) prime_17 upper_17_389 lower_17_6

theorem lower_18_5 : Lower (oddPrimorial 18) 5 0 :=
  lower_trivial _ _

theorem upper_19_389 : Upper (oddPrimorial 19) 389 148 :=
  upper_step 18 67 389 148 0
    (by decide) prime_18 upper_18_389 lower_18_5

theorem upper_20_389 : Upper (oddPrimorial 20) 389 148 :=
  upper_step 19 71 389 148 0
    (by decide) prime_19 upper_19_389 lower_19_5

theorem upper_21_389 : Upper (oddPrimorial 21) 389 148 :=
  upper_step 20 73 389 148 0
    (by decide) prime_20 upper_20_389 lower_20_5

theorem lower_21_4 : Lower (oddPrimorial 21) 4 0 :=
  lower_trivial _ _

theorem upper_22_389 : Upper (oddPrimorial 22) 389 148 :=
  upper_step 21 79 389 148 0
    (by decide) prime_21 upper_21_389 lower_21_4

theorem upper_23_389 : Upper (oddPrimorial 23) 389 148 :=
  upper_step 22 83 389 148 0
    (by decide) prime_22 upper_22_389 lower_22_4

theorem upper_24_389 : Upper (oddPrimorial 24) 389 148 :=
  upper_step 23 89 389 148 0
    (by decide) prime_23 upper_23_389 lower_23_4

theorem upper_25_389 : Upper (oddPrimorial 25) 389 148 :=
  upper_step 24 97 389 148 0
    (by decide) prime_24 upper_24_389 lower_24_4

theorem lower_25_3 : Lower (oddPrimorial 25) 3 0 :=
  lower_trivial _ _

theorem upper_26_389 : Upper (oddPrimorial 26) 389 148 :=
  upper_step 25 101 389 148 0
    (by decide) prime_25 upper_25_389 lower_25_3

theorem upper_27_389 : Upper (oddPrimorial 27) 389 148 :=
  upper_step 26 103 389 148 0
    (by decide) prime_26 upper_26_389 lower_26_3

theorem upper_28_389 : Upper (oddPrimorial 28) 389 148 :=
  upper_step 27 107 389 148 0
    (by decide) prime_27 upper_27_389 lower_27_3

theorem upper_29_389 : Upper (oddPrimorial 29) 389 148 :=
  upper_step 28 109 389 148 0
    (by decide) prime_28 upper_28_389 lower_28_3

theorem upper_30_389 : Upper (oddPrimorial 30) 389 148 :=
  upper_step 29 113 389 148 0
    (by decide) prime_29 upper_29_389 lower_29_3

theorem upper_31_389 : Upper (oddPrimorial 31) 389 148 :=
  upper_step 30 127 389 148 0
    (by decide) prime_30 upper_30_389 lower_30_3

theorem lower_31_2 : Lower (oddPrimorial 31) 2 0 :=
  lower_trivial _ _

theorem upper_32_389 : Upper (oddPrimorial 32) 389 148 :=
  upper_step 31 131 389 148 0
    (by decide) prime_31 upper_31_389 lower_31_2

theorem lower_32_2 : Lower (oddPrimorial 32) 2 0 :=
  lower_trivial _ _

theorem upper_33_389 : Upper (oddPrimorial 33) 389 148 :=
  upper_step 32 137 389 148 0
    (by decide) prime_32 upper_32_389 lower_32_2

theorem upper_34_389 : Upper (oddPrimorial 34) 389 148 :=
  upper_step 33 139 389 148 0
    (by decide) prime_33 upper_33_389 lower_33_2

theorem upper_35_389 : Upper (oddPrimorial 35) 389 148 :=
  upper_step 34 149 389 148 0
    (by decide) prime_34 upper_34_389 lower_34_2

theorem upper_36_389 : Upper (oddPrimorial 36) 389 148 :=
  upper_step 35 151 389 148 0
    (by decide) prime_35 upper_35_389 lower_35_2

theorem upper_37_389 : Upper (oddPrimorial 37) 389 148 :=
  upper_step 36 157 389 148 0
    (by decide) prime_36 upper_36_389 lower_36_2

theorem upper_38_389 : Upper (oddPrimorial 38) 389 148 :=
  upper_step 37 163 389 148 0
    (by decide) prime_37 upper_37_389 lower_37_2

theorem upper_39_389 : Upper (oddPrimorial 39) 389 148 :=
  upper_step 38 167 389 148 0
    (by decide) prime_38 upper_38_389 lower_38_2

theorem upper_40_389 : Upper (oddPrimorial 40) 389 148 :=
  upper_step 39 173 389 148 0
    (by decide) prime_39 upper_39_389 lower_39_2

theorem upper_41_389 : Upper (oddPrimorial 41) 389 148 :=
  upper_step 40 179 389 148 0
    (by decide) prime_40 upper_40_389 lower_40_2

theorem upper_42_389 : Upper (oddPrimorial 42) 389 148 :=
  upper_step 41 181 389 148 0
    (by decide) prime_41 upper_41_389 lower_41_2

theorem upper_43_389 : Upper (oddPrimorial 43) 389 148 :=
  upper_step 42 191 389 148 0
    (by decide) prime_42 upper_42_389 lower_42_2

theorem upper_44_389 : Upper (oddPrimorial 44) 389 148 :=
  upper_step 43 193 389 148 0
    (by decide) prime_43 upper_43_389 lower_43_2

theorem lower_44_1 : Lower (oddPrimorial 44) 1 0 :=
  lower_trivial _ _

theorem upper_45_389 : Upper (oddPrimorial 45) 389 148 :=
  upper_step 44 197 389 148 0
    (by decide) prime_44 upper_44_389 lower_44_1

theorem lower_45_1 : Lower (oddPrimorial 45) 1 0 :=
  lower_trivial _ _

theorem upper_46_389 : Upper (oddPrimorial 46) 389 148 :=
  upper_step 45 199 389 148 0
    (by decide) prime_45 upper_45_389 lower_45_1

theorem lower_46_1 : Lower (oddPrimorial 46) 1 0 :=
  lower_trivial _ _

theorem upper_47_389 : Upper (oddPrimorial 47) 389 148 :=
  upper_step 46 211 389 148 0
    (by decide) prime_46 upper_46_389 lower_46_1

theorem lower_48_86553 : Lower (oddPrimorial 48) 86553 14590 :=
  lower_step 47 223 86553 14738 148
    (by decide) prime_47 lower_47_86553 upper_47_389

theorem upper_6_382 : Upper (oddPrimorial 6) 382 152 :=
  upper_base 382 152 wheel_upper_382

theorem upper_7_382 : Upper (oddPrimorial 7) 382 147 :=
  upper_step 6 17 382 152 5
    (by decide) prime_6 upper_6_382 lower_6_22

theorem upper_8_382 : Upper (oddPrimorial 8) 382 145 :=
  upper_step 7 19 382 147 2
    (by decide) prime_7 upper_7_382 lower_7_20

theorem upper_9_382 : Upper (oddPrimorial 9) 382 145 :=
  upper_step 8 23 382 145 0
    (by decide) prime_8 upper_8_382 lower_8_16

theorem upper_10_382 : Upper (oddPrimorial 10) 382 145 :=
  upper_step 9 29 382 145 0
    (by decide) prime_9 upper_9_382 lower_9_13

theorem upper_11_382 : Upper (oddPrimorial 11) 382 145 :=
  upper_step 10 31 382 145 0
    (by decide) prime_10 upper_10_382 lower_10_12

theorem upper_12_382 : Upper (oddPrimorial 12) 382 145 :=
  upper_step 11 37 382 145 0
    (by decide) prime_11 upper_11_382 lower_11_10

theorem upper_13_382 : Upper (oddPrimorial 13) 382 145 :=
  upper_step 12 41 382 145 0
    (by decide) prime_12 upper_12_382 lower_12_9

theorem lower_13_8 : Lower (oddPrimorial 13) 8 0 :=
  lower_trivial _ _

theorem upper_14_382 : Upper (oddPrimorial 14) 382 145 :=
  upper_step 13 43 382 145 0
    (by decide) prime_13 upper_13_382 lower_13_8

theorem upper_15_382 : Upper (oddPrimorial 15) 382 145 :=
  upper_step 14 47 382 145 0
    (by decide) prime_14 upper_14_382 lower_14_8

theorem upper_16_382 : Upper (oddPrimorial 16) 382 145 :=
  upper_step 15 53 382 145 0
    (by decide) prime_15 upper_15_382 lower_15_7

theorem upper_17_382 : Upper (oddPrimorial 17) 382 145 :=
  upper_step 16 59 382 145 0
    (by decide) prime_16 upper_16_382 lower_16_6

end JacobsthalH434
