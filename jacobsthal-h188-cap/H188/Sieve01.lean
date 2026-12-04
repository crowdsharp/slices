import H188.Sieve00


namespace JacobsthalH188
open JacobsthalFormal

theorem upper_16_151 : Upper (oddPrimorial 16) 151 63 :=
  upper_step 15 53 151 63 0
    (by decide) prime_15 upper_15_151 lower_15_2

theorem upper_17_151 : Upper (oddPrimorial 17) 151 63 :=
  upper_step 16 59 151 63 0
    (by decide) prime_16 upper_16_151 lower_16_2

theorem upper_18_151 : Upper (oddPrimorial 18) 151 63 :=
  upper_step 17 61 151 63 0
    (by decide) prime_17 upper_17_151 lower_17_2

theorem upper_19_151 : Upper (oddPrimorial 19) 151 63 :=
  upper_step 18 67 151 63 0
    (by decide) prime_18 upper_18_151 lower_18_2

theorem upper_20_151 : Upper (oddPrimorial 20) 151 63 :=
  upper_step 19 71 151 63 0
    (by decide) prime_19 upper_19_151 lower_19_2

theorem upper_21_151 : Upper (oddPrimorial 21) 151 63 :=
  upper_step 20 73 151 63 0
    (by decide) prime_20 upper_20_151 lower_20_2

theorem lower_21_1 : Lower (oddPrimorial 21) 1 0 :=
  lower_trivial _ _

theorem upper_22_151 : Upper (oddPrimorial 22) 151 63 :=
  upper_step 21 79 151 63 0
    (by decide) prime_21 upper_21_151 lower_21_1

theorem lower_23_12492 : Lower (oddPrimorial 23) 12492 2671 :=
  lower_step 22 83 12492 2734 63
    (by decide) prime_22 lower_22_12492 upper_22_151

theorem upper_6_141 : Upper (oddPrimorial 6) 141 59 :=
  upper_base 141 59 wheel_upper_141

theorem upper_7_141 : Upper (oddPrimorial 7) 141 59 :=
  upper_step 6 17 141 59 0
    (by decide) prime_6 upper_6_141 lower_6_8

theorem upper_8_141 : Upper (oddPrimorial 8) 141 59 :=
  upper_step 7 19 141 59 0
    (by decide) prime_7 upper_7_141 lower_7_7

theorem upper_9_141 : Upper (oddPrimorial 9) 141 59 :=
  upper_step 8 23 141 59 0
    (by decide) prime_8 upper_8_141 lower_8_6

theorem lower_9_4 : Lower (oddPrimorial 9) 4 0 :=
  lower_trivial _ _

theorem upper_10_141 : Upper (oddPrimorial 10) 141 59 :=
  upper_step 9 29 141 59 0
    (by decide) prime_9 upper_9_141 lower_9_4

theorem upper_11_141 : Upper (oddPrimorial 11) 141 59 :=
  upper_step 10 31 141 59 0
    (by decide) prime_10 upper_10_141 lower_10_4

theorem lower_11_3 : Lower (oddPrimorial 11) 3 0 :=
  lower_trivial _ _

theorem upper_12_141 : Upper (oddPrimorial 12) 141 59 :=
  upper_step 11 37 141 59 0
    (by decide) prime_11 upper_11_141 lower_11_3

theorem upper_13_141 : Upper (oddPrimorial 13) 141 59 :=
  upper_step 12 41 141 59 0
    (by decide) prime_12 upper_12_141 lower_12_3

theorem upper_14_141 : Upper (oddPrimorial 14) 141 59 :=
  upper_step 13 43 141 59 0
    (by decide) prime_13 upper_13_141 lower_13_3

theorem upper_15_141 : Upper (oddPrimorial 15) 141 59 :=
  upper_step 14 47 141 59 0
    (by decide) prime_14 upper_14_141 lower_14_3

theorem upper_16_141 : Upper (oddPrimorial 16) 141 59 :=
  upper_step 15 53 141 59 0
    (by decide) prime_15 upper_15_141 lower_15_2

theorem upper_17_141 : Upper (oddPrimorial 17) 141 59 :=
  upper_step 16 59 141 59 0
    (by decide) prime_16 upper_16_141 lower_16_2

theorem upper_18_141 : Upper (oddPrimorial 18) 141 59 :=
  upper_step 17 61 141 59 0
    (by decide) prime_17 upper_17_141 lower_17_2

theorem upper_19_141 : Upper (oddPrimorial 19) 141 59 :=
  upper_step 18 67 141 59 0
    (by decide) prime_18 upper_18_141 lower_18_2

theorem lower_19_1 : Lower (oddPrimorial 19) 1 0 :=
  lower_trivial _ _

theorem upper_20_141 : Upper (oddPrimorial 20) 141 59 :=
  upper_step 19 71 141 59 0
    (by decide) prime_19 upper_19_141 lower_19_1

theorem lower_20_1 : Lower (oddPrimorial 20) 1 0 :=
  lower_trivial _ _

theorem upper_21_141 : Upper (oddPrimorial 21) 141 59 :=
  upper_step 20 73 141 59 0
    (by decide) prime_20 upper_20_141 lower_20_1

theorem upper_22_141 : Upper (oddPrimorial 22) 141 59 :=
  upper_step 21 79 141 59 0
    (by decide) prime_21 upper_21_141 lower_21_1

theorem lower_22_1 : Lower (oddPrimorial 22) 1 0 :=
  lower_trivial _ _

theorem upper_23_141 : Upper (oddPrimorial 23) 141 59 :=
  upper_step 22 83 141 59 0
    (by decide) prime_22 upper_22_141 lower_22_1

theorem lower_24_12492 : Lower (oddPrimorial 24) 12492 2612 :=
  lower_step 23 89 12492 2671 59
    (by decide) prime_23 lower_23_12492 upper_23_141

theorem upper_6_129 : Upper (oddPrimorial 6) 129 54 :=
  upper_base 129 54 wheel_upper_129

theorem lower_6_7 : Lower (oddPrimorial 6) 7 0 :=
  lower_trivial _ _

theorem upper_7_129 : Upper (oddPrimorial 7) 129 54 :=
  upper_step 6 17 129 54 0
    (by decide) prime_6 upper_6_129 lower_6_7

theorem lower_7_6 : Lower (oddPrimorial 7) 6 0 :=
  lower_trivial _ _

theorem upper_8_129 : Upper (oddPrimorial 8) 129 54 :=
  upper_step 7 19 129 54 0
    (by decide) prime_7 upper_7_129 lower_7_6

theorem lower_8_5 : Lower (oddPrimorial 8) 5 0 :=
  lower_trivial _ _

theorem upper_9_129 : Upper (oddPrimorial 9) 129 54 :=
  upper_step 8 23 129 54 0
    (by decide) prime_8 upper_8_129 lower_8_5

theorem upper_10_129 : Upper (oddPrimorial 10) 129 54 :=
  upper_step 9 29 129 54 0
    (by decide) prime_9 upper_9_129 lower_9_4

theorem upper_11_129 : Upper (oddPrimorial 11) 129 54 :=
  upper_step 10 31 129 54 0
    (by decide) prime_10 upper_10_129 lower_10_4

theorem upper_12_129 : Upper (oddPrimorial 12) 129 54 :=
  upper_step 11 37 129 54 0
    (by decide) prime_11 upper_11_129 lower_11_3

theorem upper_13_129 : Upper (oddPrimorial 13) 129 54 :=
  upper_step 12 41 129 54 0
    (by decide) prime_12 upper_12_129 lower_12_3

theorem upper_14_129 : Upper (oddPrimorial 14) 129 54 :=
  upper_step 13 43 129 54 0
    (by decide) prime_13 upper_13_129 lower_13_3

theorem lower_14_2 : Lower (oddPrimorial 14) 2 0 :=
  lower_trivial _ _

theorem upper_15_129 : Upper (oddPrimorial 15) 129 54 :=
  upper_step 14 47 129 54 0
    (by decide) prime_14 upper_14_129 lower_14_2

theorem upper_16_129 : Upper (oddPrimorial 16) 129 54 :=
  upper_step 15 53 129 54 0
    (by decide) prime_15 upper_15_129 lower_15_2

theorem upper_17_129 : Upper (oddPrimorial 17) 129 54 :=
  upper_step 16 59 129 54 0
    (by decide) prime_16 upper_16_129 lower_16_2

theorem upper_18_129 : Upper (oddPrimorial 18) 129 54 :=
  upper_step 17 61 129 54 0
    (by decide) prime_17 upper_17_129 lower_17_2

theorem lower_18_1 : Lower (oddPrimorial 18) 1 0 :=
  lower_trivial _ _

theorem upper_19_129 : Upper (oddPrimorial 19) 129 54 :=
  upper_step 18 67 129 54 0
    (by decide) prime_18 upper_18_129 lower_18_1

theorem upper_20_129 : Upper (oddPrimorial 20) 129 54 :=
  upper_step 19 71 129 54 0
    (by decide) prime_19 upper_19_129 lower_19_1

theorem upper_21_129 : Upper (oddPrimorial 21) 129 54 :=
  upper_step 20 73 129 54 0
    (by decide) prime_20 upper_20_129 lower_20_1

theorem upper_22_129 : Upper (oddPrimorial 22) 129 54 :=
  upper_step 21 79 129 54 0
    (by decide) prime_21 upper_21_129 lower_21_1

theorem upper_23_129 : Upper (oddPrimorial 23) 129 54 :=
  upper_step 22 83 129 54 0
    (by decide) prime_22 upper_22_129 lower_22_1

theorem lower_23_1 : Lower (oddPrimorial 23) 1 0 :=
  lower_trivial _ _

theorem upper_24_129 : Upper (oddPrimorial 24) 129 54 :=
  upper_step 23 89 129 54 0
    (by decide) prime_23 upper_23_129 lower_23_1

theorem lower_25_12492 : Lower (oddPrimorial 25) 12492 2558 :=
  lower_step 24 97 12492 2612 54
    (by decide) prime_24 lower_24_12492 upper_24_129

theorem upper_6_124 : Upper (oddPrimorial 6) 124 53 :=
  upper_base 124 53 wheel_upper_124

theorem upper_7_124 : Upper (oddPrimorial 7) 124 53 :=
  upper_step 6 17 124 53 0
    (by decide) prime_6 upper_6_124 lower_6_7

theorem upper_8_124 : Upper (oddPrimorial 8) 124 53 :=
  upper_step 7 19 124 53 0
    (by decide) prime_7 upper_7_124 lower_7_6

theorem upper_9_124 : Upper (oddPrimorial 9) 124 53 :=
  upper_step 8 23 124 53 0
    (by decide) prime_8 upper_8_124 lower_8_5

theorem upper_10_124 : Upper (oddPrimorial 10) 124 53 :=
  upper_step 9 29 124 53 0
    (by decide) prime_9 upper_9_124 lower_9_4

theorem upper_11_124 : Upper (oddPrimorial 11) 124 53 :=
  upper_step 10 31 124 53 0
    (by decide) prime_10 upper_10_124 lower_10_4

theorem upper_12_124 : Upper (oddPrimorial 12) 124 53 :=
  upper_step 11 37 124 53 0
    (by decide) prime_11 upper_11_124 lower_11_3

theorem upper_13_124 : Upper (oddPrimorial 13) 124 53 :=
  upper_step 12 41 124 53 0
    (by decide) prime_12 upper_12_124 lower_12_3

theorem lower_13_2 : Lower (oddPrimorial 13) 2 0 :=
  lower_trivial _ _

theorem upper_14_124 : Upper (oddPrimorial 14) 124 53 :=
  upper_step 13 43 124 53 0
    (by decide) prime_13 upper_13_124 lower_13_2

theorem upper_15_124 : Upper (oddPrimorial 15) 124 53 :=
  upper_step 14 47 124 53 0
    (by decide) prime_14 upper_14_124 lower_14_2

theorem upper_16_124 : Upper (oddPrimorial 16) 124 53 :=
  upper_step 15 53 124 53 0
    (by decide) prime_15 upper_15_124 lower_15_2

theorem upper_17_124 : Upper (oddPrimorial 17) 124 53 :=
  upper_step 16 59 124 53 0
    (by decide) prime_16 upper_16_124 lower_16_2

theorem upper_18_124 : Upper (oddPrimorial 18) 124 53 :=
  upper_step 17 61 124 53 0
    (by decide) prime_17 upper_17_124 lower_17_2

theorem upper_19_124 : Upper (oddPrimorial 19) 124 53 :=
  upper_step 18 67 124 53 0
    (by decide) prime_18 upper_18_124 lower_18_1

theorem upper_20_124 : Upper (oddPrimorial 20) 124 53 :=
  upper_step 19 71 124 53 0
    (by decide) prime_19 upper_19_124 lower_19_1

theorem upper_21_124 : Upper (oddPrimorial 21) 124 53 :=
  upper_step 20 73 124 53 0
    (by decide) prime_20 upper_20_124 lower_20_1

theorem upper_22_124 : Upper (oddPrimorial 22) 124 53 :=
  upper_step 21 79 124 53 0
    (by decide) prime_21 upper_21_124 lower_21_1

theorem upper_23_124 : Upper (oddPrimorial 23) 124 53 :=
  upper_step 22 83 124 53 0
    (by decide) prime_22 upper_22_124 lower_22_1

theorem upper_24_124 : Upper (oddPrimorial 24) 124 53 :=
  upper_step 23 89 124 53 0
    (by decide) prime_23 upper_23_124 lower_23_1

theorem lower_24_1 : Lower (oddPrimorial 24) 1 0 :=
  lower_trivial _ _

theorem upper_25_124 : Upper (oddPrimorial 25) 124 53 :=
  upper_step 24 97 124 53 0
    (by decide) prime_24 upper_24_124 lower_24_1

theorem lower_26_12492 : Lower (oddPrimorial 26) 12492 2505 :=
  lower_step 25 101 12492 2558 53
    (by decide) prime_25 lower_25_12492 upper_25_124

theorem upper_6_122 : Upper (oddPrimorial 6) 122 52 :=
  upper_base 122 52 wheel_upper_122

theorem upper_7_122 : Upper (oddPrimorial 7) 122 52 :=
  upper_step 6 17 122 52 0
    (by decide) prime_6 upper_6_122 lower_6_7

theorem upper_8_122 : Upper (oddPrimorial 8) 122 52 :=
  upper_step 7 19 122 52 0
    (by decide) prime_7 upper_7_122 lower_7_6

theorem upper_9_122 : Upper (oddPrimorial 9) 122 52 :=
  upper_step 8 23 122 52 0
    (by decide) prime_8 upper_8_122 lower_8_5

theorem upper_10_122 : Upper (oddPrimorial 10) 122 52 :=
  upper_step 9 29 122 52 0
    (by decide) prime_9 upper_9_122 lower_9_4

theorem lower_10_3 : Lower (oddPrimorial 10) 3 0 :=
  lower_trivial _ _

theorem upper_11_122 : Upper (oddPrimorial 11) 122 52 :=
  upper_step 10 31 122 52 0
    (by decide) prime_10 upper_10_122 lower_10_3

theorem upper_12_122 : Upper (oddPrimorial 12) 122 52 :=
  upper_step 11 37 122 52 0
    (by decide) prime_11 upper_11_122 lower_11_3

theorem lower_12_2 : Lower (oddPrimorial 12) 2 0 :=
  lower_trivial _ _

theorem upper_13_122 : Upper (oddPrimorial 13) 122 52 :=
  upper_step 12 41 122 52 0
    (by decide) prime_12 upper_12_122 lower_12_2

theorem upper_14_122 : Upper (oddPrimorial 14) 122 52 :=
  upper_step 13 43 122 52 0
    (by decide) prime_13 upper_13_122 lower_13_2

theorem upper_15_122 : Upper (oddPrimorial 15) 122 52 :=
  upper_step 14 47 122 52 0
    (by decide) prime_14 upper_14_122 lower_14_2

theorem upper_16_122 : Upper (oddPrimorial 16) 122 52 :=
  upper_step 15 53 122 52 0
    (by decide) prime_15 upper_15_122 lower_15_2

theorem upper_17_122 : Upper (oddPrimorial 17) 122 52 :=
  upper_step 16 59 122 52 0
    (by decide) prime_16 upper_16_122 lower_16_2

theorem upper_18_122 : Upper (oddPrimorial 18) 122 52 :=
  upper_step 17 61 122 52 0
    (by decide) prime_17 upper_17_122 lower_17_2

theorem upper_19_122 : Upper (oddPrimorial 19) 122 52 :=
  upper_step 18 67 122 52 0
    (by decide) prime_18 upper_18_122 lower_18_1

theorem upper_20_122 : Upper (oddPrimorial 20) 122 52 :=
  upper_step 19 71 122 52 0
    (by decide) prime_19 upper_19_122 lower_19_1

theorem upper_21_122 : Upper (oddPrimorial 21) 122 52 :=
  upper_step 20 73 122 52 0
    (by decide) prime_20 upper_20_122 lower_20_1

theorem upper_22_122 : Upper (oddPrimorial 22) 122 52 :=
  upper_step 21 79 122 52 0
    (by decide) prime_21 upper_21_122 lower_21_1

theorem upper_23_122 : Upper (oddPrimorial 23) 122 52 :=
  upper_step 22 83 122 52 0
    (by decide) prime_22 upper_22_122 lower_22_1

theorem upper_24_122 : Upper (oddPrimorial 24) 122 52 :=
  upper_step 23 89 122 52 0
    (by decide) prime_23 upper_23_122 lower_23_1

theorem upper_25_122 : Upper (oddPrimorial 25) 122 52 :=
  upper_step 24 97 122 52 0
    (by decide) prime_24 upper_24_122 lower_24_1

theorem lower_25_1 : Lower (oddPrimorial 25) 1 0 :=
  lower_trivial _ _

theorem upper_26_122 : Upper (oddPrimorial 26) 122 52 :=
  upper_step 25 101 122 52 0
    (by decide) prime_25 upper_25_122 lower_25_1

theorem lower_27_12492 : Lower (oddPrimorial 27) 12492 2453 :=
  lower_step 26 103 12492 2505 52
    (by decide) prime_26 lower_26_12492 upper_26_122

theorem upper_6_117 : Upper (oddPrimorial 6) 117 50 :=
  upper_base 117 50 wheel_upper_117

theorem lower_6_6 : Lower (oddPrimorial 6) 6 0 :=
  lower_trivial _ _

theorem upper_7_117 : Upper (oddPrimorial 7) 117 50 :=
  upper_step 6 17 117 50 0
    (by decide) prime_6 upper_6_117 lower_6_6

theorem upper_8_117 : Upper (oddPrimorial 8) 117 50 :=
  upper_step 7 19 117 50 0
    (by decide) prime_7 upper_7_117 lower_7_6

theorem upper_9_117 : Upper (oddPrimorial 9) 117 50 :=
  upper_step 8 23 117 50 0
    (by decide) prime_8 upper_8_117 lower_8_5

theorem upper_10_117 : Upper (oddPrimorial 10) 117 50 :=
  upper_step 9 29 117 50 0
    (by decide) prime_9 upper_9_117 lower_9_4

theorem upper_11_117 : Upper (oddPrimorial 11) 117 50 :=
  upper_step 10 31 117 50 0
    (by decide) prime_10 upper_10_117 lower_10_3

theorem upper_12_117 : Upper (oddPrimorial 12) 117 50 :=
  upper_step 11 37 117 50 0
    (by decide) prime_11 upper_11_117 lower_11_3

theorem upper_13_117 : Upper (oddPrimorial 13) 117 50 :=
  upper_step 12 41 117 50 0
    (by decide) prime_12 upper_12_117 lower_12_2

theorem upper_14_117 : Upper (oddPrimorial 14) 117 50 :=
  upper_step 13 43 117 50 0
    (by decide) prime_13 upper_13_117 lower_13_2

theorem upper_15_117 : Upper (oddPrimorial 15) 117 50 :=
  upper_step 14 47 117 50 0
    (by decide) prime_14 upper_14_117 lower_14_2

theorem upper_16_117 : Upper (oddPrimorial 16) 117 50 :=
  upper_step 15 53 117 50 0
    (by decide) prime_15 upper_15_117 lower_15_2

theorem lower_16_1 : Lower (oddPrimorial 16) 1 0 :=
  lower_trivial _ _

theorem upper_17_117 : Upper (oddPrimorial 17) 117 50 :=
  upper_step 16 59 117 50 0
    (by decide) prime_16 upper_16_117 lower_16_1

theorem lower_17_1 : Lower (oddPrimorial 17) 1 0 :=
  lower_trivial _ _

theorem upper_18_117 : Upper (oddPrimorial 18) 117 50 :=
  upper_step 17 61 117 50 0
    (by decide) prime_17 upper_17_117 lower_17_1

theorem upper_19_117 : Upper (oddPrimorial 19) 117 50 :=
  upper_step 18 67 117 50 0
    (by decide) prime_18 upper_18_117 lower_18_1

theorem upper_20_117 : Upper (oddPrimorial 20) 117 50 :=
  upper_step 19 71 117 50 0
    (by decide) prime_19 upper_19_117 lower_19_1

theorem upper_21_117 : Upper (oddPrimorial 21) 117 50 :=
  upper_step 20 73 117 50 0
    (by decide) prime_20 upper_20_117 lower_20_1

theorem upper_22_117 : Upper (oddPrimorial 22) 117 50 :=
  upper_step 21 79 117 50 0
    (by decide) prime_21 upper_21_117 lower_21_1

theorem upper_23_117 : Upper (oddPrimorial 23) 117 50 :=
  upper_step 22 83 117 50 0
    (by decide) prime_22 upper_22_117 lower_22_1

theorem upper_24_117 : Upper (oddPrimorial 24) 117 50 :=
  upper_step 23 89 117 50 0
    (by decide) prime_23 upper_23_117 lower_23_1

theorem upper_25_117 : Upper (oddPrimorial 25) 117 50 :=
  upper_step 24 97 117 50 0
    (by decide) prime_24 upper_24_117 lower_24_1

theorem upper_26_117 : Upper (oddPrimorial 26) 117 50 :=
  upper_step 25 101 117 50 0
    (by decide) prime_25 upper_25_117 lower_25_1

theorem lower_26_1 : Lower (oddPrimorial 26) 1 0 :=
  lower_trivial _ _

theorem upper_27_117 : Upper (oddPrimorial 27) 117 50 :=
  upper_step 26 103 117 50 0
    (by decide) prime_26 upper_26_117 lower_26_1

theorem lower_28_12492 : Lower (oddPrimorial 28) 12492 2403 :=
  lower_step 27 107 12492 2453 50
    (by decide) prime_27 lower_27_12492 upper_27_117

theorem upper_6_115 : Upper (oddPrimorial 6) 115 50 :=
  upper_base 115 50 wheel_upper_115

theorem upper_7_115 : Upper (oddPrimorial 7) 115 50 :=
  upper_step 6 17 115 50 0
    (by decide) prime_6 upper_6_115 lower_6_6

theorem upper_8_115 : Upper (oddPrimorial 8) 115 50 :=
  upper_step 7 19 115 50 0
    (by decide) prime_7 upper_7_115 lower_7_6

theorem upper_9_115 : Upper (oddPrimorial 9) 115 50 :=
  upper_step 8 23 115 50 0
    (by decide) prime_8 upper_8_115 lower_8_5

theorem lower_9_3 : Lower (oddPrimorial 9) 3 0 :=
  lower_trivial _ _

theorem upper_10_115 : Upper (oddPrimorial 10) 115 50 :=
  upper_step 9 29 115 50 0
    (by decide) prime_9 upper_9_115 lower_9_3

theorem upper_11_115 : Upper (oddPrimorial 11) 115 50 :=
  upper_step 10 31 115 50 0
    (by decide) prime_10 upper_10_115 lower_10_3

theorem upper_12_115 : Upper (oddPrimorial 12) 115 50 :=
  upper_step 11 37 115 50 0
    (by decide) prime_11 upper_11_115 lower_11_3

theorem upper_13_115 : Upper (oddPrimorial 13) 115 50 :=
  upper_step 12 41 115 50 0
    (by decide) prime_12 upper_12_115 lower_12_2

theorem upper_14_115 : Upper (oddPrimorial 14) 115 50 :=
  upper_step 13 43 115 50 0
    (by decide) prime_13 upper_13_115 lower_13_2

theorem upper_15_115 : Upper (oddPrimorial 15) 115 50 :=
  upper_step 14 47 115 50 0
    (by decide) prime_14 upper_14_115 lower_14_2

theorem upper_16_115 : Upper (oddPrimorial 16) 115 50 :=
  upper_step 15 53 115 50 0
    (by decide) prime_15 upper_15_115 lower_15_2

theorem upper_17_115 : Upper (oddPrimorial 17) 115 50 :=
  upper_step 16 59 115 50 0
    (by decide) prime_16 upper_16_115 lower_16_1

theorem upper_18_115 : Upper (oddPrimorial 18) 115 50 :=
  upper_step 17 61 115 50 0
    (by decide) prime_17 upper_17_115 lower_17_1

theorem upper_19_115 : Upper (oddPrimorial 19) 115 50 :=
  upper_step 18 67 115 50 0
    (by decide) prime_18 upper_18_115 lower_18_1

theorem upper_20_115 : Upper (oddPrimorial 20) 115 50 :=
  upper_step 19 71 115 50 0
    (by decide) prime_19 upper_19_115 lower_19_1

theorem upper_21_115 : Upper (oddPrimorial 21) 115 50 :=
  upper_step 20 73 115 50 0
    (by decide) prime_20 upper_20_115 lower_20_1

theorem upper_22_115 : Upper (oddPrimorial 22) 115 50 :=
  upper_step 21 79 115 50 0
    (by decide) prime_21 upper_21_115 lower_21_1

theorem upper_23_115 : Upper (oddPrimorial 23) 115 50 :=
  upper_step 22 83 115 50 0
    (by decide) prime_22 upper_22_115 lower_22_1

theorem upper_24_115 : Upper (oddPrimorial 24) 115 50 :=
  upper_step 23 89 115 50 0
    (by decide) prime_23 upper_23_115 lower_23_1

theorem upper_25_115 : Upper (oddPrimorial 25) 115 50 :=
  upper_step 24 97 115 50 0
    (by decide) prime_24 upper_24_115 lower_24_1

theorem upper_26_115 : Upper (oddPrimorial 26) 115 50 :=
  upper_step 25 101 115 50 0
    (by decide) prime_25 upper_25_115 lower_25_1

theorem upper_27_115 : Upper (oddPrimorial 27) 115 50 :=
  upper_step 26 103 115 50 0
    (by decide) prime_26 upper_26_115 lower_26_1

theorem lower_27_1 : Lower (oddPrimorial 27) 1 0 :=
  lower_trivial _ _

theorem upper_28_115 : Upper (oddPrimorial 28) 115 50 :=
  upper_step 27 107 115 50 0
    (by decide) prime_27 upper_27_115 lower_27_1

theorem lower_29_12492 : Lower (oddPrimorial 29) 12492 2353 :=
  lower_step 28 109 12492 2403 50
    (by decide) prime_28 lower_28_12492 upper_28_115

theorem upper_6_111 : Upper (oddPrimorial 6) 111 48 :=
  upper_base 111 48 wheel_upper_111

theorem upper_7_111 : Upper (oddPrimorial 7) 111 48 :=
  upper_step 6 17 111 48 0
    (by decide) prime_6 upper_6_111 lower_6_6

theorem lower_7_5 : Lower (oddPrimorial 7) 5 0 :=
  lower_trivial _ _

theorem upper_8_111 : Upper (oddPrimorial 8) 111 48 :=
  upper_step 7 19 111 48 0
    (by decide) prime_7 upper_7_111 lower_7_5

theorem lower_8_4 : Lower (oddPrimorial 8) 4 0 :=
  lower_trivial _ _

theorem upper_9_111 : Upper (oddPrimorial 9) 111 48 :=
  upper_step 8 23 111 48 0
    (by decide) prime_8 upper_8_111 lower_8_4

theorem upper_10_111 : Upper (oddPrimorial 10) 111 48 :=
  upper_step 9 29 111 48 0
    (by decide) prime_9 upper_9_111 lower_9_3

theorem upper_11_111 : Upper (oddPrimorial 11) 111 48 :=
  upper_step 10 31 111 48 0
    (by decide) prime_10 upper_10_111 lower_10_3

theorem upper_12_111 : Upper (oddPrimorial 12) 111 48 :=
  upper_step 11 37 111 48 0
    (by decide) prime_11 upper_11_111 lower_11_3

theorem upper_13_111 : Upper (oddPrimorial 13) 111 48 :=
  upper_step 12 41 111 48 0
    (by decide) prime_12 upper_12_111 lower_12_2

theorem upper_14_111 : Upper (oddPrimorial 14) 111 48 :=
  upper_step 13 43 111 48 0
    (by decide) prime_13 upper_13_111 lower_13_2

theorem upper_15_111 : Upper (oddPrimorial 15) 111 48 :=
  upper_step 14 47 111 48 0
    (by decide) prime_14 upper_14_111 lower_14_2

theorem upper_16_111 : Upper (oddPrimorial 16) 111 48 :=
  upper_step 15 53 111 48 0
    (by decide) prime_15 upper_15_111 lower_15_2

theorem upper_17_111 : Upper (oddPrimorial 17) 111 48 :=
  upper_step 16 59 111 48 0
    (by decide) prime_16 upper_16_111 lower_16_1

theorem upper_18_111 : Upper (oddPrimorial 18) 111 48 :=
  upper_step 17 61 111 48 0
    (by decide) prime_17 upper_17_111 lower_17_1

theorem upper_19_111 : Upper (oddPrimorial 19) 111 48 :=
  upper_step 18 67 111 48 0
    (by decide) prime_18 upper_18_111 lower_18_1

theorem upper_20_111 : Upper (oddPrimorial 20) 111 48 :=
  upper_step 19 71 111 48 0
    (by decide) prime_19 upper_19_111 lower_19_1

theorem upper_21_111 : Upper (oddPrimorial 21) 111 48 :=
  upper_step 20 73 111 48 0
    (by decide) prime_20 upper_20_111 lower_20_1

theorem upper_22_111 : Upper (oddPrimorial 22) 111 48 :=
  upper_step 21 79 111 48 0
    (by decide) prime_21 upper_21_111 lower_21_1

theorem upper_23_111 : Upper (oddPrimorial 23) 111 48 :=
  upper_step 22 83 111 48 0
    (by decide) prime_22 upper_22_111 lower_22_1

theorem upper_24_111 : Upper (oddPrimorial 24) 111 48 :=
  upper_step 23 89 111 48 0
    (by decide) prime_23 upper_23_111 lower_23_1

theorem upper_25_111 : Upper (oddPrimorial 25) 111 48 :=
  upper_step 24 97 111 48 0
    (by decide) prime_24 upper_24_111 lower_24_1

theorem upper_26_111 : Upper (oddPrimorial 26) 111 48 :=
  upper_step 25 101 111 48 0
    (by decide) prime_25 upper_25_111 lower_25_1

theorem upper_27_111 : Upper (oddPrimorial 27) 111 48 :=
  upper_step 26 103 111 48 0
    (by decide) prime_26 upper_26_111 lower_26_1

theorem upper_28_111 : Upper (oddPrimorial 28) 111 48 :=
  upper_step 27 107 111 48 0
    (by decide) prime_27 upper_27_111 lower_27_1

theorem lower_28_1 : Lower (oddPrimorial 28) 1 0 :=
  lower_trivial _ _

theorem upper_29_111 : Upper (oddPrimorial 29) 111 48 :=
  upper_step 28 109 111 48 0
    (by decide) prime_28 upper_28_111 lower_28_1

theorem lower_30_12492 : Lower (oddPrimorial 30) 12492 2305 :=
  lower_step 29 113 12492 2353 48
    (by decide) prime_29 lower_29_12492 upper_29_111

theorem upper_6_99 : Upper (oddPrimorial 6) 99 43 :=
  upper_base 99 43 wheel_upper_99

theorem lower_6_5 : Lower (oddPrimorial 6) 5 0 :=
  lower_trivial _ _

theorem upper_7_99 : Upper (oddPrimorial 7) 99 43 :=
  upper_step 6 17 99 43 0
    (by decide) prime_6 upper_6_99 lower_6_5

theorem upper_8_99 : Upper (oddPrimorial 8) 99 43 :=
  upper_step 7 19 99 43 0
    (by decide) prime_7 upper_7_99 lower_7_5

theorem upper_9_99 : Upper (oddPrimorial 9) 99 43 :=
  upper_step 8 23 99 43 0
    (by decide) prime_8 upper_8_99 lower_8_4

theorem upper_10_99 : Upper (oddPrimorial 10) 99 43 :=
  upper_step 9 29 99 43 0
    (by decide) prime_9 upper_9_99 lower_9_3

theorem upper_11_99 : Upper (oddPrimorial 11) 99 43 :=
  upper_step 10 31 99 43 0
    (by decide) prime_10 upper_10_99 lower_10_3

theorem lower_11_2 : Lower (oddPrimorial 11) 2 0 :=
  lower_trivial _ _

theorem upper_12_99 : Upper (oddPrimorial 12) 99 43 :=
  upper_step 11 37 99 43 0
    (by decide) prime_11 upper_11_99 lower_11_2

theorem upper_13_99 : Upper (oddPrimorial 13) 99 43 :=
  upper_step 12 41 99 43 0
    (by decide) prime_12 upper_12_99 lower_12_2

theorem upper_14_99 : Upper (oddPrimorial 14) 99 43 :=
  upper_step 13 43 99 43 0
    (by decide) prime_13 upper_13_99 lower_13_2

theorem upper_15_99 : Upper (oddPrimorial 15) 99 43 :=
  upper_step 14 47 99 43 0
    (by decide) prime_14 upper_14_99 lower_14_2

theorem lower_15_1 : Lower (oddPrimorial 15) 1 0 :=
  lower_trivial _ _

theorem upper_16_99 : Upper (oddPrimorial 16) 99 43 :=
  upper_step 15 53 99 43 0
    (by decide) prime_15 upper_15_99 lower_15_1

theorem upper_17_99 : Upper (oddPrimorial 17) 99 43 :=
  upper_step 16 59 99 43 0
    (by decide) prime_16 upper_16_99 lower_16_1

theorem upper_18_99 : Upper (oddPrimorial 18) 99 43 :=
  upper_step 17 61 99 43 0
    (by decide) prime_17 upper_17_99 lower_17_1

theorem upper_19_99 : Upper (oddPrimorial 19) 99 43 :=
  upper_step 18 67 99 43 0
    (by decide) prime_18 upper_18_99 lower_18_1

theorem upper_20_99 : Upper (oddPrimorial 20) 99 43 :=
  upper_step 19 71 99 43 0
    (by decide) prime_19 upper_19_99 lower_19_1

theorem upper_21_99 : Upper (oddPrimorial 21) 99 43 :=
  upper_step 20 73 99 43 0
    (by decide) prime_20 upper_20_99 lower_20_1

theorem upper_22_99 : Upper (oddPrimorial 22) 99 43 :=
  upper_step 21 79 99 43 0
    (by decide) prime_21 upper_21_99 lower_21_1

theorem upper_23_99 : Upper (oddPrimorial 23) 99 43 :=
  upper_step 22 83 99 43 0
    (by decide) prime_22 upper_22_99 lower_22_1

theorem upper_24_99 : Upper (oddPrimorial 24) 99 43 :=
  upper_step 23 89 99 43 0
    (by decide) prime_23 upper_23_99 lower_23_1

theorem upper_25_99 : Upper (oddPrimorial 25) 99 43 :=
  upper_step 24 97 99 43 0
    (by decide) prime_24 upper_24_99 lower_24_1

theorem upper_30_99 : Upper (oddPrimorial 30) 99 43 :=
  upper_divisor_mono (oddPrimorial_dvd (show 25 ≤ 30 by decide)) upper_25_99

theorem lower_31_12492 : Lower (oddPrimorial 31) 12492 2262 :=
  lower_step 30 127 12492 2305 43
    (by decide) prime_30 lower_30_12492 upper_30_99

theorem upper_6_96 : Upper (oddPrimorial 6) 96 42 :=
  upper_base 96 42 wheel_upper_96

theorem upper_7_96 : Upper (oddPrimorial 7) 96 42 :=
  upper_step 6 17 96 42 0
    (by decide) prime_6 upper_6_96 lower_6_5

theorem upper_8_96 : Upper (oddPrimorial 8) 96 42 :=
  upper_step 7 19 96 42 0
    (by decide) prime_7 upper_7_96 lower_7_5

theorem upper_9_96 : Upper (oddPrimorial 9) 96 42 :=
  upper_step 8 23 96 42 0
    (by decide) prime_8 upper_8_96 lower_8_4

theorem upper_10_96 : Upper (oddPrimorial 10) 96 42 :=
  upper_step 9 29 96 42 0
    (by decide) prime_9 upper_9_96 lower_9_3

theorem upper_11_96 : Upper (oddPrimorial 11) 96 42 :=
  upper_step 10 31 96 42 0
    (by decide) prime_10 upper_10_96 lower_10_3

theorem upper_12_96 : Upper (oddPrimorial 12) 96 42 :=
  upper_step 11 37 96 42 0
    (by decide) prime_11 upper_11_96 lower_11_2

theorem upper_13_96 : Upper (oddPrimorial 13) 96 42 :=
  upper_step 12 41 96 42 0
    (by decide) prime_12 upper_12_96 lower_12_2

theorem upper_14_96 : Upper (oddPrimorial 14) 96 42 :=
  upper_step 13 43 96 42 0
    (by decide) prime_13 upper_13_96 lower_13_2

theorem upper_15_96 : Upper (oddPrimorial 15) 96 42 :=
  upper_step 14 47 96 42 0
    (by decide) prime_14 upper_14_96 lower_14_2

theorem upper_16_96 : Upper (oddPrimorial 16) 96 42 :=
  upper_step 15 53 96 42 0
    (by decide) prime_15 upper_15_96 lower_15_1

theorem upper_17_96 : Upper (oddPrimorial 17) 96 42 :=
  upper_step 16 59 96 42 0
    (by decide) prime_16 upper_16_96 lower_16_1

theorem upper_18_96 : Upper (oddPrimorial 18) 96 42 :=
  upper_step 17 61 96 42 0
    (by decide) prime_17 upper_17_96 lower_17_1

theorem upper_19_96 : Upper (oddPrimorial 19) 96 42 :=
  upper_step 18 67 96 42 0
    (by decide) prime_18 upper_18_96 lower_18_1

theorem upper_20_96 : Upper (oddPrimorial 20) 96 42 :=
  upper_step 19 71 96 42 0
    (by decide) prime_19 upper_19_96 lower_19_1

theorem upper_21_96 : Upper (oddPrimorial 21) 96 42 :=
  upper_step 20 73 96 42 0
    (by decide) prime_20 upper_20_96 lower_20_1

theorem upper_22_96 : Upper (oddPrimorial 22) 96 42 :=
  upper_step 21 79 96 42 0
    (by decide) prime_21 upper_21_96 lower_21_1

theorem upper_23_96 : Upper (oddPrimorial 23) 96 42 :=
  upper_step 22 83 96 42 0
    (by decide) prime_22 upper_22_96 lower_22_1

theorem upper_24_96 : Upper (oddPrimorial 24) 96 42 :=
  upper_step 23 89 96 42 0
    (by decide) prime_23 upper_23_96 lower_23_1

theorem upper_31_96 : Upper (oddPrimorial 31) 96 42 :=
  upper_divisor_mono (oddPrimorial_dvd (show 24 ≤ 31 by decide)) upper_24_96

theorem lower_32_12492 : Lower (oddPrimorial 32) 12492 2220 :=
  lower_step 31 131 12492 2262 42
    (by decide) prime_31 lower_31_12492 upper_31_96

theorem upper_6_92 : Upper (oddPrimorial 6) 92 40 :=
  upper_base 92 40 wheel_upper_92

theorem upper_7_92 : Upper (oddPrimorial 7) 92 40 :=
  upper_step 6 17 92 40 0
    (by decide) prime_6 upper_6_92 lower_6_5

theorem lower_7_4 : Lower (oddPrimorial 7) 4 0 :=
  lower_trivial _ _

theorem upper_8_92 : Upper (oddPrimorial 8) 92 40 :=
  upper_step 7 19 92 40 0
    (by decide) prime_7 upper_7_92 lower_7_4

theorem upper_9_92 : Upper (oddPrimorial 9) 92 40 :=
  upper_step 8 23 92 40 0
    (by decide) prime_8 upper_8_92 lower_8_4

theorem upper_10_92 : Upper (oddPrimorial 10) 92 40 :=
  upper_step 9 29 92 40 0
    (by decide) prime_9 upper_9_92 lower_9_3

theorem lower_10_2 : Lower (oddPrimorial 10) 2 0 :=
  lower_trivial _ _

theorem upper_11_92 : Upper (oddPrimorial 11) 92 40 :=
  upper_step 10 31 92 40 0
    (by decide) prime_10 upper_10_92 lower_10_2

theorem upper_12_92 : Upper (oddPrimorial 12) 92 40 :=
  upper_step 11 37 92 40 0
    (by decide) prime_11 upper_11_92 lower_11_2

theorem upper_13_92 : Upper (oddPrimorial 13) 92 40 :=
  upper_step 12 41 92 40 0
    (by decide) prime_12 upper_12_92 lower_12_2

theorem upper_14_92 : Upper (oddPrimorial 14) 92 40 :=
  upper_step 13 43 92 40 0
    (by decide) prime_13 upper_13_92 lower_13_2

theorem lower_14_1 : Lower (oddPrimorial 14) 1 0 :=
  lower_trivial _ _

theorem upper_15_92 : Upper (oddPrimorial 15) 92 40 :=
  upper_step 14 47 92 40 0
    (by decide) prime_14 upper_14_92 lower_14_1

theorem upper_16_92 : Upper (oddPrimorial 16) 92 40 :=
  upper_step 15 53 92 40 0
    (by decide) prime_15 upper_15_92 lower_15_1

theorem upper_17_92 : Upper (oddPrimorial 17) 92 40 :=
  upper_step 16 59 92 40 0
    (by decide) prime_16 upper_16_92 lower_16_1

theorem upper_18_92 : Upper (oddPrimorial 18) 92 40 :=
  upper_step 17 61 92 40 0
    (by decide) prime_17 upper_17_92 lower_17_1

end JacobsthalH188
