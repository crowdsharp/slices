import H434.Sieve18


namespace JacobsthalH434
open JacobsthalFormal

theorem upper_25_126 : Upper (oddPrimorial 25) 126 54 :=
  upper_step 24 97 126 54 0
    (by decide) prime_24 upper_24_126 lower_24_1

theorem upper_26_126 : Upper (oddPrimorial 26) 126 54 :=
  upper_step 25 101 126 54 0
    (by decide) prime_25 upper_25_126 lower_25_1

theorem upper_27_126 : Upper (oddPrimorial 27) 126 54 :=
  upper_step 26 103 126 54 0
    (by decide) prime_26 upper_26_126 lower_26_1

theorem upper_28_126 : Upper (oddPrimorial 28) 126 54 :=
  upper_step 27 107 126 54 0
    (by decide) prime_27 upper_27_126 lower_27_1

theorem upper_29_126 : Upper (oddPrimorial 29) 126 54 :=
  upper_step 28 109 126 54 0
    (by decide) prime_28 upper_28_126 lower_28_1

theorem upper_30_126 : Upper (oddPrimorial 30) 126 54 :=
  upper_step 29 113 126 54 0
    (by decide) prime_29 upper_29_126 lower_29_1

theorem upper_124_126 : Upper (oddPrimorial 124) 126 54 :=
  upper_divisor_mono (oddPrimorial_dvd (show 30 ≤ 124 by decide)) upper_30_126

theorem lower_125_86553 : Lower (oddPrimorial 125) 86553 7995 :=
  lower_step 124 691 86553 8049 54
    (by decide) prime_124 lower_124_86553 upper_124_126

theorem upper_6_124 : Upper (oddPrimorial 6) 124 54 :=
  upper_base 124 54 wheel_upper_124

theorem upper_7_124 : Upper (oddPrimorial 7) 124 54 :=
  upper_step 6 17 124 54 0
    (by decide) prime_6 upper_6_124 lower_6_7

theorem upper_8_124 : Upper (oddPrimorial 8) 124 54 :=
  upper_step 7 19 124 54 0
    (by decide) prime_7 upper_7_124 lower_7_6

theorem upper_9_124 : Upper (oddPrimorial 9) 124 54 :=
  upper_step 8 23 124 54 0
    (by decide) prime_8 upper_8_124 lower_8_5

theorem upper_10_124 : Upper (oddPrimorial 10) 124 54 :=
  upper_step 9 29 124 54 0
    (by decide) prime_9 upper_9_124 lower_9_4

theorem upper_11_124 : Upper (oddPrimorial 11) 124 54 :=
  upper_step 10 31 124 54 0
    (by decide) prime_10 upper_10_124 lower_10_4

theorem upper_12_124 : Upper (oddPrimorial 12) 124 54 :=
  upper_step 11 37 124 54 0
    (by decide) prime_11 upper_11_124 lower_11_3

theorem upper_13_124 : Upper (oddPrimorial 13) 124 54 :=
  upper_step 12 41 124 54 0
    (by decide) prime_12 upper_12_124 lower_12_3

theorem upper_14_124 : Upper (oddPrimorial 14) 124 54 :=
  upper_step 13 43 124 54 0
    (by decide) prime_13 upper_13_124 lower_13_2

theorem upper_15_124 : Upper (oddPrimorial 15) 124 54 :=
  upper_step 14 47 124 54 0
    (by decide) prime_14 upper_14_124 lower_14_2

theorem upper_16_124 : Upper (oddPrimorial 16) 124 54 :=
  upper_step 15 53 124 54 0
    (by decide) prime_15 upper_15_124 lower_15_2

theorem upper_17_124 : Upper (oddPrimorial 17) 124 54 :=
  upper_step 16 59 124 54 0
    (by decide) prime_16 upper_16_124 lower_16_2

theorem upper_18_124 : Upper (oddPrimorial 18) 124 54 :=
  upper_step 17 61 124 54 0
    (by decide) prime_17 upper_17_124 lower_17_2

theorem upper_19_124 : Upper (oddPrimorial 19) 124 54 :=
  upper_step 18 67 124 54 0
    (by decide) prime_18 upper_18_124 lower_18_1

theorem upper_20_124 : Upper (oddPrimorial 20) 124 54 :=
  upper_step 19 71 124 54 0
    (by decide) prime_19 upper_19_124 lower_19_1

theorem upper_21_124 : Upper (oddPrimorial 21) 124 54 :=
  upper_step 20 73 124 54 0
    (by decide) prime_20 upper_20_124 lower_20_1

theorem upper_22_124 : Upper (oddPrimorial 22) 124 54 :=
  upper_step 21 79 124 54 0
    (by decide) prime_21 upper_21_124 lower_21_1

theorem upper_23_124 : Upper (oddPrimorial 23) 124 54 :=
  upper_step 22 83 124 54 0
    (by decide) prime_22 upper_22_124 lower_22_1

theorem upper_24_124 : Upper (oddPrimorial 24) 124 54 :=
  upper_step 23 89 124 54 0
    (by decide) prime_23 upper_23_124 lower_23_1

theorem upper_25_124 : Upper (oddPrimorial 25) 124 54 :=
  upper_step 24 97 124 54 0
    (by decide) prime_24 upper_24_124 lower_24_1

theorem upper_26_124 : Upper (oddPrimorial 26) 124 54 :=
  upper_step 25 101 124 54 0
    (by decide) prime_25 upper_25_124 lower_25_1

theorem upper_27_124 : Upper (oddPrimorial 27) 124 54 :=
  upper_step 26 103 124 54 0
    (by decide) prime_26 upper_26_124 lower_26_1

theorem upper_28_124 : Upper (oddPrimorial 28) 124 54 :=
  upper_step 27 107 124 54 0
    (by decide) prime_27 upper_27_124 lower_27_1

theorem upper_29_124 : Upper (oddPrimorial 29) 124 54 :=
  upper_step 28 109 124 54 0
    (by decide) prime_28 upper_28_124 lower_28_1

theorem upper_30_124 : Upper (oddPrimorial 30) 124 54 :=
  upper_step 29 113 124 54 0
    (by decide) prime_29 upper_29_124 lower_29_1

theorem upper_125_124 : Upper (oddPrimorial 125) 124 54 :=
  upper_divisor_mono (oddPrimorial_dvd (show 30 ≤ 125 by decide)) upper_30_124

theorem lower_126_86553 : Lower (oddPrimorial 126) 86553 7941 :=
  lower_step 125 701 86553 7995 54
    (by decide) prime_125 lower_125_86553 upper_125_124

theorem upper_6_123 : Upper (oddPrimorial 6) 123 53 :=
  upper_base 123 53 wheel_upper_123

theorem upper_7_123 : Upper (oddPrimorial 7) 123 53 :=
  upper_step 6 17 123 53 0
    (by decide) prime_6 upper_6_123 lower_6_7

theorem upper_8_123 : Upper (oddPrimorial 8) 123 53 :=
  upper_step 7 19 123 53 0
    (by decide) prime_7 upper_7_123 lower_7_6

theorem upper_9_123 : Upper (oddPrimorial 9) 123 53 :=
  upper_step 8 23 123 53 0
    (by decide) prime_8 upper_8_123 lower_8_5

theorem upper_10_123 : Upper (oddPrimorial 10) 123 53 :=
  upper_step 9 29 123 53 0
    (by decide) prime_9 upper_9_123 lower_9_4

theorem lower_10_3 : Lower (oddPrimorial 10) 3 0 :=
  lower_trivial _ _

theorem upper_11_123 : Upper (oddPrimorial 11) 123 53 :=
  upper_step 10 31 123 53 0
    (by decide) prime_10 upper_10_123 lower_10_3

theorem upper_12_123 : Upper (oddPrimorial 12) 123 53 :=
  upper_step 11 37 123 53 0
    (by decide) prime_11 upper_11_123 lower_11_3

theorem upper_13_123 : Upper (oddPrimorial 13) 123 53 :=
  upper_step 12 41 123 53 0
    (by decide) prime_12 upper_12_123 lower_12_3

theorem upper_14_123 : Upper (oddPrimorial 14) 123 53 :=
  upper_step 13 43 123 53 0
    (by decide) prime_13 upper_13_123 lower_13_2

theorem upper_15_123 : Upper (oddPrimorial 15) 123 53 :=
  upper_step 14 47 123 53 0
    (by decide) prime_14 upper_14_123 lower_14_2

theorem upper_16_123 : Upper (oddPrimorial 16) 123 53 :=
  upper_step 15 53 123 53 0
    (by decide) prime_15 upper_15_123 lower_15_2

theorem upper_17_123 : Upper (oddPrimorial 17) 123 53 :=
  upper_step 16 59 123 53 0
    (by decide) prime_16 upper_16_123 lower_16_2

theorem upper_18_123 : Upper (oddPrimorial 18) 123 53 :=
  upper_step 17 61 123 53 0
    (by decide) prime_17 upper_17_123 lower_17_2

theorem upper_19_123 : Upper (oddPrimorial 19) 123 53 :=
  upper_step 18 67 123 53 0
    (by decide) prime_18 upper_18_123 lower_18_1

theorem upper_20_123 : Upper (oddPrimorial 20) 123 53 :=
  upper_step 19 71 123 53 0
    (by decide) prime_19 upper_19_123 lower_19_1

theorem upper_21_123 : Upper (oddPrimorial 21) 123 53 :=
  upper_step 20 73 123 53 0
    (by decide) prime_20 upper_20_123 lower_20_1

theorem upper_22_123 : Upper (oddPrimorial 22) 123 53 :=
  upper_step 21 79 123 53 0
    (by decide) prime_21 upper_21_123 lower_21_1

theorem upper_23_123 : Upper (oddPrimorial 23) 123 53 :=
  upper_step 22 83 123 53 0
    (by decide) prime_22 upper_22_123 lower_22_1

theorem upper_24_123 : Upper (oddPrimorial 24) 123 53 :=
  upper_step 23 89 123 53 0
    (by decide) prime_23 upper_23_123 lower_23_1

theorem upper_25_123 : Upper (oddPrimorial 25) 123 53 :=
  upper_step 24 97 123 53 0
    (by decide) prime_24 upper_24_123 lower_24_1

theorem upper_26_123 : Upper (oddPrimorial 26) 123 53 :=
  upper_step 25 101 123 53 0
    (by decide) prime_25 upper_25_123 lower_25_1

theorem upper_27_123 : Upper (oddPrimorial 27) 123 53 :=
  upper_step 26 103 123 53 0
    (by decide) prime_26 upper_26_123 lower_26_1

theorem upper_28_123 : Upper (oddPrimorial 28) 123 53 :=
  upper_step 27 107 123 53 0
    (by decide) prime_27 upper_27_123 lower_27_1

theorem upper_29_123 : Upper (oddPrimorial 29) 123 53 :=
  upper_step 28 109 123 53 0
    (by decide) prime_28 upper_28_123 lower_28_1

theorem upper_30_123 : Upper (oddPrimorial 30) 123 53 :=
  upper_step 29 113 123 53 0
    (by decide) prime_29 upper_29_123 lower_29_1

theorem upper_126_123 : Upper (oddPrimorial 126) 123 53 :=
  upper_divisor_mono (oddPrimorial_dvd (show 30 ≤ 126 by decide)) upper_30_123

theorem lower_127_86553 : Lower (oddPrimorial 127) 86553 7888 :=
  lower_step 126 709 86553 7941 53
    (by decide) prime_126 lower_126_86553 upper_126_123

theorem upper_6_121 : Upper (oddPrimorial 6) 121 52 :=
  upper_base 121 52 wheel_upper_121

theorem upper_7_121 : Upper (oddPrimorial 7) 121 52 :=
  upper_step 6 17 121 52 0
    (by decide) prime_6 upper_6_121 lower_6_7

theorem upper_8_121 : Upper (oddPrimorial 8) 121 52 :=
  upper_step 7 19 121 52 0
    (by decide) prime_7 upper_7_121 lower_7_6

theorem upper_9_121 : Upper (oddPrimorial 9) 121 52 :=
  upper_step 8 23 121 52 0
    (by decide) prime_8 upper_8_121 lower_8_5

theorem upper_10_121 : Upper (oddPrimorial 10) 121 52 :=
  upper_step 9 29 121 52 0
    (by decide) prime_9 upper_9_121 lower_9_4

theorem upper_11_121 : Upper (oddPrimorial 11) 121 52 :=
  upper_step 10 31 121 52 0
    (by decide) prime_10 upper_10_121 lower_10_3

theorem upper_12_121 : Upper (oddPrimorial 12) 121 52 :=
  upper_step 11 37 121 52 0
    (by decide) prime_11 upper_11_121 lower_11_3

theorem lower_12_2 : Lower (oddPrimorial 12) 2 0 :=
  lower_trivial _ _

theorem upper_13_121 : Upper (oddPrimorial 13) 121 52 :=
  upper_step 12 41 121 52 0
    (by decide) prime_12 upper_12_121 lower_12_2

theorem upper_14_121 : Upper (oddPrimorial 14) 121 52 :=
  upper_step 13 43 121 52 0
    (by decide) prime_13 upper_13_121 lower_13_2

theorem upper_15_121 : Upper (oddPrimorial 15) 121 52 :=
  upper_step 14 47 121 52 0
    (by decide) prime_14 upper_14_121 lower_14_2

theorem upper_16_121 : Upper (oddPrimorial 16) 121 52 :=
  upper_step 15 53 121 52 0
    (by decide) prime_15 upper_15_121 lower_15_2

theorem upper_17_121 : Upper (oddPrimorial 17) 121 52 :=
  upper_step 16 59 121 52 0
    (by decide) prime_16 upper_16_121 lower_16_2

theorem lower_17_1 : Lower (oddPrimorial 17) 1 0 :=
  lower_trivial _ _

theorem upper_18_121 : Upper (oddPrimorial 18) 121 52 :=
  upper_step 17 61 121 52 0
    (by decide) prime_17 upper_17_121 lower_17_1

theorem upper_19_121 : Upper (oddPrimorial 19) 121 52 :=
  upper_step 18 67 121 52 0
    (by decide) prime_18 upper_18_121 lower_18_1

theorem upper_20_121 : Upper (oddPrimorial 20) 121 52 :=
  upper_step 19 71 121 52 0
    (by decide) prime_19 upper_19_121 lower_19_1

theorem upper_21_121 : Upper (oddPrimorial 21) 121 52 :=
  upper_step 20 73 121 52 0
    (by decide) prime_20 upper_20_121 lower_20_1

theorem upper_22_121 : Upper (oddPrimorial 22) 121 52 :=
  upper_step 21 79 121 52 0
    (by decide) prime_21 upper_21_121 lower_21_1

theorem upper_23_121 : Upper (oddPrimorial 23) 121 52 :=
  upper_step 22 83 121 52 0
    (by decide) prime_22 upper_22_121 lower_22_1

theorem upper_24_121 : Upper (oddPrimorial 24) 121 52 :=
  upper_step 23 89 121 52 0
    (by decide) prime_23 upper_23_121 lower_23_1

theorem upper_25_121 : Upper (oddPrimorial 25) 121 52 :=
  upper_step 24 97 121 52 0
    (by decide) prime_24 upper_24_121 lower_24_1

theorem upper_26_121 : Upper (oddPrimorial 26) 121 52 :=
  upper_step 25 101 121 52 0
    (by decide) prime_25 upper_25_121 lower_25_1

theorem upper_27_121 : Upper (oddPrimorial 27) 121 52 :=
  upper_step 26 103 121 52 0
    (by decide) prime_26 upper_26_121 lower_26_1

theorem upper_28_121 : Upper (oddPrimorial 28) 121 52 :=
  upper_step 27 107 121 52 0
    (by decide) prime_27 upper_27_121 lower_27_1

theorem upper_29_121 : Upper (oddPrimorial 29) 121 52 :=
  upper_step 28 109 121 52 0
    (by decide) prime_28 upper_28_121 lower_28_1

theorem upper_30_121 : Upper (oddPrimorial 30) 121 52 :=
  upper_step 29 113 121 52 0
    (by decide) prime_29 upper_29_121 lower_29_1

theorem upper_127_121 : Upper (oddPrimorial 127) 121 52 :=
  upper_divisor_mono (oddPrimorial_dvd (show 30 ≤ 127 by decide)) upper_30_121

theorem lower_128_86553 : Lower (oddPrimorial 128) 86553 7836 :=
  lower_step 127 719 86553 7888 52
    (by decide) prime_127 lower_127_86553 upper_127_121

theorem upper_6_120 : Upper (oddPrimorial 6) 120 51 :=
  upper_base 120 51 wheel_upper_120

theorem upper_7_120 : Upper (oddPrimorial 7) 120 51 :=
  upper_step 6 17 120 51 0
    (by decide) prime_6 upper_6_120 lower_6_7

theorem upper_8_120 : Upper (oddPrimorial 8) 120 51 :=
  upper_step 7 19 120 51 0
    (by decide) prime_7 upper_7_120 lower_7_6

theorem upper_9_120 : Upper (oddPrimorial 9) 120 51 :=
  upper_step 8 23 120 51 0
    (by decide) prime_8 upper_8_120 lower_8_5

theorem upper_10_120 : Upper (oddPrimorial 10) 120 51 :=
  upper_step 9 29 120 51 0
    (by decide) prime_9 upper_9_120 lower_9_4

theorem upper_11_120 : Upper (oddPrimorial 11) 120 51 :=
  upper_step 10 31 120 51 0
    (by decide) prime_10 upper_10_120 lower_10_3

theorem upper_12_120 : Upper (oddPrimorial 12) 120 51 :=
  upper_step 11 37 120 51 0
    (by decide) prime_11 upper_11_120 lower_11_3

theorem upper_13_120 : Upper (oddPrimorial 13) 120 51 :=
  upper_step 12 41 120 51 0
    (by decide) prime_12 upper_12_120 lower_12_2

theorem upper_14_120 : Upper (oddPrimorial 14) 120 51 :=
  upper_step 13 43 120 51 0
    (by decide) prime_13 upper_13_120 lower_13_2

theorem upper_15_120 : Upper (oddPrimorial 15) 120 51 :=
  upper_step 14 47 120 51 0
    (by decide) prime_14 upper_14_120 lower_14_2

theorem upper_16_120 : Upper (oddPrimorial 16) 120 51 :=
  upper_step 15 53 120 51 0
    (by decide) prime_15 upper_15_120 lower_15_2

theorem upper_17_120 : Upper (oddPrimorial 17) 120 51 :=
  upper_step 16 59 120 51 0
    (by decide) prime_16 upper_16_120 lower_16_2

theorem upper_18_120 : Upper (oddPrimorial 18) 120 51 :=
  upper_step 17 61 120 51 0
    (by decide) prime_17 upper_17_120 lower_17_1

theorem upper_19_120 : Upper (oddPrimorial 19) 120 51 :=
  upper_step 18 67 120 51 0
    (by decide) prime_18 upper_18_120 lower_18_1

theorem upper_20_120 : Upper (oddPrimorial 20) 120 51 :=
  upper_step 19 71 120 51 0
    (by decide) prime_19 upper_19_120 lower_19_1

theorem upper_21_120 : Upper (oddPrimorial 21) 120 51 :=
  upper_step 20 73 120 51 0
    (by decide) prime_20 upper_20_120 lower_20_1

theorem upper_22_120 : Upper (oddPrimorial 22) 120 51 :=
  upper_step 21 79 120 51 0
    (by decide) prime_21 upper_21_120 lower_21_1

theorem upper_23_120 : Upper (oddPrimorial 23) 120 51 :=
  upper_step 22 83 120 51 0
    (by decide) prime_22 upper_22_120 lower_22_1

theorem upper_24_120 : Upper (oddPrimorial 24) 120 51 :=
  upper_step 23 89 120 51 0
    (by decide) prime_23 upper_23_120 lower_23_1

theorem upper_25_120 : Upper (oddPrimorial 25) 120 51 :=
  upper_step 24 97 120 51 0
    (by decide) prime_24 upper_24_120 lower_24_1

theorem upper_26_120 : Upper (oddPrimorial 26) 120 51 :=
  upper_step 25 101 120 51 0
    (by decide) prime_25 upper_25_120 lower_25_1

theorem upper_27_120 : Upper (oddPrimorial 27) 120 51 :=
  upper_step 26 103 120 51 0
    (by decide) prime_26 upper_26_120 lower_26_1

theorem upper_28_120 : Upper (oddPrimorial 28) 120 51 :=
  upper_step 27 107 120 51 0
    (by decide) prime_27 upper_27_120 lower_27_1

theorem upper_29_120 : Upper (oddPrimorial 29) 120 51 :=
  upper_step 28 109 120 51 0
    (by decide) prime_28 upper_28_120 lower_28_1

theorem upper_30_120 : Upper (oddPrimorial 30) 120 51 :=
  upper_step 29 113 120 51 0
    (by decide) prime_29 upper_29_120 lower_29_1

theorem upper_128_120 : Upper (oddPrimorial 128) 120 51 :=
  upper_divisor_mono (oddPrimorial_dvd (show 30 ≤ 128 by decide)) upper_30_120

theorem lower_129_86553 : Lower (oddPrimorial 129) 86553 7785 :=
  lower_step 128 727 86553 7836 51
    (by decide) prime_128 lower_128_86553 upper_128_120

theorem upper_6_119 : Upper (oddPrimorial 6) 119 51 :=
  upper_base 119 51 wheel_upper_119

theorem upper_7_119 : Upper (oddPrimorial 7) 119 51 :=
  upper_step 6 17 119 51 0
    (by decide) prime_6 upper_6_119 lower_6_7

theorem upper_8_119 : Upper (oddPrimorial 8) 119 51 :=
  upper_step 7 19 119 51 0
    (by decide) prime_7 upper_7_119 lower_7_6

theorem upper_9_119 : Upper (oddPrimorial 9) 119 51 :=
  upper_step 8 23 119 51 0
    (by decide) prime_8 upper_8_119 lower_8_5

theorem upper_10_119 : Upper (oddPrimorial 10) 119 51 :=
  upper_step 9 29 119 51 0
    (by decide) prime_9 upper_9_119 lower_9_4

theorem upper_11_119 : Upper (oddPrimorial 11) 119 51 :=
  upper_step 10 31 119 51 0
    (by decide) prime_10 upper_10_119 lower_10_3

theorem upper_12_119 : Upper (oddPrimorial 12) 119 51 :=
  upper_step 11 37 119 51 0
    (by decide) prime_11 upper_11_119 lower_11_3

theorem upper_13_119 : Upper (oddPrimorial 13) 119 51 :=
  upper_step 12 41 119 51 0
    (by decide) prime_12 upper_12_119 lower_12_2

theorem upper_14_119 : Upper (oddPrimorial 14) 119 51 :=
  upper_step 13 43 119 51 0
    (by decide) prime_13 upper_13_119 lower_13_2

theorem upper_15_119 : Upper (oddPrimorial 15) 119 51 :=
  upper_step 14 47 119 51 0
    (by decide) prime_14 upper_14_119 lower_14_2

theorem upper_16_119 : Upper (oddPrimorial 16) 119 51 :=
  upper_step 15 53 119 51 0
    (by decide) prime_15 upper_15_119 lower_15_2

theorem upper_17_119 : Upper (oddPrimorial 17) 119 51 :=
  upper_step 16 59 119 51 0
    (by decide) prime_16 upper_16_119 lower_16_2

theorem upper_18_119 : Upper (oddPrimorial 18) 119 51 :=
  upper_step 17 61 119 51 0
    (by decide) prime_17 upper_17_119 lower_17_1

theorem upper_19_119 : Upper (oddPrimorial 19) 119 51 :=
  upper_step 18 67 119 51 0
    (by decide) prime_18 upper_18_119 lower_18_1

theorem upper_20_119 : Upper (oddPrimorial 20) 119 51 :=
  upper_step 19 71 119 51 0
    (by decide) prime_19 upper_19_119 lower_19_1

theorem upper_21_119 : Upper (oddPrimorial 21) 119 51 :=
  upper_step 20 73 119 51 0
    (by decide) prime_20 upper_20_119 lower_20_1

theorem upper_22_119 : Upper (oddPrimorial 22) 119 51 :=
  upper_step 21 79 119 51 0
    (by decide) prime_21 upper_21_119 lower_21_1

theorem upper_23_119 : Upper (oddPrimorial 23) 119 51 :=
  upper_step 22 83 119 51 0
    (by decide) prime_22 upper_22_119 lower_22_1

theorem upper_24_119 : Upper (oddPrimorial 24) 119 51 :=
  upper_step 23 89 119 51 0
    (by decide) prime_23 upper_23_119 lower_23_1

theorem upper_25_119 : Upper (oddPrimorial 25) 119 51 :=
  upper_step 24 97 119 51 0
    (by decide) prime_24 upper_24_119 lower_24_1

theorem upper_26_119 : Upper (oddPrimorial 26) 119 51 :=
  upper_step 25 101 119 51 0
    (by decide) prime_25 upper_25_119 lower_25_1

theorem upper_27_119 : Upper (oddPrimorial 27) 119 51 :=
  upper_step 26 103 119 51 0
    (by decide) prime_26 upper_26_119 lower_26_1

theorem upper_28_119 : Upper (oddPrimorial 28) 119 51 :=
  upper_step 27 107 119 51 0
    (by decide) prime_27 upper_27_119 lower_27_1

theorem upper_29_119 : Upper (oddPrimorial 29) 119 51 :=
  upper_step 28 109 119 51 0
    (by decide) prime_28 upper_28_119 lower_28_1

theorem upper_30_119 : Upper (oddPrimorial 30) 119 51 :=
  upper_step 29 113 119 51 0
    (by decide) prime_29 upper_29_119 lower_29_1

theorem upper_129_119 : Upper (oddPrimorial 129) 119 51 :=
  upper_divisor_mono (oddPrimorial_dvd (show 30 ≤ 129 by decide)) upper_30_119

theorem lower_130_86553 : Lower (oddPrimorial 130) 86553 7734 :=
  lower_step 129 733 86553 7785 51
    (by decide) prime_129 lower_129_86553 upper_129_119

theorem upper_6_118 : Upper (oddPrimorial 6) 118 51 :=
  upper_base 118 51 wheel_upper_118

theorem lower_6_6 : Lower (oddPrimorial 6) 6 0 :=
  lower_trivial _ _

theorem upper_7_118 : Upper (oddPrimorial 7) 118 51 :=
  upper_step 6 17 118 51 0
    (by decide) prime_6 upper_6_118 lower_6_6

theorem upper_8_118 : Upper (oddPrimorial 8) 118 51 :=
  upper_step 7 19 118 51 0
    (by decide) prime_7 upper_7_118 lower_7_6

theorem upper_9_118 : Upper (oddPrimorial 9) 118 51 :=
  upper_step 8 23 118 51 0
    (by decide) prime_8 upper_8_118 lower_8_5

theorem upper_10_118 : Upper (oddPrimorial 10) 118 51 :=
  upper_step 9 29 118 51 0
    (by decide) prime_9 upper_9_118 lower_9_4

theorem upper_11_118 : Upper (oddPrimorial 11) 118 51 :=
  upper_step 10 31 118 51 0
    (by decide) prime_10 upper_10_118 lower_10_3

theorem upper_12_118 : Upper (oddPrimorial 12) 118 51 :=
  upper_step 11 37 118 51 0
    (by decide) prime_11 upper_11_118 lower_11_3

theorem upper_13_118 : Upper (oddPrimorial 13) 118 51 :=
  upper_step 12 41 118 51 0
    (by decide) prime_12 upper_12_118 lower_12_2

theorem upper_14_118 : Upper (oddPrimorial 14) 118 51 :=
  upper_step 13 43 118 51 0
    (by decide) prime_13 upper_13_118 lower_13_2

theorem upper_15_118 : Upper (oddPrimorial 15) 118 51 :=
  upper_step 14 47 118 51 0
    (by decide) prime_14 upper_14_118 lower_14_2

theorem upper_16_118 : Upper (oddPrimorial 16) 118 51 :=
  upper_step 15 53 118 51 0
    (by decide) prime_15 upper_15_118 lower_15_2

theorem upper_17_118 : Upper (oddPrimorial 17) 118 51 :=
  upper_step 16 59 118 51 0
    (by decide) prime_16 upper_16_118 lower_16_2

theorem upper_18_118 : Upper (oddPrimorial 18) 118 51 :=
  upper_step 17 61 118 51 0
    (by decide) prime_17 upper_17_118 lower_17_1

theorem upper_19_118 : Upper (oddPrimorial 19) 118 51 :=
  upper_step 18 67 118 51 0
    (by decide) prime_18 upper_18_118 lower_18_1

theorem upper_20_118 : Upper (oddPrimorial 20) 118 51 :=
  upper_step 19 71 118 51 0
    (by decide) prime_19 upper_19_118 lower_19_1

theorem upper_21_118 : Upper (oddPrimorial 21) 118 51 :=
  upper_step 20 73 118 51 0
    (by decide) prime_20 upper_20_118 lower_20_1

theorem upper_22_118 : Upper (oddPrimorial 22) 118 51 :=
  upper_step 21 79 118 51 0
    (by decide) prime_21 upper_21_118 lower_21_1

theorem upper_23_118 : Upper (oddPrimorial 23) 118 51 :=
  upper_step 22 83 118 51 0
    (by decide) prime_22 upper_22_118 lower_22_1

theorem upper_24_118 : Upper (oddPrimorial 24) 118 51 :=
  upper_step 23 89 118 51 0
    (by decide) prime_23 upper_23_118 lower_23_1

theorem upper_25_118 : Upper (oddPrimorial 25) 118 51 :=
  upper_step 24 97 118 51 0
    (by decide) prime_24 upper_24_118 lower_24_1

theorem upper_26_118 : Upper (oddPrimorial 26) 118 51 :=
  upper_step 25 101 118 51 0
    (by decide) prime_25 upper_25_118 lower_25_1

theorem upper_27_118 : Upper (oddPrimorial 27) 118 51 :=
  upper_step 26 103 118 51 0
    (by decide) prime_26 upper_26_118 lower_26_1

theorem upper_28_118 : Upper (oddPrimorial 28) 118 51 :=
  upper_step 27 107 118 51 0
    (by decide) prime_27 upper_27_118 lower_27_1

theorem upper_29_118 : Upper (oddPrimorial 29) 118 51 :=
  upper_step 28 109 118 51 0
    (by decide) prime_28 upper_28_118 lower_28_1

theorem upper_30_118 : Upper (oddPrimorial 30) 118 51 :=
  upper_step 29 113 118 51 0
    (by decide) prime_29 upper_29_118 lower_29_1

theorem upper_130_118 : Upper (oddPrimorial 130) 118 51 :=
  upper_divisor_mono (oddPrimorial_dvd (show 30 ≤ 130 by decide)) upper_30_118

theorem lower_131_86553 : Lower (oddPrimorial 131) 86553 7683 :=
  lower_step 130 739 86553 7734 51
    (by decide) prime_130 lower_130_86553 upper_130_118

theorem upper_6_117 : Upper (oddPrimorial 6) 117 51 :=
  upper_base 117 51 wheel_upper_117

theorem upper_7_117 : Upper (oddPrimorial 7) 117 51 :=
  upper_step 6 17 117 51 0
    (by decide) prime_6 upper_6_117 lower_6_6

theorem upper_8_117 : Upper (oddPrimorial 8) 117 51 :=
  upper_step 7 19 117 51 0
    (by decide) prime_7 upper_7_117 lower_7_6

theorem upper_9_117 : Upper (oddPrimorial 9) 117 51 :=
  upper_step 8 23 117 51 0
    (by decide) prime_8 upper_8_117 lower_8_5

theorem upper_10_117 : Upper (oddPrimorial 10) 117 51 :=
  upper_step 9 29 117 51 0
    (by decide) prime_9 upper_9_117 lower_9_4

theorem upper_11_117 : Upper (oddPrimorial 11) 117 51 :=
  upper_step 10 31 117 51 0
    (by decide) prime_10 upper_10_117 lower_10_3

theorem upper_12_117 : Upper (oddPrimorial 12) 117 51 :=
  upper_step 11 37 117 51 0
    (by decide) prime_11 upper_11_117 lower_11_3

theorem upper_13_117 : Upper (oddPrimorial 13) 117 51 :=
  upper_step 12 41 117 51 0
    (by decide) prime_12 upper_12_117 lower_12_2

theorem upper_14_117 : Upper (oddPrimorial 14) 117 51 :=
  upper_step 13 43 117 51 0
    (by decide) prime_13 upper_13_117 lower_13_2

theorem upper_15_117 : Upper (oddPrimorial 15) 117 51 :=
  upper_step 14 47 117 51 0
    (by decide) prime_14 upper_14_117 lower_14_2

theorem upper_16_117 : Upper (oddPrimorial 16) 117 51 :=
  upper_step 15 53 117 51 0
    (by decide) prime_15 upper_15_117 lower_15_2

theorem lower_16_1 : Lower (oddPrimorial 16) 1 0 :=
  lower_trivial _ _

theorem upper_17_117 : Upper (oddPrimorial 17) 117 51 :=
  upper_step 16 59 117 51 0
    (by decide) prime_16 upper_16_117 lower_16_1

theorem upper_18_117 : Upper (oddPrimorial 18) 117 51 :=
  upper_step 17 61 117 51 0
    (by decide) prime_17 upper_17_117 lower_17_1

theorem upper_19_117 : Upper (oddPrimorial 19) 117 51 :=
  upper_step 18 67 117 51 0
    (by decide) prime_18 upper_18_117 lower_18_1

theorem upper_20_117 : Upper (oddPrimorial 20) 117 51 :=
  upper_step 19 71 117 51 0
    (by decide) prime_19 upper_19_117 lower_19_1

theorem upper_21_117 : Upper (oddPrimorial 21) 117 51 :=
  upper_step 20 73 117 51 0
    (by decide) prime_20 upper_20_117 lower_20_1

theorem upper_22_117 : Upper (oddPrimorial 22) 117 51 :=
  upper_step 21 79 117 51 0
    (by decide) prime_21 upper_21_117 lower_21_1

theorem upper_23_117 : Upper (oddPrimorial 23) 117 51 :=
  upper_step 22 83 117 51 0
    (by decide) prime_22 upper_22_117 lower_22_1

theorem upper_24_117 : Upper (oddPrimorial 24) 117 51 :=
  upper_step 23 89 117 51 0
    (by decide) prime_23 upper_23_117 lower_23_1

theorem upper_25_117 : Upper (oddPrimorial 25) 117 51 :=
  upper_step 24 97 117 51 0
    (by decide) prime_24 upper_24_117 lower_24_1

theorem upper_26_117 : Upper (oddPrimorial 26) 117 51 :=
  upper_step 25 101 117 51 0
    (by decide) prime_25 upper_25_117 lower_25_1

theorem upper_27_117 : Upper (oddPrimorial 27) 117 51 :=
  upper_step 26 103 117 51 0
    (by decide) prime_26 upper_26_117 lower_26_1

theorem upper_28_117 : Upper (oddPrimorial 28) 117 51 :=
  upper_step 27 107 117 51 0
    (by decide) prime_27 upper_27_117 lower_27_1

theorem upper_29_117 : Upper (oddPrimorial 29) 117 51 :=
  upper_step 28 109 117 51 0
    (by decide) prime_28 upper_28_117 lower_28_1

theorem upper_30_117 : Upper (oddPrimorial 30) 117 51 :=
  upper_step 29 113 117 51 0
    (by decide) prime_29 upper_29_117 lower_29_1

theorem upper_131_117 : Upper (oddPrimorial 131) 117 51 :=
  upper_divisor_mono (oddPrimorial_dvd (show 30 ≤ 131 by decide)) upper_30_117

theorem lower_132_86553 : Lower (oddPrimorial 132) 86553 7632 :=
  lower_step 131 743 86553 7683 51
    (by decide) prime_131 lower_131_86553 upper_131_117

theorem upper_6_116 : Upper (oddPrimorial 6) 116 51 :=
  upper_base 116 51 wheel_upper_116

theorem upper_7_116 : Upper (oddPrimorial 7) 116 51 :=
  upper_step 6 17 116 51 0
    (by decide) prime_6 upper_6_116 lower_6_6

theorem upper_8_116 : Upper (oddPrimorial 8) 116 51 :=
  upper_step 7 19 116 51 0
    (by decide) prime_7 upper_7_116 lower_7_6

theorem upper_9_116 : Upper (oddPrimorial 9) 116 51 :=
  upper_step 8 23 116 51 0
    (by decide) prime_8 upper_8_116 lower_8_5

theorem upper_10_116 : Upper (oddPrimorial 10) 116 51 :=
  upper_step 9 29 116 51 0
    (by decide) prime_9 upper_9_116 lower_9_4

theorem upper_11_116 : Upper (oddPrimorial 11) 116 51 :=
  upper_step 10 31 116 51 0
    (by decide) prime_10 upper_10_116 lower_10_3

theorem upper_12_116 : Upper (oddPrimorial 12) 116 51 :=
  upper_step 11 37 116 51 0
    (by decide) prime_11 upper_11_116 lower_11_3

theorem upper_13_116 : Upper (oddPrimorial 13) 116 51 :=
  upper_step 12 41 116 51 0
    (by decide) prime_12 upper_12_116 lower_12_2

theorem upper_14_116 : Upper (oddPrimorial 14) 116 51 :=
  upper_step 13 43 116 51 0
    (by decide) prime_13 upper_13_116 lower_13_2

theorem upper_15_116 : Upper (oddPrimorial 15) 116 51 :=
  upper_step 14 47 116 51 0
    (by decide) prime_14 upper_14_116 lower_14_2

theorem upper_16_116 : Upper (oddPrimorial 16) 116 51 :=
  upper_step 15 53 116 51 0
    (by decide) prime_15 upper_15_116 lower_15_2

theorem upper_17_116 : Upper (oddPrimorial 17) 116 51 :=
  upper_step 16 59 116 51 0
    (by decide) prime_16 upper_16_116 lower_16_1

theorem upper_18_116 : Upper (oddPrimorial 18) 116 51 :=
  upper_step 17 61 116 51 0
    (by decide) prime_17 upper_17_116 lower_17_1

theorem upper_19_116 : Upper (oddPrimorial 19) 116 51 :=
  upper_step 18 67 116 51 0
    (by decide) prime_18 upper_18_116 lower_18_1

theorem upper_20_116 : Upper (oddPrimorial 20) 116 51 :=
  upper_step 19 71 116 51 0
    (by decide) prime_19 upper_19_116 lower_19_1

theorem upper_21_116 : Upper (oddPrimorial 21) 116 51 :=
  upper_step 20 73 116 51 0
    (by decide) prime_20 upper_20_116 lower_20_1

theorem upper_22_116 : Upper (oddPrimorial 22) 116 51 :=
  upper_step 21 79 116 51 0
    (by decide) prime_21 upper_21_116 lower_21_1

theorem upper_23_116 : Upper (oddPrimorial 23) 116 51 :=
  upper_step 22 83 116 51 0
    (by decide) prime_22 upper_22_116 lower_22_1

theorem upper_24_116 : Upper (oddPrimorial 24) 116 51 :=
  upper_step 23 89 116 51 0
    (by decide) prime_23 upper_23_116 lower_23_1

theorem upper_25_116 : Upper (oddPrimorial 25) 116 51 :=
  upper_step 24 97 116 51 0
    (by decide) prime_24 upper_24_116 lower_24_1

theorem upper_26_116 : Upper (oddPrimorial 26) 116 51 :=
  upper_step 25 101 116 51 0
    (by decide) prime_25 upper_25_116 lower_25_1

theorem upper_27_116 : Upper (oddPrimorial 27) 116 51 :=
  upper_step 26 103 116 51 0
    (by decide) prime_26 upper_26_116 lower_26_1

theorem upper_28_116 : Upper (oddPrimorial 28) 116 51 :=
  upper_step 27 107 116 51 0
    (by decide) prime_27 upper_27_116 lower_27_1

theorem upper_29_116 : Upper (oddPrimorial 29) 116 51 :=
  upper_step 28 109 116 51 0
    (by decide) prime_28 upper_28_116 lower_28_1

theorem upper_30_116 : Upper (oddPrimorial 30) 116 51 :=
  upper_step 29 113 116 51 0
    (by decide) prime_29 upper_29_116 lower_29_1

theorem upper_132_116 : Upper (oddPrimorial 132) 116 51 :=
  upper_divisor_mono (oddPrimorial_dvd (show 30 ≤ 132 by decide)) upper_30_116

theorem lower_133_86553 : Lower (oddPrimorial 133) 86553 7581 :=
  lower_step 132 751 86553 7632 51
    (by decide) prime_132 lower_132_86553 upper_132_116

theorem upper_6_115 : Upper (oddPrimorial 6) 115 51 :=
  upper_base 115 51 wheel_upper_115

theorem upper_7_115 : Upper (oddPrimorial 7) 115 51 :=
  upper_step 6 17 115 51 0
    (by decide) prime_6 upper_6_115 lower_6_6

theorem upper_8_115 : Upper (oddPrimorial 8) 115 51 :=
  upper_step 7 19 115 51 0
    (by decide) prime_7 upper_7_115 lower_7_6

theorem upper_9_115 : Upper (oddPrimorial 9) 115 51 :=
  upper_step 8 23 115 51 0
    (by decide) prime_8 upper_8_115 lower_8_5

theorem lower_9_3 : Lower (oddPrimorial 9) 3 0 :=
  lower_trivial _ _

theorem upper_10_115 : Upper (oddPrimorial 10) 115 51 :=
  upper_step 9 29 115 51 0
    (by decide) prime_9 upper_9_115 lower_9_3

theorem upper_11_115 : Upper (oddPrimorial 11) 115 51 :=
  upper_step 10 31 115 51 0
    (by decide) prime_10 upper_10_115 lower_10_3

theorem upper_12_115 : Upper (oddPrimorial 12) 115 51 :=
  upper_step 11 37 115 51 0
    (by decide) prime_11 upper_11_115 lower_11_3

theorem upper_13_115 : Upper (oddPrimorial 13) 115 51 :=
  upper_step 12 41 115 51 0
    (by decide) prime_12 upper_12_115 lower_12_2

theorem upper_14_115 : Upper (oddPrimorial 14) 115 51 :=
  upper_step 13 43 115 51 0
    (by decide) prime_13 upper_13_115 lower_13_2

theorem upper_15_115 : Upper (oddPrimorial 15) 115 51 :=
  upper_step 14 47 115 51 0
    (by decide) prime_14 upper_14_115 lower_14_2

theorem upper_16_115 : Upper (oddPrimorial 16) 115 51 :=
  upper_step 15 53 115 51 0
    (by decide) prime_15 upper_15_115 lower_15_2

theorem upper_17_115 : Upper (oddPrimorial 17) 115 51 :=
  upper_step 16 59 115 51 0
    (by decide) prime_16 upper_16_115 lower_16_1

theorem upper_18_115 : Upper (oddPrimorial 18) 115 51 :=
  upper_step 17 61 115 51 0
    (by decide) prime_17 upper_17_115 lower_17_1

theorem upper_19_115 : Upper (oddPrimorial 19) 115 51 :=
  upper_step 18 67 115 51 0
    (by decide) prime_18 upper_18_115 lower_18_1

theorem upper_20_115 : Upper (oddPrimorial 20) 115 51 :=
  upper_step 19 71 115 51 0
    (by decide) prime_19 upper_19_115 lower_19_1

theorem upper_21_115 : Upper (oddPrimorial 21) 115 51 :=
  upper_step 20 73 115 51 0
    (by decide) prime_20 upper_20_115 lower_20_1

theorem upper_22_115 : Upper (oddPrimorial 22) 115 51 :=
  upper_step 21 79 115 51 0
    (by decide) prime_21 upper_21_115 lower_21_1

theorem upper_23_115 : Upper (oddPrimorial 23) 115 51 :=
  upper_step 22 83 115 51 0
    (by decide) prime_22 upper_22_115 lower_22_1

theorem upper_24_115 : Upper (oddPrimorial 24) 115 51 :=
  upper_step 23 89 115 51 0
    (by decide) prime_23 upper_23_115 lower_23_1

theorem upper_25_115 : Upper (oddPrimorial 25) 115 51 :=
  upper_step 24 97 115 51 0
    (by decide) prime_24 upper_24_115 lower_24_1

end JacobsthalH434
