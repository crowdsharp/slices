import H335.Sieve09


namespace JacobsthalH335
open JacobsthalFormal

theorem upper_14_105 : Upper (oddPrimorial 14) 105 44 :=
  upper_step 13 43 105 44 0
    (by decide) prime_13 upper_13_105 lower_13_2

theorem upper_15_105 : Upper (oddPrimorial 15) 105 44 :=
  upper_step 14 47 105 44 0
    (by decide) prime_14 upper_14_105 lower_14_2

theorem lower_15_1 : Lower (oddPrimorial 15) 1 0 :=
  lower_trivial _ _

theorem upper_16_105 : Upper (oddPrimorial 16) 105 44 :=
  upper_step 15 53 105 44 0
    (by decide) prime_15 upper_15_105 lower_15_1

theorem upper_17_105 : Upper (oddPrimorial 17) 105 44 :=
  upper_step 16 59 105 44 0
    (by decide) prime_16 upper_16_105 lower_16_1

theorem upper_18_105 : Upper (oddPrimorial 18) 105 44 :=
  upper_step 17 61 105 44 0
    (by decide) prime_17 upper_17_105 lower_17_1

theorem upper_19_105 : Upper (oddPrimorial 19) 105 44 :=
  upper_step 18 67 105 44 0
    (by decide) prime_18 upper_18_105 lower_18_1

theorem upper_20_105 : Upper (oddPrimorial 20) 105 44 :=
  upper_step 19 71 105 44 0
    (by decide) prime_19 upper_19_105 lower_19_1

theorem upper_21_105 : Upper (oddPrimorial 21) 105 44 :=
  upper_step 20 73 105 44 0
    (by decide) prime_20 upper_20_105 lower_20_1

theorem upper_22_105 : Upper (oddPrimorial 22) 105 44 :=
  upper_step 21 79 105 44 0
    (by decide) prime_21 upper_21_105 lower_21_1

theorem upper_23_105 : Upper (oddPrimorial 23) 105 44 :=
  upper_step 22 83 105 44 0
    (by decide) prime_22 upper_22_105 lower_22_1

theorem upper_24_105 : Upper (oddPrimorial 24) 105 44 :=
  upper_step 23 89 105 44 0
    (by decide) prime_23 upper_23_105 lower_23_1

theorem upper_25_105 : Upper (oddPrimorial 25) 105 44 :=
  upper_step 24 97 105 44 0
    (by decide) prime_24 upper_24_105 lower_24_1

theorem upper_26_105 : Upper (oddPrimorial 26) 105 44 :=
  upper_step 25 101 105 44 0
    (by decide) prime_25 upper_25_105 lower_25_1

theorem upper_27_105 : Upper (oddPrimorial 27) 105 44 :=
  upper_step 26 103 105 44 0
    (by decide) prime_26 upper_26_105 lower_26_1

theorem upper_84_105 : Upper (oddPrimorial 84) 105 44 :=
  upper_divisor_mono (oddPrimorial_dvd (show 27 ≤ 84 by decide)) upper_27_105

theorem lower_85_45831 : Lower (oddPrimorial 85) 45831 5115 :=
  lower_step 84 439 45831 5159 44
    (by decide) prime_84 lower_84_45831 upper_84_105

theorem upper_6_104 : Upper (oddPrimorial 6) 104 44 :=
  upper_base 104 44 wheel_upper_104

theorem upper_7_104 : Upper (oddPrimorial 7) 104 44 :=
  upper_step 6 17 104 44 0
    (by decide) prime_6 upper_6_104 lower_6_6

theorem upper_8_104 : Upper (oddPrimorial 8) 104 44 :=
  upper_step 7 19 104 44 0
    (by decide) prime_7 upper_7_104 lower_7_5

theorem upper_9_104 : Upper (oddPrimorial 9) 104 44 :=
  upper_step 8 23 104 44 0
    (by decide) prime_8 upper_8_104 lower_8_4

theorem upper_10_104 : Upper (oddPrimorial 10) 104 44 :=
  upper_step 9 29 104 44 0
    (by decide) prime_9 upper_9_104 lower_9_3

theorem upper_11_104 : Upper (oddPrimorial 11) 104 44 :=
  upper_step 10 31 104 44 0
    (by decide) prime_10 upper_10_104 lower_10_3

theorem upper_12_104 : Upper (oddPrimorial 12) 104 44 :=
  upper_step 11 37 104 44 0
    (by decide) prime_11 upper_11_104 lower_11_2

theorem upper_13_104 : Upper (oddPrimorial 13) 104 44 :=
  upper_step 12 41 104 44 0
    (by decide) prime_12 upper_12_104 lower_12_2

theorem upper_14_104 : Upper (oddPrimorial 14) 104 44 :=
  upper_step 13 43 104 44 0
    (by decide) prime_13 upper_13_104 lower_13_2

theorem upper_15_104 : Upper (oddPrimorial 15) 104 44 :=
  upper_step 14 47 104 44 0
    (by decide) prime_14 upper_14_104 lower_14_2

theorem upper_16_104 : Upper (oddPrimorial 16) 104 44 :=
  upper_step 15 53 104 44 0
    (by decide) prime_15 upper_15_104 lower_15_1

theorem upper_17_104 : Upper (oddPrimorial 17) 104 44 :=
  upper_step 16 59 104 44 0
    (by decide) prime_16 upper_16_104 lower_16_1

theorem upper_18_104 : Upper (oddPrimorial 18) 104 44 :=
  upper_step 17 61 104 44 0
    (by decide) prime_17 upper_17_104 lower_17_1

theorem upper_19_104 : Upper (oddPrimorial 19) 104 44 :=
  upper_step 18 67 104 44 0
    (by decide) prime_18 upper_18_104 lower_18_1

theorem upper_20_104 : Upper (oddPrimorial 20) 104 44 :=
  upper_step 19 71 104 44 0
    (by decide) prime_19 upper_19_104 lower_19_1

theorem upper_21_104 : Upper (oddPrimorial 21) 104 44 :=
  upper_step 20 73 104 44 0
    (by decide) prime_20 upper_20_104 lower_20_1

theorem upper_22_104 : Upper (oddPrimorial 22) 104 44 :=
  upper_step 21 79 104 44 0
    (by decide) prime_21 upper_21_104 lower_21_1

theorem upper_23_104 : Upper (oddPrimorial 23) 104 44 :=
  upper_step 22 83 104 44 0
    (by decide) prime_22 upper_22_104 lower_22_1

theorem upper_24_104 : Upper (oddPrimorial 24) 104 44 :=
  upper_step 23 89 104 44 0
    (by decide) prime_23 upper_23_104 lower_23_1

theorem upper_25_104 : Upper (oddPrimorial 25) 104 44 :=
  upper_step 24 97 104 44 0
    (by decide) prime_24 upper_24_104 lower_24_1

theorem upper_26_104 : Upper (oddPrimorial 26) 104 44 :=
  upper_step 25 101 104 44 0
    (by decide) prime_25 upper_25_104 lower_25_1

theorem upper_27_104 : Upper (oddPrimorial 27) 104 44 :=
  upper_step 26 103 104 44 0
    (by decide) prime_26 upper_26_104 lower_26_1

theorem upper_85_104 : Upper (oddPrimorial 85) 104 44 :=
  upper_divisor_mono (oddPrimorial_dvd (show 27 ≤ 85 by decide)) upper_27_104

theorem lower_86_45831 : Lower (oddPrimorial 86) 45831 5071 :=
  lower_step 85 443 45831 5115 44
    (by decide) prime_85 lower_85_45831 upper_85_104

theorem upper_6_103 : Upper (oddPrimorial 6) 103 44 :=
  upper_base 103 44 wheel_upper_103

theorem upper_7_103 : Upper (oddPrimorial 7) 103 44 :=
  upper_step 6 17 103 44 0
    (by decide) prime_6 upper_6_103 lower_6_6

theorem upper_8_103 : Upper (oddPrimorial 8) 103 44 :=
  upper_step 7 19 103 44 0
    (by decide) prime_7 upper_7_103 lower_7_5

theorem upper_9_103 : Upper (oddPrimorial 9) 103 44 :=
  upper_step 8 23 103 44 0
    (by decide) prime_8 upper_8_103 lower_8_4

theorem upper_10_103 : Upper (oddPrimorial 10) 103 44 :=
  upper_step 9 29 103 44 0
    (by decide) prime_9 upper_9_103 lower_9_3

theorem upper_11_103 : Upper (oddPrimorial 11) 103 44 :=
  upper_step 10 31 103 44 0
    (by decide) prime_10 upper_10_103 lower_10_3

theorem upper_12_103 : Upper (oddPrimorial 12) 103 44 :=
  upper_step 11 37 103 44 0
    (by decide) prime_11 upper_11_103 lower_11_2

theorem upper_13_103 : Upper (oddPrimorial 13) 103 44 :=
  upper_step 12 41 103 44 0
    (by decide) prime_12 upper_12_103 lower_12_2

theorem upper_14_103 : Upper (oddPrimorial 14) 103 44 :=
  upper_step 13 43 103 44 0
    (by decide) prime_13 upper_13_103 lower_13_2

theorem upper_15_103 : Upper (oddPrimorial 15) 103 44 :=
  upper_step 14 47 103 44 0
    (by decide) prime_14 upper_14_103 lower_14_2

theorem upper_16_103 : Upper (oddPrimorial 16) 103 44 :=
  upper_step 15 53 103 44 0
    (by decide) prime_15 upper_15_103 lower_15_1

theorem upper_17_103 : Upper (oddPrimorial 17) 103 44 :=
  upper_step 16 59 103 44 0
    (by decide) prime_16 upper_16_103 lower_16_1

theorem upper_18_103 : Upper (oddPrimorial 18) 103 44 :=
  upper_step 17 61 103 44 0
    (by decide) prime_17 upper_17_103 lower_17_1

theorem upper_19_103 : Upper (oddPrimorial 19) 103 44 :=
  upper_step 18 67 103 44 0
    (by decide) prime_18 upper_18_103 lower_18_1

theorem upper_20_103 : Upper (oddPrimorial 20) 103 44 :=
  upper_step 19 71 103 44 0
    (by decide) prime_19 upper_19_103 lower_19_1

theorem upper_21_103 : Upper (oddPrimorial 21) 103 44 :=
  upper_step 20 73 103 44 0
    (by decide) prime_20 upper_20_103 lower_20_1

theorem upper_22_103 : Upper (oddPrimorial 22) 103 44 :=
  upper_step 21 79 103 44 0
    (by decide) prime_21 upper_21_103 lower_21_1

theorem upper_23_103 : Upper (oddPrimorial 23) 103 44 :=
  upper_step 22 83 103 44 0
    (by decide) prime_22 upper_22_103 lower_22_1

theorem upper_24_103 : Upper (oddPrimorial 24) 103 44 :=
  upper_step 23 89 103 44 0
    (by decide) prime_23 upper_23_103 lower_23_1

theorem upper_25_103 : Upper (oddPrimorial 25) 103 44 :=
  upper_step 24 97 103 44 0
    (by decide) prime_24 upper_24_103 lower_24_1

theorem upper_26_103 : Upper (oddPrimorial 26) 103 44 :=
  upper_step 25 101 103 44 0
    (by decide) prime_25 upper_25_103 lower_25_1

theorem upper_27_103 : Upper (oddPrimorial 27) 103 44 :=
  upper_step 26 103 103 44 0
    (by decide) prime_26 upper_26_103 lower_26_1

theorem upper_86_103 : Upper (oddPrimorial 86) 103 44 :=
  upper_divisor_mono (oddPrimorial_dvd (show 27 ≤ 86 by decide)) upper_27_103

theorem lower_87_45831 : Lower (oddPrimorial 87) 45831 5027 :=
  lower_step 86 449 45831 5071 44
    (by decide) prime_86 lower_86_45831 upper_86_103

theorem upper_6_101 : Upper (oddPrimorial 6) 101 44 :=
  upper_base 101 44 wheel_upper_101

theorem lower_6_5 : Lower (oddPrimorial 6) 5 0 :=
  lower_trivial _ _

theorem upper_7_101 : Upper (oddPrimorial 7) 101 44 :=
  upper_step 6 17 101 44 0
    (by decide) prime_6 upper_6_101 lower_6_5

theorem upper_8_101 : Upper (oddPrimorial 8) 101 44 :=
  upper_step 7 19 101 44 0
    (by decide) prime_7 upper_7_101 lower_7_5

theorem upper_9_101 : Upper (oddPrimorial 9) 101 44 :=
  upper_step 8 23 101 44 0
    (by decide) prime_8 upper_8_101 lower_8_4

theorem upper_10_101 : Upper (oddPrimorial 10) 101 44 :=
  upper_step 9 29 101 44 0
    (by decide) prime_9 upper_9_101 lower_9_3

theorem upper_11_101 : Upper (oddPrimorial 11) 101 44 :=
  upper_step 10 31 101 44 0
    (by decide) prime_10 upper_10_101 lower_10_3

theorem upper_12_101 : Upper (oddPrimorial 12) 101 44 :=
  upper_step 11 37 101 44 0
    (by decide) prime_11 upper_11_101 lower_11_2

theorem upper_13_101 : Upper (oddPrimorial 13) 101 44 :=
  upper_step 12 41 101 44 0
    (by decide) prime_12 upper_12_101 lower_12_2

theorem upper_14_101 : Upper (oddPrimorial 14) 101 44 :=
  upper_step 13 43 101 44 0
    (by decide) prime_13 upper_13_101 lower_13_2

theorem upper_15_101 : Upper (oddPrimorial 15) 101 44 :=
  upper_step 14 47 101 44 0
    (by decide) prime_14 upper_14_101 lower_14_2

theorem upper_16_101 : Upper (oddPrimorial 16) 101 44 :=
  upper_step 15 53 101 44 0
    (by decide) prime_15 upper_15_101 lower_15_1

theorem upper_17_101 : Upper (oddPrimorial 17) 101 44 :=
  upper_step 16 59 101 44 0
    (by decide) prime_16 upper_16_101 lower_16_1

theorem upper_18_101 : Upper (oddPrimorial 18) 101 44 :=
  upper_step 17 61 101 44 0
    (by decide) prime_17 upper_17_101 lower_17_1

theorem upper_19_101 : Upper (oddPrimorial 19) 101 44 :=
  upper_step 18 67 101 44 0
    (by decide) prime_18 upper_18_101 lower_18_1

theorem upper_20_101 : Upper (oddPrimorial 20) 101 44 :=
  upper_step 19 71 101 44 0
    (by decide) prime_19 upper_19_101 lower_19_1

theorem upper_21_101 : Upper (oddPrimorial 21) 101 44 :=
  upper_step 20 73 101 44 0
    (by decide) prime_20 upper_20_101 lower_20_1

theorem upper_22_101 : Upper (oddPrimorial 22) 101 44 :=
  upper_step 21 79 101 44 0
    (by decide) prime_21 upper_21_101 lower_21_1

theorem upper_23_101 : Upper (oddPrimorial 23) 101 44 :=
  upper_step 22 83 101 44 0
    (by decide) prime_22 upper_22_101 lower_22_1

theorem upper_24_101 : Upper (oddPrimorial 24) 101 44 :=
  upper_step 23 89 101 44 0
    (by decide) prime_23 upper_23_101 lower_23_1

theorem upper_25_101 : Upper (oddPrimorial 25) 101 44 :=
  upper_step 24 97 101 44 0
    (by decide) prime_24 upper_24_101 lower_24_1

theorem upper_26_101 : Upper (oddPrimorial 26) 101 44 :=
  upper_step 25 101 101 44 0
    (by decide) prime_25 upper_25_101 lower_25_1

theorem upper_87_101 : Upper (oddPrimorial 87) 101 44 :=
  upper_divisor_mono (oddPrimorial_dvd (show 26 ≤ 87 by decide)) upper_26_101

theorem lower_88_45831 : Lower (oddPrimorial 88) 45831 4983 :=
  lower_step 87 457 45831 5027 44
    (by decide) prime_87 lower_87_45831 upper_87_101

theorem upper_6_100 : Upper (oddPrimorial 6) 100 43 :=
  upper_base 100 43 wheel_upper_100

theorem upper_7_100 : Upper (oddPrimorial 7) 100 43 :=
  upper_step 6 17 100 43 0
    (by decide) prime_6 upper_6_100 lower_6_5

theorem upper_8_100 : Upper (oddPrimorial 8) 100 43 :=
  upper_step 7 19 100 43 0
    (by decide) prime_7 upper_7_100 lower_7_5

theorem upper_9_100 : Upper (oddPrimorial 9) 100 43 :=
  upper_step 8 23 100 43 0
    (by decide) prime_8 upper_8_100 lower_8_4

theorem upper_10_100 : Upper (oddPrimorial 10) 100 43 :=
  upper_step 9 29 100 43 0
    (by decide) prime_9 upper_9_100 lower_9_3

theorem upper_11_100 : Upper (oddPrimorial 11) 100 43 :=
  upper_step 10 31 100 43 0
    (by decide) prime_10 upper_10_100 lower_10_3

theorem upper_12_100 : Upper (oddPrimorial 12) 100 43 :=
  upper_step 11 37 100 43 0
    (by decide) prime_11 upper_11_100 lower_11_2

theorem upper_13_100 : Upper (oddPrimorial 13) 100 43 :=
  upper_step 12 41 100 43 0
    (by decide) prime_12 upper_12_100 lower_12_2

theorem upper_14_100 : Upper (oddPrimorial 14) 100 43 :=
  upper_step 13 43 100 43 0
    (by decide) prime_13 upper_13_100 lower_13_2

theorem upper_15_100 : Upper (oddPrimorial 15) 100 43 :=
  upper_step 14 47 100 43 0
    (by decide) prime_14 upper_14_100 lower_14_2

theorem upper_16_100 : Upper (oddPrimorial 16) 100 43 :=
  upper_step 15 53 100 43 0
    (by decide) prime_15 upper_15_100 lower_15_1

theorem upper_17_100 : Upper (oddPrimorial 17) 100 43 :=
  upper_step 16 59 100 43 0
    (by decide) prime_16 upper_16_100 lower_16_1

theorem upper_18_100 : Upper (oddPrimorial 18) 100 43 :=
  upper_step 17 61 100 43 0
    (by decide) prime_17 upper_17_100 lower_17_1

theorem upper_19_100 : Upper (oddPrimorial 19) 100 43 :=
  upper_step 18 67 100 43 0
    (by decide) prime_18 upper_18_100 lower_18_1

theorem upper_20_100 : Upper (oddPrimorial 20) 100 43 :=
  upper_step 19 71 100 43 0
    (by decide) prime_19 upper_19_100 lower_19_1

theorem upper_21_100 : Upper (oddPrimorial 21) 100 43 :=
  upper_step 20 73 100 43 0
    (by decide) prime_20 upper_20_100 lower_20_1

theorem upper_22_100 : Upper (oddPrimorial 22) 100 43 :=
  upper_step 21 79 100 43 0
    (by decide) prime_21 upper_21_100 lower_21_1

theorem upper_23_100 : Upper (oddPrimorial 23) 100 43 :=
  upper_step 22 83 100 43 0
    (by decide) prime_22 upper_22_100 lower_22_1

theorem upper_24_100 : Upper (oddPrimorial 24) 100 43 :=
  upper_step 23 89 100 43 0
    (by decide) prime_23 upper_23_100 lower_23_1

theorem upper_25_100 : Upper (oddPrimorial 25) 100 43 :=
  upper_step 24 97 100 43 0
    (by decide) prime_24 upper_24_100 lower_24_1

theorem upper_88_100 : Upper (oddPrimorial 88) 100 43 :=
  upper_divisor_mono (oddPrimorial_dvd (show 25 ≤ 88 by decide)) upper_25_100

theorem lower_89_45831 : Lower (oddPrimorial 89) 45831 4940 :=
  lower_step 88 461 45831 4983 43
    (by decide) prime_88 lower_88_45831 upper_88_100

theorem upper_6_99 : Upper (oddPrimorial 6) 99 43 :=
  upper_base 99 43 wheel_upper_99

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

theorem upper_89_99 : Upper (oddPrimorial 89) 99 43 :=
  upper_divisor_mono (oddPrimorial_dvd (show 25 ≤ 89 by decide)) upper_25_99

theorem lower_90_45831 : Lower (oddPrimorial 90) 45831 4897 :=
  lower_step 89 463 45831 4940 43
    (by decide) prime_89 lower_89_45831 upper_89_99

theorem upper_90_99 : Upper (oddPrimorial 90) 99 43 :=
  upper_divisor_mono (oddPrimorial_dvd (show 25 ≤ 90 by decide)) upper_25_99

theorem lower_91_45831 : Lower (oddPrimorial 91) 45831 4854 :=
  lower_step 90 467 45831 4897 43
    (by decide) prime_90 lower_90_45831 upper_90_99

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

theorem upper_91_96 : Upper (oddPrimorial 91) 96 42 :=
  upper_divisor_mono (oddPrimorial_dvd (show 24 ≤ 91 by decide)) upper_24_96

theorem lower_92_45831 : Lower (oddPrimorial 92) 45831 4812 :=
  lower_step 91 479 45831 4854 42
    (by decide) prime_91 lower_91_45831 upper_91_96

theorem upper_6_95 : Upper (oddPrimorial 6) 95 42 :=
  upper_base 95 42 wheel_upper_95

theorem upper_7_95 : Upper (oddPrimorial 7) 95 42 :=
  upper_step 6 17 95 42 0
    (by decide) prime_6 upper_6_95 lower_6_5

theorem upper_8_95 : Upper (oddPrimorial 8) 95 42 :=
  upper_step 7 19 95 42 0
    (by decide) prime_7 upper_7_95 lower_7_5

theorem upper_9_95 : Upper (oddPrimorial 9) 95 42 :=
  upper_step 8 23 95 42 0
    (by decide) prime_8 upper_8_95 lower_8_4

theorem upper_10_95 : Upper (oddPrimorial 10) 95 42 :=
  upper_step 9 29 95 42 0
    (by decide) prime_9 upper_9_95 lower_9_3

theorem upper_11_95 : Upper (oddPrimorial 11) 95 42 :=
  upper_step 10 31 95 42 0
    (by decide) prime_10 upper_10_95 lower_10_3

theorem upper_12_95 : Upper (oddPrimorial 12) 95 42 :=
  upper_step 11 37 95 42 0
    (by decide) prime_11 upper_11_95 lower_11_2

theorem upper_13_95 : Upper (oddPrimorial 13) 95 42 :=
  upper_step 12 41 95 42 0
    (by decide) prime_12 upper_12_95 lower_12_2

theorem upper_14_95 : Upper (oddPrimorial 14) 95 42 :=
  upper_step 13 43 95 42 0
    (by decide) prime_13 upper_13_95 lower_13_2

theorem upper_15_95 : Upper (oddPrimorial 15) 95 42 :=
  upper_step 14 47 95 42 0
    (by decide) prime_14 upper_14_95 lower_14_2

theorem upper_16_95 : Upper (oddPrimorial 16) 95 42 :=
  upper_step 15 53 95 42 0
    (by decide) prime_15 upper_15_95 lower_15_1

theorem upper_17_95 : Upper (oddPrimorial 17) 95 42 :=
  upper_step 16 59 95 42 0
    (by decide) prime_16 upper_16_95 lower_16_1

theorem upper_18_95 : Upper (oddPrimorial 18) 95 42 :=
  upper_step 17 61 95 42 0
    (by decide) prime_17 upper_17_95 lower_17_1

theorem upper_19_95 : Upper (oddPrimorial 19) 95 42 :=
  upper_step 18 67 95 42 0
    (by decide) prime_18 upper_18_95 lower_18_1

theorem upper_20_95 : Upper (oddPrimorial 20) 95 42 :=
  upper_step 19 71 95 42 0
    (by decide) prime_19 upper_19_95 lower_19_1

theorem upper_21_95 : Upper (oddPrimorial 21) 95 42 :=
  upper_step 20 73 95 42 0
    (by decide) prime_20 upper_20_95 lower_20_1

theorem upper_22_95 : Upper (oddPrimorial 22) 95 42 :=
  upper_step 21 79 95 42 0
    (by decide) prime_21 upper_21_95 lower_21_1

theorem upper_23_95 : Upper (oddPrimorial 23) 95 42 :=
  upper_step 22 83 95 42 0
    (by decide) prime_22 upper_22_95 lower_22_1

theorem upper_24_95 : Upper (oddPrimorial 24) 95 42 :=
  upper_step 23 89 95 42 0
    (by decide) prime_23 upper_23_95 lower_23_1

theorem upper_92_95 : Upper (oddPrimorial 92) 95 42 :=
  upper_divisor_mono (oddPrimorial_dvd (show 24 ≤ 92 by decide)) upper_24_95

theorem lower_93_45831 : Lower (oddPrimorial 93) 45831 4770 :=
  lower_step 92 487 45831 4812 42
    (by decide) prime_92 lower_92_45831 upper_92_95

theorem upper_6_94 : Upper (oddPrimorial 6) 94 41 :=
  upper_base 94 41 wheel_upper_94

theorem upper_7_94 : Upper (oddPrimorial 7) 94 41 :=
  upper_step 6 17 94 41 0
    (by decide) prime_6 upper_6_94 lower_6_5

theorem lower_7_4 : Lower (oddPrimorial 7) 4 0 :=
  lower_trivial _ _

theorem upper_8_94 : Upper (oddPrimorial 8) 94 41 :=
  upper_step 7 19 94 41 0
    (by decide) prime_7 upper_7_94 lower_7_4

theorem upper_9_94 : Upper (oddPrimorial 9) 94 41 :=
  upper_step 8 23 94 41 0
    (by decide) prime_8 upper_8_94 lower_8_4

theorem upper_10_94 : Upper (oddPrimorial 10) 94 41 :=
  upper_step 9 29 94 41 0
    (by decide) prime_9 upper_9_94 lower_9_3

theorem upper_11_94 : Upper (oddPrimorial 11) 94 41 :=
  upper_step 10 31 94 41 0
    (by decide) prime_10 upper_10_94 lower_10_3

theorem upper_12_94 : Upper (oddPrimorial 12) 94 41 :=
  upper_step 11 37 94 41 0
    (by decide) prime_11 upper_11_94 lower_11_2

theorem upper_13_94 : Upper (oddPrimorial 13) 94 41 :=
  upper_step 12 41 94 41 0
    (by decide) prime_12 upper_12_94 lower_12_2

theorem upper_14_94 : Upper (oddPrimorial 14) 94 41 :=
  upper_step 13 43 94 41 0
    (by decide) prime_13 upper_13_94 lower_13_2

theorem upper_15_94 : Upper (oddPrimorial 15) 94 41 :=
  upper_step 14 47 94 41 0
    (by decide) prime_14 upper_14_94 lower_14_2

theorem upper_16_94 : Upper (oddPrimorial 16) 94 41 :=
  upper_step 15 53 94 41 0
    (by decide) prime_15 upper_15_94 lower_15_1

theorem upper_17_94 : Upper (oddPrimorial 17) 94 41 :=
  upper_step 16 59 94 41 0
    (by decide) prime_16 upper_16_94 lower_16_1

theorem upper_18_94 : Upper (oddPrimorial 18) 94 41 :=
  upper_step 17 61 94 41 0
    (by decide) prime_17 upper_17_94 lower_17_1

theorem upper_19_94 : Upper (oddPrimorial 19) 94 41 :=
  upper_step 18 67 94 41 0
    (by decide) prime_18 upper_18_94 lower_18_1

theorem upper_20_94 : Upper (oddPrimorial 20) 94 41 :=
  upper_step 19 71 94 41 0
    (by decide) prime_19 upper_19_94 lower_19_1

theorem upper_21_94 : Upper (oddPrimorial 21) 94 41 :=
  upper_step 20 73 94 41 0
    (by decide) prime_20 upper_20_94 lower_20_1

theorem upper_22_94 : Upper (oddPrimorial 22) 94 41 :=
  upper_step 21 79 94 41 0
    (by decide) prime_21 upper_21_94 lower_21_1

theorem upper_23_94 : Upper (oddPrimorial 23) 94 41 :=
  upper_step 22 83 94 41 0
    (by decide) prime_22 upper_22_94 lower_22_1

theorem upper_24_94 : Upper (oddPrimorial 24) 94 41 :=
  upper_step 23 89 94 41 0
    (by decide) prime_23 upper_23_94 lower_23_1

theorem upper_93_94 : Upper (oddPrimorial 93) 94 41 :=
  upper_divisor_mono (oddPrimorial_dvd (show 24 ≤ 93 by decide)) upper_24_94

theorem lower_94_45831 : Lower (oddPrimorial 94) 45831 4729 :=
  lower_step 93 491 45831 4770 41
    (by decide) prime_93 lower_93_45831 upper_93_94

theorem upper_6_92 : Upper (oddPrimorial 6) 92 40 :=
  upper_base 92 40 wheel_upper_92

theorem upper_7_92 : Upper (oddPrimorial 7) 92 40 :=
  upper_step 6 17 92 40 0
    (by decide) prime_6 upper_6_92 lower_6_5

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

theorem upper_19_92 : Upper (oddPrimorial 19) 92 40 :=
  upper_step 18 67 92 40 0
    (by decide) prime_18 upper_18_92 lower_18_1

theorem upper_20_92 : Upper (oddPrimorial 20) 92 40 :=
  upper_step 19 71 92 40 0
    (by decide) prime_19 upper_19_92 lower_19_1

theorem upper_21_92 : Upper (oddPrimorial 21) 92 40 :=
  upper_step 20 73 92 40 0
    (by decide) prime_20 upper_20_92 lower_20_1

theorem upper_22_92 : Upper (oddPrimorial 22) 92 40 :=
  upper_step 21 79 92 40 0
    (by decide) prime_21 upper_21_92 lower_21_1

theorem upper_23_92 : Upper (oddPrimorial 23) 92 40 :=
  upper_step 22 83 92 40 0
    (by decide) prime_22 upper_22_92 lower_22_1

theorem upper_24_92 : Upper (oddPrimorial 24) 92 40 :=
  upper_step 23 89 92 40 0
    (by decide) prime_23 upper_23_92 lower_23_1

theorem upper_94_92 : Upper (oddPrimorial 94) 92 40 :=
  upper_divisor_mono (oddPrimorial_dvd (show 24 ≤ 94 by decide)) upper_24_92

theorem lower_95_45831 : Lower (oddPrimorial 95) 45831 4689 :=
  lower_step 94 499 45831 4729 40
    (by decide) prime_94 lower_94_45831 upper_94_92

theorem upper_95_92 : Upper (oddPrimorial 95) 92 40 :=
  upper_divisor_mono (oddPrimorial_dvd (show 24 ≤ 95 by decide)) upper_24_92

theorem lower_96_45831 : Lower (oddPrimorial 96) 45831 4649 :=
  lower_step 95 503 45831 4689 40
    (by decide) prime_95 lower_95_45831 upper_95_92

theorem upper_6_91 : Upper (oddPrimorial 6) 91 39 :=
  upper_base 91 39 wheel_upper_91

theorem upper_7_91 : Upper (oddPrimorial 7) 91 39 :=
  upper_step 6 17 91 39 0
    (by decide) prime_6 upper_6_91 lower_6_5

theorem upper_8_91 : Upper (oddPrimorial 8) 91 39 :=
  upper_step 7 19 91 39 0
    (by decide) prime_7 upper_7_91 lower_7_4

theorem lower_8_3 : Lower (oddPrimorial 8) 3 0 :=
  lower_trivial _ _

theorem upper_9_91 : Upper (oddPrimorial 9) 91 39 :=
  upper_step 8 23 91 39 0
    (by decide) prime_8 upper_8_91 lower_8_3

theorem upper_10_91 : Upper (oddPrimorial 10) 91 39 :=
  upper_step 9 29 91 39 0
    (by decide) prime_9 upper_9_91 lower_9_3

theorem upper_11_91 : Upper (oddPrimorial 11) 91 39 :=
  upper_step 10 31 91 39 0
    (by decide) prime_10 upper_10_91 lower_10_2

theorem upper_12_91 : Upper (oddPrimorial 12) 91 39 :=
  upper_step 11 37 91 39 0
    (by decide) prime_11 upper_11_91 lower_11_2

theorem upper_13_91 : Upper (oddPrimorial 13) 91 39 :=
  upper_step 12 41 91 39 0
    (by decide) prime_12 upper_12_91 lower_12_2

theorem upper_14_91 : Upper (oddPrimorial 14) 91 39 :=
  upper_step 13 43 91 39 0
    (by decide) prime_13 upper_13_91 lower_13_2

theorem upper_15_91 : Upper (oddPrimorial 15) 91 39 :=
  upper_step 14 47 91 39 0
    (by decide) prime_14 upper_14_91 lower_14_1

theorem upper_16_91 : Upper (oddPrimorial 16) 91 39 :=
  upper_step 15 53 91 39 0
    (by decide) prime_15 upper_15_91 lower_15_1

theorem upper_17_91 : Upper (oddPrimorial 17) 91 39 :=
  upper_step 16 59 91 39 0
    (by decide) prime_16 upper_16_91 lower_16_1

theorem upper_18_91 : Upper (oddPrimorial 18) 91 39 :=
  upper_step 17 61 91 39 0
    (by decide) prime_17 upper_17_91 lower_17_1

theorem upper_19_91 : Upper (oddPrimorial 19) 91 39 :=
  upper_step 18 67 91 39 0
    (by decide) prime_18 upper_18_91 lower_18_1

theorem upper_20_91 : Upper (oddPrimorial 20) 91 39 :=
  upper_step 19 71 91 39 0
    (by decide) prime_19 upper_19_91 lower_19_1

theorem upper_21_91 : Upper (oddPrimorial 21) 91 39 :=
  upper_step 20 73 91 39 0
    (by decide) prime_20 upper_20_91 lower_20_1

theorem upper_22_91 : Upper (oddPrimorial 22) 91 39 :=
  upper_step 21 79 91 39 0
    (by decide) prime_21 upper_21_91 lower_21_1

theorem upper_23_91 : Upper (oddPrimorial 23) 91 39 :=
  upper_step 22 83 91 39 0
    (by decide) prime_22 upper_22_91 lower_22_1

theorem upper_24_91 : Upper (oddPrimorial 24) 91 39 :=
  upper_step 23 89 91 39 0
    (by decide) prime_23 upper_23_91 lower_23_1

theorem upper_96_91 : Upper (oddPrimorial 96) 91 39 :=
  upper_divisor_mono (oddPrimorial_dvd (show 24 ≤ 96 by decide)) upper_24_91

theorem lower_97_45831 : Lower (oddPrimorial 97) 45831 4610 :=
  lower_step 96 509 45831 4649 39
    (by decide) prime_96 lower_96_45831 upper_96_91

theorem upper_6_88 : Upper (oddPrimorial 6) 88 38 :=
  upper_base 88 38 wheel_upper_88

theorem upper_7_88 : Upper (oddPrimorial 7) 88 38 :=
  upper_step 6 17 88 38 0
    (by decide) prime_6 upper_6_88 lower_6_5

theorem upper_8_88 : Upper (oddPrimorial 8) 88 38 :=
  upper_step 7 19 88 38 0
    (by decide) prime_7 upper_7_88 lower_7_4

theorem upper_9_88 : Upper (oddPrimorial 9) 88 38 :=
  upper_step 8 23 88 38 0
    (by decide) prime_8 upper_8_88 lower_8_3

end JacobsthalH335
