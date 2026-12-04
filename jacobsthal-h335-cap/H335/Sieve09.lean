import H335.Sieve08


namespace JacobsthalH335
open JacobsthalFormal

theorem upper_6_120 : Upper (oddPrimorial 6) 120 50 :=
  upper_base 120 50 wheel_upper_120

theorem upper_7_120 : Upper (oddPrimorial 7) 120 50 :=
  upper_step 6 17 120 50 0
    (by decide) prime_6 upper_6_120 lower_6_7

theorem upper_8_120 : Upper (oddPrimorial 8) 120 50 :=
  upper_step 7 19 120 50 0
    (by decide) prime_7 upper_7_120 lower_7_6

theorem upper_9_120 : Upper (oddPrimorial 9) 120 50 :=
  upper_step 8 23 120 50 0
    (by decide) prime_8 upper_8_120 lower_8_5

theorem upper_10_120 : Upper (oddPrimorial 10) 120 50 :=
  upper_step 9 29 120 50 0
    (by decide) prime_9 upper_9_120 lower_9_4

theorem upper_11_120 : Upper (oddPrimorial 11) 120 50 :=
  upper_step 10 31 120 50 0
    (by decide) prime_10 upper_10_120 lower_10_3

theorem upper_12_120 : Upper (oddPrimorial 12) 120 50 :=
  upper_step 11 37 120 50 0
    (by decide) prime_11 upper_11_120 lower_11_3

theorem upper_13_120 : Upper (oddPrimorial 13) 120 50 :=
  upper_step 12 41 120 50 0
    (by decide) prime_12 upper_12_120 lower_12_2

theorem upper_14_120 : Upper (oddPrimorial 14) 120 50 :=
  upper_step 13 43 120 50 0
    (by decide) prime_13 upper_13_120 lower_13_2

theorem upper_15_120 : Upper (oddPrimorial 15) 120 50 :=
  upper_step 14 47 120 50 0
    (by decide) prime_14 upper_14_120 lower_14_2

theorem upper_16_120 : Upper (oddPrimorial 16) 120 50 :=
  upper_step 15 53 120 50 0
    (by decide) prime_15 upper_15_120 lower_15_2

theorem upper_17_120 : Upper (oddPrimorial 17) 120 50 :=
  upper_step 16 59 120 50 0
    (by decide) prime_16 upper_16_120 lower_16_2

theorem upper_18_120 : Upper (oddPrimorial 18) 120 50 :=
  upper_step 17 61 120 50 0
    (by decide) prime_17 upper_17_120 lower_17_1

theorem upper_19_120 : Upper (oddPrimorial 19) 120 50 :=
  upper_step 18 67 120 50 0
    (by decide) prime_18 upper_18_120 lower_18_1

theorem upper_20_120 : Upper (oddPrimorial 20) 120 50 :=
  upper_step 19 71 120 50 0
    (by decide) prime_19 upper_19_120 lower_19_1

theorem upper_21_120 : Upper (oddPrimorial 21) 120 50 :=
  upper_step 20 73 120 50 0
    (by decide) prime_20 upper_20_120 lower_20_1

theorem upper_22_120 : Upper (oddPrimorial 22) 120 50 :=
  upper_step 21 79 120 50 0
    (by decide) prime_21 upper_21_120 lower_21_1

theorem upper_23_120 : Upper (oddPrimorial 23) 120 50 :=
  upper_step 22 83 120 50 0
    (by decide) prime_22 upper_22_120 lower_22_1

theorem upper_24_120 : Upper (oddPrimorial 24) 120 50 :=
  upper_step 23 89 120 50 0
    (by decide) prime_23 upper_23_120 lower_23_1

theorem upper_25_120 : Upper (oddPrimorial 25) 120 50 :=
  upper_step 24 97 120 50 0
    (by decide) prime_24 upper_24_120 lower_24_1

theorem upper_26_120 : Upper (oddPrimorial 26) 120 50 :=
  upper_step 25 101 120 50 0
    (by decide) prime_25 upper_25_120 lower_25_1

theorem upper_27_120 : Upper (oddPrimorial 27) 120 50 :=
  upper_step 26 103 120 50 0
    (by decide) prime_26 upper_26_120 lower_26_1

theorem upper_28_120 : Upper (oddPrimorial 28) 120 50 :=
  upper_step 27 107 120 50 0
    (by decide) prime_27 upper_27_120 lower_27_1

theorem upper_29_120 : Upper (oddPrimorial 29) 120 50 :=
  upper_step 28 109 120 50 0
    (by decide) prime_28 upper_28_120 lower_28_1

theorem upper_30_120 : Upper (oddPrimorial 30) 120 50 :=
  upper_step 29 113 120 50 0
    (by decide) prime_29 upper_29_120 lower_29_1

theorem upper_75_120 : Upper (oddPrimorial 75) 120 50 :=
  upper_divisor_mono (oddPrimorial_dvd (show 30 ≤ 75 by decide)) upper_30_120

theorem lower_76_45831 : Lower (oddPrimorial 76) 45831 5544 :=
  lower_step 75 383 45831 5594 50
    (by decide) prime_75 lower_75_45831 upper_75_120

theorem upper_6_118 : Upper (oddPrimorial 6) 118 50 :=
  upper_base 118 50 wheel_upper_118

theorem lower_6_6 : Lower (oddPrimorial 6) 6 0 :=
  lower_trivial _ _

theorem upper_7_118 : Upper (oddPrimorial 7) 118 50 :=
  upper_step 6 17 118 50 0
    (by decide) prime_6 upper_6_118 lower_6_6

theorem upper_8_118 : Upper (oddPrimorial 8) 118 50 :=
  upper_step 7 19 118 50 0
    (by decide) prime_7 upper_7_118 lower_7_6

theorem upper_9_118 : Upper (oddPrimorial 9) 118 50 :=
  upper_step 8 23 118 50 0
    (by decide) prime_8 upper_8_118 lower_8_5

theorem upper_10_118 : Upper (oddPrimorial 10) 118 50 :=
  upper_step 9 29 118 50 0
    (by decide) prime_9 upper_9_118 lower_9_4

theorem upper_11_118 : Upper (oddPrimorial 11) 118 50 :=
  upper_step 10 31 118 50 0
    (by decide) prime_10 upper_10_118 lower_10_3

theorem upper_12_118 : Upper (oddPrimorial 12) 118 50 :=
  upper_step 11 37 118 50 0
    (by decide) prime_11 upper_11_118 lower_11_3

theorem upper_13_118 : Upper (oddPrimorial 13) 118 50 :=
  upper_step 12 41 118 50 0
    (by decide) prime_12 upper_12_118 lower_12_2

theorem upper_14_118 : Upper (oddPrimorial 14) 118 50 :=
  upper_step 13 43 118 50 0
    (by decide) prime_13 upper_13_118 lower_13_2

theorem upper_15_118 : Upper (oddPrimorial 15) 118 50 :=
  upper_step 14 47 118 50 0
    (by decide) prime_14 upper_14_118 lower_14_2

theorem upper_16_118 : Upper (oddPrimorial 16) 118 50 :=
  upper_step 15 53 118 50 0
    (by decide) prime_15 upper_15_118 lower_15_2

theorem upper_17_118 : Upper (oddPrimorial 17) 118 50 :=
  upper_step 16 59 118 50 0
    (by decide) prime_16 upper_16_118 lower_16_2

theorem upper_18_118 : Upper (oddPrimorial 18) 118 50 :=
  upper_step 17 61 118 50 0
    (by decide) prime_17 upper_17_118 lower_17_1

theorem upper_19_118 : Upper (oddPrimorial 19) 118 50 :=
  upper_step 18 67 118 50 0
    (by decide) prime_18 upper_18_118 lower_18_1

theorem upper_20_118 : Upper (oddPrimorial 20) 118 50 :=
  upper_step 19 71 118 50 0
    (by decide) prime_19 upper_19_118 lower_19_1

theorem upper_21_118 : Upper (oddPrimorial 21) 118 50 :=
  upper_step 20 73 118 50 0
    (by decide) prime_20 upper_20_118 lower_20_1

theorem upper_22_118 : Upper (oddPrimorial 22) 118 50 :=
  upper_step 21 79 118 50 0
    (by decide) prime_21 upper_21_118 lower_21_1

theorem upper_23_118 : Upper (oddPrimorial 23) 118 50 :=
  upper_step 22 83 118 50 0
    (by decide) prime_22 upper_22_118 lower_22_1

theorem upper_24_118 : Upper (oddPrimorial 24) 118 50 :=
  upper_step 23 89 118 50 0
    (by decide) prime_23 upper_23_118 lower_23_1

theorem upper_25_118 : Upper (oddPrimorial 25) 118 50 :=
  upper_step 24 97 118 50 0
    (by decide) prime_24 upper_24_118 lower_24_1

theorem upper_26_118 : Upper (oddPrimorial 26) 118 50 :=
  upper_step 25 101 118 50 0
    (by decide) prime_25 upper_25_118 lower_25_1

theorem upper_27_118 : Upper (oddPrimorial 27) 118 50 :=
  upper_step 26 103 118 50 0
    (by decide) prime_26 upper_26_118 lower_26_1

theorem upper_28_118 : Upper (oddPrimorial 28) 118 50 :=
  upper_step 27 107 118 50 0
    (by decide) prime_27 upper_27_118 lower_27_1

theorem upper_29_118 : Upper (oddPrimorial 29) 118 50 :=
  upper_step 28 109 118 50 0
    (by decide) prime_28 upper_28_118 lower_28_1

theorem upper_30_118 : Upper (oddPrimorial 30) 118 50 :=
  upper_step 29 113 118 50 0
    (by decide) prime_29 upper_29_118 lower_29_1

theorem upper_76_118 : Upper (oddPrimorial 76) 118 50 :=
  upper_divisor_mono (oddPrimorial_dvd (show 30 ≤ 76 by decide)) upper_30_118

theorem lower_77_45831 : Lower (oddPrimorial 77) 45831 5494 :=
  lower_step 76 389 45831 5544 50
    (by decide) prime_76 lower_76_45831 upper_76_118

theorem upper_6_116 : Upper (oddPrimorial 6) 116 50 :=
  upper_base 116 50 wheel_upper_116

theorem upper_7_116 : Upper (oddPrimorial 7) 116 50 :=
  upper_step 6 17 116 50 0
    (by decide) prime_6 upper_6_116 lower_6_6

theorem upper_8_116 : Upper (oddPrimorial 8) 116 50 :=
  upper_step 7 19 116 50 0
    (by decide) prime_7 upper_7_116 lower_7_6

theorem upper_9_116 : Upper (oddPrimorial 9) 116 50 :=
  upper_step 8 23 116 50 0
    (by decide) prime_8 upper_8_116 lower_8_5

theorem upper_10_116 : Upper (oddPrimorial 10) 116 50 :=
  upper_step 9 29 116 50 0
    (by decide) prime_9 upper_9_116 lower_9_4

theorem upper_11_116 : Upper (oddPrimorial 11) 116 50 :=
  upper_step 10 31 116 50 0
    (by decide) prime_10 upper_10_116 lower_10_3

theorem upper_12_116 : Upper (oddPrimorial 12) 116 50 :=
  upper_step 11 37 116 50 0
    (by decide) prime_11 upper_11_116 lower_11_3

theorem upper_13_116 : Upper (oddPrimorial 13) 116 50 :=
  upper_step 12 41 116 50 0
    (by decide) prime_12 upper_12_116 lower_12_2

theorem upper_14_116 : Upper (oddPrimorial 14) 116 50 :=
  upper_step 13 43 116 50 0
    (by decide) prime_13 upper_13_116 lower_13_2

theorem upper_15_116 : Upper (oddPrimorial 15) 116 50 :=
  upper_step 14 47 116 50 0
    (by decide) prime_14 upper_14_116 lower_14_2

theorem upper_16_116 : Upper (oddPrimorial 16) 116 50 :=
  upper_step 15 53 116 50 0
    (by decide) prime_15 upper_15_116 lower_15_2

theorem lower_16_1 : Lower (oddPrimorial 16) 1 0 :=
  lower_trivial _ _

theorem upper_17_116 : Upper (oddPrimorial 17) 116 50 :=
  upper_step 16 59 116 50 0
    (by decide) prime_16 upper_16_116 lower_16_1

theorem upper_18_116 : Upper (oddPrimorial 18) 116 50 :=
  upper_step 17 61 116 50 0
    (by decide) prime_17 upper_17_116 lower_17_1

theorem upper_19_116 : Upper (oddPrimorial 19) 116 50 :=
  upper_step 18 67 116 50 0
    (by decide) prime_18 upper_18_116 lower_18_1

theorem upper_20_116 : Upper (oddPrimorial 20) 116 50 :=
  upper_step 19 71 116 50 0
    (by decide) prime_19 upper_19_116 lower_19_1

theorem upper_21_116 : Upper (oddPrimorial 21) 116 50 :=
  upper_step 20 73 116 50 0
    (by decide) prime_20 upper_20_116 lower_20_1

theorem upper_22_116 : Upper (oddPrimorial 22) 116 50 :=
  upper_step 21 79 116 50 0
    (by decide) prime_21 upper_21_116 lower_21_1

theorem upper_23_116 : Upper (oddPrimorial 23) 116 50 :=
  upper_step 22 83 116 50 0
    (by decide) prime_22 upper_22_116 lower_22_1

theorem upper_24_116 : Upper (oddPrimorial 24) 116 50 :=
  upper_step 23 89 116 50 0
    (by decide) prime_23 upper_23_116 lower_23_1

theorem upper_25_116 : Upper (oddPrimorial 25) 116 50 :=
  upper_step 24 97 116 50 0
    (by decide) prime_24 upper_24_116 lower_24_1

theorem upper_26_116 : Upper (oddPrimorial 26) 116 50 :=
  upper_step 25 101 116 50 0
    (by decide) prime_25 upper_25_116 lower_25_1

theorem upper_27_116 : Upper (oddPrimorial 27) 116 50 :=
  upper_step 26 103 116 50 0
    (by decide) prime_26 upper_26_116 lower_26_1

theorem upper_28_116 : Upper (oddPrimorial 28) 116 50 :=
  upper_step 27 107 116 50 0
    (by decide) prime_27 upper_27_116 lower_27_1

theorem upper_29_116 : Upper (oddPrimorial 29) 116 50 :=
  upper_step 28 109 116 50 0
    (by decide) prime_28 upper_28_116 lower_28_1

theorem upper_30_116 : Upper (oddPrimorial 30) 116 50 :=
  upper_step 29 113 116 50 0
    (by decide) prime_29 upper_29_116 lower_29_1

theorem upper_77_116 : Upper (oddPrimorial 77) 116 50 :=
  upper_divisor_mono (oddPrimorial_dvd (show 30 ≤ 77 by decide)) upper_30_116

theorem lower_78_45831 : Lower (oddPrimorial 78) 45831 5444 :=
  lower_step 77 397 45831 5494 50
    (by decide) prime_77 lower_77_45831 upper_77_116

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

theorem upper_28_115 : Upper (oddPrimorial 28) 115 50 :=
  upper_step 27 107 115 50 0
    (by decide) prime_27 upper_27_115 lower_27_1

theorem upper_29_115 : Upper (oddPrimorial 29) 115 50 :=
  upper_step 28 109 115 50 0
    (by decide) prime_28 upper_28_115 lower_28_1

theorem upper_30_115 : Upper (oddPrimorial 30) 115 50 :=
  upper_step 29 113 115 50 0
    (by decide) prime_29 upper_29_115 lower_29_1

theorem upper_78_115 : Upper (oddPrimorial 78) 115 50 :=
  upper_divisor_mono (oddPrimorial_dvd (show 30 ≤ 78 by decide)) upper_30_115

theorem lower_79_45831 : Lower (oddPrimorial 79) 45831 5394 :=
  lower_step 78 401 45831 5444 50
    (by decide) prime_78 lower_78_45831 upper_78_115

theorem upper_6_113 : Upper (oddPrimorial 6) 113 49 :=
  upper_base 113 49 wheel_upper_113

theorem upper_7_113 : Upper (oddPrimorial 7) 113 49 :=
  upper_step 6 17 113 49 0
    (by decide) prime_6 upper_6_113 lower_6_6

theorem lower_7_5 : Lower (oddPrimorial 7) 5 0 :=
  lower_trivial _ _

theorem upper_8_113 : Upper (oddPrimorial 8) 113 49 :=
  upper_step 7 19 113 49 0
    (by decide) prime_7 upper_7_113 lower_7_5

theorem lower_8_4 : Lower (oddPrimorial 8) 4 0 :=
  lower_trivial _ _

theorem upper_9_113 : Upper (oddPrimorial 9) 113 49 :=
  upper_step 8 23 113 49 0
    (by decide) prime_8 upper_8_113 lower_8_4

theorem upper_10_113 : Upper (oddPrimorial 10) 113 49 :=
  upper_step 9 29 113 49 0
    (by decide) prime_9 upper_9_113 lower_9_3

theorem upper_11_113 : Upper (oddPrimorial 11) 113 49 :=
  upper_step 10 31 113 49 0
    (by decide) prime_10 upper_10_113 lower_10_3

theorem upper_12_113 : Upper (oddPrimorial 12) 113 49 :=
  upper_step 11 37 113 49 0
    (by decide) prime_11 upper_11_113 lower_11_3

theorem upper_13_113 : Upper (oddPrimorial 13) 113 49 :=
  upper_step 12 41 113 49 0
    (by decide) prime_12 upper_12_113 lower_12_2

theorem upper_14_113 : Upper (oddPrimorial 14) 113 49 :=
  upper_step 13 43 113 49 0
    (by decide) prime_13 upper_13_113 lower_13_2

theorem upper_15_113 : Upper (oddPrimorial 15) 113 49 :=
  upper_step 14 47 113 49 0
    (by decide) prime_14 upper_14_113 lower_14_2

theorem upper_16_113 : Upper (oddPrimorial 16) 113 49 :=
  upper_step 15 53 113 49 0
    (by decide) prime_15 upper_15_113 lower_15_2

theorem upper_17_113 : Upper (oddPrimorial 17) 113 49 :=
  upper_step 16 59 113 49 0
    (by decide) prime_16 upper_16_113 lower_16_1

theorem upper_18_113 : Upper (oddPrimorial 18) 113 49 :=
  upper_step 17 61 113 49 0
    (by decide) prime_17 upper_17_113 lower_17_1

theorem upper_19_113 : Upper (oddPrimorial 19) 113 49 :=
  upper_step 18 67 113 49 0
    (by decide) prime_18 upper_18_113 lower_18_1

theorem upper_20_113 : Upper (oddPrimorial 20) 113 49 :=
  upper_step 19 71 113 49 0
    (by decide) prime_19 upper_19_113 lower_19_1

theorem upper_21_113 : Upper (oddPrimorial 21) 113 49 :=
  upper_step 20 73 113 49 0
    (by decide) prime_20 upper_20_113 lower_20_1

theorem upper_22_113 : Upper (oddPrimorial 22) 113 49 :=
  upper_step 21 79 113 49 0
    (by decide) prime_21 upper_21_113 lower_21_1

theorem upper_23_113 : Upper (oddPrimorial 23) 113 49 :=
  upper_step 22 83 113 49 0
    (by decide) prime_22 upper_22_113 lower_22_1

theorem upper_24_113 : Upper (oddPrimorial 24) 113 49 :=
  upper_step 23 89 113 49 0
    (by decide) prime_23 upper_23_113 lower_23_1

theorem upper_25_113 : Upper (oddPrimorial 25) 113 49 :=
  upper_step 24 97 113 49 0
    (by decide) prime_24 upper_24_113 lower_24_1

theorem upper_26_113 : Upper (oddPrimorial 26) 113 49 :=
  upper_step 25 101 113 49 0
    (by decide) prime_25 upper_25_113 lower_25_1

theorem upper_27_113 : Upper (oddPrimorial 27) 113 49 :=
  upper_step 26 103 113 49 0
    (by decide) prime_26 upper_26_113 lower_26_1

theorem upper_28_113 : Upper (oddPrimorial 28) 113 49 :=
  upper_step 27 107 113 49 0
    (by decide) prime_27 upper_27_113 lower_27_1

theorem upper_29_113 : Upper (oddPrimorial 29) 113 49 :=
  upper_step 28 109 113 49 0
    (by decide) prime_28 upper_28_113 lower_28_1

theorem upper_30_113 : Upper (oddPrimorial 30) 113 49 :=
  upper_step 29 113 113 49 0
    (by decide) prime_29 upper_29_113 lower_29_1

theorem upper_79_113 : Upper (oddPrimorial 79) 113 49 :=
  upper_divisor_mono (oddPrimorial_dvd (show 30 ≤ 79 by decide)) upper_30_113

theorem lower_80_45831 : Lower (oddPrimorial 80) 45831 5345 :=
  lower_step 79 409 45831 5394 49
    (by decide) prime_79 lower_79_45831 upper_79_113

theorem upper_6_110 : Upper (oddPrimorial 6) 110 48 :=
  upper_base 110 48 wheel_upper_110

theorem upper_7_110 : Upper (oddPrimorial 7) 110 48 :=
  upper_step 6 17 110 48 0
    (by decide) prime_6 upper_6_110 lower_6_6

theorem upper_8_110 : Upper (oddPrimorial 8) 110 48 :=
  upper_step 7 19 110 48 0
    (by decide) prime_7 upper_7_110 lower_7_5

theorem upper_9_110 : Upper (oddPrimorial 9) 110 48 :=
  upper_step 8 23 110 48 0
    (by decide) prime_8 upper_8_110 lower_8_4

theorem upper_10_110 : Upper (oddPrimorial 10) 110 48 :=
  upper_step 9 29 110 48 0
    (by decide) prime_9 upper_9_110 lower_9_3

theorem upper_11_110 : Upper (oddPrimorial 11) 110 48 :=
  upper_step 10 31 110 48 0
    (by decide) prime_10 upper_10_110 lower_10_3

theorem lower_11_2 : Lower (oddPrimorial 11) 2 0 :=
  lower_trivial _ _

theorem upper_12_110 : Upper (oddPrimorial 12) 110 48 :=
  upper_step 11 37 110 48 0
    (by decide) prime_11 upper_11_110 lower_11_2

theorem upper_13_110 : Upper (oddPrimorial 13) 110 48 :=
  upper_step 12 41 110 48 0
    (by decide) prime_12 upper_12_110 lower_12_2

theorem upper_14_110 : Upper (oddPrimorial 14) 110 48 :=
  upper_step 13 43 110 48 0
    (by decide) prime_13 upper_13_110 lower_13_2

theorem upper_15_110 : Upper (oddPrimorial 15) 110 48 :=
  upper_step 14 47 110 48 0
    (by decide) prime_14 upper_14_110 lower_14_2

theorem upper_16_110 : Upper (oddPrimorial 16) 110 48 :=
  upper_step 15 53 110 48 0
    (by decide) prime_15 upper_15_110 lower_15_2

theorem upper_17_110 : Upper (oddPrimorial 17) 110 48 :=
  upper_step 16 59 110 48 0
    (by decide) prime_16 upper_16_110 lower_16_1

theorem upper_18_110 : Upper (oddPrimorial 18) 110 48 :=
  upper_step 17 61 110 48 0
    (by decide) prime_17 upper_17_110 lower_17_1

theorem upper_19_110 : Upper (oddPrimorial 19) 110 48 :=
  upper_step 18 67 110 48 0
    (by decide) prime_18 upper_18_110 lower_18_1

theorem upper_20_110 : Upper (oddPrimorial 20) 110 48 :=
  upper_step 19 71 110 48 0
    (by decide) prime_19 upper_19_110 lower_19_1

theorem upper_21_110 : Upper (oddPrimorial 21) 110 48 :=
  upper_step 20 73 110 48 0
    (by decide) prime_20 upper_20_110 lower_20_1

theorem upper_22_110 : Upper (oddPrimorial 22) 110 48 :=
  upper_step 21 79 110 48 0
    (by decide) prime_21 upper_21_110 lower_21_1

theorem upper_23_110 : Upper (oddPrimorial 23) 110 48 :=
  upper_step 22 83 110 48 0
    (by decide) prime_22 upper_22_110 lower_22_1

theorem upper_24_110 : Upper (oddPrimorial 24) 110 48 :=
  upper_step 23 89 110 48 0
    (by decide) prime_23 upper_23_110 lower_23_1

theorem upper_25_110 : Upper (oddPrimorial 25) 110 48 :=
  upper_step 24 97 110 48 0
    (by decide) prime_24 upper_24_110 lower_24_1

theorem upper_26_110 : Upper (oddPrimorial 26) 110 48 :=
  upper_step 25 101 110 48 0
    (by decide) prime_25 upper_25_110 lower_25_1

theorem upper_27_110 : Upper (oddPrimorial 27) 110 48 :=
  upper_step 26 103 110 48 0
    (by decide) prime_26 upper_26_110 lower_26_1

theorem upper_28_110 : Upper (oddPrimorial 28) 110 48 :=
  upper_step 27 107 110 48 0
    (by decide) prime_27 upper_27_110 lower_27_1

theorem upper_29_110 : Upper (oddPrimorial 29) 110 48 :=
  upper_step 28 109 110 48 0
    (by decide) prime_28 upper_28_110 lower_28_1

theorem upper_80_110 : Upper (oddPrimorial 80) 110 48 :=
  upper_divisor_mono (oddPrimorial_dvd (show 29 ≤ 80 by decide)) upper_29_110

theorem lower_81_45831 : Lower (oddPrimorial 81) 45831 5297 :=
  lower_step 80 419 45831 5345 48
    (by decide) prime_80 lower_80_45831 upper_80_110

theorem upper_6_109 : Upper (oddPrimorial 6) 109 47 :=
  upper_base 109 47 wheel_upper_109

theorem upper_7_109 : Upper (oddPrimorial 7) 109 47 :=
  upper_step 6 17 109 47 0
    (by decide) prime_6 upper_6_109 lower_6_6

theorem upper_8_109 : Upper (oddPrimorial 8) 109 47 :=
  upper_step 7 19 109 47 0
    (by decide) prime_7 upper_7_109 lower_7_5

theorem upper_9_109 : Upper (oddPrimorial 9) 109 47 :=
  upper_step 8 23 109 47 0
    (by decide) prime_8 upper_8_109 lower_8_4

theorem upper_10_109 : Upper (oddPrimorial 10) 109 47 :=
  upper_step 9 29 109 47 0
    (by decide) prime_9 upper_9_109 lower_9_3

theorem upper_11_109 : Upper (oddPrimorial 11) 109 47 :=
  upper_step 10 31 109 47 0
    (by decide) prime_10 upper_10_109 lower_10_3

theorem upper_12_109 : Upper (oddPrimorial 12) 109 47 :=
  upper_step 11 37 109 47 0
    (by decide) prime_11 upper_11_109 lower_11_2

theorem upper_13_109 : Upper (oddPrimorial 13) 109 47 :=
  upper_step 12 41 109 47 0
    (by decide) prime_12 upper_12_109 lower_12_2

theorem upper_14_109 : Upper (oddPrimorial 14) 109 47 :=
  upper_step 13 43 109 47 0
    (by decide) prime_13 upper_13_109 lower_13_2

theorem upper_15_109 : Upper (oddPrimorial 15) 109 47 :=
  upper_step 14 47 109 47 0
    (by decide) prime_14 upper_14_109 lower_14_2

theorem upper_16_109 : Upper (oddPrimorial 16) 109 47 :=
  upper_step 15 53 109 47 0
    (by decide) prime_15 upper_15_109 lower_15_2

theorem upper_17_109 : Upper (oddPrimorial 17) 109 47 :=
  upper_step 16 59 109 47 0
    (by decide) prime_16 upper_16_109 lower_16_1

theorem upper_18_109 : Upper (oddPrimorial 18) 109 47 :=
  upper_step 17 61 109 47 0
    (by decide) prime_17 upper_17_109 lower_17_1

theorem upper_19_109 : Upper (oddPrimorial 19) 109 47 :=
  upper_step 18 67 109 47 0
    (by decide) prime_18 upper_18_109 lower_18_1

theorem upper_20_109 : Upper (oddPrimorial 20) 109 47 :=
  upper_step 19 71 109 47 0
    (by decide) prime_19 upper_19_109 lower_19_1

theorem upper_21_109 : Upper (oddPrimorial 21) 109 47 :=
  upper_step 20 73 109 47 0
    (by decide) prime_20 upper_20_109 lower_20_1

theorem upper_22_109 : Upper (oddPrimorial 22) 109 47 :=
  upper_step 21 79 109 47 0
    (by decide) prime_21 upper_21_109 lower_21_1

theorem upper_23_109 : Upper (oddPrimorial 23) 109 47 :=
  upper_step 22 83 109 47 0
    (by decide) prime_22 upper_22_109 lower_22_1

theorem upper_24_109 : Upper (oddPrimorial 24) 109 47 :=
  upper_step 23 89 109 47 0
    (by decide) prime_23 upper_23_109 lower_23_1

theorem upper_25_109 : Upper (oddPrimorial 25) 109 47 :=
  upper_step 24 97 109 47 0
    (by decide) prime_24 upper_24_109 lower_24_1

theorem upper_26_109 : Upper (oddPrimorial 26) 109 47 :=
  upper_step 25 101 109 47 0
    (by decide) prime_25 upper_25_109 lower_25_1

theorem upper_27_109 : Upper (oddPrimorial 27) 109 47 :=
  upper_step 26 103 109 47 0
    (by decide) prime_26 upper_26_109 lower_26_1

theorem upper_28_109 : Upper (oddPrimorial 28) 109 47 :=
  upper_step 27 107 109 47 0
    (by decide) prime_27 upper_27_109 lower_27_1

theorem upper_29_109 : Upper (oddPrimorial 29) 109 47 :=
  upper_step 28 109 109 47 0
    (by decide) prime_28 upper_28_109 lower_28_1

theorem upper_81_109 : Upper (oddPrimorial 81) 109 47 :=
  upper_divisor_mono (oddPrimorial_dvd (show 29 ≤ 81 by decide)) upper_29_109

theorem lower_82_45831 : Lower (oddPrimorial 82) 45831 5250 :=
  lower_step 81 421 45831 5297 47
    (by decide) prime_81 lower_81_45831 upper_81_109

theorem upper_6_107 : Upper (oddPrimorial 6) 107 46 :=
  upper_base 107 46 wheel_upper_107

theorem upper_7_107 : Upper (oddPrimorial 7) 107 46 :=
  upper_step 6 17 107 46 0
    (by decide) prime_6 upper_6_107 lower_6_6

theorem upper_8_107 : Upper (oddPrimorial 8) 107 46 :=
  upper_step 7 19 107 46 0
    (by decide) prime_7 upper_7_107 lower_7_5

theorem upper_9_107 : Upper (oddPrimorial 9) 107 46 :=
  upper_step 8 23 107 46 0
    (by decide) prime_8 upper_8_107 lower_8_4

theorem upper_10_107 : Upper (oddPrimorial 10) 107 46 :=
  upper_step 9 29 107 46 0
    (by decide) prime_9 upper_9_107 lower_9_3

theorem upper_11_107 : Upper (oddPrimorial 11) 107 46 :=
  upper_step 10 31 107 46 0
    (by decide) prime_10 upper_10_107 lower_10_3

theorem upper_12_107 : Upper (oddPrimorial 12) 107 46 :=
  upper_step 11 37 107 46 0
    (by decide) prime_11 upper_11_107 lower_11_2

theorem upper_13_107 : Upper (oddPrimorial 13) 107 46 :=
  upper_step 12 41 107 46 0
    (by decide) prime_12 upper_12_107 lower_12_2

theorem upper_14_107 : Upper (oddPrimorial 14) 107 46 :=
  upper_step 13 43 107 46 0
    (by decide) prime_13 upper_13_107 lower_13_2

theorem upper_15_107 : Upper (oddPrimorial 15) 107 46 :=
  upper_step 14 47 107 46 0
    (by decide) prime_14 upper_14_107 lower_14_2

theorem upper_16_107 : Upper (oddPrimorial 16) 107 46 :=
  upper_step 15 53 107 46 0
    (by decide) prime_15 upper_15_107 lower_15_2

theorem upper_17_107 : Upper (oddPrimorial 17) 107 46 :=
  upper_step 16 59 107 46 0
    (by decide) prime_16 upper_16_107 lower_16_1

theorem upper_18_107 : Upper (oddPrimorial 18) 107 46 :=
  upper_step 17 61 107 46 0
    (by decide) prime_17 upper_17_107 lower_17_1

theorem upper_19_107 : Upper (oddPrimorial 19) 107 46 :=
  upper_step 18 67 107 46 0
    (by decide) prime_18 upper_18_107 lower_18_1

theorem upper_20_107 : Upper (oddPrimorial 20) 107 46 :=
  upper_step 19 71 107 46 0
    (by decide) prime_19 upper_19_107 lower_19_1

theorem upper_21_107 : Upper (oddPrimorial 21) 107 46 :=
  upper_step 20 73 107 46 0
    (by decide) prime_20 upper_20_107 lower_20_1

theorem upper_22_107 : Upper (oddPrimorial 22) 107 46 :=
  upper_step 21 79 107 46 0
    (by decide) prime_21 upper_21_107 lower_21_1

theorem upper_23_107 : Upper (oddPrimorial 23) 107 46 :=
  upper_step 22 83 107 46 0
    (by decide) prime_22 upper_22_107 lower_22_1

theorem upper_24_107 : Upper (oddPrimorial 24) 107 46 :=
  upper_step 23 89 107 46 0
    (by decide) prime_23 upper_23_107 lower_23_1

theorem upper_25_107 : Upper (oddPrimorial 25) 107 46 :=
  upper_step 24 97 107 46 0
    (by decide) prime_24 upper_24_107 lower_24_1

theorem upper_26_107 : Upper (oddPrimorial 26) 107 46 :=
  upper_step 25 101 107 46 0
    (by decide) prime_25 upper_25_107 lower_25_1

theorem upper_27_107 : Upper (oddPrimorial 27) 107 46 :=
  upper_step 26 103 107 46 0
    (by decide) prime_26 upper_26_107 lower_26_1

theorem upper_28_107 : Upper (oddPrimorial 28) 107 46 :=
  upper_step 27 107 107 46 0
    (by decide) prime_27 upper_27_107 lower_27_1

theorem upper_82_107 : Upper (oddPrimorial 82) 107 46 :=
  upper_divisor_mono (oddPrimorial_dvd (show 28 ≤ 82 by decide)) upper_28_107

theorem lower_83_45831 : Lower (oddPrimorial 83) 45831 5204 :=
  lower_step 82 431 45831 5250 46
    (by decide) prime_82 lower_82_45831 upper_82_107

theorem upper_6_106 : Upper (oddPrimorial 6) 106 45 :=
  upper_base 106 45 wheel_upper_106

theorem upper_7_106 : Upper (oddPrimorial 7) 106 45 :=
  upper_step 6 17 106 45 0
    (by decide) prime_6 upper_6_106 lower_6_6

theorem upper_8_106 : Upper (oddPrimorial 8) 106 45 :=
  upper_step 7 19 106 45 0
    (by decide) prime_7 upper_7_106 lower_7_5

theorem upper_9_106 : Upper (oddPrimorial 9) 106 45 :=
  upper_step 8 23 106 45 0
    (by decide) prime_8 upper_8_106 lower_8_4

theorem upper_10_106 : Upper (oddPrimorial 10) 106 45 :=
  upper_step 9 29 106 45 0
    (by decide) prime_9 upper_9_106 lower_9_3

theorem upper_11_106 : Upper (oddPrimorial 11) 106 45 :=
  upper_step 10 31 106 45 0
    (by decide) prime_10 upper_10_106 lower_10_3

theorem upper_12_106 : Upper (oddPrimorial 12) 106 45 :=
  upper_step 11 37 106 45 0
    (by decide) prime_11 upper_11_106 lower_11_2

theorem upper_13_106 : Upper (oddPrimorial 13) 106 45 :=
  upper_step 12 41 106 45 0
    (by decide) prime_12 upper_12_106 lower_12_2

theorem upper_14_106 : Upper (oddPrimorial 14) 106 45 :=
  upper_step 13 43 106 45 0
    (by decide) prime_13 upper_13_106 lower_13_2

theorem upper_15_106 : Upper (oddPrimorial 15) 106 45 :=
  upper_step 14 47 106 45 0
    (by decide) prime_14 upper_14_106 lower_14_2

theorem upper_16_106 : Upper (oddPrimorial 16) 106 45 :=
  upper_step 15 53 106 45 0
    (by decide) prime_15 upper_15_106 lower_15_2

theorem upper_17_106 : Upper (oddPrimorial 17) 106 45 :=
  upper_step 16 59 106 45 0
    (by decide) prime_16 upper_16_106 lower_16_1

theorem upper_18_106 : Upper (oddPrimorial 18) 106 45 :=
  upper_step 17 61 106 45 0
    (by decide) prime_17 upper_17_106 lower_17_1

theorem upper_19_106 : Upper (oddPrimorial 19) 106 45 :=
  upper_step 18 67 106 45 0
    (by decide) prime_18 upper_18_106 lower_18_1

theorem upper_20_106 : Upper (oddPrimorial 20) 106 45 :=
  upper_step 19 71 106 45 0
    (by decide) prime_19 upper_19_106 lower_19_1

theorem upper_21_106 : Upper (oddPrimorial 21) 106 45 :=
  upper_step 20 73 106 45 0
    (by decide) prime_20 upper_20_106 lower_20_1

theorem upper_22_106 : Upper (oddPrimorial 22) 106 45 :=
  upper_step 21 79 106 45 0
    (by decide) prime_21 upper_21_106 lower_21_1

theorem upper_23_106 : Upper (oddPrimorial 23) 106 45 :=
  upper_step 22 83 106 45 0
    (by decide) prime_22 upper_22_106 lower_22_1

theorem upper_24_106 : Upper (oddPrimorial 24) 106 45 :=
  upper_step 23 89 106 45 0
    (by decide) prime_23 upper_23_106 lower_23_1

theorem upper_25_106 : Upper (oddPrimorial 25) 106 45 :=
  upper_step 24 97 106 45 0
    (by decide) prime_24 upper_24_106 lower_24_1

theorem upper_26_106 : Upper (oddPrimorial 26) 106 45 :=
  upper_step 25 101 106 45 0
    (by decide) prime_25 upper_25_106 lower_25_1

theorem upper_27_106 : Upper (oddPrimorial 27) 106 45 :=
  upper_step 26 103 106 45 0
    (by decide) prime_26 upper_26_106 lower_26_1

theorem upper_83_106 : Upper (oddPrimorial 83) 106 45 :=
  upper_divisor_mono (oddPrimorial_dvd (show 27 ≤ 83 by decide)) upper_27_106

theorem lower_84_45831 : Lower (oddPrimorial 84) 45831 5159 :=
  lower_step 83 433 45831 5204 45
    (by decide) prime_83 lower_83_45831 upper_83_106

theorem upper_6_105 : Upper (oddPrimorial 6) 105 44 :=
  upper_base 105 44 wheel_upper_105

theorem upper_7_105 : Upper (oddPrimorial 7) 105 44 :=
  upper_step 6 17 105 44 0
    (by decide) prime_6 upper_6_105 lower_6_6

theorem upper_8_105 : Upper (oddPrimorial 8) 105 44 :=
  upper_step 7 19 105 44 0
    (by decide) prime_7 upper_7_105 lower_7_5

theorem upper_9_105 : Upper (oddPrimorial 9) 105 44 :=
  upper_step 8 23 105 44 0
    (by decide) prime_8 upper_8_105 lower_8_4

theorem upper_10_105 : Upper (oddPrimorial 10) 105 44 :=
  upper_step 9 29 105 44 0
    (by decide) prime_9 upper_9_105 lower_9_3

theorem upper_11_105 : Upper (oddPrimorial 11) 105 44 :=
  upper_step 10 31 105 44 0
    (by decide) prime_10 upper_10_105 lower_10_3

theorem upper_12_105 : Upper (oddPrimorial 12) 105 44 :=
  upper_step 11 37 105 44 0
    (by decide) prime_11 upper_11_105 lower_11_2

theorem upper_13_105 : Upper (oddPrimorial 13) 105 44 :=
  upper_step 12 41 105 44 0
    (by decide) prime_12 upper_12_105 lower_12_2

end JacobsthalH335
