import H335.Sieve10


namespace JacobsthalH335
open JacobsthalFormal

theorem upper_10_88 : Upper (oddPrimorial 10) 88 38 :=
  upper_step 9 29 88 38 0
    (by decide) prime_9 upper_9_88 lower_9_3

theorem upper_11_88 : Upper (oddPrimorial 11) 88 38 :=
  upper_step 10 31 88 38 0
    (by decide) prime_10 upper_10_88 lower_10_2

theorem upper_12_88 : Upper (oddPrimorial 12) 88 38 :=
  upper_step 11 37 88 38 0
    (by decide) prime_11 upper_11_88 lower_11_2

theorem upper_13_88 : Upper (oddPrimorial 13) 88 38 :=
  upper_step 12 41 88 38 0
    (by decide) prime_12 upper_12_88 lower_12_2

theorem upper_14_88 : Upper (oddPrimorial 14) 88 38 :=
  upper_step 13 43 88 38 0
    (by decide) prime_13 upper_13_88 lower_13_2

theorem upper_15_88 : Upper (oddPrimorial 15) 88 38 :=
  upper_step 14 47 88 38 0
    (by decide) prime_14 upper_14_88 lower_14_1

theorem upper_16_88 : Upper (oddPrimorial 16) 88 38 :=
  upper_step 15 53 88 38 0
    (by decide) prime_15 upper_15_88 lower_15_1

theorem upper_17_88 : Upper (oddPrimorial 17) 88 38 :=
  upper_step 16 59 88 38 0
    (by decide) prime_16 upper_16_88 lower_16_1

theorem upper_18_88 : Upper (oddPrimorial 18) 88 38 :=
  upper_step 17 61 88 38 0
    (by decide) prime_17 upper_17_88 lower_17_1

theorem upper_19_88 : Upper (oddPrimorial 19) 88 38 :=
  upper_step 18 67 88 38 0
    (by decide) prime_18 upper_18_88 lower_18_1

theorem upper_20_88 : Upper (oddPrimorial 20) 88 38 :=
  upper_step 19 71 88 38 0
    (by decide) prime_19 upper_19_88 lower_19_1

theorem upper_21_88 : Upper (oddPrimorial 21) 88 38 :=
  upper_step 20 73 88 38 0
    (by decide) prime_20 upper_20_88 lower_20_1

theorem upper_22_88 : Upper (oddPrimorial 22) 88 38 :=
  upper_step 21 79 88 38 0
    (by decide) prime_21 upper_21_88 lower_21_1

theorem upper_23_88 : Upper (oddPrimorial 23) 88 38 :=
  upper_step 22 83 88 38 0
    (by decide) prime_22 upper_22_88 lower_22_1

theorem upper_97_88 : Upper (oddPrimorial 97) 88 38 :=
  upper_divisor_mono (oddPrimorial_dvd (show 23 ≤ 97 by decide)) upper_23_88

theorem lower_98_45831 : Lower (oddPrimorial 98) 45831 4572 :=
  lower_step 97 521 45831 4610 38
    (by decide) prime_97 lower_97_45831 upper_97_88

theorem upper_98_88 : Upper (oddPrimorial 98) 88 38 :=
  upper_divisor_mono (oddPrimorial_dvd (show 23 ≤ 98 by decide)) upper_23_88

theorem lower_99_45831 : Lower (oddPrimorial 99) 45831 4534 :=
  lower_step 98 523 45831 4572 38
    (by decide) prime_98 lower_98_45831 upper_98_88

theorem upper_6_85 : Upper (oddPrimorial 6) 85 37 :=
  upper_base 85 37 wheel_upper_85

theorem upper_7_85 : Upper (oddPrimorial 7) 85 37 :=
  upper_step 6 17 85 37 0
    (by decide) prime_6 upper_6_85 lower_6_5

theorem upper_8_85 : Upper (oddPrimorial 8) 85 37 :=
  upper_step 7 19 85 37 0
    (by decide) prime_7 upper_7_85 lower_7_4

theorem upper_9_85 : Upper (oddPrimorial 9) 85 37 :=
  upper_step 8 23 85 37 0
    (by decide) prime_8 upper_8_85 lower_8_3

theorem lower_9_2 : Lower (oddPrimorial 9) 2 0 :=
  lower_trivial _ _

theorem upper_10_85 : Upper (oddPrimorial 10) 85 37 :=
  upper_step 9 29 85 37 0
    (by decide) prime_9 upper_9_85 lower_9_2

theorem upper_11_85 : Upper (oddPrimorial 11) 85 37 :=
  upper_step 10 31 85 37 0
    (by decide) prime_10 upper_10_85 lower_10_2

theorem upper_12_85 : Upper (oddPrimorial 12) 85 37 :=
  upper_step 11 37 85 37 0
    (by decide) prime_11 upper_11_85 lower_11_2

theorem upper_13_85 : Upper (oddPrimorial 13) 85 37 :=
  upper_step 12 41 85 37 0
    (by decide) prime_12 upper_12_85 lower_12_2

theorem lower_13_1 : Lower (oddPrimorial 13) 1 0 :=
  lower_trivial _ _

theorem upper_14_85 : Upper (oddPrimorial 14) 85 37 :=
  upper_step 13 43 85 37 0
    (by decide) prime_13 upper_13_85 lower_13_1

theorem upper_15_85 : Upper (oddPrimorial 15) 85 37 :=
  upper_step 14 47 85 37 0
    (by decide) prime_14 upper_14_85 lower_14_1

theorem upper_16_85 : Upper (oddPrimorial 16) 85 37 :=
  upper_step 15 53 85 37 0
    (by decide) prime_15 upper_15_85 lower_15_1

theorem upper_17_85 : Upper (oddPrimorial 17) 85 37 :=
  upper_step 16 59 85 37 0
    (by decide) prime_16 upper_16_85 lower_16_1

theorem upper_18_85 : Upper (oddPrimorial 18) 85 37 :=
  upper_step 17 61 85 37 0
    (by decide) prime_17 upper_17_85 lower_17_1

theorem upper_19_85 : Upper (oddPrimorial 19) 85 37 :=
  upper_step 18 67 85 37 0
    (by decide) prime_18 upper_18_85 lower_18_1

theorem upper_20_85 : Upper (oddPrimorial 20) 85 37 :=
  upper_step 19 71 85 37 0
    (by decide) prime_19 upper_19_85 lower_19_1

theorem upper_21_85 : Upper (oddPrimorial 21) 85 37 :=
  upper_step 20 73 85 37 0
    (by decide) prime_20 upper_20_85 lower_20_1

theorem upper_22_85 : Upper (oddPrimorial 22) 85 37 :=
  upper_step 21 79 85 37 0
    (by decide) prime_21 upper_21_85 lower_21_1

theorem upper_23_85 : Upper (oddPrimorial 23) 85 37 :=
  upper_step 22 83 85 37 0
    (by decide) prime_22 upper_22_85 lower_22_1

theorem upper_99_85 : Upper (oddPrimorial 99) 85 37 :=
  upper_divisor_mono (oddPrimorial_dvd (show 23 ≤ 99 by decide)) upper_23_85

theorem lower_100_45831 : Lower (oddPrimorial 100) 45831 4497 :=
  lower_step 99 541 45831 4534 37
    (by decide) prime_99 lower_99_45831 upper_99_85

theorem upper_6_84 : Upper (oddPrimorial 6) 84 36 :=
  upper_base 84 36 wheel_upper_84

theorem lower_6_4 : Lower (oddPrimorial 6) 4 0 :=
  lower_trivial _ _

theorem upper_7_84 : Upper (oddPrimorial 7) 84 36 :=
  upper_step 6 17 84 36 0
    (by decide) prime_6 upper_6_84 lower_6_4

theorem upper_8_84 : Upper (oddPrimorial 8) 84 36 :=
  upper_step 7 19 84 36 0
    (by decide) prime_7 upper_7_84 lower_7_4

theorem upper_9_84 : Upper (oddPrimorial 9) 84 36 :=
  upper_step 8 23 84 36 0
    (by decide) prime_8 upper_8_84 lower_8_3

theorem upper_10_84 : Upper (oddPrimorial 10) 84 36 :=
  upper_step 9 29 84 36 0
    (by decide) prime_9 upper_9_84 lower_9_2

theorem upper_11_84 : Upper (oddPrimorial 11) 84 36 :=
  upper_step 10 31 84 36 0
    (by decide) prime_10 upper_10_84 lower_10_2

theorem upper_12_84 : Upper (oddPrimorial 12) 84 36 :=
  upper_step 11 37 84 36 0
    (by decide) prime_11 upper_11_84 lower_11_2

theorem upper_13_84 : Upper (oddPrimorial 13) 84 36 :=
  upper_step 12 41 84 36 0
    (by decide) prime_12 upper_12_84 lower_12_2

theorem upper_14_84 : Upper (oddPrimorial 14) 84 36 :=
  upper_step 13 43 84 36 0
    (by decide) prime_13 upper_13_84 lower_13_1

theorem upper_15_84 : Upper (oddPrimorial 15) 84 36 :=
  upper_step 14 47 84 36 0
    (by decide) prime_14 upper_14_84 lower_14_1

theorem upper_16_84 : Upper (oddPrimorial 16) 84 36 :=
  upper_step 15 53 84 36 0
    (by decide) prime_15 upper_15_84 lower_15_1

theorem upper_17_84 : Upper (oddPrimorial 17) 84 36 :=
  upper_step 16 59 84 36 0
    (by decide) prime_16 upper_16_84 lower_16_1

theorem upper_18_84 : Upper (oddPrimorial 18) 84 36 :=
  upper_step 17 61 84 36 0
    (by decide) prime_17 upper_17_84 lower_17_1

theorem upper_19_84 : Upper (oddPrimorial 19) 84 36 :=
  upper_step 18 67 84 36 0
    (by decide) prime_18 upper_18_84 lower_18_1

theorem upper_20_84 : Upper (oddPrimorial 20) 84 36 :=
  upper_step 19 71 84 36 0
    (by decide) prime_19 upper_19_84 lower_19_1

theorem upper_21_84 : Upper (oddPrimorial 21) 84 36 :=
  upper_step 20 73 84 36 0
    (by decide) prime_20 upper_20_84 lower_20_1

theorem upper_22_84 : Upper (oddPrimorial 22) 84 36 :=
  upper_step 21 79 84 36 0
    (by decide) prime_21 upper_21_84 lower_21_1

theorem upper_23_84 : Upper (oddPrimorial 23) 84 36 :=
  upper_step 22 83 84 36 0
    (by decide) prime_22 upper_22_84 lower_22_1

theorem upper_100_84 : Upper (oddPrimorial 100) 84 36 :=
  upper_divisor_mono (oddPrimorial_dvd (show 23 ≤ 100 by decide)) upper_23_84

theorem lower_101_45831 : Lower (oddPrimorial 101) 45831 4461 :=
  lower_step 100 547 45831 4497 36
    (by decide) prime_100 lower_100_45831 upper_100_84

theorem upper_6_83 : Upper (oddPrimorial 6) 83 36 :=
  upper_base 83 36 wheel_upper_83

theorem upper_7_83 : Upper (oddPrimorial 7) 83 36 :=
  upper_step 6 17 83 36 0
    (by decide) prime_6 upper_6_83 lower_6_4

theorem upper_8_83 : Upper (oddPrimorial 8) 83 36 :=
  upper_step 7 19 83 36 0
    (by decide) prime_7 upper_7_83 lower_7_4

theorem upper_9_83 : Upper (oddPrimorial 9) 83 36 :=
  upper_step 8 23 83 36 0
    (by decide) prime_8 upper_8_83 lower_8_3

theorem upper_10_83 : Upper (oddPrimorial 10) 83 36 :=
  upper_step 9 29 83 36 0
    (by decide) prime_9 upper_9_83 lower_9_2

theorem upper_11_83 : Upper (oddPrimorial 11) 83 36 :=
  upper_step 10 31 83 36 0
    (by decide) prime_10 upper_10_83 lower_10_2

theorem upper_12_83 : Upper (oddPrimorial 12) 83 36 :=
  upper_step 11 37 83 36 0
    (by decide) prime_11 upper_11_83 lower_11_2

theorem upper_13_83 : Upper (oddPrimorial 13) 83 36 :=
  upper_step 12 41 83 36 0
    (by decide) prime_12 upper_12_83 lower_12_2

theorem upper_14_83 : Upper (oddPrimorial 14) 83 36 :=
  upper_step 13 43 83 36 0
    (by decide) prime_13 upper_13_83 lower_13_1

theorem upper_15_83 : Upper (oddPrimorial 15) 83 36 :=
  upper_step 14 47 83 36 0
    (by decide) prime_14 upper_14_83 lower_14_1

theorem upper_16_83 : Upper (oddPrimorial 16) 83 36 :=
  upper_step 15 53 83 36 0
    (by decide) prime_15 upper_15_83 lower_15_1

theorem upper_17_83 : Upper (oddPrimorial 17) 83 36 :=
  upper_step 16 59 83 36 0
    (by decide) prime_16 upper_16_83 lower_16_1

theorem upper_18_83 : Upper (oddPrimorial 18) 83 36 :=
  upper_step 17 61 83 36 0
    (by decide) prime_17 upper_17_83 lower_17_1

theorem upper_19_83 : Upper (oddPrimorial 19) 83 36 :=
  upper_step 18 67 83 36 0
    (by decide) prime_18 upper_18_83 lower_18_1

theorem upper_20_83 : Upper (oddPrimorial 20) 83 36 :=
  upper_step 19 71 83 36 0
    (by decide) prime_19 upper_19_83 lower_19_1

theorem upper_21_83 : Upper (oddPrimorial 21) 83 36 :=
  upper_step 20 73 83 36 0
    (by decide) prime_20 upper_20_83 lower_20_1

theorem upper_22_83 : Upper (oddPrimorial 22) 83 36 :=
  upper_step 21 79 83 36 0
    (by decide) prime_21 upper_21_83 lower_21_1

theorem upper_23_83 : Upper (oddPrimorial 23) 83 36 :=
  upper_step 22 83 83 36 0
    (by decide) prime_22 upper_22_83 lower_22_1

theorem upper_101_83 : Upper (oddPrimorial 101) 83 36 :=
  upper_divisor_mono (oddPrimorial_dvd (show 23 ≤ 101 by decide)) upper_23_83

theorem lower_102_45831 : Lower (oddPrimorial 102) 45831 4425 :=
  lower_step 101 557 45831 4461 36
    (by decide) prime_101 lower_101_45831 upper_101_83

theorem upper_6_82 : Upper (oddPrimorial 6) 82 36 :=
  upper_base 82 36 wheel_upper_82

theorem upper_7_82 : Upper (oddPrimorial 7) 82 36 :=
  upper_step 6 17 82 36 0
    (by decide) prime_6 upper_6_82 lower_6_4

theorem upper_8_82 : Upper (oddPrimorial 8) 82 36 :=
  upper_step 7 19 82 36 0
    (by decide) prime_7 upper_7_82 lower_7_4

theorem upper_9_82 : Upper (oddPrimorial 9) 82 36 :=
  upper_step 8 23 82 36 0
    (by decide) prime_8 upper_8_82 lower_8_3

theorem upper_10_82 : Upper (oddPrimorial 10) 82 36 :=
  upper_step 9 29 82 36 0
    (by decide) prime_9 upper_9_82 lower_9_2

theorem upper_11_82 : Upper (oddPrimorial 11) 82 36 :=
  upper_step 10 31 82 36 0
    (by decide) prime_10 upper_10_82 lower_10_2

theorem upper_12_82 : Upper (oddPrimorial 12) 82 36 :=
  upper_step 11 37 82 36 0
    (by decide) prime_11 upper_11_82 lower_11_2

theorem upper_13_82 : Upper (oddPrimorial 13) 82 36 :=
  upper_step 12 41 82 36 0
    (by decide) prime_12 upper_12_82 lower_12_2

theorem upper_14_82 : Upper (oddPrimorial 14) 82 36 :=
  upper_step 13 43 82 36 0
    (by decide) prime_13 upper_13_82 lower_13_1

theorem upper_15_82 : Upper (oddPrimorial 15) 82 36 :=
  upper_step 14 47 82 36 0
    (by decide) prime_14 upper_14_82 lower_14_1

theorem upper_16_82 : Upper (oddPrimorial 16) 82 36 :=
  upper_step 15 53 82 36 0
    (by decide) prime_15 upper_15_82 lower_15_1

theorem upper_17_82 : Upper (oddPrimorial 17) 82 36 :=
  upper_step 16 59 82 36 0
    (by decide) prime_16 upper_16_82 lower_16_1

theorem upper_18_82 : Upper (oddPrimorial 18) 82 36 :=
  upper_step 17 61 82 36 0
    (by decide) prime_17 upper_17_82 lower_17_1

theorem upper_19_82 : Upper (oddPrimorial 19) 82 36 :=
  upper_step 18 67 82 36 0
    (by decide) prime_18 upper_18_82 lower_18_1

theorem upper_20_82 : Upper (oddPrimorial 20) 82 36 :=
  upper_step 19 71 82 36 0
    (by decide) prime_19 upper_19_82 lower_19_1

theorem upper_21_82 : Upper (oddPrimorial 21) 82 36 :=
  upper_step 20 73 82 36 0
    (by decide) prime_20 upper_20_82 lower_20_1

theorem upper_22_82 : Upper (oddPrimorial 22) 82 36 :=
  upper_step 21 79 82 36 0
    (by decide) prime_21 upper_21_82 lower_21_1

theorem upper_102_82 : Upper (oddPrimorial 102) 82 36 :=
  upper_divisor_mono (oddPrimorial_dvd (show 22 ≤ 102 by decide)) upper_22_82

theorem lower_103_45831 : Lower (oddPrimorial 103) 45831 4389 :=
  lower_step 102 563 45831 4425 36
    (by decide) prime_102 lower_102_45831 upper_102_82

theorem upper_6_81 : Upper (oddPrimorial 6) 81 35 :=
  upper_base 81 35 wheel_upper_81

theorem upper_7_81 : Upper (oddPrimorial 7) 81 35 :=
  upper_step 6 17 81 35 0
    (by decide) prime_6 upper_6_81 lower_6_4

theorem upper_8_81 : Upper (oddPrimorial 8) 81 35 :=
  upper_step 7 19 81 35 0
    (by decide) prime_7 upper_7_81 lower_7_4

theorem upper_9_81 : Upper (oddPrimorial 9) 81 35 :=
  upper_step 8 23 81 35 0
    (by decide) prime_8 upper_8_81 lower_8_3

theorem upper_10_81 : Upper (oddPrimorial 10) 81 35 :=
  upper_step 9 29 81 35 0
    (by decide) prime_9 upper_9_81 lower_9_2

theorem upper_11_81 : Upper (oddPrimorial 11) 81 35 :=
  upper_step 10 31 81 35 0
    (by decide) prime_10 upper_10_81 lower_10_2

theorem upper_12_81 : Upper (oddPrimorial 12) 81 35 :=
  upper_step 11 37 81 35 0
    (by decide) prime_11 upper_11_81 lower_11_2

theorem lower_12_1 : Lower (oddPrimorial 12) 1 0 :=
  lower_trivial _ _

theorem upper_13_81 : Upper (oddPrimorial 13) 81 35 :=
  upper_step 12 41 81 35 0
    (by decide) prime_12 upper_12_81 lower_12_1

theorem upper_14_81 : Upper (oddPrimorial 14) 81 35 :=
  upper_step 13 43 81 35 0
    (by decide) prime_13 upper_13_81 lower_13_1

theorem upper_15_81 : Upper (oddPrimorial 15) 81 35 :=
  upper_step 14 47 81 35 0
    (by decide) prime_14 upper_14_81 lower_14_1

theorem upper_16_81 : Upper (oddPrimorial 16) 81 35 :=
  upper_step 15 53 81 35 0
    (by decide) prime_15 upper_15_81 lower_15_1

theorem upper_17_81 : Upper (oddPrimorial 17) 81 35 :=
  upper_step 16 59 81 35 0
    (by decide) prime_16 upper_16_81 lower_16_1

theorem upper_18_81 : Upper (oddPrimorial 18) 81 35 :=
  upper_step 17 61 81 35 0
    (by decide) prime_17 upper_17_81 lower_17_1

theorem upper_19_81 : Upper (oddPrimorial 19) 81 35 :=
  upper_step 18 67 81 35 0
    (by decide) prime_18 upper_18_81 lower_18_1

theorem upper_20_81 : Upper (oddPrimorial 20) 81 35 :=
  upper_step 19 71 81 35 0
    (by decide) prime_19 upper_19_81 lower_19_1

theorem upper_21_81 : Upper (oddPrimorial 21) 81 35 :=
  upper_step 20 73 81 35 0
    (by decide) prime_20 upper_20_81 lower_20_1

theorem upper_22_81 : Upper (oddPrimorial 22) 81 35 :=
  upper_step 21 79 81 35 0
    (by decide) prime_21 upper_21_81 lower_21_1

theorem upper_103_81 : Upper (oddPrimorial 103) 81 35 :=
  upper_divisor_mono (oddPrimorial_dvd (show 22 ≤ 103 by decide)) upper_22_81

theorem lower_104_45831 : Lower (oddPrimorial 104) 45831 4354 :=
  lower_step 103 569 45831 4389 35
    (by decide) prime_103 lower_103_45831 upper_103_81

theorem upper_104_81 : Upper (oddPrimorial 104) 81 35 :=
  upper_divisor_mono (oddPrimorial_dvd (show 22 ≤ 104 by decide)) upper_22_81

theorem lower_105_45831 : Lower (oddPrimorial 105) 45831 4319 :=
  lower_step 104 571 45831 4354 35
    (by decide) prime_104 lower_104_45831 upper_104_81

theorem upper_6_80 : Upper (oddPrimorial 6) 80 35 :=
  upper_base 80 35 wheel_upper_80

theorem upper_7_80 : Upper (oddPrimorial 7) 80 35 :=
  upper_step 6 17 80 35 0
    (by decide) prime_6 upper_6_80 lower_6_4

theorem upper_8_80 : Upper (oddPrimorial 8) 80 35 :=
  upper_step 7 19 80 35 0
    (by decide) prime_7 upper_7_80 lower_7_4

theorem upper_9_80 : Upper (oddPrimorial 9) 80 35 :=
  upper_step 8 23 80 35 0
    (by decide) prime_8 upper_8_80 lower_8_3

theorem upper_10_80 : Upper (oddPrimorial 10) 80 35 :=
  upper_step 9 29 80 35 0
    (by decide) prime_9 upper_9_80 lower_9_2

theorem upper_11_80 : Upper (oddPrimorial 11) 80 35 :=
  upper_step 10 31 80 35 0
    (by decide) prime_10 upper_10_80 lower_10_2

theorem upper_12_80 : Upper (oddPrimorial 12) 80 35 :=
  upper_step 11 37 80 35 0
    (by decide) prime_11 upper_11_80 lower_11_2

theorem upper_13_80 : Upper (oddPrimorial 13) 80 35 :=
  upper_step 12 41 80 35 0
    (by decide) prime_12 upper_12_80 lower_12_1

theorem upper_14_80 : Upper (oddPrimorial 14) 80 35 :=
  upper_step 13 43 80 35 0
    (by decide) prime_13 upper_13_80 lower_13_1

theorem upper_15_80 : Upper (oddPrimorial 15) 80 35 :=
  upper_step 14 47 80 35 0
    (by decide) prime_14 upper_14_80 lower_14_1

theorem upper_16_80 : Upper (oddPrimorial 16) 80 35 :=
  upper_step 15 53 80 35 0
    (by decide) prime_15 upper_15_80 lower_15_1

theorem upper_17_80 : Upper (oddPrimorial 17) 80 35 :=
  upper_step 16 59 80 35 0
    (by decide) prime_16 upper_16_80 lower_16_1

theorem upper_18_80 : Upper (oddPrimorial 18) 80 35 :=
  upper_step 17 61 80 35 0
    (by decide) prime_17 upper_17_80 lower_17_1

theorem upper_19_80 : Upper (oddPrimorial 19) 80 35 :=
  upper_step 18 67 80 35 0
    (by decide) prime_18 upper_18_80 lower_18_1

theorem upper_20_80 : Upper (oddPrimorial 20) 80 35 :=
  upper_step 19 71 80 35 0
    (by decide) prime_19 upper_19_80 lower_19_1

theorem upper_21_80 : Upper (oddPrimorial 21) 80 35 :=
  upper_step 20 73 80 35 0
    (by decide) prime_20 upper_20_80 lower_20_1

theorem upper_22_80 : Upper (oddPrimorial 22) 80 35 :=
  upper_step 21 79 80 35 0
    (by decide) prime_21 upper_21_80 lower_21_1

theorem upper_105_80 : Upper (oddPrimorial 105) 80 35 :=
  upper_divisor_mono (oddPrimorial_dvd (show 22 ≤ 105 by decide)) upper_22_80

theorem lower_106_45831 : Lower (oddPrimorial 106) 45831 4284 :=
  lower_step 105 577 45831 4319 35
    (by decide) prime_105 lower_105_45831 upper_105_80

theorem upper_6_79 : Upper (oddPrimorial 6) 79 34 :=
  upper_base 79 34 wheel_upper_79

theorem upper_7_79 : Upper (oddPrimorial 7) 79 34 :=
  upper_step 6 17 79 34 0
    (by decide) prime_6 upper_6_79 lower_6_4

theorem upper_8_79 : Upper (oddPrimorial 8) 79 34 :=
  upper_step 7 19 79 34 0
    (by decide) prime_7 upper_7_79 lower_7_4

theorem upper_9_79 : Upper (oddPrimorial 9) 79 34 :=
  upper_step 8 23 79 34 0
    (by decide) prime_8 upper_8_79 lower_8_3

theorem upper_10_79 : Upper (oddPrimorial 10) 79 34 :=
  upper_step 9 29 79 34 0
    (by decide) prime_9 upper_9_79 lower_9_2

theorem upper_11_79 : Upper (oddPrimorial 11) 79 34 :=
  upper_step 10 31 79 34 0
    (by decide) prime_10 upper_10_79 lower_10_2

theorem upper_12_79 : Upper (oddPrimorial 12) 79 34 :=
  upper_step 11 37 79 34 0
    (by decide) prime_11 upper_11_79 lower_11_2

theorem upper_13_79 : Upper (oddPrimorial 13) 79 34 :=
  upper_step 12 41 79 34 0
    (by decide) prime_12 upper_12_79 lower_12_1

theorem upper_14_79 : Upper (oddPrimorial 14) 79 34 :=
  upper_step 13 43 79 34 0
    (by decide) prime_13 upper_13_79 lower_13_1

theorem upper_15_79 : Upper (oddPrimorial 15) 79 34 :=
  upper_step 14 47 79 34 0
    (by decide) prime_14 upper_14_79 lower_14_1

theorem upper_16_79 : Upper (oddPrimorial 16) 79 34 :=
  upper_step 15 53 79 34 0
    (by decide) prime_15 upper_15_79 lower_15_1

theorem upper_17_79 : Upper (oddPrimorial 17) 79 34 :=
  upper_step 16 59 79 34 0
    (by decide) prime_16 upper_16_79 lower_16_1

theorem upper_18_79 : Upper (oddPrimorial 18) 79 34 :=
  upper_step 17 61 79 34 0
    (by decide) prime_17 upper_17_79 lower_17_1

theorem upper_19_79 : Upper (oddPrimorial 19) 79 34 :=
  upper_step 18 67 79 34 0
    (by decide) prime_18 upper_18_79 lower_18_1

theorem upper_20_79 : Upper (oddPrimorial 20) 79 34 :=
  upper_step 19 71 79 34 0
    (by decide) prime_19 upper_19_79 lower_19_1

theorem upper_21_79 : Upper (oddPrimorial 21) 79 34 :=
  upper_step 20 73 79 34 0
    (by decide) prime_20 upper_20_79 lower_20_1

theorem upper_22_79 : Upper (oddPrimorial 22) 79 34 :=
  upper_step 21 79 79 34 0
    (by decide) prime_21 upper_21_79 lower_21_1

theorem upper_106_79 : Upper (oddPrimorial 106) 79 34 :=
  upper_divisor_mono (oddPrimorial_dvd (show 22 ≤ 106 by decide)) upper_22_79

theorem lower_107_45831 : Lower (oddPrimorial 107) 45831 4250 :=
  lower_step 106 587 45831 4284 34
    (by decide) prime_106 lower_106_45831 upper_106_79

theorem upper_6_78 : Upper (oddPrimorial 6) 78 33 :=
  upper_base 78 33 wheel_upper_78

theorem upper_7_78 : Upper (oddPrimorial 7) 78 33 :=
  upper_step 6 17 78 33 0
    (by decide) prime_6 upper_6_78 lower_6_4

theorem upper_8_78 : Upper (oddPrimorial 8) 78 33 :=
  upper_step 7 19 78 33 0
    (by decide) prime_7 upper_7_78 lower_7_4

theorem upper_9_78 : Upper (oddPrimorial 9) 78 33 :=
  upper_step 8 23 78 33 0
    (by decide) prime_8 upper_8_78 lower_8_3

theorem upper_10_78 : Upper (oddPrimorial 10) 78 33 :=
  upper_step 9 29 78 33 0
    (by decide) prime_9 upper_9_78 lower_9_2

theorem upper_11_78 : Upper (oddPrimorial 11) 78 33 :=
  upper_step 10 31 78 33 0
    (by decide) prime_10 upper_10_78 lower_10_2

theorem upper_12_78 : Upper (oddPrimorial 12) 78 33 :=
  upper_step 11 37 78 33 0
    (by decide) prime_11 upper_11_78 lower_11_2

theorem upper_13_78 : Upper (oddPrimorial 13) 78 33 :=
  upper_step 12 41 78 33 0
    (by decide) prime_12 upper_12_78 lower_12_1

theorem upper_14_78 : Upper (oddPrimorial 14) 78 33 :=
  upper_step 13 43 78 33 0
    (by decide) prime_13 upper_13_78 lower_13_1

theorem upper_15_78 : Upper (oddPrimorial 15) 78 33 :=
  upper_step 14 47 78 33 0
    (by decide) prime_14 upper_14_78 lower_14_1

theorem upper_16_78 : Upper (oddPrimorial 16) 78 33 :=
  upper_step 15 53 78 33 0
    (by decide) prime_15 upper_15_78 lower_15_1

theorem upper_17_78 : Upper (oddPrimorial 17) 78 33 :=
  upper_step 16 59 78 33 0
    (by decide) prime_16 upper_16_78 lower_16_1

theorem upper_18_78 : Upper (oddPrimorial 18) 78 33 :=
  upper_step 17 61 78 33 0
    (by decide) prime_17 upper_17_78 lower_17_1

theorem upper_19_78 : Upper (oddPrimorial 19) 78 33 :=
  upper_step 18 67 78 33 0
    (by decide) prime_18 upper_18_78 lower_18_1

theorem upper_20_78 : Upper (oddPrimorial 20) 78 33 :=
  upper_step 19 71 78 33 0
    (by decide) prime_19 upper_19_78 lower_19_1

theorem upper_21_78 : Upper (oddPrimorial 21) 78 33 :=
  upper_step 20 73 78 33 0
    (by decide) prime_20 upper_20_78 lower_20_1

theorem upper_107_78 : Upper (oddPrimorial 107) 78 33 :=
  upper_divisor_mono (oddPrimorial_dvd (show 21 ≤ 107 by decide)) upper_21_78

theorem lower_108_45831 : Lower (oddPrimorial 108) 45831 4217 :=
  lower_step 107 593 45831 4250 33
    (by decide) prime_107 lower_107_45831 upper_107_78

theorem upper_6_77 : Upper (oddPrimorial 6) 77 33 :=
  upper_base 77 33 wheel_upper_77

theorem upper_7_77 : Upper (oddPrimorial 7) 77 33 :=
  upper_step 6 17 77 33 0
    (by decide) prime_6 upper_6_77 lower_6_4

theorem upper_8_77 : Upper (oddPrimorial 8) 77 33 :=
  upper_step 7 19 77 33 0
    (by decide) prime_7 upper_7_77 lower_7_4

theorem upper_9_77 : Upper (oddPrimorial 9) 77 33 :=
  upper_step 8 23 77 33 0
    (by decide) prime_8 upper_8_77 lower_8_3

theorem upper_10_77 : Upper (oddPrimorial 10) 77 33 :=
  upper_step 9 29 77 33 0
    (by decide) prime_9 upper_9_77 lower_9_2

theorem upper_11_77 : Upper (oddPrimorial 11) 77 33 :=
  upper_step 10 31 77 33 0
    (by decide) prime_10 upper_10_77 lower_10_2

theorem upper_12_77 : Upper (oddPrimorial 12) 77 33 :=
  upper_step 11 37 77 33 0
    (by decide) prime_11 upper_11_77 lower_11_2

theorem upper_13_77 : Upper (oddPrimorial 13) 77 33 :=
  upper_step 12 41 77 33 0
    (by decide) prime_12 upper_12_77 lower_12_1

theorem upper_14_77 : Upper (oddPrimorial 14) 77 33 :=
  upper_step 13 43 77 33 0
    (by decide) prime_13 upper_13_77 lower_13_1

theorem upper_15_77 : Upper (oddPrimorial 15) 77 33 :=
  upper_step 14 47 77 33 0
    (by decide) prime_14 upper_14_77 lower_14_1

theorem upper_16_77 : Upper (oddPrimorial 16) 77 33 :=
  upper_step 15 53 77 33 0
    (by decide) prime_15 upper_15_77 lower_15_1

theorem upper_17_77 : Upper (oddPrimorial 17) 77 33 :=
  upper_step 16 59 77 33 0
    (by decide) prime_16 upper_16_77 lower_16_1

theorem upper_18_77 : Upper (oddPrimorial 18) 77 33 :=
  upper_step 17 61 77 33 0
    (by decide) prime_17 upper_17_77 lower_17_1

theorem upper_19_77 : Upper (oddPrimorial 19) 77 33 :=
  upper_step 18 67 77 33 0
    (by decide) prime_18 upper_18_77 lower_18_1

theorem upper_20_77 : Upper (oddPrimorial 20) 77 33 :=
  upper_step 19 71 77 33 0
    (by decide) prime_19 upper_19_77 lower_19_1

theorem upper_21_77 : Upper (oddPrimorial 21) 77 33 :=
  upper_step 20 73 77 33 0
    (by decide) prime_20 upper_20_77 lower_20_1

theorem upper_108_77 : Upper (oddPrimorial 108) 77 33 :=
  upper_divisor_mono (oddPrimorial_dvd (show 21 ≤ 108 by decide)) upper_21_77

theorem lower_109_45831 : Lower (oddPrimorial 109) 45831 4184 :=
  lower_step 108 599 45831 4217 33
    (by decide) prime_108 lower_108_45831 upper_108_77

theorem upper_109_77 : Upper (oddPrimorial 109) 77 33 :=
  upper_divisor_mono (oddPrimorial_dvd (show 21 ≤ 109 by decide)) upper_21_77

theorem lower_110_45831 : Lower (oddPrimorial 110) 45831 4151 :=
  lower_step 109 601 45831 4184 33
    (by decide) prime_109 lower_109_45831 upper_109_77

theorem upper_6_76 : Upper (oddPrimorial 6) 76 33 :=
  upper_base 76 33 wheel_upper_76

theorem upper_7_76 : Upper (oddPrimorial 7) 76 33 :=
  upper_step 6 17 76 33 0
    (by decide) prime_6 upper_6_76 lower_6_4

theorem upper_8_76 : Upper (oddPrimorial 8) 76 33 :=
  upper_step 7 19 76 33 0
    (by decide) prime_7 upper_7_76 lower_7_4

theorem upper_9_76 : Upper (oddPrimorial 9) 76 33 :=
  upper_step 8 23 76 33 0
    (by decide) prime_8 upper_8_76 lower_8_3

theorem upper_10_76 : Upper (oddPrimorial 10) 76 33 :=
  upper_step 9 29 76 33 0
    (by decide) prime_9 upper_9_76 lower_9_2

theorem upper_11_76 : Upper (oddPrimorial 11) 76 33 :=
  upper_step 10 31 76 33 0
    (by decide) prime_10 upper_10_76 lower_10_2

theorem upper_12_76 : Upper (oddPrimorial 12) 76 33 :=
  upper_step 11 37 76 33 0
    (by decide) prime_11 upper_11_76 lower_11_2

theorem upper_13_76 : Upper (oddPrimorial 13) 76 33 :=
  upper_step 12 41 76 33 0
    (by decide) prime_12 upper_12_76 lower_12_1

theorem upper_14_76 : Upper (oddPrimorial 14) 76 33 :=
  upper_step 13 43 76 33 0
    (by decide) prime_13 upper_13_76 lower_13_1

theorem upper_15_76 : Upper (oddPrimorial 15) 76 33 :=
  upper_step 14 47 76 33 0
    (by decide) prime_14 upper_14_76 lower_14_1

theorem upper_16_76 : Upper (oddPrimorial 16) 76 33 :=
  upper_step 15 53 76 33 0
    (by decide) prime_15 upper_15_76 lower_15_1

theorem upper_17_76 : Upper (oddPrimorial 17) 76 33 :=
  upper_step 16 59 76 33 0
    (by decide) prime_16 upper_16_76 lower_16_1

theorem upper_18_76 : Upper (oddPrimorial 18) 76 33 :=
  upper_step 17 61 76 33 0
    (by decide) prime_17 upper_17_76 lower_17_1

theorem upper_19_76 : Upper (oddPrimorial 19) 76 33 :=
  upper_step 18 67 76 33 0
    (by decide) prime_18 upper_18_76 lower_18_1

theorem upper_20_76 : Upper (oddPrimorial 20) 76 33 :=
  upper_step 19 71 76 33 0
    (by decide) prime_19 upper_19_76 lower_19_1

theorem upper_21_76 : Upper (oddPrimorial 21) 76 33 :=
  upper_step 20 73 76 33 0
    (by decide) prime_20 upper_20_76 lower_20_1

theorem upper_110_76 : Upper (oddPrimorial 110) 76 33 :=
  upper_divisor_mono (oddPrimorial_dvd (show 21 ≤ 110 by decide)) upper_21_76

theorem lower_111_45831 : Lower (oddPrimorial 111) 45831 4118 :=
  lower_step 110 607 45831 4151 33
    (by decide) prime_110 lower_110_45831 upper_110_76

theorem upper_6_75 : Upper (oddPrimorial 6) 75 32 :=
  upper_base 75 32 wheel_upper_75

theorem upper_7_75 : Upper (oddPrimorial 7) 75 32 :=
  upper_step 6 17 75 32 0
    (by decide) prime_6 upper_6_75 lower_6_4

theorem lower_7_3 : Lower (oddPrimorial 7) 3 0 :=
  lower_trivial _ _

theorem upper_8_75 : Upper (oddPrimorial 8) 75 32 :=
  upper_step 7 19 75 32 0
    (by decide) prime_7 upper_7_75 lower_7_3

theorem upper_9_75 : Upper (oddPrimorial 9) 75 32 :=
  upper_step 8 23 75 32 0
    (by decide) prime_8 upper_8_75 lower_8_3

theorem upper_10_75 : Upper (oddPrimorial 10) 75 32 :=
  upper_step 9 29 75 32 0
    (by decide) prime_9 upper_9_75 lower_9_2

theorem upper_11_75 : Upper (oddPrimorial 11) 75 32 :=
  upper_step 10 31 75 32 0
    (by decide) prime_10 upper_10_75 lower_10_2

theorem upper_12_75 : Upper (oddPrimorial 12) 75 32 :=
  upper_step 11 37 75 32 0
    (by decide) prime_11 upper_11_75 lower_11_2

theorem upper_13_75 : Upper (oddPrimorial 13) 75 32 :=
  upper_step 12 41 75 32 0
    (by decide) prime_12 upper_12_75 lower_12_1

theorem upper_14_75 : Upper (oddPrimorial 14) 75 32 :=
  upper_step 13 43 75 32 0
    (by decide) prime_13 upper_13_75 lower_13_1

theorem upper_15_75 : Upper (oddPrimorial 15) 75 32 :=
  upper_step 14 47 75 32 0
    (by decide) prime_14 upper_14_75 lower_14_1

theorem upper_16_75 : Upper (oddPrimorial 16) 75 32 :=
  upper_step 15 53 75 32 0
    (by decide) prime_15 upper_15_75 lower_15_1

theorem upper_17_75 : Upper (oddPrimorial 17) 75 32 :=
  upper_step 16 59 75 32 0
    (by decide) prime_16 upper_16_75 lower_16_1

theorem upper_18_75 : Upper (oddPrimorial 18) 75 32 :=
  upper_step 17 61 75 32 0
    (by decide) prime_17 upper_17_75 lower_17_1

theorem upper_19_75 : Upper (oddPrimorial 19) 75 32 :=
  upper_step 18 67 75 32 0
    (by decide) prime_18 upper_18_75 lower_18_1

theorem upper_20_75 : Upper (oddPrimorial 20) 75 32 :=
  upper_step 19 71 75 32 0
    (by decide) prime_19 upper_19_75 lower_19_1

theorem upper_21_75 : Upper (oddPrimorial 21) 75 32 :=
  upper_step 20 73 75 32 0
    (by decide) prime_20 upper_20_75 lower_20_1

theorem upper_111_75 : Upper (oddPrimorial 111) 75 32 :=
  upper_divisor_mono (oddPrimorial_dvd (show 21 ≤ 111 by decide)) upper_21_75

theorem lower_112_45831 : Lower (oddPrimorial 112) 45831 4086 :=
  lower_step 111 613 45831 4118 32
    (by decide) prime_111 lower_111_45831 upper_111_75

theorem upper_112_75 : Upper (oddPrimorial 112) 75 32 :=
  upper_divisor_mono (oddPrimorial_dvd (show 21 ≤ 112 by decide)) upper_21_75

theorem lower_113_45831 : Lower (oddPrimorial 113) 45831 4054 :=
  lower_step 112 617 45831 4086 32
    (by decide) prime_112 lower_112_45831 upper_112_75

theorem upper_113_75 : Upper (oddPrimorial 113) 75 32 :=
  upper_divisor_mono (oddPrimorial_dvd (show 21 ≤ 113 by decide)) upper_21_75

theorem lower_114_45831 : Lower (oddPrimorial 114) 45831 4022 :=
  lower_step 113 619 45831 4054 32
    (by decide) prime_113 lower_113_45831 upper_113_75

theorem upper_6_73 : Upper (oddPrimorial 6) 73 31 :=
  upper_base 73 31 wheel_upper_73

theorem upper_7_73 : Upper (oddPrimorial 7) 73 31 :=
  upper_step 6 17 73 31 0
    (by decide) prime_6 upper_6_73 lower_6_4

theorem upper_8_73 : Upper (oddPrimorial 8) 73 31 :=
  upper_step 7 19 73 31 0
    (by decide) prime_7 upper_7_73 lower_7_3

theorem upper_9_73 : Upper (oddPrimorial 9) 73 31 :=
  upper_step 8 23 73 31 0
    (by decide) prime_8 upper_8_73 lower_8_3

theorem upper_10_73 : Upper (oddPrimorial 10) 73 31 :=
  upper_step 9 29 73 31 0
    (by decide) prime_9 upper_9_73 lower_9_2

theorem upper_11_73 : Upper (oddPrimorial 11) 73 31 :=
  upper_step 10 31 73 31 0
    (by decide) prime_10 upper_10_73 lower_10_2

theorem lower_11_1 : Lower (oddPrimorial 11) 1 0 :=
  lower_trivial _ _

theorem upper_12_73 : Upper (oddPrimorial 12) 73 31 :=
  upper_step 11 37 73 31 0
    (by decide) prime_11 upper_11_73 lower_11_1

theorem upper_13_73 : Upper (oddPrimorial 13) 73 31 :=
  upper_step 12 41 73 31 0
    (by decide) prime_12 upper_12_73 lower_12_1

theorem upper_14_73 : Upper (oddPrimorial 14) 73 31 :=
  upper_step 13 43 73 31 0
    (by decide) prime_13 upper_13_73 lower_13_1

theorem upper_15_73 : Upper (oddPrimorial 15) 73 31 :=
  upper_step 14 47 73 31 0
    (by decide) prime_14 upper_14_73 lower_14_1

end JacobsthalH335
