import H612.Sieve0_0
import H612.Sieve0_1
import H612.Sieve0_2
import H612.Sieve0_3


namespace JacobsthalH612
open JacobsthalFormal

theorem lower_4_114 : Lower (oddPrimorial 4) 114 50 :=
  lower_base 114 2 wheel_lower_9

theorem lower_5_114 : Lower (oddPrimorial 5) 114 43 :=
  lower_step 4 11 114 50 7
    (by decide) prime_4 lower_4_114 upper_4_11

theorem lower_6_114 : Lower (oddPrimorial 6) 114 37 :=
  lower_step 5 13 114 43 6
    (by decide) prime_5 lower_5_114 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_9)

theorem lower_7_114 : Lower (oddPrimorial 7) 114 32 :=
  lower_step 6 17 114 37 5
    (by decide) prime_6 lower_6_114 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_7)

theorem lower_8_114 : Lower (oddPrimorial 8) 114 28 :=
  lower_step 7 19 114 32 4
    (by decide) prime_7 lower_7_114 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_6)

theorem lower_9_114 : Lower (oddPrimorial 9) 114 24 :=
  lower_step 8 23 114 28 4
    (by decide) prime_8 lower_8_114 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_5)

theorem lower_10_114 : Lower (oddPrimorial 10) 114 21 :=
  lower_step 9 29 114 24 3
    (by decide) prime_9 lower_9_114 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_4)

theorem lower_11_114 : Lower (oddPrimorial 11) 114 18 :=
  lower_step 10 31 114 21 3
    (by decide) prime_10 lower_10_114 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 10 by decide)) upper_4_4)

theorem upper_4_114 : Upper (oddPrimorial 4) 114 54 :=
  upper_base 114 6 wheel_upper_9

theorem upper_5_114 : Upper (oddPrimorial 5) 114 52 :=
  upper_step 4 11 114 54 2
    (by decide) prime_4 upper_4_114 lower_4_10

theorem upper_6_114 : Upper (oddPrimorial 6) 114 51 :=
  upper_step 5 13 114 52 1
    (by decide) prime_5 upper_5_114 lower_5_8

theorem upper_7_114 : Upper (oddPrimorial 7) 114 51 :=
  upper_step 6 17 114 51 0
    (by decide) prime_6 upper_6_114 (lower_trivial (oddPrimorial 6) 6)

theorem upper_8_114 : Upper (oddPrimorial 8) 114 51 :=
  upper_step 7 19 114 51 0
    (by decide) prime_7 upper_7_114 (lower_trivial (oddPrimorial 7) 6)

theorem upper_9_114 : Upper (oddPrimorial 9) 114 51 :=
  upper_step 8 23 114 51 0
    (by decide) prime_8 upper_8_114 (lower_trivial (oddPrimorial 8) 4)

theorem upper_10_114 : Upper (oddPrimorial 10) 114 51 :=
  upper_step 9 29 114 51 0
    (by decide) prime_9 upper_9_114 (lower_trivial (oddPrimorial 9) 3)

theorem upper_11_114 : Upper (oddPrimorial 11) 114 51 :=
  upper_step 10 31 114 51 0
    (by decide) prime_10 upper_10_114 (lower_trivial (oddPrimorial 10) 3)

theorem upper_12_114 : Upper (oddPrimorial 12) 114 51 :=
  upper_step 11 37 114 51 0
    (by decide) prime_11 upper_11_114 (lower_trivial (oddPrimorial 11) 3)

theorem upper_13_114 : Upper (oddPrimorial 13) 114 51 :=
  upper_step 12 41 114 51 0
    (by decide) prime_12 upper_12_114 (lower_trivial (oddPrimorial 12) 2)

theorem upper_14_114 : Upper (oddPrimorial 14) 114 51 :=
  upper_step 13 43 114 51 0
    (by decide) prime_13 upper_13_114 (lower_trivial (oddPrimorial 13) 2)

theorem upper_15_114 : Upper (oddPrimorial 15) 114 51 :=
  upper_step 14 47 114 51 0
    (by decide) prime_14 upper_14_114 (lower_trivial (oddPrimorial 14) 2)

theorem upper_16_114 : Upper (oddPrimorial 16) 114 51 :=
  upper_step 15 53 114 51 0
    (by decide) prime_15 upper_15_114 (lower_trivial (oddPrimorial 15) 2)

theorem upper_17_114 : Upper (oddPrimorial 17) 114 51 :=
  upper_step 16 59 114 51 0
    (by decide) prime_16 upper_16_114 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_114 : Upper (oddPrimorial 18) 114 51 :=
  upper_step 17 61 114 51 0
    (by decide) prime_17 upper_17_114 (lower_trivial (oddPrimorial 17) 1)

theorem upper_19_114 : Upper (oddPrimorial 19) 114 51 :=
  upper_step 18 67 114 51 0
    (by decide) prime_18 upper_18_114 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_114 : Upper (oddPrimorial 20) 114 51 :=
  upper_step 19 71 114 51 0
    (by decide) prime_19 upper_19_114 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_114 : Upper (oddPrimorial 21) 114 51 :=
  upper_step 20 73 114 51 0
    (by decide) prime_20 upper_20_114 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_114 : Upper (oddPrimorial 22) 114 51 :=
  upper_step 21 79 114 51 0
    (by decide) prime_21 upper_21_114 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_114 : Upper (oddPrimorial 23) 114 51 :=
  upper_step 22 83 114 51 0
    (by decide) prime_22 upper_22_114 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_114 : Upper (oddPrimorial 24) 114 51 :=
  upper_step 23 89 114 51 0
    (by decide) prime_23 upper_23_114 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_114 : Upper (oddPrimorial 25) 114 51 :=
  upper_step 24 97 114 51 0
    (by decide) prime_24 upper_24_114 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_114 : Upper (oddPrimorial 26) 114 51 :=
  upper_step 25 101 114 51 0
    (by decide) prime_25 upper_25_114 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_114 : Upper (oddPrimorial 27) 114 51 :=
  upper_step 26 103 114 51 0
    (by decide) prime_26 upper_26_114 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_114 : Upper (oddPrimorial 28) 114 51 :=
  upper_step 27 107 114 51 0
    (by decide) prime_27 upper_27_114 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_114 : Upper (oddPrimorial 29) 114 51 :=
  upper_step 28 109 114 51 0
    (by decide) prime_28 upper_28_114 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_114 : Upper (oddPrimorial 30) 114 51 :=
  upper_step 29 113 114 51 0
    (by decide) prime_29 upper_29_114 (lower_trivial (oddPrimorial 29) 1)

theorem lower_4_102 : Lower (oddPrimorial 4) 102 46 :=
  lower_base 102 46 wheel_lower_102

theorem lower_5_102 : Lower (oddPrimorial 5) 102 40 :=
  lower_step 4 11 102 46 6
    (by decide) prime_4 lower_4_102 upper_4_10

theorem lower_6_102 : Lower (oddPrimorial 6) 102 35 :=
  lower_step 5 13 102 40 5
    (by decide) prime_5 lower_5_102 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_8)

theorem lower_7_102 : Lower (oddPrimorial 7) 102 31 :=
  lower_step 6 17 102 35 4
    (by decide) prime_6 lower_6_102 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_6)

theorem lower_8_102 : Lower (oddPrimorial 8) 102 27 :=
  lower_step 7 19 102 31 4
    (by decide) prime_7 lower_7_102 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_6)

theorem lower_9_102 : Lower (oddPrimorial 9) 102 23 :=
  lower_step 8 23 102 27 4
    (by decide) prime_8 lower_8_102 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_5)

theorem lower_10_102 : Lower (oddPrimorial 10) 102 20 :=
  lower_step 9 29 102 23 3
    (by decide) prime_9 lower_9_102 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_4)

theorem lower_11_102 : Lower (oddPrimorial 11) 102 17 :=
  lower_step 10 31 102 20 3
    (by decide) prime_10 lower_10_102 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 10 by decide)) upper_4_4)

theorem lower_12_102 : Lower (oddPrimorial 12) 102 15 :=
  lower_step 11 37 102 17 2
    (by decide) prime_11 lower_11_102 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 11 by decide)) upper_4_3)

theorem upper_4_102 : Upper (oddPrimorial 4) 102 48 :=
  upper_base 102 48 wheel_upper_102

theorem upper_5_102 : Upper (oddPrimorial 5) 102 46 :=
  upper_step 4 11 102 48 2
    (by decide) prime_4 upper_4_102 lower_4_9

theorem upper_6_102 : Upper (oddPrimorial 6) 102 45 :=
  upper_step 5 13 102 46 1
    (by decide) prime_5 upper_5_102 lower_5_7

theorem upper_7_102 : Upper (oddPrimorial 7) 102 45 :=
  upper_step 6 17 102 45 0
    (by decide) prime_6 upper_6_102 (lower_trivial (oddPrimorial 6) 6)

theorem upper_8_102 : Upper (oddPrimorial 8) 102 45 :=
  upper_step 7 19 102 45 0
    (by decide) prime_7 upper_7_102 (lower_trivial (oddPrimorial 7) 5)

theorem upper_9_102 : Upper (oddPrimorial 9) 102 45 :=
  upper_step 8 23 102 45 0
    (by decide) prime_8 upper_8_102 (lower_trivial (oddPrimorial 8) 4)

theorem upper_10_102 : Upper (oddPrimorial 10) 102 45 :=
  upper_step 9 29 102 45 0
    (by decide) prime_9 upper_9_102 (lower_trivial (oddPrimorial 9) 3)

theorem upper_11_102 : Upper (oddPrimorial 11) 102 45 :=
  upper_step 10 31 102 45 0
    (by decide) prime_10 upper_10_102 (lower_trivial (oddPrimorial 10) 3)

theorem upper_12_102 : Upper (oddPrimorial 12) 102 45 :=
  upper_step 11 37 102 45 0
    (by decide) prime_11 upper_11_102 (lower_trivial (oddPrimorial 11) 2)

theorem upper_13_102 : Upper (oddPrimorial 13) 102 45 :=
  upper_step 12 41 102 45 0
    (by decide) prime_12 upper_12_102 (lower_trivial (oddPrimorial 12) 2)

theorem upper_14_102 : Upper (oddPrimorial 14) 102 45 :=
  upper_step 13 43 102 45 0
    (by decide) prime_13 upper_13_102 (lower_trivial (oddPrimorial 13) 2)

theorem upper_15_102 : Upper (oddPrimorial 15) 102 45 :=
  upper_step 14 47 102 45 0
    (by decide) prime_14 upper_14_102 (lower_trivial (oddPrimorial 14) 2)

theorem upper_16_102 : Upper (oddPrimorial 16) 102 45 :=
  upper_step 15 53 102 45 0
    (by decide) prime_15 upper_15_102 (lower_trivial (oddPrimorial 15) 1)

theorem upper_17_102 : Upper (oddPrimorial 17) 102 45 :=
  upper_step 16 59 102 45 0
    (by decide) prime_16 upper_16_102 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_102 : Upper (oddPrimorial 18) 102 45 :=
  upper_step 17 61 102 45 0
    (by decide) prime_17 upper_17_102 (lower_trivial (oddPrimorial 17) 1)

theorem upper_19_102 : Upper (oddPrimorial 19) 102 45 :=
  upper_step 18 67 102 45 0
    (by decide) prime_18 upper_18_102 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_102 : Upper (oddPrimorial 20) 102 45 :=
  upper_step 19 71 102 45 0
    (by decide) prime_19 upper_19_102 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_102 : Upper (oddPrimorial 21) 102 45 :=
  upper_step 20 73 102 45 0
    (by decide) prime_20 upper_20_102 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_102 : Upper (oddPrimorial 22) 102 45 :=
  upper_step 21 79 102 45 0
    (by decide) prime_21 upper_21_102 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_102 : Upper (oddPrimorial 23) 102 45 :=
  upper_step 22 83 102 45 0
    (by decide) prime_22 upper_22_102 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_102 : Upper (oddPrimorial 24) 102 45 :=
  upper_step 23 89 102 45 0
    (by decide) prime_23 upper_23_102 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_102 : Upper (oddPrimorial 25) 102 45 :=
  upper_step 24 97 102 45 0
    (by decide) prime_24 upper_24_102 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_102 : Upper (oddPrimorial 26) 102 45 :=
  upper_step 25 101 102 45 0
    (by decide) prime_25 upper_25_102 (lower_trivial (oddPrimorial 25) 1)

theorem lower_4_107 : Lower (oddPrimorial 4) 107 48 :=
  lower_base 107 0 wheel_lower_2

theorem lower_5_107 : Lower (oddPrimorial 5) 107 42 :=
  lower_step 4 11 107 48 6
    (by decide) prime_4 lower_4_107 upper_4_10

theorem lower_6_107 : Lower (oddPrimorial 6) 107 36 :=
  lower_step 5 13 107 42 6
    (by decide) prime_5 lower_5_107 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_9)

theorem lower_7_107 : Lower (oddPrimorial 7) 107 31 :=
  lower_step 6 17 107 36 5
    (by decide) prime_6 lower_6_107 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_7)

theorem lower_8_107 : Lower (oddPrimorial 8) 107 27 :=
  lower_step 7 19 107 31 4
    (by decide) prime_7 lower_7_107 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_6)

theorem lower_9_107 : Lower (oddPrimorial 9) 107 23 :=
  lower_step 8 23 107 27 4
    (by decide) prime_8 lower_8_107 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_5)

theorem lower_10_107 : Lower (oddPrimorial 10) 107 20 :=
  lower_step 9 29 107 23 3
    (by decide) prime_9 lower_9_107 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_4)

theorem upper_4_107 : Upper (oddPrimorial 4) 107 50 :=
  upper_base 107 2 wheel_upper_2

theorem upper_5_107 : Upper (oddPrimorial 5) 107 48 :=
  upper_step 4 11 107 50 2
    (by decide) prime_4 upper_4_107 lower_4_9

theorem upper_6_107 : Upper (oddPrimorial 6) 107 47 :=
  upper_step 5 13 107 48 1
    (by decide) prime_5 upper_5_107 lower_5_8

theorem upper_7_107 : Upper (oddPrimorial 7) 107 47 :=
  upper_step 6 17 107 47 0
    (by decide) prime_6 upper_6_107 (lower_trivial (oddPrimorial 6) 6)

theorem upper_8_107 : Upper (oddPrimorial 8) 107 47 :=
  upper_step 7 19 107 47 0
    (by decide) prime_7 upper_7_107 (lower_trivial (oddPrimorial 7) 5)

theorem upper_9_107 : Upper (oddPrimorial 9) 107 47 :=
  upper_step 8 23 107 47 0
    (by decide) prime_8 upper_8_107 (lower_trivial (oddPrimorial 8) 4)

theorem upper_10_107 : Upper (oddPrimorial 10) 107 47 :=
  upper_step 9 29 107 47 0
    (by decide) prime_9 upper_9_107 (lower_trivial (oddPrimorial 9) 3)

theorem upper_11_107 : Upper (oddPrimorial 11) 107 47 :=
  upper_step 10 31 107 47 0
    (by decide) prime_10 upper_10_107 (lower_trivial (oddPrimorial 10) 3)

theorem upper_12_107 : Upper (oddPrimorial 12) 107 47 :=
  upper_step 11 37 107 47 0
    (by decide) prime_11 upper_11_107 (lower_trivial (oddPrimorial 11) 2)

theorem upper_13_107 : Upper (oddPrimorial 13) 107 47 :=
  upper_step 12 41 107 47 0
    (by decide) prime_12 upper_12_107 (lower_trivial (oddPrimorial 12) 2)

theorem upper_14_107 : Upper (oddPrimorial 14) 107 47 :=
  upper_step 13 43 107 47 0
    (by decide) prime_13 upper_13_107 (lower_trivial (oddPrimorial 13) 2)

theorem upper_15_107 : Upper (oddPrimorial 15) 107 47 :=
  upper_step 14 47 107 47 0
    (by decide) prime_14 upper_14_107 (lower_trivial (oddPrimorial 14) 2)

theorem upper_16_107 : Upper (oddPrimorial 16) 107 47 :=
  upper_step 15 53 107 47 0
    (by decide) prime_15 upper_15_107 (lower_trivial (oddPrimorial 15) 2)

theorem upper_17_107 : Upper (oddPrimorial 17) 107 47 :=
  upper_step 16 59 107 47 0
    (by decide) prime_16 upper_16_107 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_107 : Upper (oddPrimorial 18) 107 47 :=
  upper_step 17 61 107 47 0
    (by decide) prime_17 upper_17_107 (lower_trivial (oddPrimorial 17) 1)

theorem upper_19_107 : Upper (oddPrimorial 19) 107 47 :=
  upper_step 18 67 107 47 0
    (by decide) prime_18 upper_18_107 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_107 : Upper (oddPrimorial 20) 107 47 :=
  upper_step 19 71 107 47 0
    (by decide) prime_19 upper_19_107 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_107 : Upper (oddPrimorial 21) 107 47 :=
  upper_step 20 73 107 47 0
    (by decide) prime_20 upper_20_107 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_107 : Upper (oddPrimorial 22) 107 47 :=
  upper_step 21 79 107 47 0
    (by decide) prime_21 upper_21_107 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_107 : Upper (oddPrimorial 23) 107 47 :=
  upper_step 22 83 107 47 0
    (by decide) prime_22 upper_22_107 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_107 : Upper (oddPrimorial 24) 107 47 :=
  upper_step 23 89 107 47 0
    (by decide) prime_23 upper_23_107 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_107 : Upper (oddPrimorial 25) 107 47 :=
  upper_step 24 97 107 47 0
    (by decide) prime_24 upper_24_107 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_107 : Upper (oddPrimorial 26) 107 47 :=
  upper_step 25 101 107 47 0
    (by decide) prime_25 upper_25_107 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_107 : Upper (oddPrimorial 27) 107 47 :=
  upper_step 26 103 107 47 0
    (by decide) prime_26 upper_26_107 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_107 : Upper (oddPrimorial 28) 107 47 :=
  upper_step 27 107 107 47 0
    (by decide) prime_27 upper_27_107 (lower_trivial (oddPrimorial 27) 1)

theorem lower_4_88 : Lower (oddPrimorial 4) 88 38 :=
  lower_base 88 38 wheel_lower_88

theorem lower_5_88 : Lower (oddPrimorial 5) 88 33 :=
  lower_step 4 11 88 38 5
    (by decide) prime_4 lower_4_88 upper_4_8

theorem lower_6_88 : Lower (oddPrimorial 6) 88 28 :=
  lower_step 5 13 88 33 5
    (by decide) prime_5 lower_5_88 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_7)

theorem lower_7_88 : Lower (oddPrimorial 7) 88 24 :=
  lower_step 6 17 88 28 4
    (by decide) prime_6 lower_6_88 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_6)

theorem lower_8_88 : Lower (oddPrimorial 8) 88 20 :=
  lower_step 7 19 88 24 4
    (by decide) prime_7 lower_7_88 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_5)

theorem lower_9_88 : Lower (oddPrimorial 9) 88 17 :=
  lower_step 8 23 88 20 3
    (by decide) prime_8 lower_8_88 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_4)

theorem lower_10_88 : Lower (oddPrimorial 10) 88 14 :=
  lower_step 9 29 88 17 3
    (by decide) prime_9 lower_9_88 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_4)

theorem lower_11_88 : Lower (oddPrimorial 11) 88 12 :=
  lower_step 10 31 88 14 2
    (by decide) prime_10 lower_10_88 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 10 by decide)) upper_4_3)

theorem lower_12_88 : Lower (oddPrimorial 12) 88 10 :=
  lower_step 11 37 88 12 2
    (by decide) prime_11 lower_11_88 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 11 by decide)) upper_4_3)

theorem lower_13_88 : Lower (oddPrimorial 13) 88 8 :=
  lower_step 12 41 88 10 2
    (by decide) prime_12 lower_12_88 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 12 by decide)) upper_4_3)

theorem upper_4_88 : Upper (oddPrimorial 4) 88 42 :=
  upper_base 88 42 wheel_upper_88

theorem upper_5_88 : Upper (oddPrimorial 5) 88 40 :=
  upper_step 4 11 88 42 2
    (by decide) prime_4 upper_4_88 lower_4_8

theorem upper_6_88 : Upper (oddPrimorial 6) 88 40 :=
  upper_step 5 13 88 40 0
    (by decide) prime_5 upper_5_88 (lower_trivial (oddPrimorial 5) 6)

theorem upper_7_88 : Upper (oddPrimorial 7) 88 40 :=
  upper_step 6 17 88 40 0
    (by decide) prime_6 upper_6_88 (lower_trivial (oddPrimorial 6) 5)

theorem upper_8_88 : Upper (oddPrimorial 8) 88 40 :=
  upper_step 7 19 88 40 0
    (by decide) prime_7 upper_7_88 (lower_trivial (oddPrimorial 7) 4)

theorem upper_9_88 : Upper (oddPrimorial 9) 88 40 :=
  upper_step 8 23 88 40 0
    (by decide) prime_8 upper_8_88 (lower_trivial (oddPrimorial 8) 3)

theorem upper_10_88 : Upper (oddPrimorial 10) 88 40 :=
  upper_step 9 29 88 40 0
    (by decide) prime_9 upper_9_88 (lower_trivial (oddPrimorial 9) 3)

theorem upper_11_88 : Upper (oddPrimorial 11) 88 40 :=
  upper_step 10 31 88 40 0
    (by decide) prime_10 upper_10_88 (lower_trivial (oddPrimorial 10) 2)

theorem upper_12_88 : Upper (oddPrimorial 12) 88 40 :=
  upper_step 11 37 88 40 0
    (by decide) prime_11 upper_11_88 (lower_trivial (oddPrimorial 11) 2)

theorem upper_13_88 : Upper (oddPrimorial 13) 88 40 :=
  upper_step 12 41 88 40 0
    (by decide) prime_12 upper_12_88 (lower_trivial (oddPrimorial 12) 2)

theorem upper_14_88 : Upper (oddPrimorial 14) 88 40 :=
  upper_step 13 43 88 40 0
    (by decide) prime_13 upper_13_88 (lower_trivial (oddPrimorial 13) 2)

theorem upper_15_88 : Upper (oddPrimorial 15) 88 40 :=
  upper_step 14 47 88 40 0
    (by decide) prime_14 upper_14_88 (lower_trivial (oddPrimorial 14) 1)

theorem upper_16_88 : Upper (oddPrimorial 16) 88 40 :=
  upper_step 15 53 88 40 0
    (by decide) prime_15 upper_15_88 (lower_trivial (oddPrimorial 15) 1)

theorem upper_17_88 : Upper (oddPrimorial 17) 88 40 :=
  upper_step 16 59 88 40 0
    (by decide) prime_16 upper_16_88 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_88 : Upper (oddPrimorial 18) 88 40 :=
  upper_step 17 61 88 40 0
    (by decide) prime_17 upper_17_88 (lower_trivial (oddPrimorial 17) 1)

theorem upper_19_88 : Upper (oddPrimorial 19) 88 40 :=
  upper_step 18 67 88 40 0
    (by decide) prime_18 upper_18_88 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_88 : Upper (oddPrimorial 20) 88 40 :=
  upper_step 19 71 88 40 0
    (by decide) prime_19 upper_19_88 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_88 : Upper (oddPrimorial 21) 88 40 :=
  upper_step 20 73 88 40 0
    (by decide) prime_20 upper_20_88 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_88 : Upper (oddPrimorial 22) 88 40 :=
  upper_step 21 79 88 40 0
    (by decide) prime_21 upper_21_88 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_88 : Upper (oddPrimorial 23) 88 40 :=
  upper_step 22 83 88 40 0
    (by decide) prime_22 upper_22_88 (lower_trivial (oddPrimorial 22) 1)

theorem lower_4_85 : Lower (oddPrimorial 4) 85 37 :=
  lower_base 85 37 wheel_lower_85

theorem lower_5_85 : Lower (oddPrimorial 5) 85 32 :=
  lower_step 4 11 85 37 5
    (by decide) prime_4 lower_4_85 upper_4_8

theorem lower_6_85 : Lower (oddPrimorial 6) 85 27 :=
  lower_step 5 13 85 32 5
    (by decide) prime_5 lower_5_85 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_7)

theorem lower_7_85 : Lower (oddPrimorial 7) 85 23 :=
  lower_step 6 17 85 27 4
    (by decide) prime_6 lower_6_85 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_5)

theorem lower_8_85 : Lower (oddPrimorial 8) 85 19 :=
  lower_step 7 19 85 23 4
    (by decide) prime_7 lower_7_85 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_5)

theorem lower_9_85 : Lower (oddPrimorial 9) 85 16 :=
  lower_step 8 23 85 19 3
    (by decide) prime_8 lower_8_85 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_4)

theorem lower_10_85 : Lower (oddPrimorial 10) 85 14 :=
  lower_step 9 29 85 16 2
    (by decide) prime_9 lower_9_85 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_3)

theorem lower_11_85 : Lower (oddPrimorial 11) 85 12 :=
  lower_step 10 31 85 14 2
    (by decide) prime_10 lower_10_85 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 10 by decide)) upper_4_3)

theorem lower_12_85 : Lower (oddPrimorial 12) 85 10 :=
  lower_step 11 37 85 12 2
    (by decide) prime_11 lower_11_85 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 11 by decide)) upper_4_3)

theorem lower_13_85 : Lower (oddPrimorial 13) 85 8 :=
  lower_step 12 41 85 10 2
    (by decide) prime_12 lower_12_85 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 12 by decide)) upper_4_3)

theorem upper_4_85 : Upper (oddPrimorial 4) 85 40 :=
  upper_base 85 40 wheel_upper_85

theorem upper_5_85 : Upper (oddPrimorial 5) 85 38 :=
  upper_step 4 11 85 40 2
    (by decide) prime_4 upper_4_85 lower_4_7

theorem upper_6_85 : Upper (oddPrimorial 6) 85 38 :=
  upper_step 5 13 85 38 0
    (by decide) prime_5 upper_5_85 (lower_trivial (oddPrimorial 5) 6)

theorem upper_7_85 : Upper (oddPrimorial 7) 85 38 :=
  upper_step 6 17 85 38 0
    (by decide) prime_6 upper_6_85 (lower_trivial (oddPrimorial 6) 5)

theorem upper_8_85 : Upper (oddPrimorial 8) 85 38 :=
  upper_step 7 19 85 38 0
    (by decide) prime_7 upper_7_85 (lower_trivial (oddPrimorial 7) 4)

theorem upper_9_85 : Upper (oddPrimorial 9) 85 38 :=
  upper_step 8 23 85 38 0
    (by decide) prime_8 upper_8_85 (lower_trivial (oddPrimorial 8) 3)

theorem upper_10_85 : Upper (oddPrimorial 10) 85 38 :=
  upper_step 9 29 85 38 0
    (by decide) prime_9 upper_9_85 (lower_trivial (oddPrimorial 9) 2)

theorem upper_11_85 : Upper (oddPrimorial 11) 85 38 :=
  upper_step 10 31 85 38 0
    (by decide) prime_10 upper_10_85 (lower_trivial (oddPrimorial 10) 2)

theorem upper_12_85 : Upper (oddPrimorial 12) 85 38 :=
  upper_step 11 37 85 38 0
    (by decide) prime_11 upper_11_85 (lower_trivial (oddPrimorial 11) 2)

theorem upper_13_85 : Upper (oddPrimorial 13) 85 38 :=
  upper_step 12 41 85 38 0
    (by decide) prime_12 upper_12_85 (lower_trivial (oddPrimorial 12) 2)

theorem upper_14_85 : Upper (oddPrimorial 14) 85 38 :=
  upper_step 13 43 85 38 0
    (by decide) prime_13 upper_13_85 (lower_trivial (oddPrimorial 13) 1)

theorem upper_15_85 : Upper (oddPrimorial 15) 85 38 :=
  upper_step 14 47 85 38 0
    (by decide) prime_14 upper_14_85 (lower_trivial (oddPrimorial 14) 1)

theorem upper_16_85 : Upper (oddPrimorial 16) 85 38 :=
  upper_step 15 53 85 38 0
    (by decide) prime_15 upper_15_85 (lower_trivial (oddPrimorial 15) 1)

theorem upper_17_85 : Upper (oddPrimorial 17) 85 38 :=
  upper_step 16 59 85 38 0
    (by decide) prime_16 upper_16_85 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_85 : Upper (oddPrimorial 18) 85 38 :=
  upper_step 17 61 85 38 0
    (by decide) prime_17 upper_17_85 (lower_trivial (oddPrimorial 17) 1)

theorem upper_19_85 : Upper (oddPrimorial 19) 85 38 :=
  upper_step 18 67 85 38 0
    (by decide) prime_18 upper_18_85 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_85 : Upper (oddPrimorial 20) 85 38 :=
  upper_step 19 71 85 38 0
    (by decide) prime_19 upper_19_85 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_85 : Upper (oddPrimorial 21) 85 38 :=
  upper_step 20 73 85 38 0
    (by decide) prime_20 upper_20_85 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_85 : Upper (oddPrimorial 22) 85 38 :=
  upper_step 21 79 85 38 0
    (by decide) prime_21 upper_21_85 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_85 : Upper (oddPrimorial 23) 85 38 :=
  upper_step 22 83 85 38 0
    (by decide) prime_22 upper_22_85 (lower_trivial (oddPrimorial 22) 1)

theorem lower_4_78 : Lower (oddPrimorial 4) 78 34 :=
  lower_base 78 34 wheel_lower_78

theorem lower_5_78 : Lower (oddPrimorial 5) 78 29 :=
  lower_step 4 11 78 34 5
    (by decide) prime_4 lower_4_78 upper_4_8

theorem lower_6_78 : Lower (oddPrimorial 6) 78 25 :=
  lower_step 5 13 78 29 4
    (by decide) prime_5 lower_5_78 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_6)

theorem lower_7_78 : Lower (oddPrimorial 7) 78 21 :=
  lower_step 6 17 78 25 4
    (by decide) prime_6 lower_6_78 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_5)

theorem lower_8_78 : Lower (oddPrimorial 8) 78 17 :=
  lower_step 7 19 78 21 4
    (by decide) prime_7 lower_7_78 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_5)

theorem lower_9_78 : Lower (oddPrimorial 9) 78 14 :=
  lower_step 8 23 78 17 3
    (by decide) prime_8 lower_8_78 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_4)

theorem lower_10_78 : Lower (oddPrimorial 10) 78 12 :=
  lower_step 9 29 78 14 2
    (by decide) prime_9 lower_9_78 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_3)

theorem lower_11_78 : Lower (oddPrimorial 11) 78 10 :=
  lower_step 10 31 78 12 2
    (by decide) prime_10 lower_10_78 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 10 by decide)) upper_4_3)

theorem lower_12_78 : Lower (oddPrimorial 12) 78 8 :=
  lower_step 11 37 78 10 2
    (by decide) prime_11 lower_11_78 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 11 by decide)) upper_4_3)

theorem lower_13_78 : Lower (oddPrimorial 13) 78 6 :=
  lower_step 12 41 78 8 2
    (by decide) prime_12 lower_12_78 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 12 by decide)) upper_4_2)

theorem lower_14_78 : Lower (oddPrimorial 14) 78 4 :=
  lower_step 13 43 78 6 2
    (by decide) prime_13 lower_13_78 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 13 by decide)) upper_4_2)

theorem upper_4_78 : Upper (oddPrimorial 4) 78 37 :=
  upper_base 78 37 wheel_upper_78

theorem upper_5_78 : Upper (oddPrimorial 5) 78 35 :=
  upper_step 4 11 78 37 2
    (by decide) prime_4 upper_4_78 lower_4_7

theorem upper_6_78 : Upper (oddPrimorial 6) 78 35 :=
  upper_step 5 13 78 35 0
    (by decide) prime_5 upper_5_78 (lower_trivial (oddPrimorial 5) 6)

theorem upper_7_78 : Upper (oddPrimorial 7) 78 35 :=
  upper_step 6 17 78 35 0
    (by decide) prime_6 upper_6_78 (lower_trivial (oddPrimorial 6) 4)

theorem upper_8_78 : Upper (oddPrimorial 8) 78 35 :=
  upper_step 7 19 78 35 0
    (by decide) prime_7 upper_7_78 (lower_trivial (oddPrimorial 7) 4)

theorem upper_9_78 : Upper (oddPrimorial 9) 78 35 :=
  upper_step 8 23 78 35 0
    (by decide) prime_8 upper_8_78 (lower_trivial (oddPrimorial 8) 3)

theorem upper_10_78 : Upper (oddPrimorial 10) 78 35 :=
  upper_step 9 29 78 35 0
    (by decide) prime_9 upper_9_78 (lower_trivial (oddPrimorial 9) 2)

theorem upper_11_78 : Upper (oddPrimorial 11) 78 35 :=
  upper_step 10 31 78 35 0
    (by decide) prime_10 upper_10_78 (lower_trivial (oddPrimorial 10) 2)

theorem upper_12_78 : Upper (oddPrimorial 12) 78 35 :=
  upper_step 11 37 78 35 0
    (by decide) prime_11 upper_11_78 (lower_trivial (oddPrimorial 11) 2)

theorem upper_13_78 : Upper (oddPrimorial 13) 78 35 :=
  upper_step 12 41 78 35 0
    (by decide) prime_12 upper_12_78 (lower_trivial (oddPrimorial 12) 1)

theorem upper_14_78 : Upper (oddPrimorial 14) 78 35 :=
  upper_step 13 43 78 35 0
    (by decide) prime_13 upper_13_78 (lower_trivial (oddPrimorial 13) 1)

theorem upper_15_78 : Upper (oddPrimorial 15) 78 35 :=
  upper_step 14 47 78 35 0
    (by decide) prime_14 upper_14_78 (lower_trivial (oddPrimorial 14) 1)

theorem upper_16_78 : Upper (oddPrimorial 16) 78 35 :=
  upper_step 15 53 78 35 0
    (by decide) prime_15 upper_15_78 (lower_trivial (oddPrimorial 15) 1)

theorem upper_17_78 : Upper (oddPrimorial 17) 78 35 :=
  upper_step 16 59 78 35 0
    (by decide) prime_16 upper_16_78 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_78 : Upper (oddPrimorial 18) 78 35 :=
  upper_step 17 61 78 35 0
    (by decide) prime_17 upper_17_78 (lower_trivial (oddPrimorial 17) 1)

theorem upper_19_78 : Upper (oddPrimorial 19) 78 35 :=
  upper_step 18 67 78 35 0
    (by decide) prime_18 upper_18_78 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_78 : Upper (oddPrimorial 20) 78 35 :=
  upper_step 19 71 78 35 0
    (by decide) prime_19 upper_19_78 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_78 : Upper (oddPrimorial 21) 78 35 :=
  upper_step 20 73 78 35 0
    (by decide) prime_20 upper_20_78 (lower_trivial (oddPrimorial 20) 1)

theorem lower_4_81 : Lower (oddPrimorial 4) 81 36 :=
  lower_base 81 36 wheel_lower_81

theorem lower_5_81 : Lower (oddPrimorial 5) 81 31 :=
  lower_step 4 11 81 36 5
    (by decide) prime_4 lower_4_81 upper_4_8

theorem lower_6_81 : Lower (oddPrimorial 6) 81 26 :=
  lower_step 5 13 81 31 5
    (by decide) prime_5 lower_5_81 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_7)

theorem lower_7_81 : Lower (oddPrimorial 7) 81 22 :=
  lower_step 6 17 81 26 4
    (by decide) prime_6 lower_6_81 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_5)

theorem lower_8_81 : Lower (oddPrimorial 8) 81 18 :=
  lower_step 7 19 81 22 4
    (by decide) prime_7 lower_7_81 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_5)

theorem lower_9_81 : Lower (oddPrimorial 9) 81 15 :=
  lower_step 8 23 81 18 3
    (by decide) prime_8 lower_8_81 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_4)

theorem lower_10_81 : Lower (oddPrimorial 10) 81 13 :=
  lower_step 9 29 81 15 2
    (by decide) prime_9 lower_9_81 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_3)

theorem lower_11_81 : Lower (oddPrimorial 11) 81 11 :=
  lower_step 10 31 81 13 2
    (by decide) prime_10 lower_10_81 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 10 by decide)) upper_4_3)

theorem lower_12_81 : Lower (oddPrimorial 12) 81 9 :=
  lower_step 11 37 81 11 2
    (by decide) prime_11 lower_11_81 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 11 by decide)) upper_4_3)

theorem upper_4_81 : Upper (oddPrimorial 4) 81 39 :=
  upper_base 81 39 wheel_upper_81

theorem upper_5_81 : Upper (oddPrimorial 5) 81 37 :=
  upper_step 4 11 81 39 2
    (by decide) prime_4 upper_4_81 lower_4_7

theorem upper_6_81 : Upper (oddPrimorial 6) 81 37 :=
  upper_step 5 13 81 37 0
    (by decide) prime_5 upper_5_81 (lower_trivial (oddPrimorial 5) 6)

theorem upper_7_81 : Upper (oddPrimorial 7) 81 37 :=
  upper_step 6 17 81 37 0
    (by decide) prime_6 upper_6_81 (lower_trivial (oddPrimorial 6) 4)

theorem upper_8_81 : Upper (oddPrimorial 8) 81 37 :=
  upper_step 7 19 81 37 0
    (by decide) prime_7 upper_7_81 (lower_trivial (oddPrimorial 7) 4)

theorem upper_9_81 : Upper (oddPrimorial 9) 81 37 :=
  upper_step 8 23 81 37 0
    (by decide) prime_8 upper_8_81 (lower_trivial (oddPrimorial 8) 3)

theorem upper_10_81 : Upper (oddPrimorial 10) 81 37 :=
  upper_step 9 29 81 37 0
    (by decide) prime_9 upper_9_81 (lower_trivial (oddPrimorial 9) 2)

theorem upper_11_81 : Upper (oddPrimorial 11) 81 37 :=
  upper_step 10 31 81 37 0
    (by decide) prime_10 upper_10_81 (lower_trivial (oddPrimorial 10) 2)

theorem upper_12_81 : Upper (oddPrimorial 12) 81 37 :=
  upper_step 11 37 81 37 0
    (by decide) prime_11 upper_11_81 (lower_trivial (oddPrimorial 11) 2)

theorem upper_13_81 : Upper (oddPrimorial 13) 81 37 :=
  upper_step 12 41 81 37 0
    (by decide) prime_12 upper_12_81 (lower_trivial (oddPrimorial 12) 1)

theorem upper_14_81 : Upper (oddPrimorial 14) 81 37 :=
  upper_step 13 43 81 37 0
    (by decide) prime_13 upper_13_81 (lower_trivial (oddPrimorial 13) 1)

theorem upper_15_81 : Upper (oddPrimorial 15) 81 37 :=
  upper_step 14 47 81 37 0
    (by decide) prime_14 upper_14_81 (lower_trivial (oddPrimorial 14) 1)

theorem upper_16_81 : Upper (oddPrimorial 16) 81 37 :=
  upper_step 15 53 81 37 0
    (by decide) prime_15 upper_15_81 (lower_trivial (oddPrimorial 15) 1)

theorem upper_17_81 : Upper (oddPrimorial 17) 81 37 :=
  upper_step 16 59 81 37 0
    (by decide) prime_16 upper_16_81 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_81 : Upper (oddPrimorial 18) 81 37 :=
  upper_step 17 61 81 37 0
    (by decide) prime_17 upper_17_81 (lower_trivial (oddPrimorial 17) 1)

theorem upper_19_81 : Upper (oddPrimorial 19) 81 37 :=
  upper_step 18 67 81 37 0
    (by decide) prime_18 upper_18_81 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_81 : Upper (oddPrimorial 20) 81 37 :=
  upper_step 19 71 81 37 0
    (by decide) prime_19 upper_19_81 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_81 : Upper (oddPrimorial 21) 81 37 :=
  upper_step 20 73 81 37 0
    (by decide) prime_20 upper_20_81 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_81 : Upper (oddPrimorial 22) 81 37 :=
  upper_step 21 79 81 37 0
    (by decide) prime_21 upper_21_81 (lower_trivial (oddPrimorial 21) 1)

theorem lower_4_97 : Lower (oddPrimorial 4) 97 43 :=
  lower_base 97 43 wheel_lower_97

theorem lower_5_97 : Lower (oddPrimorial 5) 97 37 :=
  lower_step 4 11 97 43 6
    (by decide) prime_4 lower_4_97 upper_4_9

theorem lower_6_97 : Lower (oddPrimorial 6) 97 32 :=
  lower_step 5 13 97 37 5
    (by decide) prime_5 lower_5_97 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_8)

theorem lower_7_97 : Lower (oddPrimorial 7) 97 28 :=
  lower_step 6 17 97 32 4
    (by decide) prime_6 lower_6_97 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_6)

theorem lower_8_97 : Lower (oddPrimorial 8) 97 24 :=
  lower_step 7 19 97 28 4
    (by decide) prime_7 lower_7_97 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_6)

theorem lower_9_97 : Lower (oddPrimorial 9) 97 20 :=
  lower_step 8 23 97 24 4
    (by decide) prime_8 lower_8_97 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_5)

theorem upper_4_97 : Upper (oddPrimorial 4) 97 46 :=
  upper_base 97 46 wheel_upper_97

theorem upper_5_97 : Upper (oddPrimorial 5) 97 44 :=
  upper_step 4 11 97 46 2
    (by decide) prime_4 upper_4_97 lower_4_8

theorem upper_6_97 : Upper (oddPrimorial 6) 97 43 :=
  upper_step 5 13 97 44 1
    (by decide) prime_5 upper_5_97 lower_5_7

theorem upper_7_97 : Upper (oddPrimorial 7) 97 43 :=
  upper_step 6 17 97 43 0
    (by decide) prime_6 upper_6_97 (lower_trivial (oddPrimorial 6) 5)

theorem upper_8_97 : Upper (oddPrimorial 8) 97 43 :=
  upper_step 7 19 97 43 0
    (by decide) prime_7 upper_7_97 (lower_trivial (oddPrimorial 7) 5)

theorem upper_9_97 : Upper (oddPrimorial 9) 97 43 :=
  upper_step 8 23 97 43 0
    (by decide) prime_8 upper_8_97 (lower_trivial (oddPrimorial 8) 4)

theorem upper_10_97 : Upper (oddPrimorial 10) 97 43 :=
  upper_step 9 29 97 43 0
    (by decide) prime_9 upper_9_97 (lower_trivial (oddPrimorial 9) 3)

theorem upper_11_97 : Upper (oddPrimorial 11) 97 43 :=
  upper_step 10 31 97 43 0
    (by decide) prime_10 upper_10_97 (lower_trivial (oddPrimorial 10) 3)

theorem upper_12_97 : Upper (oddPrimorial 12) 97 43 :=
  upper_step 11 37 97 43 0
    (by decide) prime_11 upper_11_97 (lower_trivial (oddPrimorial 11) 2)

theorem upper_13_97 : Upper (oddPrimorial 13) 97 43 :=
  upper_step 12 41 97 43 0
    (by decide) prime_12 upper_12_97 (lower_trivial (oddPrimorial 12) 2)

theorem upper_14_97 : Upper (oddPrimorial 14) 97 43 :=
  upper_step 13 43 97 43 0
    (by decide) prime_13 upper_13_97 (lower_trivial (oddPrimorial 13) 2)

theorem upper_15_97 : Upper (oddPrimorial 15) 97 43 :=
  upper_step 14 47 97 43 0
    (by decide) prime_14 upper_14_97 (lower_trivial (oddPrimorial 14) 2)

theorem upper_16_97 : Upper (oddPrimorial 16) 97 43 :=
  upper_step 15 53 97 43 0
    (by decide) prime_15 upper_15_97 (lower_trivial (oddPrimorial 15) 1)

theorem upper_17_97 : Upper (oddPrimorial 17) 97 43 :=
  upper_step 16 59 97 43 0
    (by decide) prime_16 upper_16_97 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_97 : Upper (oddPrimorial 18) 97 43 :=
  upper_step 17 61 97 43 0
    (by decide) prime_17 upper_17_97 (lower_trivial (oddPrimorial 17) 1)

theorem upper_19_97 : Upper (oddPrimorial 19) 97 43 :=
  upper_step 18 67 97 43 0
    (by decide) prime_18 upper_18_97 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_97 : Upper (oddPrimorial 20) 97 43 :=
  upper_step 19 71 97 43 0
    (by decide) prime_19 upper_19_97 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_97 : Upper (oddPrimorial 21) 97 43 :=
  upper_step 20 73 97 43 0
    (by decide) prime_20 upper_20_97 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_97 : Upper (oddPrimorial 22) 97 43 :=
  upper_step 21 79 97 43 0
    (by decide) prime_21 upper_21_97 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_97 : Upper (oddPrimorial 23) 97 43 :=
  upper_step 22 83 97 43 0
    (by decide) prime_22 upper_22_97 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_97 : Upper (oddPrimorial 24) 97 43 :=
  upper_step 23 89 97 43 0
    (by decide) prime_23 upper_23_97 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_97 : Upper (oddPrimorial 25) 97 43 :=
  upper_step 24 97 97 43 0
    (by decide) prime_24 upper_24_97 (lower_trivial (oddPrimorial 24) 1)

theorem lower_4_82 : Lower (oddPrimorial 4) 82 36 :=
  lower_base 82 36 wheel_lower_82

theorem lower_5_82 : Lower (oddPrimorial 5) 82 31 :=
  lower_step 4 11 82 36 5
    (by decide) prime_4 lower_4_82 upper_4_8

theorem lower_6_82 : Lower (oddPrimorial 6) 82 26 :=
  lower_step 5 13 82 31 5
    (by decide) prime_5 lower_5_82 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_7)

theorem lower_7_82 : Lower (oddPrimorial 7) 82 22 :=
  lower_step 6 17 82 26 4
    (by decide) prime_6 lower_6_82 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_5)

theorem lower_8_82 : Lower (oddPrimorial 8) 82 18 :=
  lower_step 7 19 82 22 4
    (by decide) prime_7 lower_7_82 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_5)

theorem lower_9_82 : Lower (oddPrimorial 9) 82 15 :=
  lower_step 8 23 82 18 3
    (by decide) prime_8 lower_8_82 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_4)

theorem lower_10_82 : Lower (oddPrimorial 10) 82 13 :=
  lower_step 9 29 82 15 2
    (by decide) prime_9 lower_9_82 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_3)

theorem lower_11_82 : Lower (oddPrimorial 11) 82 11 :=
  lower_step 10 31 82 13 2
    (by decide) prime_10 lower_10_82 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 10 by decide)) upper_4_3)

theorem upper_4_82 : Upper (oddPrimorial 4) 82 39 :=
  upper_base 82 39 wheel_upper_82

theorem upper_5_82 : Upper (oddPrimorial 5) 82 37 :=
  upper_step 4 11 82 39 2
    (by decide) prime_4 upper_4_82 lower_4_7

theorem upper_6_82 : Upper (oddPrimorial 6) 82 37 :=
  upper_step 5 13 82 37 0
    (by decide) prime_5 upper_5_82 (lower_trivial (oddPrimorial 5) 6)

theorem upper_7_82 : Upper (oddPrimorial 7) 82 37 :=
  upper_step 6 17 82 37 0
    (by decide) prime_6 upper_6_82 (lower_trivial (oddPrimorial 6) 4)

theorem upper_8_82 : Upper (oddPrimorial 8) 82 37 :=
  upper_step 7 19 82 37 0
    (by decide) prime_7 upper_7_82 (lower_trivial (oddPrimorial 7) 4)

theorem upper_9_82 : Upper (oddPrimorial 9) 82 37 :=
  upper_step 8 23 82 37 0
    (by decide) prime_8 upper_8_82 (lower_trivial (oddPrimorial 8) 3)

theorem upper_10_82 : Upper (oddPrimorial 10) 82 37 :=
  upper_step 9 29 82 37 0
    (by decide) prime_9 upper_9_82 (lower_trivial (oddPrimorial 9) 2)

theorem upper_11_82 : Upper (oddPrimorial 11) 82 37 :=
  upper_step 10 31 82 37 0
    (by decide) prime_10 upper_10_82 (lower_trivial (oddPrimorial 10) 2)

theorem upper_12_82 : Upper (oddPrimorial 12) 82 37 :=
  upper_step 11 37 82 37 0
    (by decide) prime_11 upper_11_82 (lower_trivial (oddPrimorial 11) 2)

theorem upper_13_82 : Upper (oddPrimorial 13) 82 37 :=
  upper_step 12 41 82 37 0
    (by decide) prime_12 upper_12_82 (lower_trivial (oddPrimorial 12) 2)

theorem upper_14_82 : Upper (oddPrimorial 14) 82 37 :=
  upper_step 13 43 82 37 0
    (by decide) prime_13 upper_13_82 (lower_trivial (oddPrimorial 13) 1)

theorem upper_15_82 : Upper (oddPrimorial 15) 82 37 :=
  upper_step 14 47 82 37 0
    (by decide) prime_14 upper_14_82 (lower_trivial (oddPrimorial 14) 1)

theorem upper_16_82 : Upper (oddPrimorial 16) 82 37 :=
  upper_step 15 53 82 37 0
    (by decide) prime_15 upper_15_82 (lower_trivial (oddPrimorial 15) 1)

theorem upper_17_82 : Upper (oddPrimorial 17) 82 37 :=
  upper_step 16 59 82 37 0
    (by decide) prime_16 upper_16_82 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_82 : Upper (oddPrimorial 18) 82 37 :=
  upper_step 17 61 82 37 0
    (by decide) prime_17 upper_17_82 (lower_trivial (oddPrimorial 17) 1)

theorem upper_19_82 : Upper (oddPrimorial 19) 82 37 :=
  upper_step 18 67 82 37 0
    (by decide) prime_18 upper_18_82 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_82 : Upper (oddPrimorial 20) 82 37 :=
  upper_step 19 71 82 37 0
    (by decide) prime_19 upper_19_82 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_82 : Upper (oddPrimorial 21) 82 37 :=
  upper_step 20 73 82 37 0
    (by decide) prime_20 upper_20_82 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_82 : Upper (oddPrimorial 22) 82 37 :=
  upper_step 21 79 82 37 0
    (by decide) prime_21 upper_21_82 (lower_trivial (oddPrimorial 21) 1)

theorem lower_4_103 : Lower (oddPrimorial 4) 103 46 :=
  lower_base 103 46 wheel_lower_103

theorem lower_5_103 : Lower (oddPrimorial 5) 103 40 :=
  lower_step 4 11 103 46 6
    (by decide) prime_4 lower_4_103 upper_4_10

theorem lower_6_103 : Lower (oddPrimorial 6) 103 35 :=
  lower_step 5 13 103 40 5
    (by decide) prime_5 lower_5_103 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_8)

theorem upper_4_103 : Upper (oddPrimorial 4) 103 48 :=
  upper_base 103 48 wheel_upper_103

theorem upper_5_103 : Upper (oddPrimorial 5) 103 46 :=
  upper_step 4 11 103 48 2
    (by decide) prime_4 upper_4_103 lower_4_9

theorem upper_6_103 : Upper (oddPrimorial 6) 103 45 :=
  upper_step 5 13 103 46 1
    (by decide) prime_5 upper_5_103 lower_5_7

theorem upper_7_103 : Upper (oddPrimorial 7) 103 45 :=
  upper_step 6 17 103 45 0
    (by decide) prime_6 upper_6_103 (lower_trivial (oddPrimorial 6) 6)

theorem upper_8_103 : Upper (oddPrimorial 8) 103 45 :=
  upper_step 7 19 103 45 0
    (by decide) prime_7 upper_7_103 (lower_trivial (oddPrimorial 7) 5)

theorem upper_9_103 : Upper (oddPrimorial 9) 103 45 :=
  upper_step 8 23 103 45 0
    (by decide) prime_8 upper_8_103 (lower_trivial (oddPrimorial 8) 4)

theorem upper_10_103 : Upper (oddPrimorial 10) 103 45 :=
  upper_step 9 29 103 45 0
    (by decide) prime_9 upper_9_103 (lower_trivial (oddPrimorial 9) 3)

theorem upper_11_103 : Upper (oddPrimorial 11) 103 45 :=
  upper_step 10 31 103 45 0
    (by decide) prime_10 upper_10_103 (lower_trivial (oddPrimorial 10) 3)

theorem upper_12_103 : Upper (oddPrimorial 12) 103 45 :=
  upper_step 11 37 103 45 0
    (by decide) prime_11 upper_11_103 (lower_trivial (oddPrimorial 11) 2)

theorem upper_13_103 : Upper (oddPrimorial 13) 103 45 :=
  upper_step 12 41 103 45 0
    (by decide) prime_12 upper_12_103 (lower_trivial (oddPrimorial 12) 2)

theorem upper_14_103 : Upper (oddPrimorial 14) 103 45 :=
  upper_step 13 43 103 45 0
    (by decide) prime_13 upper_13_103 (lower_trivial (oddPrimorial 13) 2)

theorem upper_15_103 : Upper (oddPrimorial 15) 103 45 :=
  upper_step 14 47 103 45 0
    (by decide) prime_14 upper_14_103 (lower_trivial (oddPrimorial 14) 2)

theorem upper_16_103 : Upper (oddPrimorial 16) 103 45 :=
  upper_step 15 53 103 45 0
    (by decide) prime_15 upper_15_103 (lower_trivial (oddPrimorial 15) 1)

theorem upper_17_103 : Upper (oddPrimorial 17) 103 45 :=
  upper_step 16 59 103 45 0
    (by decide) prime_16 upper_16_103 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_103 : Upper (oddPrimorial 18) 103 45 :=
  upper_step 17 61 103 45 0
    (by decide) prime_17 upper_17_103 (lower_trivial (oddPrimorial 17) 1)

theorem upper_19_103 : Upper (oddPrimorial 19) 103 45 :=
  upper_step 18 67 103 45 0
    (by decide) prime_18 upper_18_103 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_103 : Upper (oddPrimorial 20) 103 45 :=
  upper_step 19 71 103 45 0
    (by decide) prime_19 upper_19_103 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_103 : Upper (oddPrimorial 21) 103 45 :=
  upper_step 20 73 103 45 0
    (by decide) prime_20 upper_20_103 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_103 : Upper (oddPrimorial 22) 103 45 :=
  upper_step 21 79 103 45 0
    (by decide) prime_21 upper_21_103 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_103 : Upper (oddPrimorial 23) 103 45 :=
  upper_step 22 83 103 45 0
    (by decide) prime_22 upper_22_103 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_103 : Upper (oddPrimorial 24) 103 45 :=
  upper_step 23 89 103 45 0
    (by decide) prime_23 upper_23_103 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_103 : Upper (oddPrimorial 25) 103 45 :=
  upper_step 24 97 103 45 0
    (by decide) prime_24 upper_24_103 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_103 : Upper (oddPrimorial 26) 103 45 :=
  upper_step 25 101 103 45 0
    (by decide) prime_25 upper_25_103 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_103 : Upper (oddPrimorial 27) 103 45 :=
  upper_step 26 103 103 45 0
    (by decide) prime_26 upper_26_103 (lower_trivial (oddPrimorial 26) 1)

theorem lower_4_96 : Lower (oddPrimorial 4) 96 42 :=
  lower_base 96 42 wheel_lower_96

theorem lower_5_96 : Lower (oddPrimorial 5) 96 36 :=
  lower_step 4 11 96 42 6
    (by decide) prime_4 lower_4_96 upper_4_9

theorem lower_6_96 : Lower (oddPrimorial 6) 96 31 :=
  lower_step 5 13 96 36 5
    (by decide) prime_5 lower_5_96 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_8)

theorem lower_7_96 : Lower (oddPrimorial 7) 96 27 :=
  lower_step 6 17 96 31 4
    (by decide) prime_6 lower_6_96 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_6)

theorem lower_8_96 : Lower (oddPrimorial 8) 96 23 :=
  lower_step 7 19 96 27 4
    (by decide) prime_7 lower_7_96 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_6)

theorem upper_4_96 : Upper (oddPrimorial 4) 96 46 :=
  upper_base 96 46 wheel_upper_96

theorem upper_5_96 : Upper (oddPrimorial 5) 96 44 :=
  upper_step 4 11 96 46 2
    (by decide) prime_4 upper_4_96 lower_4_8

theorem upper_6_96 : Upper (oddPrimorial 6) 96 43 :=
  upper_step 5 13 96 44 1
    (by decide) prime_5 upper_5_96 lower_5_7

theorem upper_7_96 : Upper (oddPrimorial 7) 96 43 :=
  upper_step 6 17 96 43 0
    (by decide) prime_6 upper_6_96 (lower_trivial (oddPrimorial 6) 5)

theorem upper_8_96 : Upper (oddPrimorial 8) 96 43 :=
  upper_step 7 19 96 43 0
    (by decide) prime_7 upper_7_96 (lower_trivial (oddPrimorial 7) 5)

theorem upper_9_96 : Upper (oddPrimorial 9) 96 43 :=
  upper_step 8 23 96 43 0
    (by decide) prime_8 upper_8_96 (lower_trivial (oddPrimorial 8) 4)

theorem upper_10_96 : Upper (oddPrimorial 10) 96 43 :=
  upper_step 9 29 96 43 0
    (by decide) prime_9 upper_9_96 (lower_trivial (oddPrimorial 9) 3)

theorem upper_11_96 : Upper (oddPrimorial 11) 96 43 :=
  upper_step 10 31 96 43 0
    (by decide) prime_10 upper_10_96 (lower_trivial (oddPrimorial 10) 3)

theorem upper_12_96 : Upper (oddPrimorial 12) 96 43 :=
  upper_step 11 37 96 43 0
    (by decide) prime_11 upper_11_96 (lower_trivial (oddPrimorial 11) 2)

theorem upper_13_96 : Upper (oddPrimorial 13) 96 43 :=
  upper_step 12 41 96 43 0
    (by decide) prime_12 upper_12_96 (lower_trivial (oddPrimorial 12) 2)

theorem upper_14_96 : Upper (oddPrimorial 14) 96 43 :=
  upper_step 13 43 96 43 0
    (by decide) prime_13 upper_13_96 (lower_trivial (oddPrimorial 13) 2)

theorem upper_15_96 : Upper (oddPrimorial 15) 96 43 :=
  upper_step 14 47 96 43 0
    (by decide) prime_14 upper_14_96 (lower_trivial (oddPrimorial 14) 2)

theorem upper_16_96 : Upper (oddPrimorial 16) 96 43 :=
  upper_step 15 53 96 43 0
    (by decide) prime_15 upper_15_96 (lower_trivial (oddPrimorial 15) 1)

theorem upper_17_96 : Upper (oddPrimorial 17) 96 43 :=
  upper_step 16 59 96 43 0
    (by decide) prime_16 upper_16_96 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_96 : Upper (oddPrimorial 18) 96 43 :=
  upper_step 17 61 96 43 0
    (by decide) prime_17 upper_17_96 (lower_trivial (oddPrimorial 17) 1)

theorem upper_19_96 : Upper (oddPrimorial 19) 96 43 :=
  upper_step 18 67 96 43 0
    (by decide) prime_18 upper_18_96 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_96 : Upper (oddPrimorial 20) 96 43 :=
  upper_step 19 71 96 43 0
    (by decide) prime_19 upper_19_96 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_96 : Upper (oddPrimorial 21) 96 43 :=
  upper_step 20 73 96 43 0
    (by decide) prime_20 upper_20_96 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_96 : Upper (oddPrimorial 22) 96 43 :=
  upper_step 21 79 96 43 0
    (by decide) prime_21 upper_21_96 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_96 : Upper (oddPrimorial 23) 96 43 :=
  upper_step 22 83 96 43 0
    (by decide) prime_22 upper_22_96 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_96 : Upper (oddPrimorial 24) 96 43 :=
  upper_step 23 89 96 43 0
    (by decide) prime_23 upper_23_96 (lower_trivial (oddPrimorial 23) 1)

theorem lower_4_72 : Lower (oddPrimorial 4) 72 31 :=
  lower_base 72 31 wheel_lower_72

theorem lower_5_72 : Lower (oddPrimorial 5) 72 26 :=
  lower_step 4 11 72 31 5
    (by decide) prime_4 lower_4_72 upper_4_7

theorem lower_6_72 : Lower (oddPrimorial 6) 72 22 :=
  lower_step 5 13 72 26 4
    (by decide) prime_5 lower_5_72 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_6)

theorem lower_7_72 : Lower (oddPrimorial 7) 72 18 :=
  lower_step 6 17 72 22 4
    (by decide) prime_6 lower_6_72 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_5)

theorem lower_8_72 : Lower (oddPrimorial 8) 72 15 :=
  lower_step 7 19 72 18 3
    (by decide) prime_7 lower_7_72 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_4)

theorem lower_9_72 : Lower (oddPrimorial 9) 72 12 :=
  lower_step 8 23 72 15 3
    (by decide) prime_8 lower_8_72 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_4)

theorem lower_10_72 : Lower (oddPrimorial 10) 72 10 :=
  lower_step 9 29 72 12 2
    (by decide) prime_9 lower_9_72 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_3)

theorem lower_11_72 : Lower (oddPrimorial 11) 72 8 :=
  lower_step 10 31 72 10 2
    (by decide) prime_10 lower_10_72 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 10 by decide)) upper_4_3)

theorem upper_4_72 : Upper (oddPrimorial 4) 72 34 :=
  upper_base 72 34 wheel_upper_72

theorem upper_5_72 : Upper (oddPrimorial 5) 72 33 :=
  upper_step 4 11 72 34 1
    (by decide) prime_4 upper_4_72 lower_4_6

theorem upper_6_72 : Upper (oddPrimorial 6) 72 33 :=
  upper_step 5 13 72 33 0
    (by decide) prime_5 upper_5_72 (lower_trivial (oddPrimorial 5) 5)

theorem upper_7_72 : Upper (oddPrimorial 7) 72 33 :=
  upper_step 6 17 72 33 0
    (by decide) prime_6 upper_6_72 (lower_trivial (oddPrimorial 6) 4)

theorem upper_8_72 : Upper (oddPrimorial 8) 72 33 :=
  upper_step 7 19 72 33 0
    (by decide) prime_7 upper_7_72 (lower_trivial (oddPrimorial 7) 3)

theorem upper_9_72 : Upper (oddPrimorial 9) 72 33 :=
  upper_step 8 23 72 33 0
    (by decide) prime_8 upper_8_72 (lower_trivial (oddPrimorial 8) 3)

theorem upper_10_72 : Upper (oddPrimorial 10) 72 33 :=
  upper_step 9 29 72 33 0
    (by decide) prime_9 upper_9_72 (lower_trivial (oddPrimorial 9) 2)

theorem upper_11_72 : Upper (oddPrimorial 11) 72 33 :=
  upper_step 10 31 72 33 0
    (by decide) prime_10 upper_10_72 (lower_trivial (oddPrimorial 10) 2)

theorem upper_12_72 : Upper (oddPrimorial 12) 72 33 :=
  upper_step 11 37 72 33 0
    (by decide) prime_11 upper_11_72 (lower_trivial (oddPrimorial 11) 1)

theorem upper_13_72 : Upper (oddPrimorial 13) 72 33 :=
  upper_step 12 41 72 33 0
    (by decide) prime_12 upper_12_72 (lower_trivial (oddPrimorial 12) 1)

theorem upper_14_72 : Upper (oddPrimorial 14) 72 33 :=
  upper_step 13 43 72 33 0
    (by decide) prime_13 upper_13_72 (lower_trivial (oddPrimorial 13) 1)

theorem upper_15_72 : Upper (oddPrimorial 15) 72 33 :=
  upper_step 14 47 72 33 0
    (by decide) prime_14 upper_14_72 (lower_trivial (oddPrimorial 14) 1)

theorem upper_16_72 : Upper (oddPrimorial 16) 72 33 :=
  upper_step 15 53 72 33 0
    (by decide) prime_15 upper_15_72 (lower_trivial (oddPrimorial 15) 1)

theorem upper_17_72 : Upper (oddPrimorial 17) 72 33 :=
  upper_step 16 59 72 33 0
    (by decide) prime_16 upper_16_72 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_72 : Upper (oddPrimorial 18) 72 33 :=
  upper_step 17 61 72 33 0
    (by decide) prime_17 upper_17_72 (lower_trivial (oddPrimorial 17) 1)

theorem upper_19_72 : Upper (oddPrimorial 19) 72 33 :=
  upper_step 18 67 72 33 0
    (by decide) prime_18 upper_18_72 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_72 : Upper (oddPrimorial 20) 72 33 :=
  upper_step 19 71 72 33 0
    (by decide) prime_19 upper_19_72 (lower_trivial (oddPrimorial 19) 1)

theorem lower_4_61 : Lower (oddPrimorial 4) 61 26 :=
  lower_base 61 26 wheel_lower_61

theorem lower_5_61 : Lower (oddPrimorial 5) 61 22 :=
  lower_step 4 11 61 26 4
    (by decide) prime_4 lower_4_61 upper_4_6

theorem lower_6_61 : Lower (oddPrimorial 6) 61 18 :=
  lower_step 5 13 61 22 4
    (by decide) prime_5 lower_5_61 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_5)

theorem lower_7_61 : Lower (oddPrimorial 7) 61 15 :=
  lower_step 6 17 61 18 3
    (by decide) prime_6 lower_6_61 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_4)

theorem lower_8_61 : Lower (oddPrimorial 8) 61 12 :=
  lower_step 7 19 61 15 3
    (by decide) prime_7 lower_7_61 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_4)

theorem lower_9_61 : Lower (oddPrimorial 9) 61 10 :=
  lower_step 8 23 61 12 2
    (by decide) prime_8 lower_8_61 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_3)

theorem lower_10_61 : Lower (oddPrimorial 10) 61 8 :=
  lower_step 9 29 61 10 2
    (by decide) prime_9 lower_9_61 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_3)

theorem lower_11_61 : Lower (oddPrimorial 11) 61 6 :=
  lower_step 10 31 61 8 2
    (by decide) prime_10 lower_10_61 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 10 by decide)) upper_4_2)

theorem lower_12_61 : Lower (oddPrimorial 12) 61 4 :=
  lower_step 11 37 61 6 2
    (by decide) prime_11 lower_11_61 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 11 by decide)) upper_4_2)

theorem upper_4_61 : Upper (oddPrimorial 4) 61 30 :=
  upper_base 61 30 wheel_upper_61

theorem upper_5_61 : Upper (oddPrimorial 5) 61 29 :=
  upper_step 4 11 61 30 1
    (by decide) prime_4 upper_4_61 lower_4_5

theorem upper_6_61 : Upper (oddPrimorial 6) 61 29 :=
  upper_step 5 13 61 29 0
    (by decide) prime_5 upper_5_61 (lower_trivial (oddPrimorial 5) 4)

theorem upper_7_61 : Upper (oddPrimorial 7) 61 29 :=
  upper_step 6 17 61 29 0
    (by decide) prime_6 upper_6_61 (lower_trivial (oddPrimorial 6) 3)

theorem upper_8_61 : Upper (oddPrimorial 8) 61 29 :=
  upper_step 7 19 61 29 0
    (by decide) prime_7 upper_7_61 (lower_trivial (oddPrimorial 7) 3)

theorem upper_9_61 : Upper (oddPrimorial 9) 61 29 :=
  upper_step 8 23 61 29 0
    (by decide) prime_8 upper_8_61 (lower_trivial (oddPrimorial 8) 2)

theorem upper_10_61 : Upper (oddPrimorial 10) 61 29 :=
  upper_step 9 29 61 29 0
    (by decide) prime_9 upper_9_61 (lower_trivial (oddPrimorial 9) 2)

theorem upper_11_61 : Upper (oddPrimorial 11) 61 29 :=
  upper_step 10 31 61 29 0
    (by decide) prime_10 upper_10_61 (lower_trivial (oddPrimorial 10) 1)

theorem upper_12_61 : Upper (oddPrimorial 12) 61 29 :=
  upper_step 11 37 61 29 0
    (by decide) prime_11 upper_11_61 (lower_trivial (oddPrimorial 11) 1)

theorem upper_13_61 : Upper (oddPrimorial 13) 61 29 :=
  upper_step 12 41 61 29 0
    (by decide) prime_12 upper_12_61 (lower_trivial (oddPrimorial 12) 1)

theorem upper_14_61 : Upper (oddPrimorial 14) 61 29 :=
  upper_step 13 43 61 29 0
    (by decide) prime_13 upper_13_61 (lower_trivial (oddPrimorial 13) 1)

theorem upper_15_61 : Upper (oddPrimorial 15) 61 29 :=
  upper_step 14 47 61 29 0
    (by decide) prime_14 upper_14_61 (lower_trivial (oddPrimorial 14) 1)

theorem upper_16_61 : Upper (oddPrimorial 16) 61 29 :=
  upper_step 15 53 61 29 0
    (by decide) prime_15 upper_15_61 (lower_trivial (oddPrimorial 15) 1)

theorem upper_17_61 : Upper (oddPrimorial 17) 61 29 :=
  upper_step 16 59 61 29 0
    (by decide) prime_16 upper_16_61 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_61 : Upper (oddPrimorial 18) 61 29 :=
  upper_step 17 61 61 29 0
    (by decide) prime_17 upper_17_61 (lower_trivial (oddPrimorial 17) 1)

theorem lower_4_70 : Lower (oddPrimorial 4) 70 30 :=
  lower_base 70 30 wheel_lower_70

theorem lower_5_70 : Lower (oddPrimorial 5) 70 25 :=
  lower_step 4 11 70 30 5
    (by decide) prime_4 lower_4_70 upper_4_7

theorem lower_6_70 : Lower (oddPrimorial 6) 70 21 :=
  lower_step 5 13 70 25 4
    (by decide) prime_5 lower_5_70 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_6)

theorem lower_7_70 : Lower (oddPrimorial 7) 70 17 :=
  lower_step 6 17 70 21 4
    (by decide) prime_6 lower_6_70 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_5)

theorem lower_8_70 : Lower (oddPrimorial 8) 70 14 :=
  lower_step 7 19 70 17 3
    (by decide) prime_7 lower_7_70 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_4)

theorem lower_9_70 : Lower (oddPrimorial 9) 70 11 :=
  lower_step 8 23 70 14 3
    (by decide) prime_8 lower_8_70 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_4)

theorem lower_10_70 : Lower (oddPrimorial 10) 70 9 :=
  lower_step 9 29 70 11 2
    (by decide) prime_9 lower_9_70 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_3)

theorem upper_4_70 : Upper (oddPrimorial 4) 70 33 :=
  upper_base 70 33 wheel_upper_70

theorem upper_5_70 : Upper (oddPrimorial 5) 70 32 :=
  upper_step 4 11 70 33 1
    (by decide) prime_4 upper_4_70 lower_4_6

theorem upper_6_70 : Upper (oddPrimorial 6) 70 32 :=
  upper_step 5 13 70 32 0
    (by decide) prime_5 upper_5_70 (lower_trivial (oddPrimorial 5) 5)

theorem upper_7_70 : Upper (oddPrimorial 7) 70 32 :=
  upper_step 6 17 70 32 0
    (by decide) prime_6 upper_6_70 (lower_trivial (oddPrimorial 6) 4)

theorem upper_8_70 : Upper (oddPrimorial 8) 70 32 :=
  upper_step 7 19 70 32 0
    (by decide) prime_7 upper_7_70 (lower_trivial (oddPrimorial 7) 3)

theorem upper_9_70 : Upper (oddPrimorial 9) 70 32 :=
  upper_step 8 23 70 32 0
    (by decide) prime_8 upper_8_70 (lower_trivial (oddPrimorial 8) 3)

theorem upper_10_70 : Upper (oddPrimorial 10) 70 32 :=
  upper_step 9 29 70 32 0
    (by decide) prime_9 upper_9_70 (lower_trivial (oddPrimorial 9) 2)

theorem upper_11_70 : Upper (oddPrimorial 11) 70 32 :=
  upper_step 10 31 70 32 0
    (by decide) prime_10 upper_10_70 (lower_trivial (oddPrimorial 10) 2)

theorem upper_12_70 : Upper (oddPrimorial 12) 70 32 :=
  upper_step 11 37 70 32 0
    (by decide) prime_11 upper_11_70 (lower_trivial (oddPrimorial 11) 1)

theorem upper_13_70 : Upper (oddPrimorial 13) 70 32 :=
  upper_step 12 41 70 32 0
    (by decide) prime_12 upper_12_70 (lower_trivial (oddPrimorial 12) 1)

theorem upper_14_70 : Upper (oddPrimorial 14) 70 32 :=
  upper_step 13 43 70 32 0
    (by decide) prime_13 upper_13_70 (lower_trivial (oddPrimorial 13) 1)

theorem upper_15_70 : Upper (oddPrimorial 15) 70 32 :=
  upper_step 14 47 70 32 0
    (by decide) prime_14 upper_14_70 (lower_trivial (oddPrimorial 14) 1)

theorem upper_16_70 : Upper (oddPrimorial 16) 70 32 :=
  upper_step 15 53 70 32 0
    (by decide) prime_15 upper_15_70 (lower_trivial (oddPrimorial 15) 1)

theorem upper_17_70 : Upper (oddPrimorial 17) 70 32 :=
  upper_step 16 59 70 32 0
    (by decide) prime_16 upper_16_70 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_70 : Upper (oddPrimorial 18) 70 32 :=
  upper_step 17 61 70 32 0
    (by decide) prime_17 upper_17_70 (lower_trivial (oddPrimorial 17) 1)

theorem upper_19_70 : Upper (oddPrimorial 19) 70 32 :=
  upper_step 18 67 70 32 0
    (by decide) prime_18 upper_18_70 (lower_trivial (oddPrimorial 18) 1)

theorem upper_4_54 : Upper (oddPrimorial 4) 54 26 :=
  upper_base 54 26 wheel_upper_54

theorem upper_5_54 : Upper (oddPrimorial 5) 54 26 :=
  upper_step 4 11 54 26 0
    (by decide) prime_4 upper_4_54 (lower_trivial (oddPrimorial 4) 4)

theorem lower_4_54 : Lower (oddPrimorial 4) 54 23 :=
  lower_base 54 23 wheel_lower_54

theorem lower_5_54 : Lower (oddPrimorial 5) 54 19 :=
  lower_step 4 11 54 23 4
    (by decide) prime_4 lower_4_54 upper_4_5

theorem lower_6_54 : Lower (oddPrimorial 6) 54 15 :=
  lower_step 5 13 54 19 4
    (by decide) prime_5 lower_5_54 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_5)

theorem lower_7_54 : Lower (oddPrimorial 7) 54 12 :=
  lower_step 6 17 54 15 3
    (by decide) prime_6 lower_6_54 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_4)

theorem lower_8_54 : Lower (oddPrimorial 8) 54 10 :=
  lower_step 7 19 54 12 2
    (by decide) prime_7 lower_7_54 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_3)

theorem lower_9_54 : Lower (oddPrimorial 9) 54 8 :=
  lower_step 8 23 54 10 2
    (by decide) prime_8 lower_8_54 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_3)

theorem lower_10_54 : Lower (oddPrimorial 10) 54 6 :=
  lower_step 9 29 54 8 2
    (by decide) prime_9 lower_9_54 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_2)

theorem lower_11_54 : Lower (oddPrimorial 11) 54 4 :=
  lower_step 10 31 54 6 2
    (by decide) prime_10 lower_10_54 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 10 by decide)) upper_4_2)

theorem lower_12_54 : Lower (oddPrimorial 12) 54 2 :=
  lower_step 11 37 54 4 2
    (by decide) prime_11 lower_11_54 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 11 by decide)) upper_4_2)

theorem upper_6_54 : Upper (oddPrimorial 6) 54 26 :=
  upper_step 5 13 54 26 0
    (by decide) prime_5 upper_5_54 (lower_trivial (oddPrimorial 5) 4)

theorem upper_7_54 : Upper (oddPrimorial 7) 54 26 :=
  upper_step 6 17 54 26 0
    (by decide) prime_6 upper_6_54 (lower_trivial (oddPrimorial 6) 3)

theorem upper_8_54 : Upper (oddPrimorial 8) 54 26 :=
  upper_step 7 19 54 26 0
    (by decide) prime_7 upper_7_54 (lower_trivial (oddPrimorial 7) 2)

theorem upper_9_54 : Upper (oddPrimorial 9) 54 26 :=
  upper_step 8 23 54 26 0
    (by decide) prime_8 upper_8_54 (lower_trivial (oddPrimorial 8) 2)

theorem upper_10_54 : Upper (oddPrimorial 10) 54 26 :=
  upper_step 9 29 54 26 0
    (by decide) prime_9 upper_9_54 (lower_trivial (oddPrimorial 9) 1)

theorem upper_11_54 : Upper (oddPrimorial 11) 54 26 :=
  upper_step 10 31 54 26 0
    (by decide) prime_10 upper_10_54 (lower_trivial (oddPrimorial 10) 1)

theorem upper_12_54 : Upper (oddPrimorial 12) 54 26 :=
  upper_step 11 37 54 26 0
    (by decide) prime_11 upper_11_54 (lower_trivial (oddPrimorial 11) 1)

theorem upper_13_54 : Upper (oddPrimorial 13) 54 26 :=
  upper_step 12 41 54 26 0
    (by decide) prime_12 upper_12_54 (lower_trivial (oddPrimorial 12) 1)

theorem upper_14_54 : Upper (oddPrimorial 14) 54 26 :=
  upper_step 13 43 54 26 0
    (by decide) prime_13 upper_13_54 (lower_trivial (oddPrimorial 13) 1)

theorem upper_15_54 : Upper (oddPrimorial 15) 54 26 :=
  upper_step 14 47 54 26 0
    (by decide) prime_14 upper_14_54 (lower_trivial (oddPrimorial 14) 1)

theorem upper_16_54 : Upper (oddPrimorial 16) 54 26 :=
  upper_step 15 53 54 26 0
    (by decide) prime_15 upper_15_54 (lower_trivial (oddPrimorial 15) 1)

theorem lower_4_59 : Lower (oddPrimorial 4) 59 25 :=
  lower_base 59 25 wheel_lower_59

theorem lower_5_59 : Lower (oddPrimorial 5) 59 21 :=
  lower_step 4 11 59 25 4
    (by decide) prime_4 lower_4_59 upper_4_6

theorem lower_6_59 : Lower (oddPrimorial 6) 59 17 :=
  lower_step 5 13 59 21 4
    (by decide) prime_5 lower_5_59 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_5)

theorem lower_7_59 : Lower (oddPrimorial 7) 59 14 :=
  lower_step 6 17 59 17 3
    (by decide) prime_6 lower_6_59 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_4)

theorem lower_8_59 : Lower (oddPrimorial 8) 59 11 :=
  lower_step 7 19 59 14 3
    (by decide) prime_7 lower_7_59 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_4)

theorem lower_9_59 : Lower (oddPrimorial 9) 59 9 :=
  lower_step 8 23 59 11 2
    (by decide) prime_8 lower_8_59 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_3)

theorem lower_10_59 : Lower (oddPrimorial 10) 59 7 :=
  lower_step 9 29 59 9 2
    (by decide) prime_9 lower_9_59 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_3)

theorem lower_11_59 : Lower (oddPrimorial 11) 59 5 :=
  lower_step 10 31 59 7 2
    (by decide) prime_10 lower_10_59 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 10 by decide)) upper_4_2)

theorem upper_4_59 : Upper (oddPrimorial 4) 59 29 :=
  upper_base 59 29 wheel_upper_59

theorem upper_5_59 : Upper (oddPrimorial 5) 59 28 :=
  upper_step 4 11 59 29 1
    (by decide) prime_4 upper_4_59 lower_4_5

theorem upper_6_59 : Upper (oddPrimorial 6) 59 28 :=
  upper_step 5 13 59 28 0
    (by decide) prime_5 upper_5_59 (lower_trivial (oddPrimorial 5) 4)

theorem upper_7_59 : Upper (oddPrimorial 7) 59 28 :=
  upper_step 6 17 59 28 0
    (by decide) prime_6 upper_6_59 (lower_trivial (oddPrimorial 6) 3)

theorem upper_8_59 : Upper (oddPrimorial 8) 59 28 :=
  upper_step 7 19 59 28 0
    (by decide) prime_7 upper_7_59 (lower_trivial (oddPrimorial 7) 3)

theorem upper_9_59 : Upper (oddPrimorial 9) 59 28 :=
  upper_step 8 23 59 28 0
    (by decide) prime_8 upper_8_59 (lower_trivial (oddPrimorial 8) 2)

theorem upper_10_59 : Upper (oddPrimorial 10) 59 28 :=
  upper_step 9 29 59 28 0
    (by decide) prime_9 upper_9_59 (lower_trivial (oddPrimorial 9) 2)

theorem upper_11_59 : Upper (oddPrimorial 11) 59 28 :=
  upper_step 10 31 59 28 0
    (by decide) prime_10 upper_10_59 (lower_trivial (oddPrimorial 10) 1)

theorem upper_12_59 : Upper (oddPrimorial 12) 59 28 :=
  upper_step 11 37 59 28 0
    (by decide) prime_11 upper_11_59 (lower_trivial (oddPrimorial 11) 1)

theorem upper_13_59 : Upper (oddPrimorial 13) 59 28 :=
  upper_step 12 41 59 28 0
    (by decide) prime_12 upper_12_59 (lower_trivial (oddPrimorial 12) 1)

theorem upper_14_59 : Upper (oddPrimorial 14) 59 28 :=
  upper_step 13 43 59 28 0
    (by decide) prime_13 upper_13_59 (lower_trivial (oddPrimorial 13) 1)

theorem upper_15_59 : Upper (oddPrimorial 15) 59 28 :=
  upper_step 14 47 59 28 0
    (by decide) prime_14 upper_14_59 (lower_trivial (oddPrimorial 14) 1)

theorem upper_16_59 : Upper (oddPrimorial 16) 59 28 :=
  upper_step 15 53 59 28 0
    (by decide) prime_15 upper_15_59 (lower_trivial (oddPrimorial 15) 1)

theorem upper_17_59 : Upper (oddPrimorial 17) 59 28 :=
  upper_step 16 59 59 28 0
    (by decide) prime_16 upper_16_59 (lower_trivial (oddPrimorial 16) 1)

theorem lower_4_50 : Lower (oddPrimorial 4) 50 21 :=
  lower_base 50 21 wheel_lower_50

theorem lower_5_50 : Lower (oddPrimorial 5) 50 17 :=
  lower_step 4 11 50 21 4
    (by decide) prime_4 lower_4_50 upper_4_5

theorem lower_6_50 : Lower (oddPrimorial 6) 50 14 :=
  lower_step 5 13 50 17 3
    (by decide) prime_5 lower_5_50 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_4)

theorem lower_7_50 : Lower (oddPrimorial 7) 50 12 :=
  lower_step 6 17 50 14 2
    (by decide) prime_6 lower_6_50 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_3)

theorem lower_8_50 : Lower (oddPrimorial 8) 50 10 :=
  lower_step 7 19 50 12 2
    (by decide) prime_7 lower_7_50 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_3)

theorem lower_9_50 : Lower (oddPrimorial 9) 50 8 :=
  lower_step 8 23 50 10 2
    (by decide) prime_8 lower_8_50 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_3)

theorem lower_10_50 : Lower (oddPrimorial 10) 50 6 :=
  lower_step 9 29 50 8 2
    (by decide) prime_9 lower_9_50 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_2)

theorem lower_11_50 : Lower (oddPrimorial 11) 50 4 :=
  lower_step 10 31 50 6 2
    (by decide) prime_10 lower_10_50 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 10 by decide)) upper_4_2)

theorem lower_12_50 : Lower (oddPrimorial 12) 50 2 :=
  lower_step 11 37 50 4 2
    (by decide) prime_11 lower_11_50 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 11 by decide)) upper_4_2)

theorem upper_4_50 : Upper (oddPrimorial 4) 50 25 :=
  upper_base 50 25 wheel_upper_50

theorem upper_5_50 : Upper (oddPrimorial 5) 50 25 :=
  upper_step 4 11 50 25 0
    (by decide) prime_4 upper_4_50 (lower_trivial (oddPrimorial 4) 4)

theorem upper_6_50 : Upper (oddPrimorial 6) 50 25 :=
  upper_step 5 13 50 25 0
    (by decide) prime_5 upper_5_50 (lower_trivial (oddPrimorial 5) 3)

theorem upper_7_50 : Upper (oddPrimorial 7) 50 25 :=
  upper_step 6 17 50 25 0
    (by decide) prime_6 upper_6_50 (lower_trivial (oddPrimorial 6) 2)

theorem upper_8_50 : Upper (oddPrimorial 8) 50 25 :=
  upper_step 7 19 50 25 0
    (by decide) prime_7 upper_7_50 (lower_trivial (oddPrimorial 7) 2)

theorem upper_9_50 : Upper (oddPrimorial 9) 50 25 :=
  upper_step 8 23 50 25 0
    (by decide) prime_8 upper_8_50 (lower_trivial (oddPrimorial 8) 2)

theorem upper_10_50 : Upper (oddPrimorial 10) 50 25 :=
  upper_step 9 29 50 25 0
    (by decide) prime_9 upper_9_50 (lower_trivial (oddPrimorial 9) 1)

theorem upper_11_50 : Upper (oddPrimorial 11) 50 25 :=
  upper_step 10 31 50 25 0
    (by decide) prime_10 upper_10_50 (lower_trivial (oddPrimorial 10) 1)

theorem upper_12_50 : Upper (oddPrimorial 12) 50 25 :=
  upper_step 11 37 50 25 0
    (by decide) prime_11 upper_11_50 (lower_trivial (oddPrimorial 11) 1)

theorem upper_13_50 : Upper (oddPrimorial 13) 50 25 :=
  upper_step 12 41 50 25 0
    (by decide) prime_12 upper_12_50 (lower_trivial (oddPrimorial 12) 1)

theorem upper_14_50 : Upper (oddPrimorial 14) 50 25 :=
  upper_step 13 43 50 25 0
    (by decide) prime_13 upper_13_50 (lower_trivial (oddPrimorial 13) 1)

theorem upper_15_50 : Upper (oddPrimorial 15) 50 25 :=
  upper_step 14 47 50 25 0
    (by decide) prime_14 upper_14_50 (lower_trivial (oddPrimorial 14) 1)

theorem lower_4_60 : Lower (oddPrimorial 4) 60 26 :=
  lower_base 60 26 wheel_lower_60

theorem lower_5_60 : Lower (oddPrimorial 5) 60 22 :=
  lower_step 4 11 60 26 4
    (by decide) prime_4 lower_4_60 upper_4_6

theorem lower_6_60 : Lower (oddPrimorial 6) 60 18 :=
  lower_step 5 13 60 22 4
    (by decide) prime_5 lower_5_60 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_5)

theorem lower_7_60 : Lower (oddPrimorial 7) 60 15 :=
  lower_step 6 17 60 18 3
    (by decide) prime_6 lower_6_60 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_4)

theorem lower_8_60 : Lower (oddPrimorial 8) 60 12 :=
  lower_step 7 19 60 15 3
    (by decide) prime_7 lower_7_60 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_4)

theorem lower_9_60 : Lower (oddPrimorial 9) 60 10 :=
  lower_step 8 23 60 12 2
    (by decide) prime_8 lower_8_60 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_3)

theorem upper_4_60 : Upper (oddPrimorial 4) 60 29 :=
  upper_base 60 29 wheel_upper_60

theorem upper_5_60 : Upper (oddPrimorial 5) 60 28 :=
  upper_step 4 11 60 29 1
    (by decide) prime_4 upper_4_60 lower_4_5

theorem upper_6_60 : Upper (oddPrimorial 6) 60 28 :=
  upper_step 5 13 60 28 0
    (by decide) prime_5 upper_5_60 (lower_trivial (oddPrimorial 5) 4)

theorem upper_7_60 : Upper (oddPrimorial 7) 60 28 :=
  upper_step 6 17 60 28 0
    (by decide) prime_6 upper_6_60 (lower_trivial (oddPrimorial 6) 3)

theorem upper_8_60 : Upper (oddPrimorial 8) 60 28 :=
  upper_step 7 19 60 28 0
    (by decide) prime_7 upper_7_60 (lower_trivial (oddPrimorial 7) 3)

theorem upper_9_60 : Upper (oddPrimorial 9) 60 28 :=
  upper_step 8 23 60 28 0
    (by decide) prime_8 upper_8_60 (lower_trivial (oddPrimorial 8) 2)

theorem upper_10_60 : Upper (oddPrimorial 10) 60 28 :=
  upper_step 9 29 60 28 0
    (by decide) prime_9 upper_9_60 (lower_trivial (oddPrimorial 9) 2)

theorem upper_11_60 : Upper (oddPrimorial 11) 60 28 :=
  upper_step 10 31 60 28 0
    (by decide) prime_10 upper_10_60 (lower_trivial (oddPrimorial 10) 1)

theorem upper_12_60 : Upper (oddPrimorial 12) 60 28 :=
  upper_step 11 37 60 28 0
    (by decide) prime_11 upper_11_60 (lower_trivial (oddPrimorial 11) 1)

theorem upper_13_60 : Upper (oddPrimorial 13) 60 28 :=
  upper_step 12 41 60 28 0
    (by decide) prime_12 upper_12_60 (lower_trivial (oddPrimorial 12) 1)

theorem upper_14_60 : Upper (oddPrimorial 14) 60 28 :=
  upper_step 13 43 60 28 0
    (by decide) prime_13 upper_13_60 (lower_trivial (oddPrimorial 13) 1)

theorem upper_15_60 : Upper (oddPrimorial 15) 60 28 :=
  upper_step 14 47 60 28 0
    (by decide) prime_14 upper_14_60 (lower_trivial (oddPrimorial 14) 1)

theorem upper_16_60 : Upper (oddPrimorial 16) 60 28 :=
  upper_step 15 53 60 28 0
    (by decide) prime_15 upper_15_60 (lower_trivial (oddPrimorial 15) 1)

theorem upper_17_60 : Upper (oddPrimorial 17) 60 28 :=
  upper_step 16 59 60 28 0
    (by decide) prime_16 upper_16_60 (lower_trivial (oddPrimorial 16) 1)

theorem upper_4_40 : Upper (oddPrimorial 4) 40 20 :=
  upper_base 40 20 wheel_upper_40

theorem upper_5_40 : Upper (oddPrimorial 5) 40 20 :=
  upper_step 4 11 40 20 0
    (by decide) prime_4 upper_4_40 (lower_trivial (oddPrimorial 4) 3)

theorem lower_4_40 : Lower (oddPrimorial 4) 40 17 :=
  lower_base 40 17 wheel_lower_40

theorem lower_5_40 : Lower (oddPrimorial 5) 40 14 :=
  lower_step 4 11 40 17 3
    (by decide) prime_4 lower_4_40 upper_4_4

theorem lower_6_40 : Lower (oddPrimorial 6) 40 11 :=
  lower_step 5 13 40 14 3
    (by decide) prime_5 lower_5_40 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_4)

theorem lower_7_40 : Lower (oddPrimorial 7) 40 9 :=
  lower_step 6 17 40 11 2
    (by decide) prime_6 lower_6_40 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_3)

theorem lower_8_40 : Lower (oddPrimorial 8) 40 7 :=
  lower_step 7 19 40 9 2
    (by decide) prime_7 lower_7_40 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_3)

theorem lower_9_40 : Lower (oddPrimorial 9) 40 5 :=
  lower_step 8 23 40 7 2
    (by decide) prime_8 lower_8_40 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_2)

theorem lower_10_40 : Lower (oddPrimorial 10) 40 3 :=
  lower_step 9 29 40 5 2
    (by decide) prime_9 lower_9_40 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_2)

theorem lower_11_40 : Lower (oddPrimorial 11) 40 1 :=
  lower_step 10 31 40 3 2
    (by decide) prime_10 lower_10_40 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 10 by decide)) upper_4_2)

theorem upper_4_37 : Upper (oddPrimorial 4) 37 19 :=
  upper_base 37 19 wheel_upper_37

theorem lower_4_37 : Lower (oddPrimorial 4) 37 15 :=
  lower_base 37 15 wheel_lower_37

theorem lower_5_37 : Lower (oddPrimorial 5) 37 12 :=
  lower_step 4 11 37 15 3
    (by decide) prime_4 lower_4_37 upper_4_4

theorem lower_6_37 : Lower (oddPrimorial 6) 37 10 :=
  lower_step 5 13 37 12 2
    (by decide) prime_5 lower_5_37 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_3)

theorem lower_7_37 : Lower (oddPrimorial 7) 37 8 :=
  lower_step 6 17 37 10 2
    (by decide) prime_6 lower_6_37 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_3)

theorem lower_8_37 : Lower (oddPrimorial 8) 37 6 :=
  lower_step 7 19 37 8 2
    (by decide) prime_7 lower_7_37 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_2)

theorem lower_9_37 : Lower (oddPrimorial 9) 37 4 :=
  lower_step 8 23 37 6 2
    (by decide) prime_8 lower_8_37 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_2)

theorem lower_10_37 : Lower (oddPrimorial 10) 37 2 :=
  lower_step 9 29 37 4 2
    (by decide) prime_9 lower_9_37 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_2)

theorem upper_4_39 : Upper (oddPrimorial 4) 39 19 :=
  upper_base 39 19 wheel_upper_39

theorem lower_4_39 : Lower (oddPrimorial 4) 39 16 :=
  lower_base 39 16 wheel_lower_39

theorem lower_5_39 : Lower (oddPrimorial 5) 39 13 :=
  lower_step 4 11 39 16 3
    (by decide) prime_4 lower_4_39 upper_4_4

theorem lower_6_39 : Lower (oddPrimorial 6) 39 11 :=
  lower_step 5 13 39 13 2
    (by decide) prime_5 lower_5_39 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_3)

theorem lower_7_39 : Lower (oddPrimorial 7) 39 9 :=
  lower_step 6 17 39 11 2
    (by decide) prime_6 lower_6_39 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_3)

theorem lower_8_39 : Lower (oddPrimorial 8) 39 7 :=
  lower_step 7 19 39 9 2
    (by decide) prime_7 lower_7_39 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_3)

theorem lower_9_39 : Lower (oddPrimorial 9) 39 5 :=
  lower_step 8 23 39 7 2
    (by decide) prime_8 lower_8_39 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_2)

theorem lower_10_39 : Lower (oddPrimorial 10) 39 3 :=
  lower_step 9 29 39 5 2
    (by decide) prime_9 lower_9_39 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_2)

theorem upper_4_29 : Upper (oddPrimorial 4) 29 15 :=
  upper_base 29 15 wheel_upper_29

theorem lower_4_29 : Lower (oddPrimorial 4) 29 12 :=
  lower_base 29 12 wheel_lower_29

theorem lower_5_29 : Lower (oddPrimorial 5) 29 10 :=
  lower_step 4 11 29 12 2
    (by decide) prime_4 lower_4_29 upper_4_3

theorem lower_6_29 : Lower (oddPrimorial 6) 29 8 :=
  lower_step 5 13 29 10 2
    (by decide) prime_5 lower_5_29 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_3)

theorem lower_7_29 : Lower (oddPrimorial 7) 29 6 :=
  lower_step 6 17 29 8 2
    (by decide) prime_6 lower_6_29 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_2)

theorem lower_8_29 : Lower (oddPrimorial 8) 29 4 :=
  lower_step 7 19 29 6 2
    (by decide) prime_7 lower_7_29 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_2)

theorem lower_9_29 : Lower (oddPrimorial 9) 29 2 :=
  lower_step 8 23 29 4 2
    (by decide) prime_8 lower_8_29 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_2)

theorem lower_10_29 : Lower (oddPrimorial 10) 29 1 :=
  lower_step 9 29 29 2 1
    (by decide) prime_9 lower_9_29 (upper_trivial (oddPrimorial 9) 1)

theorem lower_4_46 : Lower (oddPrimorial 4) 46 19 :=
  lower_base 46 19 wheel_lower_46

theorem lower_5_46 : Lower (oddPrimorial 5) 46 15 :=
  lower_step 4 11 46 19 4
    (by decide) prime_4 lower_4_46 upper_4_5

theorem lower_6_46 : Lower (oddPrimorial 6) 46 12 :=
  lower_step 5 13 46 15 3
    (by decide) prime_5 lower_5_46 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_4)

theorem lower_7_46 : Lower (oddPrimorial 7) 46 10 :=
  lower_step 6 17 46 12 2
    (by decide) prime_6 lower_6_46 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_3)

theorem lower_8_46 : Lower (oddPrimorial 8) 46 8 :=
  lower_step 7 19 46 10 2
    (by decide) prime_7 lower_7_46 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_3)

theorem lower_9_46 : Lower (oddPrimorial 9) 46 6 :=
  lower_step 8 23 46 8 2
    (by decide) prime_8 lower_8_46 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_2)

theorem lower_10_46 : Lower (oddPrimorial 10) 46 4 :=
  lower_step 9 29 46 6 2
    (by decide) prime_9 lower_9_46 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_2)

theorem lower_11_46 : Lower (oddPrimorial 11) 46 2 :=
  lower_step 10 31 46 4 2
    (by decide) prime_10 lower_10_46 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 10 by decide)) upper_4_2)

theorem upper_4_26 : Upper (oddPrimorial 4) 26 14 :=
  upper_base 26 14 wheel_upper_26

theorem upper_5_26 : Upper (oddPrimorial 5) 26 14 :=
  upper_step 4 11 26 14 0
    (by decide) prime_4 upper_4_26 (lower_trivial (oddPrimorial 4) 2)

theorem lower_4_26 : Lower (oddPrimorial 4) 26 10 :=
  lower_base 26 10 wheel_lower_26

theorem lower_5_26 : Lower (oddPrimorial 5) 26 8 :=
  lower_step 4 11 26 10 2
    (by decide) prime_4 lower_4_26 upper_4_3

theorem lower_6_26 : Lower (oddPrimorial 6) 26 6 :=
  lower_step 5 13 26 8 2
    (by decide) prime_5 lower_5_26 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_2)

theorem lower_7_26 : Lower (oddPrimorial 7) 26 4 :=
  lower_step 6 17 26 6 2
    (by decide) prime_6 lower_6_26 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_2)

theorem lower_8_26 : Lower (oddPrimorial 8) 26 2 :=
  lower_step 7 19 26 4 2
    (by decide) prime_7 lower_7_26 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_2)

theorem upper_4_15 : Upper (oddPrimorial 4) 15 8 :=
  upper_base 15 8 wheel_upper_15

theorem upper_5_15 : Upper (oddPrimorial 5) 15 8 :=
  upper_step 4 11 15 8 0
    (by decide) prime_4 upper_4_15 (lower_trivial (oddPrimorial 4) 1)

theorem upper_6_15 : Upper (oddPrimorial 6) 15 8 :=
  upper_step 5 13 15 8 0
    (by decide) prime_5 upper_5_15 (lower_trivial (oddPrimorial 5) 1)

theorem lower_4_15 : Lower (oddPrimorial 4) 15 6 :=
  lower_base 15 6 wheel_lower_15

theorem lower_5_15 : Lower (oddPrimorial 5) 15 4 :=
  lower_step 4 11 15 6 2
    (by decide) prime_4 lower_4_15 upper_4_2

theorem lower_6_15 : Lower (oddPrimorial 6) 15 2 :=
  lower_step 5 13 15 4 2
    (by decide) prime_5 lower_5_15 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_2)

theorem lower_7_15 : Lower (oddPrimorial 7) 15 1 :=
  lower_step 6 17 15 2 1
    (by decide) prime_6 lower_6_15 (upper_trivial (oddPrimorial 6) 1)

theorem lower_4_45 : Lower (oddPrimorial 4) 45 19 :=
  lower_base 45 19 wheel_lower_45

theorem lower_5_45 : Lower (oddPrimorial 5) 45 15 :=
  lower_step 4 11 45 19 4
    (by decide) prime_4 lower_4_45 upper_4_5

theorem lower_6_45 : Lower (oddPrimorial 6) 45 12 :=
  lower_step 5 13 45 15 3
    (by decide) prime_5 lower_5_45 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_4)

theorem lower_7_45 : Lower (oddPrimorial 7) 45 10 :=
  lower_step 6 17 45 12 2
    (by decide) prime_6 lower_6_45 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_3)

theorem lower_8_45 : Lower (oddPrimorial 8) 45 8 :=
  lower_step 7 19 45 10 2
    (by decide) prime_7 lower_7_45 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_3)

theorem lower_9_45 : Lower (oddPrimorial 9) 45 6 :=
  lower_step 8 23 45 8 2
    (by decide) prime_8 lower_8_45 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_2)

theorem lower_10_45 : Lower (oddPrimorial 10) 45 4 :=
  lower_step 9 29 45 6 2
    (by decide) prime_9 lower_9_45 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_2)

theorem upper_4_21 : Upper (oddPrimorial 4) 21 11 :=
  upper_base 21 11 wheel_upper_21

theorem upper_5_21 : Upper (oddPrimorial 5) 21 11 :=
  upper_step 4 11 21 11 0
    (by decide) prime_4 upper_4_21 (lower_trivial (oddPrimorial 4) 1)

theorem lower_4_21 : Lower (oddPrimorial 4) 21 8 :=
  lower_base 21 8 wheel_lower_21

theorem lower_5_21 : Lower (oddPrimorial 5) 21 6 :=
  lower_step 4 11 21 8 2
    (by decide) prime_4 lower_4_21 upper_4_2

theorem lower_6_21 : Lower (oddPrimorial 6) 21 4 :=
  lower_step 5 13 21 6 2
    (by decide) prime_5 lower_5_21 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_2)

theorem lower_7_21 : Lower (oddPrimorial 7) 21 2 :=
  lower_step 6 17 21 4 2
    (by decide) prime_6 lower_6_21 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_2)

end JacobsthalH612
