import H612.Sieve0_0
import H612.Sieve0_1
import H612.Sieve0_2
import H612.Sieve0_3


namespace JacobsthalH612
open JacobsthalFormal

theorem lower_4_118 : Lower (oddPrimorial 4) 118 52 :=
  lower_base 118 4 wheel_lower_13

theorem lower_5_118 : Lower (oddPrimorial 5) 118 45 :=
  lower_step 4 11 118 52 7
    (by decide) prime_4 lower_4_118 upper_4_11

theorem lower_6_118 : Lower (oddPrimorial 6) 118 39 :=
  lower_step 5 13 118 45 6
    (by decide) prime_5 lower_5_118 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_10)

theorem lower_7_118 : Lower (oddPrimorial 7) 118 34 :=
  lower_step 6 17 118 39 5
    (by decide) prime_6 lower_6_118 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_7)

theorem lower_8_118 : Lower (oddPrimorial 8) 118 29 :=
  lower_step 7 19 118 34 5
    (by decide) prime_7 lower_7_118 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_7)

theorem lower_9_118 : Lower (oddPrimorial 9) 118 25 :=
  lower_step 8 23 118 29 4
    (by decide) prime_8 lower_8_118 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_6)

theorem lower_10_118 : Lower (oddPrimorial 10) 118 21 :=
  lower_step 9 29 118 25 4
    (by decide) prime_9 lower_9_118 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_5)

theorem upper_4_118 : Upper (oddPrimorial 4) 118 55 :=
  upper_base 118 7 wheel_upper_13

theorem upper_5_118 : Upper (oddPrimorial 5) 118 53 :=
  upper_step 4 11 118 55 2
    (by decide) prime_4 upper_4_118 lower_4_10

theorem upper_6_118 : Upper (oddPrimorial 6) 118 52 :=
  upper_step 5 13 118 53 1
    (by decide) prime_5 upper_5_118 lower_5_9

theorem upper_7_118 : Upper (oddPrimorial 7) 118 52 :=
  upper_step 6 17 118 52 0
    (by decide) prime_6 upper_6_118 (lower_trivial (oddPrimorial 6) 6)

theorem upper_8_118 : Upper (oddPrimorial 8) 118 52 :=
  upper_step 7 19 118 52 0
    (by decide) prime_7 upper_7_118 (lower_trivial (oddPrimorial 7) 6)

theorem upper_9_118 : Upper (oddPrimorial 9) 118 52 :=
  upper_step 8 23 118 52 0
    (by decide) prime_8 upper_8_118 (lower_trivial (oddPrimorial 8) 5)

theorem upper_10_118 : Upper (oddPrimorial 10) 118 52 :=
  upper_step 9 29 118 52 0
    (by decide) prime_9 upper_9_118 (lower_trivial (oddPrimorial 9) 4)

theorem upper_11_118 : Upper (oddPrimorial 11) 118 52 :=
  upper_step 10 31 118 52 0
    (by decide) prime_10 upper_10_118 (lower_trivial (oddPrimorial 10) 3)

theorem upper_12_118 : Upper (oddPrimorial 12) 118 52 :=
  upper_step 11 37 118 52 0
    (by decide) prime_11 upper_11_118 (lower_trivial (oddPrimorial 11) 3)

theorem upper_13_118 : Upper (oddPrimorial 13) 118 52 :=
  upper_step 12 41 118 52 0
    (by decide) prime_12 upper_12_118 (lower_trivial (oddPrimorial 12) 2)

theorem upper_14_118 : Upper (oddPrimorial 14) 118 52 :=
  upper_step 13 43 118 52 0
    (by decide) prime_13 upper_13_118 (lower_trivial (oddPrimorial 13) 2)

theorem upper_15_118 : Upper (oddPrimorial 15) 118 52 :=
  upper_step 14 47 118 52 0
    (by decide) prime_14 upper_14_118 (lower_trivial (oddPrimorial 14) 2)

theorem upper_16_118 : Upper (oddPrimorial 16) 118 52 :=
  upper_step 15 53 118 52 0
    (by decide) prime_15 upper_15_118 (lower_trivial (oddPrimorial 15) 2)

theorem upper_17_118 : Upper (oddPrimorial 17) 118 52 :=
  upper_step 16 59 118 52 0
    (by decide) prime_16 upper_16_118 (lower_trivial (oddPrimorial 16) 2)

theorem upper_18_118 : Upper (oddPrimorial 18) 118 52 :=
  upper_step 17 61 118 52 0
    (by decide) prime_17 upper_17_118 (lower_trivial (oddPrimorial 17) 1)

theorem upper_19_118 : Upper (oddPrimorial 19) 118 52 :=
  upper_step 18 67 118 52 0
    (by decide) prime_18 upper_18_118 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_118 : Upper (oddPrimorial 20) 118 52 :=
  upper_step 19 71 118 52 0
    (by decide) prime_19 upper_19_118 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_118 : Upper (oddPrimorial 21) 118 52 :=
  upper_step 20 73 118 52 0
    (by decide) prime_20 upper_20_118 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_118 : Upper (oddPrimorial 22) 118 52 :=
  upper_step 21 79 118 52 0
    (by decide) prime_21 upper_21_118 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_118 : Upper (oddPrimorial 23) 118 52 :=
  upper_step 22 83 118 52 0
    (by decide) prime_22 upper_22_118 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_118 : Upper (oddPrimorial 24) 118 52 :=
  upper_step 23 89 118 52 0
    (by decide) prime_23 upper_23_118 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_118 : Upper (oddPrimorial 25) 118 52 :=
  upper_step 24 97 118 52 0
    (by decide) prime_24 upper_24_118 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_118 : Upper (oddPrimorial 26) 118 52 :=
  upper_step 25 101 118 52 0
    (by decide) prime_25 upper_25_118 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_118 : Upper (oddPrimorial 27) 118 52 :=
  upper_step 26 103 118 52 0
    (by decide) prime_26 upper_26_118 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_118 : Upper (oddPrimorial 28) 118 52 :=
  upper_step 27 107 118 52 0
    (by decide) prime_27 upper_27_118 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_118 : Upper (oddPrimorial 29) 118 52 :=
  upper_step 28 109 118 52 0
    (by decide) prime_28 upper_28_118 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_118 : Upper (oddPrimorial 30) 118 52 :=
  upper_step 29 113 118 52 0
    (by decide) prime_29 upper_29_118 (lower_trivial (oddPrimorial 29) 1)

theorem lower_4_115 : Lower (oddPrimorial 4) 115 50 :=
  lower_base 115 2 wheel_lower_10

theorem lower_5_115 : Lower (oddPrimorial 5) 115 43 :=
  lower_step 4 11 115 50 7
    (by decide) prime_4 lower_4_115 upper_4_11

theorem lower_6_115 : Lower (oddPrimorial 6) 115 37 :=
  lower_step 5 13 115 43 6
    (by decide) prime_5 lower_5_115 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_9)

theorem lower_7_115 : Lower (oddPrimorial 7) 115 32 :=
  lower_step 6 17 115 37 5
    (by decide) prime_6 lower_6_115 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_7)

theorem lower_8_115 : Lower (oddPrimorial 8) 115 27 :=
  lower_step 7 19 115 32 5
    (by decide) prime_7 lower_7_115 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_7)

theorem lower_9_115 : Lower (oddPrimorial 9) 115 23 :=
  lower_step 8 23 115 27 4
    (by decide) prime_8 lower_8_115 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_5)

theorem upper_4_115 : Upper (oddPrimorial 4) 115 54 :=
  upper_base 115 6 wheel_upper_10

theorem upper_5_115 : Upper (oddPrimorial 5) 115 52 :=
  upper_step 4 11 115 54 2
    (by decide) prime_4 upper_4_115 lower_4_10

theorem upper_6_115 : Upper (oddPrimorial 6) 115 51 :=
  upper_step 5 13 115 52 1
    (by decide) prime_5 upper_5_115 lower_5_8

theorem upper_7_115 : Upper (oddPrimorial 7) 115 51 :=
  upper_step 6 17 115 51 0
    (by decide) prime_6 upper_6_115 (lower_trivial (oddPrimorial 6) 6)

theorem upper_8_115 : Upper (oddPrimorial 8) 115 51 :=
  upper_step 7 19 115 51 0
    (by decide) prime_7 upper_7_115 (lower_trivial (oddPrimorial 7) 6)

theorem upper_9_115 : Upper (oddPrimorial 9) 115 51 :=
  upper_step 8 23 115 51 0
    (by decide) prime_8 upper_8_115 (lower_trivial (oddPrimorial 8) 5)

theorem upper_10_115 : Upper (oddPrimorial 10) 115 51 :=
  upper_step 9 29 115 51 0
    (by decide) prime_9 upper_9_115 (lower_trivial (oddPrimorial 9) 3)

theorem upper_11_115 : Upper (oddPrimorial 11) 115 51 :=
  upper_step 10 31 115 51 0
    (by decide) prime_10 upper_10_115 (lower_trivial (oddPrimorial 10) 3)

theorem upper_12_115 : Upper (oddPrimorial 12) 115 51 :=
  upper_step 11 37 115 51 0
    (by decide) prime_11 upper_11_115 (lower_trivial (oddPrimorial 11) 3)

theorem upper_13_115 : Upper (oddPrimorial 13) 115 51 :=
  upper_step 12 41 115 51 0
    (by decide) prime_12 upper_12_115 (lower_trivial (oddPrimorial 12) 2)

theorem upper_14_115 : Upper (oddPrimorial 14) 115 51 :=
  upper_step 13 43 115 51 0
    (by decide) prime_13 upper_13_115 (lower_trivial (oddPrimorial 13) 2)

theorem upper_15_115 : Upper (oddPrimorial 15) 115 51 :=
  upper_step 14 47 115 51 0
    (by decide) prime_14 upper_14_115 (lower_trivial (oddPrimorial 14) 2)

theorem upper_16_115 : Upper (oddPrimorial 16) 115 51 :=
  upper_step 15 53 115 51 0
    (by decide) prime_15 upper_15_115 (lower_trivial (oddPrimorial 15) 2)

theorem upper_17_115 : Upper (oddPrimorial 17) 115 51 :=
  upper_step 16 59 115 51 0
    (by decide) prime_16 upper_16_115 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_115 : Upper (oddPrimorial 18) 115 51 :=
  upper_step 17 61 115 51 0
    (by decide) prime_17 upper_17_115 (lower_trivial (oddPrimorial 17) 1)

theorem upper_19_115 : Upper (oddPrimorial 19) 115 51 :=
  upper_step 18 67 115 51 0
    (by decide) prime_18 upper_18_115 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_115 : Upper (oddPrimorial 20) 115 51 :=
  upper_step 19 71 115 51 0
    (by decide) prime_19 upper_19_115 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_115 : Upper (oddPrimorial 21) 115 51 :=
  upper_step 20 73 115 51 0
    (by decide) prime_20 upper_20_115 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_115 : Upper (oddPrimorial 22) 115 51 :=
  upper_step 21 79 115 51 0
    (by decide) prime_21 upper_21_115 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_115 : Upper (oddPrimorial 23) 115 51 :=
  upper_step 22 83 115 51 0
    (by decide) prime_22 upper_22_115 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_115 : Upper (oddPrimorial 24) 115 51 :=
  upper_step 23 89 115 51 0
    (by decide) prime_23 upper_23_115 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_115 : Upper (oddPrimorial 25) 115 51 :=
  upper_step 24 97 115 51 0
    (by decide) prime_24 upper_24_115 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_115 : Upper (oddPrimorial 26) 115 51 :=
  upper_step 25 101 115 51 0
    (by decide) prime_25 upper_25_115 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_115 : Upper (oddPrimorial 27) 115 51 :=
  upper_step 26 103 115 51 0
    (by decide) prime_26 upper_26_115 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_115 : Upper (oddPrimorial 28) 115 51 :=
  upper_step 27 107 115 51 0
    (by decide) prime_27 upper_27_115 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_115 : Upper (oddPrimorial 29) 115 51 :=
  upper_step 28 109 115 51 0
    (by decide) prime_28 upper_28_115 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_115 : Upper (oddPrimorial 30) 115 51 :=
  upper_step 29 113 115 51 0
    (by decide) prime_29 upper_29_115 (lower_trivial (oddPrimorial 29) 1)

theorem lower_4_117 : Lower (oddPrimorial 4) 117 52 :=
  lower_base 117 4 wheel_lower_12

theorem lower_5_117 : Lower (oddPrimorial 5) 117 45 :=
  lower_step 4 11 117 52 7
    (by decide) prime_4 lower_4_117 upper_4_11

theorem lower_6_117 : Lower (oddPrimorial 6) 117 39 :=
  lower_step 5 13 117 45 6
    (by decide) prime_5 lower_5_117 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_9)

theorem lower_7_117 : Lower (oddPrimorial 7) 117 34 :=
  lower_step 6 17 117 39 5
    (by decide) prime_6 lower_6_117 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_7)

theorem lower_8_117 : Lower (oddPrimorial 8) 117 29 :=
  lower_step 7 19 117 34 5
    (by decide) prime_7 lower_7_117 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_7)

theorem upper_4_117 : Upper (oddPrimorial 4) 117 55 :=
  upper_base 117 7 wheel_upper_12

theorem upper_5_117 : Upper (oddPrimorial 5) 117 53 :=
  upper_step 4 11 117 55 2
    (by decide) prime_4 upper_4_117 lower_4_10

theorem upper_6_117 : Upper (oddPrimorial 6) 117 52 :=
  upper_step 5 13 117 53 1
    (by decide) prime_5 upper_5_117 lower_5_9

theorem upper_7_117 : Upper (oddPrimorial 7) 117 52 :=
  upper_step 6 17 117 52 0
    (by decide) prime_6 upper_6_117 (lower_trivial (oddPrimorial 6) 6)

theorem upper_8_117 : Upper (oddPrimorial 8) 117 52 :=
  upper_step 7 19 117 52 0
    (by decide) prime_7 upper_7_117 (lower_trivial (oddPrimorial 7) 6)

theorem upper_9_117 : Upper (oddPrimorial 9) 117 52 :=
  upper_step 8 23 117 52 0
    (by decide) prime_8 upper_8_117 (lower_trivial (oddPrimorial 8) 5)

theorem upper_10_117 : Upper (oddPrimorial 10) 117 52 :=
  upper_step 9 29 117 52 0
    (by decide) prime_9 upper_9_117 (lower_trivial (oddPrimorial 9) 4)

theorem upper_11_117 : Upper (oddPrimorial 11) 117 52 :=
  upper_step 10 31 117 52 0
    (by decide) prime_10 upper_10_117 (lower_trivial (oddPrimorial 10) 3)

theorem upper_12_117 : Upper (oddPrimorial 12) 117 52 :=
  upper_step 11 37 117 52 0
    (by decide) prime_11 upper_11_117 (lower_trivial (oddPrimorial 11) 3)

theorem upper_13_117 : Upper (oddPrimorial 13) 117 52 :=
  upper_step 12 41 117 52 0
    (by decide) prime_12 upper_12_117 (lower_trivial (oddPrimorial 12) 2)

theorem upper_14_117 : Upper (oddPrimorial 14) 117 52 :=
  upper_step 13 43 117 52 0
    (by decide) prime_13 upper_13_117 (lower_trivial (oddPrimorial 13) 2)

theorem upper_15_117 : Upper (oddPrimorial 15) 117 52 :=
  upper_step 14 47 117 52 0
    (by decide) prime_14 upper_14_117 (lower_trivial (oddPrimorial 14) 2)

theorem upper_16_117 : Upper (oddPrimorial 16) 117 52 :=
  upper_step 15 53 117 52 0
    (by decide) prime_15 upper_15_117 (lower_trivial (oddPrimorial 15) 2)

theorem upper_17_117 : Upper (oddPrimorial 17) 117 52 :=
  upper_step 16 59 117 52 0
    (by decide) prime_16 upper_16_117 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_117 : Upper (oddPrimorial 18) 117 52 :=
  upper_step 17 61 117 52 0
    (by decide) prime_17 upper_17_117 (lower_trivial (oddPrimorial 17) 1)

theorem upper_19_117 : Upper (oddPrimorial 19) 117 52 :=
  upper_step 18 67 117 52 0
    (by decide) prime_18 upper_18_117 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_117 : Upper (oddPrimorial 20) 117 52 :=
  upper_step 19 71 117 52 0
    (by decide) prime_19 upper_19_117 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_117 : Upper (oddPrimorial 21) 117 52 :=
  upper_step 20 73 117 52 0
    (by decide) prime_20 upper_20_117 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_117 : Upper (oddPrimorial 22) 117 52 :=
  upper_step 21 79 117 52 0
    (by decide) prime_21 upper_21_117 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_117 : Upper (oddPrimorial 23) 117 52 :=
  upper_step 22 83 117 52 0
    (by decide) prime_22 upper_22_117 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_117 : Upper (oddPrimorial 24) 117 52 :=
  upper_step 23 89 117 52 0
    (by decide) prime_23 upper_23_117 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_117 : Upper (oddPrimorial 25) 117 52 :=
  upper_step 24 97 117 52 0
    (by decide) prime_24 upper_24_117 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_117 : Upper (oddPrimorial 26) 117 52 :=
  upper_step 25 101 117 52 0
    (by decide) prime_25 upper_25_117 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_117 : Upper (oddPrimorial 27) 117 52 :=
  upper_step 26 103 117 52 0
    (by decide) prime_26 upper_26_117 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_117 : Upper (oddPrimorial 28) 117 52 :=
  upper_step 27 107 117 52 0
    (by decide) prime_27 upper_27_117 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_117 : Upper (oddPrimorial 29) 117 52 :=
  upper_step 28 109 117 52 0
    (by decide) prime_28 upper_28_117 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_117 : Upper (oddPrimorial 30) 117 52 :=
  upper_step 29 113 117 52 0
    (by decide) prime_29 upper_29_117 (lower_trivial (oddPrimorial 29) 1)

theorem lower_4_80 : Lower (oddPrimorial 4) 80 35 :=
  lower_base 80 35 wheel_lower_80

theorem lower_5_80 : Lower (oddPrimorial 5) 80 30 :=
  lower_step 4 11 80 35 5
    (by decide) prime_4 lower_4_80 upper_4_8

theorem lower_6_80 : Lower (oddPrimorial 6) 80 25 :=
  lower_step 5 13 80 30 5
    (by decide) prime_5 lower_5_80 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_7)

theorem lower_7_80 : Lower (oddPrimorial 7) 80 21 :=
  lower_step 6 17 80 25 4
    (by decide) prime_6 lower_6_80 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_5)

theorem lower_8_80 : Lower (oddPrimorial 8) 80 17 :=
  lower_step 7 19 80 21 4
    (by decide) prime_7 lower_7_80 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_5)

theorem lower_9_80 : Lower (oddPrimorial 9) 80 14 :=
  lower_step 8 23 80 17 3
    (by decide) prime_8 lower_8_80 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_4)

theorem lower_10_80 : Lower (oddPrimorial 10) 80 12 :=
  lower_step 9 29 80 14 2
    (by decide) prime_9 lower_9_80 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_3)

theorem lower_11_80 : Lower (oddPrimorial 11) 80 10 :=
  lower_step 10 31 80 12 2
    (by decide) prime_10 lower_10_80 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 10 by decide)) upper_4_3)

theorem lower_12_80 : Lower (oddPrimorial 12) 80 8 :=
  lower_step 11 37 80 10 2
    (by decide) prime_11 lower_11_80 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 11 by decide)) upper_4_3)

theorem lower_13_80 : Lower (oddPrimorial 13) 80 6 :=
  lower_step 12 41 80 8 2
    (by decide) prime_12 lower_12_80 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 12 by decide)) upper_4_2)

theorem lower_14_80 : Lower (oddPrimorial 14) 80 4 :=
  lower_step 13 43 80 6 2
    (by decide) prime_13 lower_13_80 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 13 by decide)) upper_4_2)

theorem upper_4_80 : Upper (oddPrimorial 4) 80 38 :=
  upper_base 80 38 wheel_upper_80

theorem upper_5_80 : Upper (oddPrimorial 5) 80 36 :=
  upper_step 4 11 80 38 2
    (by decide) prime_4 upper_4_80 lower_4_7

theorem upper_6_80 : Upper (oddPrimorial 6) 80 36 :=
  upper_step 5 13 80 36 0
    (by decide) prime_5 upper_5_80 (lower_trivial (oddPrimorial 5) 6)

theorem upper_7_80 : Upper (oddPrimorial 7) 80 36 :=
  upper_step 6 17 80 36 0
    (by decide) prime_6 upper_6_80 (lower_trivial (oddPrimorial 6) 4)

theorem upper_8_80 : Upper (oddPrimorial 8) 80 36 :=
  upper_step 7 19 80 36 0
    (by decide) prime_7 upper_7_80 (lower_trivial (oddPrimorial 7) 4)

theorem upper_9_80 : Upper (oddPrimorial 9) 80 36 :=
  upper_step 8 23 80 36 0
    (by decide) prime_8 upper_8_80 (lower_trivial (oddPrimorial 8) 3)

theorem upper_10_80 : Upper (oddPrimorial 10) 80 36 :=
  upper_step 9 29 80 36 0
    (by decide) prime_9 upper_9_80 (lower_trivial (oddPrimorial 9) 2)

theorem upper_11_80 : Upper (oddPrimorial 11) 80 36 :=
  upper_step 10 31 80 36 0
    (by decide) prime_10 upper_10_80 (lower_trivial (oddPrimorial 10) 2)

theorem upper_12_80 : Upper (oddPrimorial 12) 80 36 :=
  upper_step 11 37 80 36 0
    (by decide) prime_11 upper_11_80 (lower_trivial (oddPrimorial 11) 2)

theorem upper_13_80 : Upper (oddPrimorial 13) 80 36 :=
  upper_step 12 41 80 36 0
    (by decide) prime_12 upper_12_80 (lower_trivial (oddPrimorial 12) 1)

theorem upper_14_80 : Upper (oddPrimorial 14) 80 36 :=
  upper_step 13 43 80 36 0
    (by decide) prime_13 upper_13_80 (lower_trivial (oddPrimorial 13) 1)

theorem upper_15_80 : Upper (oddPrimorial 15) 80 36 :=
  upper_step 14 47 80 36 0
    (by decide) prime_14 upper_14_80 (lower_trivial (oddPrimorial 14) 1)

theorem upper_16_80 : Upper (oddPrimorial 16) 80 36 :=
  upper_step 15 53 80 36 0
    (by decide) prime_15 upper_15_80 (lower_trivial (oddPrimorial 15) 1)

theorem upper_17_80 : Upper (oddPrimorial 17) 80 36 :=
  upper_step 16 59 80 36 0
    (by decide) prime_16 upper_16_80 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_80 : Upper (oddPrimorial 18) 80 36 :=
  upper_step 17 61 80 36 0
    (by decide) prime_17 upper_17_80 (lower_trivial (oddPrimorial 17) 1)

theorem upper_19_80 : Upper (oddPrimorial 19) 80 36 :=
  upper_step 18 67 80 36 0
    (by decide) prime_18 upper_18_80 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_80 : Upper (oddPrimorial 20) 80 36 :=
  upper_step 19 71 80 36 0
    (by decide) prime_19 upper_19_80 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_80 : Upper (oddPrimorial 21) 80 36 :=
  upper_step 20 73 80 36 0
    (by decide) prime_20 upper_20_80 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_80 : Upper (oddPrimorial 22) 80 36 :=
  upper_step 21 79 80 36 0
    (by decide) prime_21 upper_21_80 (lower_trivial (oddPrimorial 21) 1)

theorem lower_4_101 : Lower (oddPrimorial 4) 101 45 :=
  lower_base 101 45 wheel_lower_101

theorem lower_5_101 : Lower (oddPrimorial 5) 101 39 :=
  lower_step 4 11 101 45 6
    (by decide) prime_4 lower_4_101 upper_4_10

theorem lower_6_101 : Lower (oddPrimorial 6) 101 34 :=
  lower_step 5 13 101 39 5
    (by decide) prime_5 lower_5_101 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_8)

theorem lower_7_101 : Lower (oddPrimorial 7) 101 30 :=
  lower_step 6 17 101 34 4
    (by decide) prime_6 lower_6_101 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_6)

theorem lower_8_101 : Lower (oddPrimorial 8) 101 26 :=
  lower_step 7 19 101 30 4
    (by decide) prime_7 lower_7_101 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_6)

theorem lower_9_101 : Lower (oddPrimorial 9) 101 22 :=
  lower_step 8 23 101 26 4
    (by decide) prime_8 lower_8_101 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_5)

theorem lower_10_101 : Lower (oddPrimorial 10) 101 19 :=
  lower_step 9 29 101 22 3
    (by decide) prime_9 lower_9_101 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_4)

theorem upper_4_101 : Upper (oddPrimorial 4) 101 48 :=
  upper_base 101 48 wheel_upper_101

theorem upper_5_101 : Upper (oddPrimorial 5) 101 46 :=
  upper_step 4 11 101 48 2
    (by decide) prime_4 upper_4_101 lower_4_9

theorem upper_6_101 : Upper (oddPrimorial 6) 101 45 :=
  upper_step 5 13 101 46 1
    (by decide) prime_5 upper_5_101 lower_5_7

theorem upper_7_101 : Upper (oddPrimorial 7) 101 45 :=
  upper_step 6 17 101 45 0
    (by decide) prime_6 upper_6_101 (lower_trivial (oddPrimorial 6) 5)

theorem upper_8_101 : Upper (oddPrimorial 8) 101 45 :=
  upper_step 7 19 101 45 0
    (by decide) prime_7 upper_7_101 (lower_trivial (oddPrimorial 7) 5)

theorem upper_9_101 : Upper (oddPrimorial 9) 101 45 :=
  upper_step 8 23 101 45 0
    (by decide) prime_8 upper_8_101 (lower_trivial (oddPrimorial 8) 4)

theorem upper_10_101 : Upper (oddPrimorial 10) 101 45 :=
  upper_step 9 29 101 45 0
    (by decide) prime_9 upper_9_101 (lower_trivial (oddPrimorial 9) 3)

theorem upper_11_101 : Upper (oddPrimorial 11) 101 45 :=
  upper_step 10 31 101 45 0
    (by decide) prime_10 upper_10_101 (lower_trivial (oddPrimorial 10) 3)

theorem upper_12_101 : Upper (oddPrimorial 12) 101 45 :=
  upper_step 11 37 101 45 0
    (by decide) prime_11 upper_11_101 (lower_trivial (oddPrimorial 11) 2)

theorem upper_13_101 : Upper (oddPrimorial 13) 101 45 :=
  upper_step 12 41 101 45 0
    (by decide) prime_12 upper_12_101 (lower_trivial (oddPrimorial 12) 2)

theorem upper_14_101 : Upper (oddPrimorial 14) 101 45 :=
  upper_step 13 43 101 45 0
    (by decide) prime_13 upper_13_101 (lower_trivial (oddPrimorial 13) 2)

theorem upper_15_101 : Upper (oddPrimorial 15) 101 45 :=
  upper_step 14 47 101 45 0
    (by decide) prime_14 upper_14_101 (lower_trivial (oddPrimorial 14) 2)

theorem upper_16_101 : Upper (oddPrimorial 16) 101 45 :=
  upper_step 15 53 101 45 0
    (by decide) prime_15 upper_15_101 (lower_trivial (oddPrimorial 15) 1)

theorem upper_17_101 : Upper (oddPrimorial 17) 101 45 :=
  upper_step 16 59 101 45 0
    (by decide) prime_16 upper_16_101 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_101 : Upper (oddPrimorial 18) 101 45 :=
  upper_step 17 61 101 45 0
    (by decide) prime_17 upper_17_101 (lower_trivial (oddPrimorial 17) 1)

theorem upper_19_101 : Upper (oddPrimorial 19) 101 45 :=
  upper_step 18 67 101 45 0
    (by decide) prime_18 upper_18_101 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_101 : Upper (oddPrimorial 20) 101 45 :=
  upper_step 19 71 101 45 0
    (by decide) prime_19 upper_19_101 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_101 : Upper (oddPrimorial 21) 101 45 :=
  upper_step 20 73 101 45 0
    (by decide) prime_20 upper_20_101 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_101 : Upper (oddPrimorial 22) 101 45 :=
  upper_step 21 79 101 45 0
    (by decide) prime_21 upper_21_101 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_101 : Upper (oddPrimorial 23) 101 45 :=
  upper_step 22 83 101 45 0
    (by decide) prime_22 upper_22_101 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_101 : Upper (oddPrimorial 24) 101 45 :=
  upper_step 23 89 101 45 0
    (by decide) prime_23 upper_23_101 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_101 : Upper (oddPrimorial 25) 101 45 :=
  upper_step 24 97 101 45 0
    (by decide) prime_24 upper_24_101 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_101 : Upper (oddPrimorial 26) 101 45 :=
  upper_step 25 101 101 45 0
    (by decide) prime_25 upper_25_101 (lower_trivial (oddPrimorial 25) 1)

theorem lower_4_90 : Lower (oddPrimorial 4) 90 40 :=
  lower_base 90 40 wheel_lower_90

theorem lower_5_90 : Lower (oddPrimorial 5) 90 34 :=
  lower_step 4 11 90 40 6
    (by decide) prime_4 lower_4_90 upper_4_9

theorem lower_6_90 : Lower (oddPrimorial 6) 90 29 :=
  lower_step 5 13 90 34 5
    (by decide) prime_5 lower_5_90 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_7)

theorem lower_7_90 : Lower (oddPrimorial 7) 90 25 :=
  lower_step 6 17 90 29 4
    (by decide) prime_6 lower_6_90 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_6)

theorem lower_8_90 : Lower (oddPrimorial 8) 90 21 :=
  lower_step 7 19 90 25 4
    (by decide) prime_7 lower_7_90 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_5)

theorem lower_9_90 : Lower (oddPrimorial 9) 90 18 :=
  lower_step 8 23 90 21 3
    (by decide) prime_8 lower_8_90 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_4)

theorem lower_10_90 : Lower (oddPrimorial 10) 90 15 :=
  lower_step 9 29 90 18 3
    (by decide) prime_9 lower_9_90 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_4)

theorem lower_11_90 : Lower (oddPrimorial 11) 90 13 :=
  lower_step 10 31 90 15 2
    (by decide) prime_10 lower_10_90 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 10 by decide)) upper_4_3)

theorem upper_4_90 : Upper (oddPrimorial 4) 90 42 :=
  upper_base 90 42 wheel_upper_90

theorem upper_5_90 : Upper (oddPrimorial 5) 90 40 :=
  upper_step 4 11 90 42 2
    (by decide) prime_4 upper_4_90 lower_4_8

theorem upper_6_90 : Upper (oddPrimorial 6) 90 40 :=
  upper_step 5 13 90 40 0
    (by decide) prime_5 upper_5_90 (lower_trivial (oddPrimorial 5) 6)

theorem upper_7_90 : Upper (oddPrimorial 7) 90 40 :=
  upper_step 6 17 90 40 0
    (by decide) prime_6 upper_6_90 (lower_trivial (oddPrimorial 6) 5)

theorem upper_8_90 : Upper (oddPrimorial 8) 90 40 :=
  upper_step 7 19 90 40 0
    (by decide) prime_7 upper_7_90 (lower_trivial (oddPrimorial 7) 4)

theorem upper_9_90 : Upper (oddPrimorial 9) 90 40 :=
  upper_step 8 23 90 40 0
    (by decide) prime_8 upper_8_90 (lower_trivial (oddPrimorial 8) 3)

theorem upper_10_90 : Upper (oddPrimorial 10) 90 40 :=
  upper_step 9 29 90 40 0
    (by decide) prime_9 upper_9_90 (lower_trivial (oddPrimorial 9) 3)

theorem upper_11_90 : Upper (oddPrimorial 11) 90 40 :=
  upper_step 10 31 90 40 0
    (by decide) prime_10 upper_10_90 (lower_trivial (oddPrimorial 10) 2)

theorem upper_12_90 : Upper (oddPrimorial 12) 90 40 :=
  upper_step 11 37 90 40 0
    (by decide) prime_11 upper_11_90 (lower_trivial (oddPrimorial 11) 2)

theorem upper_13_90 : Upper (oddPrimorial 13) 90 40 :=
  upper_step 12 41 90 40 0
    (by decide) prime_12 upper_12_90 (lower_trivial (oddPrimorial 12) 2)

theorem upper_14_90 : Upper (oddPrimorial 14) 90 40 :=
  upper_step 13 43 90 40 0
    (by decide) prime_13 upper_13_90 (lower_trivial (oddPrimorial 13) 2)

theorem upper_15_90 : Upper (oddPrimorial 15) 90 40 :=
  upper_step 14 47 90 40 0
    (by decide) prime_14 upper_14_90 (lower_trivial (oddPrimorial 14) 1)

theorem upper_16_90 : Upper (oddPrimorial 16) 90 40 :=
  upper_step 15 53 90 40 0
    (by decide) prime_15 upper_15_90 (lower_trivial (oddPrimorial 15) 1)

theorem upper_17_90 : Upper (oddPrimorial 17) 90 40 :=
  upper_step 16 59 90 40 0
    (by decide) prime_16 upper_16_90 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_90 : Upper (oddPrimorial 18) 90 40 :=
  upper_step 17 61 90 40 0
    (by decide) prime_17 upper_17_90 (lower_trivial (oddPrimorial 17) 1)

theorem upper_19_90 : Upper (oddPrimorial 19) 90 40 :=
  upper_step 18 67 90 40 0
    (by decide) prime_18 upper_18_90 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_90 : Upper (oddPrimorial 20) 90 40 :=
  upper_step 19 71 90 40 0
    (by decide) prime_19 upper_19_90 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_90 : Upper (oddPrimorial 21) 90 40 :=
  upper_step 20 73 90 40 0
    (by decide) prime_20 upper_20_90 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_90 : Upper (oddPrimorial 22) 90 40 :=
  upper_step 21 79 90 40 0
    (by decide) prime_21 upper_21_90 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_90 : Upper (oddPrimorial 23) 90 40 :=
  upper_step 22 83 90 40 0
    (by decide) prime_22 upper_22_90 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_90 : Upper (oddPrimorial 24) 90 40 :=
  upper_step 23 89 90 40 0
    (by decide) prime_23 upper_23_90 (lower_trivial (oddPrimorial 23) 1)

theorem lower_4_77 : Lower (oddPrimorial 4) 77 34 :=
  lower_base 77 34 wheel_lower_77

theorem lower_5_77 : Lower (oddPrimorial 5) 77 29 :=
  lower_step 4 11 77 34 5
    (by decide) prime_4 lower_4_77 upper_4_7

theorem lower_6_77 : Lower (oddPrimorial 6) 77 25 :=
  lower_step 5 13 77 29 4
    (by decide) prime_5 lower_5_77 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_6)

theorem lower_7_77 : Lower (oddPrimorial 7) 77 21 :=
  lower_step 6 17 77 25 4
    (by decide) prime_6 lower_6_77 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_5)

theorem lower_8_77 : Lower (oddPrimorial 8) 77 17 :=
  lower_step 7 19 77 21 4
    (by decide) prime_7 lower_7_77 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_5)

theorem lower_9_77 : Lower (oddPrimorial 9) 77 14 :=
  lower_step 8 23 77 17 3
    (by decide) prime_8 lower_8_77 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_4)

theorem lower_10_77 : Lower (oddPrimorial 10) 77 12 :=
  lower_step 9 29 77 14 2
    (by decide) prime_9 lower_9_77 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_3)

theorem lower_11_77 : Lower (oddPrimorial 11) 77 10 :=
  lower_step 10 31 77 12 2
    (by decide) prime_10 lower_10_77 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 10 by decide)) upper_4_3)

theorem lower_12_77 : Lower (oddPrimorial 12) 77 8 :=
  lower_step 11 37 77 10 2
    (by decide) prime_11 lower_11_77 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 11 by decide)) upper_4_3)

theorem lower_13_77 : Lower (oddPrimorial 13) 77 6 :=
  lower_step 12 41 77 8 2
    (by decide) prime_12 lower_12_77 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 12 by decide)) upper_4_2)

theorem upper_4_77 : Upper (oddPrimorial 4) 77 37 :=
  upper_base 77 37 wheel_upper_77

theorem upper_5_77 : Upper (oddPrimorial 5) 77 35 :=
  upper_step 4 11 77 37 2
    (by decide) prime_4 upper_4_77 lower_4_7

theorem upper_6_77 : Upper (oddPrimorial 6) 77 35 :=
  upper_step 5 13 77 35 0
    (by decide) prime_5 upper_5_77 (lower_trivial (oddPrimorial 5) 5)

theorem upper_7_77 : Upper (oddPrimorial 7) 77 35 :=
  upper_step 6 17 77 35 0
    (by decide) prime_6 upper_6_77 (lower_trivial (oddPrimorial 6) 4)

theorem upper_8_77 : Upper (oddPrimorial 8) 77 35 :=
  upper_step 7 19 77 35 0
    (by decide) prime_7 upper_7_77 (lower_trivial (oddPrimorial 7) 4)

theorem upper_9_77 : Upper (oddPrimorial 9) 77 35 :=
  upper_step 8 23 77 35 0
    (by decide) prime_8 upper_8_77 (lower_trivial (oddPrimorial 8) 3)

theorem upper_10_77 : Upper (oddPrimorial 10) 77 35 :=
  upper_step 9 29 77 35 0
    (by decide) prime_9 upper_9_77 (lower_trivial (oddPrimorial 9) 2)

theorem upper_11_77 : Upper (oddPrimorial 11) 77 35 :=
  upper_step 10 31 77 35 0
    (by decide) prime_10 upper_10_77 (lower_trivial (oddPrimorial 10) 2)

theorem upper_12_77 : Upper (oddPrimorial 12) 77 35 :=
  upper_step 11 37 77 35 0
    (by decide) prime_11 upper_11_77 (lower_trivial (oddPrimorial 11) 2)

theorem upper_13_77 : Upper (oddPrimorial 13) 77 35 :=
  upper_step 12 41 77 35 0
    (by decide) prime_12 upper_12_77 (lower_trivial (oddPrimorial 12) 1)

theorem upper_14_77 : Upper (oddPrimorial 14) 77 35 :=
  upper_step 13 43 77 35 0
    (by decide) prime_13 upper_13_77 (lower_trivial (oddPrimorial 13) 1)

theorem upper_15_77 : Upper (oddPrimorial 15) 77 35 :=
  upper_step 14 47 77 35 0
    (by decide) prime_14 upper_14_77 (lower_trivial (oddPrimorial 14) 1)

theorem upper_16_77 : Upper (oddPrimorial 16) 77 35 :=
  upper_step 15 53 77 35 0
    (by decide) prime_15 upper_15_77 (lower_trivial (oddPrimorial 15) 1)

theorem upper_17_77 : Upper (oddPrimorial 17) 77 35 :=
  upper_step 16 59 77 35 0
    (by decide) prime_16 upper_16_77 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_77 : Upper (oddPrimorial 18) 77 35 :=
  upper_step 17 61 77 35 0
    (by decide) prime_17 upper_17_77 (lower_trivial (oddPrimorial 17) 1)

theorem upper_19_77 : Upper (oddPrimorial 19) 77 35 :=
  upper_step 18 67 77 35 0
    (by decide) prime_18 upper_18_77 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_77 : Upper (oddPrimorial 20) 77 35 :=
  upper_step 19 71 77 35 0
    (by decide) prime_19 upper_19_77 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_77 : Upper (oddPrimorial 21) 77 35 :=
  upper_step 20 73 77 35 0
    (by decide) prime_20 upper_20_77 (lower_trivial (oddPrimorial 20) 1)

theorem lower_4_91 : Lower (oddPrimorial 4) 91 40 :=
  lower_base 91 40 wheel_lower_91

theorem lower_5_91 : Lower (oddPrimorial 5) 91 34 :=
  lower_step 4 11 91 40 6
    (by decide) prime_4 lower_4_91 upper_4_9

theorem lower_6_91 : Lower (oddPrimorial 6) 91 29 :=
  lower_step 5 13 91 34 5
    (by decide) prime_5 lower_5_91 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_7)

theorem lower_7_91 : Lower (oddPrimorial 7) 91 25 :=
  lower_step 6 17 91 29 4
    (by decide) prime_6 lower_6_91 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_6)

theorem lower_8_91 : Lower (oddPrimorial 8) 91 21 :=
  lower_step 7 19 91 25 4
    (by decide) prime_7 lower_7_91 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_5)

theorem lower_9_91 : Lower (oddPrimorial 9) 91 18 :=
  lower_step 8 23 91 21 3
    (by decide) prime_8 lower_8_91 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_4)

theorem lower_10_91 : Lower (oddPrimorial 10) 91 15 :=
  lower_step 9 29 91 18 3
    (by decide) prime_9 lower_9_91 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_4)

theorem upper_4_91 : Upper (oddPrimorial 4) 91 43 :=
  upper_base 91 43 wheel_upper_91

theorem upper_5_91 : Upper (oddPrimorial 5) 91 41 :=
  upper_step 4 11 91 43 2
    (by decide) prime_4 upper_4_91 lower_4_8

theorem upper_6_91 : Upper (oddPrimorial 6) 91 40 :=
  upper_step 5 13 91 41 1
    (by decide) prime_5 upper_5_91 lower_5_7

theorem upper_7_91 : Upper (oddPrimorial 7) 91 40 :=
  upper_step 6 17 91 40 0
    (by decide) prime_6 upper_6_91 (lower_trivial (oddPrimorial 6) 5)

theorem upper_8_91 : Upper (oddPrimorial 8) 91 40 :=
  upper_step 7 19 91 40 0
    (by decide) prime_7 upper_7_91 (lower_trivial (oddPrimorial 7) 4)

theorem upper_9_91 : Upper (oddPrimorial 9) 91 40 :=
  upper_step 8 23 91 40 0
    (by decide) prime_8 upper_8_91 (lower_trivial (oddPrimorial 8) 3)

theorem upper_10_91 : Upper (oddPrimorial 10) 91 40 :=
  upper_step 9 29 91 40 0
    (by decide) prime_9 upper_9_91 (lower_trivial (oddPrimorial 9) 3)

theorem upper_11_91 : Upper (oddPrimorial 11) 91 40 :=
  upper_step 10 31 91 40 0
    (by decide) prime_10 upper_10_91 (lower_trivial (oddPrimorial 10) 2)

theorem upper_12_91 : Upper (oddPrimorial 12) 91 40 :=
  upper_step 11 37 91 40 0
    (by decide) prime_11 upper_11_91 (lower_trivial (oddPrimorial 11) 2)

theorem upper_13_91 : Upper (oddPrimorial 13) 91 40 :=
  upper_step 12 41 91 40 0
    (by decide) prime_12 upper_12_91 (lower_trivial (oddPrimorial 12) 2)

theorem upper_14_91 : Upper (oddPrimorial 14) 91 40 :=
  upper_step 13 43 91 40 0
    (by decide) prime_13 upper_13_91 (lower_trivial (oddPrimorial 13) 2)

theorem upper_15_91 : Upper (oddPrimorial 15) 91 40 :=
  upper_step 14 47 91 40 0
    (by decide) prime_14 upper_14_91 (lower_trivial (oddPrimorial 14) 1)

theorem upper_16_91 : Upper (oddPrimorial 16) 91 40 :=
  upper_step 15 53 91 40 0
    (by decide) prime_15 upper_15_91 (lower_trivial (oddPrimorial 15) 1)

theorem upper_17_91 : Upper (oddPrimorial 17) 91 40 :=
  upper_step 16 59 91 40 0
    (by decide) prime_16 upper_16_91 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_91 : Upper (oddPrimorial 18) 91 40 :=
  upper_step 17 61 91 40 0
    (by decide) prime_17 upper_17_91 (lower_trivial (oddPrimorial 17) 1)

theorem upper_19_91 : Upper (oddPrimorial 19) 91 40 :=
  upper_step 18 67 91 40 0
    (by decide) prime_18 upper_18_91 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_91 : Upper (oddPrimorial 20) 91 40 :=
  upper_step 19 71 91 40 0
    (by decide) prime_19 upper_19_91 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_91 : Upper (oddPrimorial 21) 91 40 :=
  upper_step 20 73 91 40 0
    (by decide) prime_20 upper_20_91 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_91 : Upper (oddPrimorial 22) 91 40 :=
  upper_step 21 79 91 40 0
    (by decide) prime_21 upper_21_91 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_91 : Upper (oddPrimorial 23) 91 40 :=
  upper_step 22 83 91 40 0
    (by decide) prime_22 upper_22_91 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_91 : Upper (oddPrimorial 24) 91 40 :=
  upper_step 23 89 91 40 0
    (by decide) prime_23 upper_23_91 (lower_trivial (oddPrimorial 23) 1)

theorem lower_4_74 : Lower (oddPrimorial 4) 74 32 :=
  lower_base 74 32 wheel_lower_74

theorem lower_5_74 : Lower (oddPrimorial 5) 74 27 :=
  lower_step 4 11 74 32 5
    (by decide) prime_4 lower_4_74 upper_4_7

theorem lower_6_74 : Lower (oddPrimorial 6) 74 23 :=
  lower_step 5 13 74 27 4
    (by decide) prime_5 lower_5_74 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_6)

theorem lower_7_74 : Lower (oddPrimorial 7) 74 19 :=
  lower_step 6 17 74 23 4
    (by decide) prime_6 lower_6_74 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_5)

theorem lower_8_74 : Lower (oddPrimorial 8) 74 16 :=
  lower_step 7 19 74 19 3
    (by decide) prime_7 lower_7_74 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_4)

theorem lower_9_74 : Lower (oddPrimorial 9) 74 13 :=
  lower_step 8 23 74 16 3
    (by decide) prime_8 lower_8_74 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_4)

theorem lower_10_74 : Lower (oddPrimorial 10) 74 11 :=
  lower_step 9 29 74 13 2
    (by decide) prime_9 lower_9_74 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_3)

theorem lower_11_74 : Lower (oddPrimorial 11) 74 9 :=
  lower_step 10 31 74 11 2
    (by decide) prime_10 lower_10_74 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 10 by decide)) upper_4_3)

theorem lower_12_74 : Lower (oddPrimorial 12) 74 7 :=
  lower_step 11 37 74 9 2
    (by decide) prime_11 lower_11_74 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 11 by decide)) upper_4_2)

theorem upper_4_74 : Upper (oddPrimorial 4) 74 36 :=
  upper_base 74 36 wheel_upper_74

theorem upper_5_74 : Upper (oddPrimorial 5) 74 35 :=
  upper_step 4 11 74 36 1
    (by decide) prime_4 upper_4_74 lower_4_6

theorem upper_6_74 : Upper (oddPrimorial 6) 74 35 :=
  upper_step 5 13 74 35 0
    (by decide) prime_5 upper_5_74 (lower_trivial (oddPrimorial 5) 5)

theorem upper_7_74 : Upper (oddPrimorial 7) 74 35 :=
  upper_step 6 17 74 35 0
    (by decide) prime_6 upper_6_74 (lower_trivial (oddPrimorial 6) 4)

theorem upper_8_74 : Upper (oddPrimorial 8) 74 35 :=
  upper_step 7 19 74 35 0
    (by decide) prime_7 upper_7_74 (lower_trivial (oddPrimorial 7) 3)

theorem upper_9_74 : Upper (oddPrimorial 9) 74 35 :=
  upper_step 8 23 74 35 0
    (by decide) prime_8 upper_8_74 (lower_trivial (oddPrimorial 8) 3)

theorem upper_10_74 : Upper (oddPrimorial 10) 74 35 :=
  upper_step 9 29 74 35 0
    (by decide) prime_9 upper_9_74 (lower_trivial (oddPrimorial 9) 2)

theorem upper_11_74 : Upper (oddPrimorial 11) 74 35 :=
  upper_step 10 31 74 35 0
    (by decide) prime_10 upper_10_74 (lower_trivial (oddPrimorial 10) 2)

theorem upper_12_74 : Upper (oddPrimorial 12) 74 35 :=
  upper_step 11 37 74 35 0
    (by decide) prime_11 upper_11_74 (lower_trivial (oddPrimorial 11) 2)

theorem upper_13_74 : Upper (oddPrimorial 13) 74 35 :=
  upper_step 12 41 74 35 0
    (by decide) prime_12 upper_12_74 (lower_trivial (oddPrimorial 12) 1)

theorem upper_14_74 : Upper (oddPrimorial 14) 74 35 :=
  upper_step 13 43 74 35 0
    (by decide) prime_13 upper_13_74 (lower_trivial (oddPrimorial 13) 1)

theorem upper_15_74 : Upper (oddPrimorial 15) 74 35 :=
  upper_step 14 47 74 35 0
    (by decide) prime_14 upper_14_74 (lower_trivial (oddPrimorial 14) 1)

theorem upper_16_74 : Upper (oddPrimorial 16) 74 35 :=
  upper_step 15 53 74 35 0
    (by decide) prime_15 upper_15_74 (lower_trivial (oddPrimorial 15) 1)

theorem upper_17_74 : Upper (oddPrimorial 17) 74 35 :=
  upper_step 16 59 74 35 0
    (by decide) prime_16 upper_16_74 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_74 : Upper (oddPrimorial 18) 74 35 :=
  upper_step 17 61 74 35 0
    (by decide) prime_17 upper_17_74 (lower_trivial (oddPrimorial 17) 1)

theorem upper_19_74 : Upper (oddPrimorial 19) 74 35 :=
  upper_step 18 67 74 35 0
    (by decide) prime_18 upper_18_74 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_74 : Upper (oddPrimorial 20) 74 35 :=
  upper_step 19 71 74 35 0
    (by decide) prime_19 upper_19_74 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_74 : Upper (oddPrimorial 21) 74 35 :=
  upper_step 20 73 74 35 0
    (by decide) prime_20 upper_20_74 (lower_trivial (oddPrimorial 20) 1)

theorem lower_4_112 : Lower (oddPrimorial 4) 112 50 :=
  lower_base 112 2 wheel_lower_7

theorem upper_4_112 : Upper (oddPrimorial 4) 112 53 :=
  upper_base 112 5 wheel_upper_7

theorem upper_5_112 : Upper (oddPrimorial 5) 112 51 :=
  upper_step 4 11 112 53 2
    (by decide) prime_4 upper_4_112 lower_4_10

theorem upper_6_112 : Upper (oddPrimorial 6) 112 50 :=
  upper_step 5 13 112 51 1
    (by decide) prime_5 upper_5_112 lower_5_8

theorem upper_7_112 : Upper (oddPrimorial 7) 112 50 :=
  upper_step 6 17 112 50 0
    (by decide) prime_6 upper_6_112 (lower_trivial (oddPrimorial 6) 6)

theorem upper_8_112 : Upper (oddPrimorial 8) 112 50 :=
  upper_step 7 19 112 50 0
    (by decide) prime_7 upper_7_112 (lower_trivial (oddPrimorial 7) 5)

theorem upper_9_112 : Upper (oddPrimorial 9) 112 50 :=
  upper_step 8 23 112 50 0
    (by decide) prime_8 upper_8_112 (lower_trivial (oddPrimorial 8) 4)

theorem upper_10_112 : Upper (oddPrimorial 10) 112 50 :=
  upper_step 9 29 112 50 0
    (by decide) prime_9 upper_9_112 (lower_trivial (oddPrimorial 9) 3)

theorem upper_11_112 : Upper (oddPrimorial 11) 112 50 :=
  upper_step 10 31 112 50 0
    (by decide) prime_10 upper_10_112 (lower_trivial (oddPrimorial 10) 3)

theorem upper_12_112 : Upper (oddPrimorial 12) 112 50 :=
  upper_step 11 37 112 50 0
    (by decide) prime_11 upper_11_112 (lower_trivial (oddPrimorial 11) 3)

theorem upper_13_112 : Upper (oddPrimorial 13) 112 50 :=
  upper_step 12 41 112 50 0
    (by decide) prime_12 upper_12_112 (lower_trivial (oddPrimorial 12) 2)

theorem upper_14_112 : Upper (oddPrimorial 14) 112 50 :=
  upper_step 13 43 112 50 0
    (by decide) prime_13 upper_13_112 (lower_trivial (oddPrimorial 13) 2)

theorem upper_15_112 : Upper (oddPrimorial 15) 112 50 :=
  upper_step 14 47 112 50 0
    (by decide) prime_14 upper_14_112 (lower_trivial (oddPrimorial 14) 2)

theorem upper_16_112 : Upper (oddPrimorial 16) 112 50 :=
  upper_step 15 53 112 50 0
    (by decide) prime_15 upper_15_112 (lower_trivial (oddPrimorial 15) 2)

theorem upper_17_112 : Upper (oddPrimorial 17) 112 50 :=
  upper_step 16 59 112 50 0
    (by decide) prime_16 upper_16_112 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_112 : Upper (oddPrimorial 18) 112 50 :=
  upper_step 17 61 112 50 0
    (by decide) prime_17 upper_17_112 (lower_trivial (oddPrimorial 17) 1)

theorem upper_19_112 : Upper (oddPrimorial 19) 112 50 :=
  upper_step 18 67 112 50 0
    (by decide) prime_18 upper_18_112 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_112 : Upper (oddPrimorial 20) 112 50 :=
  upper_step 19 71 112 50 0
    (by decide) prime_19 upper_19_112 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_112 : Upper (oddPrimorial 21) 112 50 :=
  upper_step 20 73 112 50 0
    (by decide) prime_20 upper_20_112 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_112 : Upper (oddPrimorial 22) 112 50 :=
  upper_step 21 79 112 50 0
    (by decide) prime_21 upper_21_112 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_112 : Upper (oddPrimorial 23) 112 50 :=
  upper_step 22 83 112 50 0
    (by decide) prime_22 upper_22_112 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_112 : Upper (oddPrimorial 24) 112 50 :=
  upper_step 23 89 112 50 0
    (by decide) prime_23 upper_23_112 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_112 : Upper (oddPrimorial 25) 112 50 :=
  upper_step 24 97 112 50 0
    (by decide) prime_24 upper_24_112 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_112 : Upper (oddPrimorial 26) 112 50 :=
  upper_step 25 101 112 50 0
    (by decide) prime_25 upper_25_112 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_112 : Upper (oddPrimorial 27) 112 50 :=
  upper_step 26 103 112 50 0
    (by decide) prime_26 upper_26_112 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_112 : Upper (oddPrimorial 28) 112 50 :=
  upper_step 27 107 112 50 0
    (by decide) prime_27 upper_27_112 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_112 : Upper (oddPrimorial 29) 112 50 :=
  upper_step 28 109 112 50 0
    (by decide) prime_28 upper_28_112 (lower_trivial (oddPrimorial 28) 1)

theorem lower_4_94 : Lower (oddPrimorial 4) 94 41 :=
  lower_base 94 41 wheel_lower_94

theorem lower_5_94 : Lower (oddPrimorial 5) 94 35 :=
  lower_step 4 11 94 41 6
    (by decide) prime_4 lower_4_94 upper_4_9

theorem lower_6_94 : Lower (oddPrimorial 6) 94 30 :=
  lower_step 5 13 94 35 5
    (by decide) prime_5 lower_5_94 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_8)

theorem lower_7_94 : Lower (oddPrimorial 7) 94 26 :=
  lower_step 6 17 94 30 4
    (by decide) prime_6 lower_6_94 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_6)

theorem lower_8_94 : Lower (oddPrimorial 8) 94 22 :=
  lower_step 7 19 94 26 4
    (by decide) prime_7 lower_7_94 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_5)

theorem upper_4_94 : Upper (oddPrimorial 4) 94 45 :=
  upper_base 94 45 wheel_upper_94

theorem upper_5_94 : Upper (oddPrimorial 5) 94 43 :=
  upper_step 4 11 94 45 2
    (by decide) prime_4 upper_4_94 lower_4_8

theorem upper_6_94 : Upper (oddPrimorial 6) 94 42 :=
  upper_step 5 13 94 43 1
    (by decide) prime_5 upper_5_94 lower_5_7

theorem upper_7_94 : Upper (oddPrimorial 7) 94 42 :=
  upper_step 6 17 94 42 0
    (by decide) prime_6 upper_6_94 (lower_trivial (oddPrimorial 6) 5)

theorem upper_8_94 : Upper (oddPrimorial 8) 94 42 :=
  upper_step 7 19 94 42 0
    (by decide) prime_7 upper_7_94 (lower_trivial (oddPrimorial 7) 4)

theorem upper_9_94 : Upper (oddPrimorial 9) 94 42 :=
  upper_step 8 23 94 42 0
    (by decide) prime_8 upper_8_94 (lower_trivial (oddPrimorial 8) 4)

theorem upper_10_94 : Upper (oddPrimorial 10) 94 42 :=
  upper_step 9 29 94 42 0
    (by decide) prime_9 upper_9_94 (lower_trivial (oddPrimorial 9) 3)

theorem upper_11_94 : Upper (oddPrimorial 11) 94 42 :=
  upper_step 10 31 94 42 0
    (by decide) prime_10 upper_10_94 (lower_trivial (oddPrimorial 10) 3)

theorem upper_12_94 : Upper (oddPrimorial 12) 94 42 :=
  upper_step 11 37 94 42 0
    (by decide) prime_11 upper_11_94 (lower_trivial (oddPrimorial 11) 2)

theorem upper_13_94 : Upper (oddPrimorial 13) 94 42 :=
  upper_step 12 41 94 42 0
    (by decide) prime_12 upper_12_94 (lower_trivial (oddPrimorial 12) 2)

theorem upper_14_94 : Upper (oddPrimorial 14) 94 42 :=
  upper_step 13 43 94 42 0
    (by decide) prime_13 upper_13_94 (lower_trivial (oddPrimorial 13) 2)

theorem upper_15_94 : Upper (oddPrimorial 15) 94 42 :=
  upper_step 14 47 94 42 0
    (by decide) prime_14 upper_14_94 (lower_trivial (oddPrimorial 14) 2)

theorem upper_16_94 : Upper (oddPrimorial 16) 94 42 :=
  upper_step 15 53 94 42 0
    (by decide) prime_15 upper_15_94 (lower_trivial (oddPrimorial 15) 1)

theorem upper_17_94 : Upper (oddPrimorial 17) 94 42 :=
  upper_step 16 59 94 42 0
    (by decide) prime_16 upper_16_94 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_94 : Upper (oddPrimorial 18) 94 42 :=
  upper_step 17 61 94 42 0
    (by decide) prime_17 upper_17_94 (lower_trivial (oddPrimorial 17) 1)

theorem upper_19_94 : Upper (oddPrimorial 19) 94 42 :=
  upper_step 18 67 94 42 0
    (by decide) prime_18 upper_18_94 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_94 : Upper (oddPrimorial 20) 94 42 :=
  upper_step 19 71 94 42 0
    (by decide) prime_19 upper_19_94 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_94 : Upper (oddPrimorial 21) 94 42 :=
  upper_step 20 73 94 42 0
    (by decide) prime_20 upper_20_94 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_94 : Upper (oddPrimorial 22) 94 42 :=
  upper_step 21 79 94 42 0
    (by decide) prime_21 upper_21_94 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_94 : Upper (oddPrimorial 23) 94 42 :=
  upper_step 22 83 94 42 0
    (by decide) prime_22 upper_22_94 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_94 : Upper (oddPrimorial 24) 94 42 :=
  upper_step 23 89 94 42 0
    (by decide) prime_23 upper_23_94 (lower_trivial (oddPrimorial 23) 1)

theorem lower_4_62 : Lower (oddPrimorial 4) 62 27 :=
  lower_base 62 27 wheel_lower_62

theorem lower_5_62 : Lower (oddPrimorial 5) 62 23 :=
  lower_step 4 11 62 27 4
    (by decide) prime_4 lower_4_62 upper_4_6

theorem lower_6_62 : Lower (oddPrimorial 6) 62 19 :=
  lower_step 5 13 62 23 4
    (by decide) prime_5 lower_5_62 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_5)

theorem lower_7_62 : Lower (oddPrimorial 7) 62 16 :=
  lower_step 6 17 62 19 3
    (by decide) prime_6 lower_6_62 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_4)

theorem lower_8_62 : Lower (oddPrimorial 8) 62 13 :=
  lower_step 7 19 62 16 3
    (by decide) prime_7 lower_7_62 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_4)

theorem lower_9_62 : Lower (oddPrimorial 9) 62 11 :=
  lower_step 8 23 62 13 2
    (by decide) prime_8 lower_8_62 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_3)

theorem lower_10_62 : Lower (oddPrimorial 10) 62 9 :=
  lower_step 9 29 62 11 2
    (by decide) prime_9 lower_9_62 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_3)

theorem lower_11_62 : Lower (oddPrimorial 11) 62 7 :=
  lower_step 10 31 62 9 2
    (by decide) prime_10 lower_10_62 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 10 by decide)) upper_4_2)

theorem lower_12_62 : Lower (oddPrimorial 12) 62 5 :=
  lower_step 11 37 62 7 2
    (by decide) prime_11 lower_11_62 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 11 by decide)) upper_4_2)

theorem lower_13_62 : Lower (oddPrimorial 13) 62 3 :=
  lower_step 12 41 62 5 2
    (by decide) prime_12 lower_12_62 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 12 by decide)) upper_4_2)

theorem upper_4_62 : Upper (oddPrimorial 4) 62 30 :=
  upper_base 62 30 wheel_upper_62

theorem upper_5_62 : Upper (oddPrimorial 5) 62 29 :=
  upper_step 4 11 62 30 1
    (by decide) prime_4 upper_4_62 lower_4_5

theorem upper_6_62 : Upper (oddPrimorial 6) 62 29 :=
  upper_step 5 13 62 29 0
    (by decide) prime_5 upper_5_62 (lower_trivial (oddPrimorial 5) 4)

theorem upper_7_62 : Upper (oddPrimorial 7) 62 29 :=
  upper_step 6 17 62 29 0
    (by decide) prime_6 upper_6_62 (lower_trivial (oddPrimorial 6) 3)

theorem upper_8_62 : Upper (oddPrimorial 8) 62 29 :=
  upper_step 7 19 62 29 0
    (by decide) prime_7 upper_7_62 (lower_trivial (oddPrimorial 7) 3)

theorem upper_9_62 : Upper (oddPrimorial 9) 62 29 :=
  upper_step 8 23 62 29 0
    (by decide) prime_8 upper_8_62 (lower_trivial (oddPrimorial 8) 2)

theorem upper_10_62 : Upper (oddPrimorial 10) 62 29 :=
  upper_step 9 29 62 29 0
    (by decide) prime_9 upper_9_62 (lower_trivial (oddPrimorial 9) 2)

theorem upper_11_62 : Upper (oddPrimorial 11) 62 29 :=
  upper_step 10 31 62 29 0
    (by decide) prime_10 upper_10_62 (lower_trivial (oddPrimorial 10) 2)

theorem upper_12_62 : Upper (oddPrimorial 12) 62 29 :=
  upper_step 11 37 62 29 0
    (by decide) prime_11 upper_11_62 (lower_trivial (oddPrimorial 11) 1)

theorem upper_13_62 : Upper (oddPrimorial 13) 62 29 :=
  upper_step 12 41 62 29 0
    (by decide) prime_12 upper_12_62 (lower_trivial (oddPrimorial 12) 1)

theorem upper_14_62 : Upper (oddPrimorial 14) 62 29 :=
  upper_step 13 43 62 29 0
    (by decide) prime_13 upper_13_62 (lower_trivial (oddPrimorial 13) 1)

theorem upper_15_62 : Upper (oddPrimorial 15) 62 29 :=
  upper_step 14 47 62 29 0
    (by decide) prime_14 upper_14_62 (lower_trivial (oddPrimorial 14) 1)

theorem upper_16_62 : Upper (oddPrimorial 16) 62 29 :=
  upper_step 15 53 62 29 0
    (by decide) prime_15 upper_15_62 (lower_trivial (oddPrimorial 15) 1)

theorem upper_17_62 : Upper (oddPrimorial 17) 62 29 :=
  upper_step 16 59 62 29 0
    (by decide) prime_16 upper_16_62 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_62 : Upper (oddPrimorial 18) 62 29 :=
  upper_step 17 61 62 29 0
    (by decide) prime_17 upper_17_62 (lower_trivial (oddPrimorial 17) 1)

theorem lower_4_84 : Lower (oddPrimorial 4) 84 37 :=
  lower_base 84 37 wheel_lower_84

theorem lower_5_84 : Lower (oddPrimorial 5) 84 32 :=
  lower_step 4 11 84 37 5
    (by decide) prime_4 lower_4_84 upper_4_8

theorem lower_6_84 : Lower (oddPrimorial 6) 84 27 :=
  lower_step 5 13 84 32 5
    (by decide) prime_5 lower_5_84 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_7)

theorem lower_7_84 : Lower (oddPrimorial 7) 84 23 :=
  lower_step 6 17 84 27 4
    (by decide) prime_6 lower_6_84 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_5)

theorem upper_4_84 : Upper (oddPrimorial 4) 84 40 :=
  upper_base 84 40 wheel_upper_84

theorem upper_5_84 : Upper (oddPrimorial 5) 84 38 :=
  upper_step 4 11 84 40 2
    (by decide) prime_4 upper_4_84 lower_4_7

theorem upper_6_84 : Upper (oddPrimorial 6) 84 38 :=
  upper_step 5 13 84 38 0
    (by decide) prime_5 upper_5_84 (lower_trivial (oddPrimorial 5) 6)

theorem upper_7_84 : Upper (oddPrimorial 7) 84 38 :=
  upper_step 6 17 84 38 0
    (by decide) prime_6 upper_6_84 (lower_trivial (oddPrimorial 6) 4)

theorem upper_8_84 : Upper (oddPrimorial 8) 84 38 :=
  upper_step 7 19 84 38 0
    (by decide) prime_7 upper_7_84 (lower_trivial (oddPrimorial 7) 4)

theorem upper_9_84 : Upper (oddPrimorial 9) 84 38 :=
  upper_step 8 23 84 38 0
    (by decide) prime_8 upper_8_84 (lower_trivial (oddPrimorial 8) 3)

theorem upper_10_84 : Upper (oddPrimorial 10) 84 38 :=
  upper_step 9 29 84 38 0
    (by decide) prime_9 upper_9_84 (lower_trivial (oddPrimorial 9) 2)

theorem upper_11_84 : Upper (oddPrimorial 11) 84 38 :=
  upper_step 10 31 84 38 0
    (by decide) prime_10 upper_10_84 (lower_trivial (oddPrimorial 10) 2)

theorem upper_12_84 : Upper (oddPrimorial 12) 84 38 :=
  upper_step 11 37 84 38 0
    (by decide) prime_11 upper_11_84 (lower_trivial (oddPrimorial 11) 2)

theorem upper_13_84 : Upper (oddPrimorial 13) 84 38 :=
  upper_step 12 41 84 38 0
    (by decide) prime_12 upper_12_84 (lower_trivial (oddPrimorial 12) 2)

theorem upper_14_84 : Upper (oddPrimorial 14) 84 38 :=
  upper_step 13 43 84 38 0
    (by decide) prime_13 upper_13_84 (lower_trivial (oddPrimorial 13) 1)

theorem upper_15_84 : Upper (oddPrimorial 15) 84 38 :=
  upper_step 14 47 84 38 0
    (by decide) prime_14 upper_14_84 (lower_trivial (oddPrimorial 14) 1)

theorem upper_16_84 : Upper (oddPrimorial 16) 84 38 :=
  upper_step 15 53 84 38 0
    (by decide) prime_15 upper_15_84 (lower_trivial (oddPrimorial 15) 1)

theorem upper_17_84 : Upper (oddPrimorial 17) 84 38 :=
  upper_step 16 59 84 38 0
    (by decide) prime_16 upper_16_84 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_84 : Upper (oddPrimorial 18) 84 38 :=
  upper_step 17 61 84 38 0
    (by decide) prime_17 upper_17_84 (lower_trivial (oddPrimorial 17) 1)

theorem upper_19_84 : Upper (oddPrimorial 19) 84 38 :=
  upper_step 18 67 84 38 0
    (by decide) prime_18 upper_18_84 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_84 : Upper (oddPrimorial 20) 84 38 :=
  upper_step 19 71 84 38 0
    (by decide) prime_19 upper_19_84 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_84 : Upper (oddPrimorial 21) 84 38 :=
  upper_step 20 73 84 38 0
    (by decide) prime_20 upper_20_84 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_84 : Upper (oddPrimorial 22) 84 38 :=
  upper_step 21 79 84 38 0
    (by decide) prime_21 upper_21_84 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_84 : Upper (oddPrimorial 23) 84 38 :=
  upper_step 22 83 84 38 0
    (by decide) prime_22 upper_22_84 (lower_trivial (oddPrimorial 22) 1)

theorem lower_4_87 : Lower (oddPrimorial 4) 87 38 :=
  lower_base 87 38 wheel_lower_87

theorem lower_5_87 : Lower (oddPrimorial 5) 87 33 :=
  lower_step 4 11 87 38 5
    (by decide) prime_4 lower_4_87 upper_4_8

theorem lower_6_87 : Lower (oddPrimorial 6) 87 28 :=
  lower_step 5 13 87 33 5
    (by decide) prime_5 lower_5_87 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_7)

theorem upper_4_87 : Upper (oddPrimorial 4) 87 41 :=
  upper_base 87 41 wheel_upper_87

theorem upper_5_87 : Upper (oddPrimorial 5) 87 39 :=
  upper_step 4 11 87 41 2
    (by decide) prime_4 upper_4_87 lower_4_7

theorem upper_6_87 : Upper (oddPrimorial 6) 87 39 :=
  upper_step 5 13 87 39 0
    (by decide) prime_5 upper_5_87 (lower_trivial (oddPrimorial 5) 6)

theorem upper_7_87 : Upper (oddPrimorial 7) 87 39 :=
  upper_step 6 17 87 39 0
    (by decide) prime_6 upper_6_87 (lower_trivial (oddPrimorial 6) 5)

theorem upper_8_87 : Upper (oddPrimorial 8) 87 39 :=
  upper_step 7 19 87 39 0
    (by decide) prime_7 upper_7_87 (lower_trivial (oddPrimorial 7) 4)

theorem upper_9_87 : Upper (oddPrimorial 9) 87 39 :=
  upper_step 8 23 87 39 0
    (by decide) prime_8 upper_8_87 (lower_trivial (oddPrimorial 8) 3)

theorem upper_10_87 : Upper (oddPrimorial 10) 87 39 :=
  upper_step 9 29 87 39 0
    (by decide) prime_9 upper_9_87 (lower_trivial (oddPrimorial 9) 3)

theorem upper_11_87 : Upper (oddPrimorial 11) 87 39 :=
  upper_step 10 31 87 39 0
    (by decide) prime_10 upper_10_87 (lower_trivial (oddPrimorial 10) 2)

theorem upper_12_87 : Upper (oddPrimorial 12) 87 39 :=
  upper_step 11 37 87 39 0
    (by decide) prime_11 upper_11_87 (lower_trivial (oddPrimorial 11) 2)

theorem upper_13_87 : Upper (oddPrimorial 13) 87 39 :=
  upper_step 12 41 87 39 0
    (by decide) prime_12 upper_12_87 (lower_trivial (oddPrimorial 12) 2)

theorem upper_14_87 : Upper (oddPrimorial 14) 87 39 :=
  upper_step 13 43 87 39 0
    (by decide) prime_13 upper_13_87 (lower_trivial (oddPrimorial 13) 2)

theorem upper_15_87 : Upper (oddPrimorial 15) 87 39 :=
  upper_step 14 47 87 39 0
    (by decide) prime_14 upper_14_87 (lower_trivial (oddPrimorial 14) 1)

theorem upper_16_87 : Upper (oddPrimorial 16) 87 39 :=
  upper_step 15 53 87 39 0
    (by decide) prime_15 upper_15_87 (lower_trivial (oddPrimorial 15) 1)

theorem upper_17_87 : Upper (oddPrimorial 17) 87 39 :=
  upper_step 16 59 87 39 0
    (by decide) prime_16 upper_16_87 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_87 : Upper (oddPrimorial 18) 87 39 :=
  upper_step 17 61 87 39 0
    (by decide) prime_17 upper_17_87 (lower_trivial (oddPrimorial 17) 1)

theorem upper_19_87 : Upper (oddPrimorial 19) 87 39 :=
  upper_step 18 67 87 39 0
    (by decide) prime_18 upper_18_87 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_87 : Upper (oddPrimorial 20) 87 39 :=
  upper_step 19 71 87 39 0
    (by decide) prime_19 upper_19_87 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_87 : Upper (oddPrimorial 21) 87 39 :=
  upper_step 20 73 87 39 0
    (by decide) prime_20 upper_20_87 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_87 : Upper (oddPrimorial 22) 87 39 :=
  upper_step 21 79 87 39 0
    (by decide) prime_21 upper_21_87 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_87 : Upper (oddPrimorial 23) 87 39 :=
  upper_step 22 83 87 39 0
    (by decide) prime_22 upper_22_87 (lower_trivial (oddPrimorial 22) 1)

theorem upper_4_68 : Upper (oddPrimorial 4) 68 33 :=
  upper_base 68 33 wheel_upper_68

theorem lower_4_68 : Lower (oddPrimorial 4) 68 29 :=
  lower_base 68 29 wheel_lower_68

theorem lower_5_68 : Lower (oddPrimorial 5) 68 24 :=
  lower_step 4 11 68 29 5
    (by decide) prime_4 lower_4_68 upper_4_7

theorem lower_6_68 : Lower (oddPrimorial 6) 68 20 :=
  lower_step 5 13 68 24 4
    (by decide) prime_5 lower_5_68 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_6)

theorem lower_7_68 : Lower (oddPrimorial 7) 68 17 :=
  lower_step 6 17 68 20 3
    (by decide) prime_6 lower_6_68 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_4)

theorem lower_8_68 : Lower (oddPrimorial 8) 68 14 :=
  lower_step 7 19 68 17 3
    (by decide) prime_7 lower_7_68 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_4)

theorem lower_9_68 : Lower (oddPrimorial 9) 68 12 :=
  lower_step 8 23 68 14 2
    (by decide) prime_8 lower_8_68 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_3)

theorem upper_5_68 : Upper (oddPrimorial 5) 68 32 :=
  upper_step 4 11 68 33 1
    (by decide) prime_4 upper_4_68 lower_4_6

theorem upper_6_68 : Upper (oddPrimorial 6) 68 32 :=
  upper_step 5 13 68 32 0
    (by decide) prime_5 upper_5_68 (lower_trivial (oddPrimorial 5) 5)

theorem upper_7_68 : Upper (oddPrimorial 7) 68 32 :=
  upper_step 6 17 68 32 0
    (by decide) prime_6 upper_6_68 (lower_trivial (oddPrimorial 6) 4)

theorem upper_8_68 : Upper (oddPrimorial 8) 68 32 :=
  upper_step 7 19 68 32 0
    (by decide) prime_7 upper_7_68 (lower_trivial (oddPrimorial 7) 3)

theorem upper_9_68 : Upper (oddPrimorial 9) 68 32 :=
  upper_step 8 23 68 32 0
    (by decide) prime_8 upper_8_68 (lower_trivial (oddPrimorial 8) 2)

theorem upper_10_68 : Upper (oddPrimorial 10) 68 32 :=
  upper_step 9 29 68 32 0
    (by decide) prime_9 upper_9_68 (lower_trivial (oddPrimorial 9) 2)

theorem upper_11_68 : Upper (oddPrimorial 11) 68 32 :=
  upper_step 10 31 68 32 0
    (by decide) prime_10 upper_10_68 (lower_trivial (oddPrimorial 10) 2)

theorem upper_12_68 : Upper (oddPrimorial 12) 68 32 :=
  upper_step 11 37 68 32 0
    (by decide) prime_11 upper_11_68 (lower_trivial (oddPrimorial 11) 1)

theorem upper_13_68 : Upper (oddPrimorial 13) 68 32 :=
  upper_step 12 41 68 32 0
    (by decide) prime_12 upper_12_68 (lower_trivial (oddPrimorial 12) 1)

theorem upper_14_68 : Upper (oddPrimorial 14) 68 32 :=
  upper_step 13 43 68 32 0
    (by decide) prime_13 upper_13_68 (lower_trivial (oddPrimorial 13) 1)

theorem upper_15_68 : Upper (oddPrimorial 15) 68 32 :=
  upper_step 14 47 68 32 0
    (by decide) prime_14 upper_14_68 (lower_trivial (oddPrimorial 14) 1)

theorem upper_16_68 : Upper (oddPrimorial 16) 68 32 :=
  upper_step 15 53 68 32 0
    (by decide) prime_15 upper_15_68 (lower_trivial (oddPrimorial 15) 1)

theorem upper_17_68 : Upper (oddPrimorial 17) 68 32 :=
  upper_step 16 59 68 32 0
    (by decide) prime_16 upper_16_68 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_68 : Upper (oddPrimorial 18) 68 32 :=
  upper_step 17 61 68 32 0
    (by decide) prime_17 upper_17_68 (lower_trivial (oddPrimorial 17) 1)

theorem upper_19_68 : Upper (oddPrimorial 19) 68 32 :=
  upper_step 18 67 68 32 0
    (by decide) prime_18 upper_18_68 (lower_trivial (oddPrimorial 18) 1)

theorem lower_4_66 : Lower (oddPrimorial 4) 66 29 :=
  lower_base 66 29 wheel_lower_66

theorem lower_5_66 : Lower (oddPrimorial 5) 66 25 :=
  lower_step 4 11 66 29 4
    (by decide) prime_4 lower_4_66 upper_4_6

theorem lower_6_66 : Lower (oddPrimorial 6) 66 21 :=
  lower_step 5 13 66 25 4
    (by decide) prime_5 lower_5_66 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_6)

theorem lower_7_66 : Lower (oddPrimorial 7) 66 18 :=
  lower_step 6 17 66 21 3
    (by decide) prime_6 lower_6_66 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_4)

theorem lower_8_66 : Lower (oddPrimorial 8) 66 15 :=
  lower_step 7 19 66 18 3
    (by decide) prime_7 lower_7_66 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_4)

theorem lower_9_66 : Lower (oddPrimorial 9) 66 13 :=
  lower_step 8 23 66 15 2
    (by decide) prime_8 lower_8_66 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_3)

theorem lower_10_66 : Lower (oddPrimorial 10) 66 11 :=
  lower_step 9 29 66 13 2
    (by decide) prime_9 lower_9_66 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_3)

theorem upper_4_66 : Upper (oddPrimorial 4) 66 32 :=
  upper_base 66 32 wheel_upper_66

theorem upper_5_66 : Upper (oddPrimorial 5) 66 31 :=
  upper_step 4 11 66 32 1
    (by decide) prime_4 upper_4_66 lower_4_6

theorem upper_6_66 : Upper (oddPrimorial 6) 66 31 :=
  upper_step 5 13 66 31 0
    (by decide) prime_5 upper_5_66 (lower_trivial (oddPrimorial 5) 5)

theorem upper_7_66 : Upper (oddPrimorial 7) 66 31 :=
  upper_step 6 17 66 31 0
    (by decide) prime_6 upper_6_66 (lower_trivial (oddPrimorial 6) 3)

theorem upper_8_66 : Upper (oddPrimorial 8) 66 31 :=
  upper_step 7 19 66 31 0
    (by decide) prime_7 upper_7_66 (lower_trivial (oddPrimorial 7) 3)

theorem upper_9_66 : Upper (oddPrimorial 9) 66 31 :=
  upper_step 8 23 66 31 0
    (by decide) prime_8 upper_8_66 (lower_trivial (oddPrimorial 8) 2)

theorem upper_10_66 : Upper (oddPrimorial 10) 66 31 :=
  upper_step 9 29 66 31 0
    (by decide) prime_9 upper_9_66 (lower_trivial (oddPrimorial 9) 2)

theorem upper_11_66 : Upper (oddPrimorial 11) 66 31 :=
  upper_step 10 31 66 31 0
    (by decide) prime_10 upper_10_66 (lower_trivial (oddPrimorial 10) 2)

theorem upper_12_66 : Upper (oddPrimorial 12) 66 31 :=
  upper_step 11 37 66 31 0
    (by decide) prime_11 upper_11_66 (lower_trivial (oddPrimorial 11) 1)

theorem upper_13_66 : Upper (oddPrimorial 13) 66 31 :=
  upper_step 12 41 66 31 0
    (by decide) prime_12 upper_12_66 (lower_trivial (oddPrimorial 12) 1)

theorem upper_14_66 : Upper (oddPrimorial 14) 66 31 :=
  upper_step 13 43 66 31 0
    (by decide) prime_13 upper_13_66 (lower_trivial (oddPrimorial 13) 1)

theorem upper_15_66 : Upper (oddPrimorial 15) 66 31 :=
  upper_step 14 47 66 31 0
    (by decide) prime_14 upper_14_66 (lower_trivial (oddPrimorial 14) 1)

theorem upper_16_66 : Upper (oddPrimorial 16) 66 31 :=
  upper_step 15 53 66 31 0
    (by decide) prime_15 upper_15_66 (lower_trivial (oddPrimorial 15) 1)

theorem upper_17_66 : Upper (oddPrimorial 17) 66 31 :=
  upper_step 16 59 66 31 0
    (by decide) prime_16 upper_16_66 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_66 : Upper (oddPrimorial 18) 66 31 :=
  upper_step 17 61 66 31 0
    (by decide) prime_17 upper_17_66 (lower_trivial (oddPrimorial 17) 1)

theorem lower_4_55 : Lower (oddPrimorial 4) 55 23 :=
  lower_base 55 23 wheel_lower_55

theorem lower_5_55 : Lower (oddPrimorial 5) 55 19 :=
  lower_step 4 11 55 23 4
    (by decide) prime_4 lower_4_55 upper_4_5

theorem lower_6_55 : Lower (oddPrimorial 6) 55 15 :=
  lower_step 5 13 55 19 4
    (by decide) prime_5 lower_5_55 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_5)

theorem lower_7_55 : Lower (oddPrimorial 7) 55 12 :=
  lower_step 6 17 55 15 3
    (by decide) prime_6 lower_6_55 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_4)

theorem lower_8_55 : Lower (oddPrimorial 8) 55 10 :=
  lower_step 7 19 55 12 2
    (by decide) prime_7 lower_7_55 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_3)

theorem lower_9_55 : Lower (oddPrimorial 9) 55 8 :=
  lower_step 8 23 55 10 2
    (by decide) prime_8 lower_8_55 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_3)

theorem lower_10_55 : Lower (oddPrimorial 10) 55 6 :=
  lower_step 9 29 55 8 2
    (by decide) prime_9 lower_9_55 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_2)

theorem lower_11_55 : Lower (oddPrimorial 11) 55 4 :=
  lower_step 10 31 55 6 2
    (by decide) prime_10 lower_10_55 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 10 by decide)) upper_4_2)

theorem upper_4_55 : Upper (oddPrimorial 4) 55 27 :=
  upper_base 55 27 wheel_upper_55

theorem upper_5_55 : Upper (oddPrimorial 5) 55 26 :=
  upper_step 4 11 55 27 1
    (by decide) prime_4 upper_4_55 lower_4_5

theorem upper_6_55 : Upper (oddPrimorial 6) 55 26 :=
  upper_step 5 13 55 26 0
    (by decide) prime_5 upper_5_55 (lower_trivial (oddPrimorial 5) 4)

theorem upper_7_55 : Upper (oddPrimorial 7) 55 26 :=
  upper_step 6 17 55 26 0
    (by decide) prime_6 upper_6_55 (lower_trivial (oddPrimorial 6) 3)

theorem upper_8_55 : Upper (oddPrimorial 8) 55 26 :=
  upper_step 7 19 55 26 0
    (by decide) prime_7 upper_7_55 (lower_trivial (oddPrimorial 7) 2)

theorem upper_9_55 : Upper (oddPrimorial 9) 55 26 :=
  upper_step 8 23 55 26 0
    (by decide) prime_8 upper_8_55 (lower_trivial (oddPrimorial 8) 2)

theorem upper_10_55 : Upper (oddPrimorial 10) 55 26 :=
  upper_step 9 29 55 26 0
    (by decide) prime_9 upper_9_55 (lower_trivial (oddPrimorial 9) 1)

theorem upper_11_55 : Upper (oddPrimorial 11) 55 26 :=
  upper_step 10 31 55 26 0
    (by decide) prime_10 upper_10_55 (lower_trivial (oddPrimorial 10) 1)

theorem upper_12_55 : Upper (oddPrimorial 12) 55 26 :=
  upper_step 11 37 55 26 0
    (by decide) prime_11 upper_11_55 (lower_trivial (oddPrimorial 11) 1)

theorem upper_13_55 : Upper (oddPrimorial 13) 55 26 :=
  upper_step 12 41 55 26 0
    (by decide) prime_12 upper_12_55 (lower_trivial (oddPrimorial 12) 1)

theorem upper_14_55 : Upper (oddPrimorial 14) 55 26 :=
  upper_step 13 43 55 26 0
    (by decide) prime_13 upper_13_55 (lower_trivial (oddPrimorial 13) 1)

theorem upper_15_55 : Upper (oddPrimorial 15) 55 26 :=
  upper_step 14 47 55 26 0
    (by decide) prime_14 upper_14_55 (lower_trivial (oddPrimorial 14) 1)

theorem upper_16_55 : Upper (oddPrimorial 16) 55 26 :=
  upper_step 15 53 55 26 0
    (by decide) prime_15 upper_15_55 (lower_trivial (oddPrimorial 15) 1)

theorem lower_4_64 : Lower (oddPrimorial 4) 64 28 :=
  lower_base 64 28 wheel_lower_64

theorem lower_5_64 : Lower (oddPrimorial 5) 64 24 :=
  lower_step 4 11 64 28 4
    (by decide) prime_4 lower_4_64 upper_4_6

theorem lower_6_64 : Lower (oddPrimorial 6) 64 20 :=
  lower_step 5 13 64 24 4
    (by decide) prime_5 lower_5_64 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_5)

theorem lower_7_64 : Lower (oddPrimorial 7) 64 17 :=
  lower_step 6 17 64 20 3
    (by decide) prime_6 lower_6_64 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_4)

theorem lower_8_64 : Lower (oddPrimorial 8) 64 14 :=
  lower_step 7 19 64 17 3
    (by decide) prime_7 lower_7_64 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_4)

theorem upper_4_64 : Upper (oddPrimorial 4) 64 31 :=
  upper_base 64 31 wheel_upper_64

theorem upper_5_64 : Upper (oddPrimorial 5) 64 30 :=
  upper_step 4 11 64 31 1
    (by decide) prime_4 upper_4_64 lower_4_5

theorem upper_6_64 : Upper (oddPrimorial 6) 64 30 :=
  upper_step 5 13 64 30 0
    (by decide) prime_5 upper_5_64 (lower_trivial (oddPrimorial 5) 4)

theorem upper_7_64 : Upper (oddPrimorial 7) 64 30 :=
  upper_step 6 17 64 30 0
    (by decide) prime_6 upper_6_64 (lower_trivial (oddPrimorial 6) 3)

theorem upper_8_64 : Upper (oddPrimorial 8) 64 30 :=
  upper_step 7 19 64 30 0
    (by decide) prime_7 upper_7_64 (lower_trivial (oddPrimorial 7) 3)

theorem upper_9_64 : Upper (oddPrimorial 9) 64 30 :=
  upper_step 8 23 64 30 0
    (by decide) prime_8 upper_8_64 (lower_trivial (oddPrimorial 8) 2)

theorem upper_10_64 : Upper (oddPrimorial 10) 64 30 :=
  upper_step 9 29 64 30 0
    (by decide) prime_9 upper_9_64 (lower_trivial (oddPrimorial 9) 2)

theorem upper_11_64 : Upper (oddPrimorial 11) 64 30 :=
  upper_step 10 31 64 30 0
    (by decide) prime_10 upper_10_64 (lower_trivial (oddPrimorial 10) 2)

theorem upper_12_64 : Upper (oddPrimorial 12) 64 30 :=
  upper_step 11 37 64 30 0
    (by decide) prime_11 upper_11_64 (lower_trivial (oddPrimorial 11) 1)

theorem upper_13_64 : Upper (oddPrimorial 13) 64 30 :=
  upper_step 12 41 64 30 0
    (by decide) prime_12 upper_12_64 (lower_trivial (oddPrimorial 12) 1)

theorem upper_14_64 : Upper (oddPrimorial 14) 64 30 :=
  upper_step 13 43 64 30 0
    (by decide) prime_13 upper_13_64 (lower_trivial (oddPrimorial 13) 1)

theorem upper_15_64 : Upper (oddPrimorial 15) 64 30 :=
  upper_step 14 47 64 30 0
    (by decide) prime_14 upper_14_64 (lower_trivial (oddPrimorial 14) 1)

theorem upper_16_64 : Upper (oddPrimorial 16) 64 30 :=
  upper_step 15 53 64 30 0
    (by decide) prime_15 upper_15_64 (lower_trivial (oddPrimorial 15) 1)

theorem upper_17_64 : Upper (oddPrimorial 17) 64 30 :=
  upper_step 16 59 64 30 0
    (by decide) prime_16 upper_16_64 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_64 : Upper (oddPrimorial 18) 64 30 :=
  upper_step 17 61 64 30 0
    (by decide) prime_17 upper_17_64 (lower_trivial (oddPrimorial 17) 1)

theorem upper_4_47 : Upper (oddPrimorial 4) 47 23 :=
  upper_base 47 23 wheel_upper_47

theorem lower_4_47 : Lower (oddPrimorial 4) 47 20 :=
  lower_base 47 20 wheel_lower_47

theorem lower_5_47 : Lower (oddPrimorial 5) 47 16 :=
  lower_step 4 11 47 20 4
    (by decide) prime_4 lower_4_47 upper_4_5

theorem lower_6_47 : Lower (oddPrimorial 6) 47 13 :=
  lower_step 5 13 47 16 3
    (by decide) prime_5 lower_5_47 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_4)

theorem lower_7_47 : Lower (oddPrimorial 7) 47 11 :=
  lower_step 6 17 47 13 2
    (by decide) prime_6 lower_6_47 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_3)

theorem lower_8_47 : Lower (oddPrimorial 8) 47 9 :=
  lower_step 7 19 47 11 2
    (by decide) prime_7 lower_7_47 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_3)

theorem lower_9_47 : Lower (oddPrimorial 9) 47 7 :=
  lower_step 8 23 47 9 2
    (by decide) prime_8 lower_8_47 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_3)

theorem lower_10_47 : Lower (oddPrimorial 10) 47 5 :=
  lower_step 9 29 47 7 2
    (by decide) prime_9 lower_9_47 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_2)

theorem lower_11_47 : Lower (oddPrimorial 11) 47 3 :=
  lower_step 10 31 47 5 2
    (by decide) prime_10 lower_10_47 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 10 by decide)) upper_4_2)

theorem lower_4_48 : Lower (oddPrimorial 4) 48 21 :=
  lower_base 48 21 wheel_lower_48

theorem lower_5_48 : Lower (oddPrimorial 5) 48 17 :=
  lower_step 4 11 48 21 4
    (by decide) prime_4 lower_4_48 upper_4_5

theorem lower_6_48 : Lower (oddPrimorial 6) 48 14 :=
  lower_step 5 13 48 17 3
    (by decide) prime_5 lower_5_48 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_4)

theorem lower_7_48 : Lower (oddPrimorial 7) 48 12 :=
  lower_step 6 17 48 14 2
    (by decide) prime_6 lower_6_48 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_3)

theorem lower_8_48 : Lower (oddPrimorial 8) 48 10 :=
  lower_step 7 19 48 12 2
    (by decide) prime_7 lower_7_48 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_3)

theorem lower_9_48 : Lower (oddPrimorial 9) 48 8 :=
  lower_step 8 23 48 10 2
    (by decide) prime_8 lower_8_48 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_3)

theorem lower_10_48 : Lower (oddPrimorial 10) 48 6 :=
  lower_step 9 29 48 8 2
    (by decide) prime_9 lower_9_48 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_2)

theorem lower_11_48 : Lower (oddPrimorial 11) 48 4 :=
  lower_step 10 31 48 6 2
    (by decide) prime_10 lower_10_48 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 10 by decide)) upper_4_2)

theorem lower_12_48 : Lower (oddPrimorial 12) 48 2 :=
  lower_step 11 37 48 4 2
    (by decide) prime_11 lower_11_48 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 11 by decide)) upper_4_2)

theorem upper_4_33 : Upper (oddPrimorial 4) 33 17 :=
  upper_base 33 17 wheel_upper_33

theorem upper_5_33 : Upper (oddPrimorial 5) 33 17 :=
  upper_step 4 11 33 17 0
    (by decide) prime_4 upper_4_33 (lower_trivial (oddPrimorial 4) 3)

theorem lower_4_33 : Lower (oddPrimorial 4) 33 14 :=
  lower_base 33 14 wheel_lower_33

theorem lower_5_33 : Lower (oddPrimorial 5) 33 12 :=
  lower_step 4 11 33 14 2
    (by decide) prime_4 lower_4_33 upper_4_3

theorem lower_6_33 : Lower (oddPrimorial 6) 33 10 :=
  lower_step 5 13 33 12 2
    (by decide) prime_5 lower_5_33 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_3)

theorem lower_7_33 : Lower (oddPrimorial 7) 33 8 :=
  lower_step 6 17 33 10 2
    (by decide) prime_6 lower_6_33 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_2)

theorem lower_8_33 : Lower (oddPrimorial 8) 33 6 :=
  lower_step 7 19 33 8 2
    (by decide) prime_7 lower_7_33 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_2)

theorem lower_9_33 : Lower (oddPrimorial 9) 33 4 :=
  lower_step 8 23 33 6 2
    (by decide) prime_8 lower_8_33 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_2)

theorem upper_4_17 : Upper (oddPrimorial 4) 17 10 :=
  upper_base 17 10 wheel_upper_17

theorem upper_5_17 : Upper (oddPrimorial 5) 17 10 :=
  upper_step 4 11 17 10 0
    (by decide) prime_4 upper_4_17 (lower_trivial (oddPrimorial 4) 1)

theorem upper_6_17 : Upper (oddPrimorial 6) 17 10 :=
  upper_step 5 13 17 10 0
    (by decide) prime_5 upper_5_17 (lower_trivial (oddPrimorial 5) 1)

theorem upper_7_17 : Upper (oddPrimorial 7) 17 10 :=
  upper_step 6 17 17 10 0
    (by decide) prime_6 upper_6_17 (lower_trivial (oddPrimorial 6) 1)

theorem lower_4_17 : Lower (oddPrimorial 4) 17 6 :=
  lower_base 17 6 wheel_lower_17

theorem lower_5_17 : Lower (oddPrimorial 5) 17 4 :=
  lower_step 4 11 17 6 2
    (by decide) prime_4 lower_4_17 upper_4_2

theorem lower_6_17 : Lower (oddPrimorial 6) 17 2 :=
  lower_step 5 13 17 4 2
    (by decide) prime_5 lower_5_17 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_2)

theorem lower_7_17 : Lower (oddPrimorial 7) 17 1 :=
  lower_step 6 17 17 2 1
    (by decide) prime_6 lower_6_17 (upper_trivial (oddPrimorial 6) 1)

theorem lower_4_38 : Lower (oddPrimorial 4) 38 16 :=
  lower_base 38 16 wheel_lower_38

theorem lower_5_38 : Lower (oddPrimorial 5) 38 13 :=
  lower_step 4 11 38 16 3
    (by decide) prime_4 lower_4_38 upper_4_4

theorem lower_6_38 : Lower (oddPrimorial 6) 38 11 :=
  lower_step 5 13 38 13 2
    (by decide) prime_5 lower_5_38 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_3)

theorem lower_7_38 : Lower (oddPrimorial 7) 38 9 :=
  lower_step 6 17 38 11 2
    (by decide) prime_6 lower_6_38 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_3)

theorem lower_8_38 : Lower (oddPrimorial 8) 38 7 :=
  lower_step 7 19 38 9 2
    (by decide) prime_7 lower_7_38 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_2)

theorem lower_9_38 : Lower (oddPrimorial 9) 38 5 :=
  lower_step 8 23 38 7 2
    (by decide) prime_8 lower_8_38 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_2)

theorem lower_10_38 : Lower (oddPrimorial 10) 38 3 :=
  lower_step 9 29 38 5 2
    (by decide) prime_9 lower_9_38 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_2)

theorem lower_11_38 : Lower (oddPrimorial 11) 38 1 :=
  lower_step 10 31 38 3 2
    (by decide) prime_10 lower_10_38 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 10 by decide)) upper_4_2)

theorem upper_4_20 : Upper (oddPrimorial 4) 20 11 :=
  upper_base 20 11 wheel_upper_20

theorem upper_5_20 : Upper (oddPrimorial 5) 20 11 :=
  upper_step 4 11 20 11 0
    (by decide) prime_4 upper_4_20 (lower_trivial (oddPrimorial 4) 1)

theorem upper_6_20 : Upper (oddPrimorial 6) 20 11 :=
  upper_step 5 13 20 11 0
    (by decide) prime_5 upper_5_20 (lower_trivial (oddPrimorial 5) 1)

theorem lower_4_20 : Lower (oddPrimorial 4) 20 8 :=
  lower_base 20 8 wheel_lower_20

theorem lower_5_20 : Lower (oddPrimorial 5) 20 6 :=
  lower_step 4 11 20 8 2
    (by decide) prime_4 lower_4_20 upper_4_2

theorem lower_6_20 : Lower (oddPrimorial 6) 20 4 :=
  lower_step 5 13 20 6 2
    (by decide) prime_5 lower_5_20 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_2)

theorem lower_7_20 : Lower (oddPrimorial 7) 20 2 :=
  lower_step 6 17 20 4 2
    (by decide) prime_6 lower_6_20 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_2)

theorem upper_4_16 : Upper (oddPrimorial 4) 16 9 :=
  upper_base 16 9 wheel_upper_16

theorem upper_5_16 : Upper (oddPrimorial 5) 16 9 :=
  upper_step 4 11 16 9 0
    (by decide) prime_4 upper_4_16 (lower_trivial (oddPrimorial 4) 1)

theorem upper_6_16 : Upper (oddPrimorial 6) 16 9 :=
  upper_step 5 13 16 9 0
    (by decide) prime_5 upper_5_16 (lower_trivial (oddPrimorial 5) 1)

theorem lower_4_16 : Lower (oddPrimorial 4) 16 6 :=
  lower_base 16 6 wheel_lower_16

theorem lower_5_16 : Lower (oddPrimorial 5) 16 4 :=
  lower_step 4 11 16 6 2
    (by decide) prime_4 lower_4_16 upper_4_2

theorem lower_6_16 : Lower (oddPrimorial 6) 16 2 :=
  lower_step 5 13 16 4 2
    (by decide) prime_5 lower_5_16 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_2)

theorem lower_7_16 : Lower (oddPrimorial 7) 16 1 :=
  lower_step 6 17 16 2 1
    (by decide) prime_6 lower_6_16 (upper_trivial (oddPrimorial 6) 1)

theorem lower_4_41 : Lower (oddPrimorial 4) 41 17 :=
  lower_base 41 17 wheel_lower_41

theorem lower_5_41 : Lower (oddPrimorial 5) 41 14 :=
  lower_step 4 11 41 17 3
    (by decide) prime_4 lower_4_41 upper_4_4

theorem lower_6_41 : Lower (oddPrimorial 6) 41 11 :=
  lower_step 5 13 41 14 3
    (by decide) prime_5 lower_5_41 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_4)

theorem lower_7_41 : Lower (oddPrimorial 7) 41 9 :=
  lower_step 6 17 41 11 2
    (by decide) prime_6 lower_6_41 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_3)

theorem lower_8_41 : Lower (oddPrimorial 8) 41 7 :=
  lower_step 7 19 41 9 2
    (by decide) prime_7 lower_7_41 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_3)

theorem lower_9_41 : Lower (oddPrimorial 9) 41 5 :=
  lower_step 8 23 41 7 2
    (by decide) prime_8 lower_8_41 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_2)

theorem lower_10_41 : Lower (oddPrimorial 10) 41 3 :=
  lower_step 9 29 41 5 2
    (by decide) prime_9 lower_9_41 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_2)

theorem upper_4_13 : Upper (oddPrimorial 4) 13 7 :=
  upper_base 13 7 wheel_upper_13

theorem upper_5_13 : Upper (oddPrimorial 5) 13 7 :=
  upper_step 4 11 13 7 0
    (by decide) prime_4 upper_4_13 (lower_trivial (oddPrimorial 4) 1)

theorem upper_6_13 : Upper (oddPrimorial 6) 13 7 :=
  upper_step 5 13 13 7 0
    (by decide) prime_5 upper_5_13 (lower_trivial (oddPrimorial 5) 1)

theorem lower_4_13 : Lower (oddPrimorial 4) 13 4 :=
  lower_base 13 4 wheel_lower_13

theorem lower_5_13 : Lower (oddPrimorial 5) 13 2 :=
  lower_step 4 11 13 4 2
    (by decide) prime_4 lower_4_13 upper_4_2

theorem lower_6_13 : Lower (oddPrimorial 6) 13 1 :=
  lower_step 5 13 13 2 1
    (by decide) prime_5 lower_5_13 (upper_trivial (oddPrimorial 5) 1)

end JacobsthalH612
