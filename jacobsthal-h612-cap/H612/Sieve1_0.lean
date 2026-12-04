import H612.Sieve0_0
import H612.Sieve0_1
import H612.Sieve0_2
import H612.Sieve0_3


namespace JacobsthalH612
open JacobsthalFormal

theorem lower_4_116 : Lower (oddPrimorial 4) 116 51 :=
  lower_base 116 3 wheel_lower_11

theorem lower_5_116 : Lower (oddPrimorial 5) 116 44 :=
  lower_step 4 11 116 51 7
    (by decide) prime_4 lower_4_116 upper_4_11

theorem lower_6_116 : Lower (oddPrimorial 6) 116 38 :=
  lower_step 5 13 116 44 6
    (by decide) prime_5 lower_5_116 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_9)

theorem lower_7_116 : Lower (oddPrimorial 7) 116 33 :=
  lower_step 6 17 116 38 5
    (by decide) prime_6 lower_6_116 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_7)

theorem lower_8_116 : Lower (oddPrimorial 8) 116 28 :=
  lower_step 7 19 116 33 5
    (by decide) prime_7 lower_7_116 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_7)

theorem lower_9_116 : Lower (oddPrimorial 9) 116 24 :=
  lower_step 8 23 116 28 4
    (by decide) prime_8 lower_8_116 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_6)

theorem lower_10_116 : Lower (oddPrimorial 10) 116 21 :=
  lower_step 9 29 116 24 3
    (by decide) prime_9 lower_9_116 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_4)

theorem lower_11_116 : Lower (oddPrimorial 11) 116 18 :=
  lower_step 10 31 116 21 3
    (by decide) prime_10 lower_10_116 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 10 by decide)) upper_4_4)

theorem lower_12_116 : Lower (oddPrimorial 12) 116 15 :=
  lower_step 11 37 116 18 3
    (by decide) prime_11 lower_11_116 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 11 by decide)) upper_4_4)

theorem upper_4_116 : Upper (oddPrimorial 4) 116 55 :=
  upper_base 116 7 wheel_upper_11

theorem upper_5_116 : Upper (oddPrimorial 5) 116 53 :=
  upper_step 4 11 116 55 2
    (by decide) prime_4 upper_4_116 lower_4_10

theorem upper_6_116 : Upper (oddPrimorial 6) 116 52 :=
  upper_step 5 13 116 53 1
    (by decide) prime_5 upper_5_116 lower_5_8

theorem upper_7_116 : Upper (oddPrimorial 7) 116 52 :=
  upper_step 6 17 116 52 0
    (by decide) prime_6 upper_6_116 (lower_trivial (oddPrimorial 6) 6)

theorem upper_8_116 : Upper (oddPrimorial 8) 116 52 :=
  upper_step 7 19 116 52 0
    (by decide) prime_7 upper_7_116 (lower_trivial (oddPrimorial 7) 6)

theorem upper_9_116 : Upper (oddPrimorial 9) 116 52 :=
  upper_step 8 23 116 52 0
    (by decide) prime_8 upper_8_116 (lower_trivial (oddPrimorial 8) 5)

theorem upper_10_116 : Upper (oddPrimorial 10) 116 52 :=
  upper_step 9 29 116 52 0
    (by decide) prime_9 upper_9_116 (lower_trivial (oddPrimorial 9) 4)

theorem upper_11_116 : Upper (oddPrimorial 11) 116 52 :=
  upper_step 10 31 116 52 0
    (by decide) prime_10 upper_10_116 (lower_trivial (oddPrimorial 10) 3)

theorem upper_12_116 : Upper (oddPrimorial 12) 116 52 :=
  upper_step 11 37 116 52 0
    (by decide) prime_11 upper_11_116 (lower_trivial (oddPrimorial 11) 3)

theorem upper_13_116 : Upper (oddPrimorial 13) 116 52 :=
  upper_step 12 41 116 52 0
    (by decide) prime_12 upper_12_116 (lower_trivial (oddPrimorial 12) 2)

theorem upper_14_116 : Upper (oddPrimorial 14) 116 52 :=
  upper_step 13 43 116 52 0
    (by decide) prime_13 upper_13_116 (lower_trivial (oddPrimorial 13) 2)

theorem upper_15_116 : Upper (oddPrimorial 15) 116 52 :=
  upper_step 14 47 116 52 0
    (by decide) prime_14 upper_14_116 (lower_trivial (oddPrimorial 14) 2)

theorem upper_16_116 : Upper (oddPrimorial 16) 116 52 :=
  upper_step 15 53 116 52 0
    (by decide) prime_15 upper_15_116 (lower_trivial (oddPrimorial 15) 2)

theorem upper_17_116 : Upper (oddPrimorial 17) 116 52 :=
  upper_step 16 59 116 52 0
    (by decide) prime_16 upper_16_116 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_116 : Upper (oddPrimorial 18) 116 52 :=
  upper_step 17 61 116 52 0
    (by decide) prime_17 upper_17_116 (lower_trivial (oddPrimorial 17) 1)

theorem upper_19_116 : Upper (oddPrimorial 19) 116 52 :=
  upper_step 18 67 116 52 0
    (by decide) prime_18 upper_18_116 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_116 : Upper (oddPrimorial 20) 116 52 :=
  upper_step 19 71 116 52 0
    (by decide) prime_19 upper_19_116 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_116 : Upper (oddPrimorial 21) 116 52 :=
  upper_step 20 73 116 52 0
    (by decide) prime_20 upper_20_116 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_116 : Upper (oddPrimorial 22) 116 52 :=
  upper_step 21 79 116 52 0
    (by decide) prime_21 upper_21_116 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_116 : Upper (oddPrimorial 23) 116 52 :=
  upper_step 22 83 116 52 0
    (by decide) prime_22 upper_22_116 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_116 : Upper (oddPrimorial 24) 116 52 :=
  upper_step 23 89 116 52 0
    (by decide) prime_23 upper_23_116 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_116 : Upper (oddPrimorial 25) 116 52 :=
  upper_step 24 97 116 52 0
    (by decide) prime_24 upper_24_116 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_116 : Upper (oddPrimorial 26) 116 52 :=
  upper_step 25 101 116 52 0
    (by decide) prime_25 upper_25_116 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_116 : Upper (oddPrimorial 27) 116 52 :=
  upper_step 26 103 116 52 0
    (by decide) prime_26 upper_26_116 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_116 : Upper (oddPrimorial 28) 116 52 :=
  upper_step 27 107 116 52 0
    (by decide) prime_27 upper_27_116 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_116 : Upper (oddPrimorial 29) 116 52 :=
  upper_step 28 109 116 52 0
    (by decide) prime_28 upper_28_116 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_116 : Upper (oddPrimorial 30) 116 52 :=
  upper_step 29 113 116 52 0
    (by decide) prime_29 upper_29_116 (lower_trivial (oddPrimorial 29) 1)

theorem lower_4_98 : Lower (oddPrimorial 4) 98 43 :=
  lower_base 98 43 wheel_lower_98

theorem lower_5_98 : Lower (oddPrimorial 5) 98 37 :=
  lower_step 4 11 98 43 6
    (by decide) prime_4 lower_4_98 upper_4_9

theorem lower_6_98 : Lower (oddPrimorial 6) 98 32 :=
  lower_step 5 13 98 37 5
    (by decide) prime_5 lower_5_98 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_8)

theorem lower_7_98 : Lower (oddPrimorial 7) 98 28 :=
  lower_step 6 17 98 32 4
    (by decide) prime_6 lower_6_98 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_6)

theorem lower_8_98 : Lower (oddPrimorial 8) 98 24 :=
  lower_step 7 19 98 28 4
    (by decide) prime_7 lower_7_98 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_6)

theorem lower_9_98 : Lower (oddPrimorial 9) 98 20 :=
  lower_step 8 23 98 24 4
    (by decide) prime_8 lower_8_98 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_5)

theorem lower_10_98 : Lower (oddPrimorial 10) 98 17 :=
  lower_step 9 29 98 20 3
    (by decide) prime_9 lower_9_98 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_4)

theorem lower_11_98 : Lower (oddPrimorial 11) 98 14 :=
  lower_step 10 31 98 17 3
    (by decide) prime_10 lower_10_98 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 10 by decide)) upper_4_4)

theorem lower_12_98 : Lower (oddPrimorial 12) 98 12 :=
  lower_step 11 37 98 14 2
    (by decide) prime_11 lower_11_98 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 11 by decide)) upper_4_3)

theorem lower_13_98 : Lower (oddPrimorial 13) 98 10 :=
  lower_step 12 41 98 12 2
    (by decide) prime_12 lower_12_98 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 12 by decide)) upper_4_3)

theorem upper_4_98 : Upper (oddPrimorial 4) 98 46 :=
  upper_base 98 46 wheel_upper_98

theorem upper_5_98 : Upper (oddPrimorial 5) 98 44 :=
  upper_step 4 11 98 46 2
    (by decide) prime_4 upper_4_98 lower_4_8

theorem upper_6_98 : Upper (oddPrimorial 6) 98 43 :=
  upper_step 5 13 98 44 1
    (by decide) prime_5 upper_5_98 lower_5_7

theorem upper_7_98 : Upper (oddPrimorial 7) 98 43 :=
  upper_step 6 17 98 43 0
    (by decide) prime_6 upper_6_98 (lower_trivial (oddPrimorial 6) 5)

theorem upper_8_98 : Upper (oddPrimorial 8) 98 43 :=
  upper_step 7 19 98 43 0
    (by decide) prime_7 upper_7_98 (lower_trivial (oddPrimorial 7) 5)

theorem upper_9_98 : Upper (oddPrimorial 9) 98 43 :=
  upper_step 8 23 98 43 0
    (by decide) prime_8 upper_8_98 (lower_trivial (oddPrimorial 8) 4)

theorem upper_10_98 : Upper (oddPrimorial 10) 98 43 :=
  upper_step 9 29 98 43 0
    (by decide) prime_9 upper_9_98 (lower_trivial (oddPrimorial 9) 3)

theorem upper_11_98 : Upper (oddPrimorial 11) 98 43 :=
  upper_step 10 31 98 43 0
    (by decide) prime_10 upper_10_98 (lower_trivial (oddPrimorial 10) 3)

theorem upper_12_98 : Upper (oddPrimorial 12) 98 43 :=
  upper_step 11 37 98 43 0
    (by decide) prime_11 upper_11_98 (lower_trivial (oddPrimorial 11) 2)

theorem upper_13_98 : Upper (oddPrimorial 13) 98 43 :=
  upper_step 12 41 98 43 0
    (by decide) prime_12 upper_12_98 (lower_trivial (oddPrimorial 12) 2)

theorem upper_14_98 : Upper (oddPrimorial 14) 98 43 :=
  upper_step 13 43 98 43 0
    (by decide) prime_13 upper_13_98 (lower_trivial (oddPrimorial 13) 2)

theorem upper_15_98 : Upper (oddPrimorial 15) 98 43 :=
  upper_step 14 47 98 43 0
    (by decide) prime_14 upper_14_98 (lower_trivial (oddPrimorial 14) 2)

theorem upper_16_98 : Upper (oddPrimorial 16) 98 43 :=
  upper_step 15 53 98 43 0
    (by decide) prime_15 upper_15_98 (lower_trivial (oddPrimorial 15) 1)

theorem upper_17_98 : Upper (oddPrimorial 17) 98 43 :=
  upper_step 16 59 98 43 0
    (by decide) prime_16 upper_16_98 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_98 : Upper (oddPrimorial 18) 98 43 :=
  upper_step 17 61 98 43 0
    (by decide) prime_17 upper_17_98 (lower_trivial (oddPrimorial 17) 1)

theorem upper_19_98 : Upper (oddPrimorial 19) 98 43 :=
  upper_step 18 67 98 43 0
    (by decide) prime_18 upper_18_98 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_98 : Upper (oddPrimorial 20) 98 43 :=
  upper_step 19 71 98 43 0
    (by decide) prime_19 upper_19_98 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_98 : Upper (oddPrimorial 21) 98 43 :=
  upper_step 20 73 98 43 0
    (by decide) prime_20 upper_20_98 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_98 : Upper (oddPrimorial 22) 98 43 :=
  upper_step 21 79 98 43 0
    (by decide) prime_21 upper_21_98 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_98 : Upper (oddPrimorial 23) 98 43 :=
  upper_step 22 83 98 43 0
    (by decide) prime_22 upper_22_98 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_98 : Upper (oddPrimorial 24) 98 43 :=
  upper_step 23 89 98 43 0
    (by decide) prime_23 upper_23_98 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_98 : Upper (oddPrimorial 25) 98 43 :=
  upper_step 24 97 98 43 0
    (by decide) prime_24 upper_24_98 (lower_trivial (oddPrimorial 24) 1)

theorem lower_4_108 : Lower (oddPrimorial 4) 108 48 :=
  lower_base 108 0 wheel_lower_3

theorem lower_5_108 : Lower (oddPrimorial 5) 108 42 :=
  lower_step 4 11 108 48 6
    (by decide) prime_4 lower_4_108 upper_4_10

theorem lower_6_108 : Lower (oddPrimorial 6) 108 36 :=
  lower_step 5 13 108 42 6
    (by decide) prime_5 lower_5_108 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_9)

theorem lower_7_108 : Lower (oddPrimorial 7) 108 31 :=
  lower_step 6 17 108 36 5
    (by decide) prime_6 lower_6_108 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_7)

theorem lower_8_108 : Lower (oddPrimorial 8) 108 27 :=
  lower_step 7 19 108 31 4
    (by decide) prime_7 lower_7_108 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_6)

theorem lower_9_108 : Lower (oddPrimorial 9) 108 23 :=
  lower_step 8 23 108 27 4
    (by decide) prime_8 lower_8_108 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_5)

theorem upper_4_108 : Upper (oddPrimorial 4) 108 50 :=
  upper_base 108 2 wheel_upper_3

theorem upper_5_108 : Upper (oddPrimorial 5) 108 48 :=
  upper_step 4 11 108 50 2
    (by decide) prime_4 upper_4_108 lower_4_9

theorem upper_6_108 : Upper (oddPrimorial 6) 108 47 :=
  upper_step 5 13 108 48 1
    (by decide) prime_5 upper_5_108 lower_5_8

theorem upper_7_108 : Upper (oddPrimorial 7) 108 47 :=
  upper_step 6 17 108 47 0
    (by decide) prime_6 upper_6_108 (lower_trivial (oddPrimorial 6) 6)

theorem upper_8_108 : Upper (oddPrimorial 8) 108 47 :=
  upper_step 7 19 108 47 0
    (by decide) prime_7 upper_7_108 (lower_trivial (oddPrimorial 7) 5)

theorem upper_9_108 : Upper (oddPrimorial 9) 108 47 :=
  upper_step 8 23 108 47 0
    (by decide) prime_8 upper_8_108 (lower_trivial (oddPrimorial 8) 4)

theorem upper_10_108 : Upper (oddPrimorial 10) 108 47 :=
  upper_step 9 29 108 47 0
    (by decide) prime_9 upper_9_108 (lower_trivial (oddPrimorial 9) 3)

theorem upper_11_108 : Upper (oddPrimorial 11) 108 47 :=
  upper_step 10 31 108 47 0
    (by decide) prime_10 upper_10_108 (lower_trivial (oddPrimorial 10) 3)

theorem upper_12_108 : Upper (oddPrimorial 12) 108 47 :=
  upper_step 11 37 108 47 0
    (by decide) prime_11 upper_11_108 (lower_trivial (oddPrimorial 11) 2)

theorem upper_13_108 : Upper (oddPrimorial 13) 108 47 :=
  upper_step 12 41 108 47 0
    (by decide) prime_12 upper_12_108 (lower_trivial (oddPrimorial 12) 2)

theorem upper_14_108 : Upper (oddPrimorial 14) 108 47 :=
  upper_step 13 43 108 47 0
    (by decide) prime_13 upper_13_108 (lower_trivial (oddPrimorial 13) 2)

theorem upper_15_108 : Upper (oddPrimorial 15) 108 47 :=
  upper_step 14 47 108 47 0
    (by decide) prime_14 upper_14_108 (lower_trivial (oddPrimorial 14) 2)

theorem upper_16_108 : Upper (oddPrimorial 16) 108 47 :=
  upper_step 15 53 108 47 0
    (by decide) prime_15 upper_15_108 (lower_trivial (oddPrimorial 15) 2)

theorem upper_17_108 : Upper (oddPrimorial 17) 108 47 :=
  upper_step 16 59 108 47 0
    (by decide) prime_16 upper_16_108 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_108 : Upper (oddPrimorial 18) 108 47 :=
  upper_step 17 61 108 47 0
    (by decide) prime_17 upper_17_108 (lower_trivial (oddPrimorial 17) 1)

theorem upper_19_108 : Upper (oddPrimorial 19) 108 47 :=
  upper_step 18 67 108 47 0
    (by decide) prime_18 upper_18_108 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_108 : Upper (oddPrimorial 20) 108 47 :=
  upper_step 19 71 108 47 0
    (by decide) prime_19 upper_19_108 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_108 : Upper (oddPrimorial 21) 108 47 :=
  upper_step 20 73 108 47 0
    (by decide) prime_20 upper_20_108 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_108 : Upper (oddPrimorial 22) 108 47 :=
  upper_step 21 79 108 47 0
    (by decide) prime_21 upper_21_108 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_108 : Upper (oddPrimorial 23) 108 47 :=
  upper_step 22 83 108 47 0
    (by decide) prime_22 upper_22_108 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_108 : Upper (oddPrimorial 24) 108 47 :=
  upper_step 23 89 108 47 0
    (by decide) prime_23 upper_23_108 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_108 : Upper (oddPrimorial 25) 108 47 :=
  upper_step 24 97 108 47 0
    (by decide) prime_24 upper_24_108 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_108 : Upper (oddPrimorial 26) 108 47 :=
  upper_step 25 101 108 47 0
    (by decide) prime_25 upper_25_108 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_108 : Upper (oddPrimorial 27) 108 47 :=
  upper_step 26 103 108 47 0
    (by decide) prime_26 upper_26_108 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_108 : Upper (oddPrimorial 28) 108 47 :=
  upper_step 27 107 108 47 0
    (by decide) prime_27 upper_27_108 (lower_trivial (oddPrimorial 27) 1)

theorem lower_4_121 : Lower (oddPrimorial 4) 121 54 :=
  lower_base 121 6 wheel_lower_16

theorem lower_5_121 : Lower (oddPrimorial 5) 121 47 :=
  lower_step 4 11 121 54 7
    (by decide) prime_4 lower_4_121 upper_4_11

theorem lower_6_121 : Lower (oddPrimorial 6) 121 41 :=
  lower_step 5 13 121 47 6
    (by decide) prime_5 lower_5_121 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_10)

theorem lower_7_121 : Lower (oddPrimorial 7) 121 36 :=
  lower_step 6 17 121 41 5
    (by decide) prime_6 lower_6_121 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_8)

theorem upper_4_121 : Upper (oddPrimorial 4) 121 57 :=
  upper_base 121 9 wheel_upper_16

theorem upper_5_121 : Upper (oddPrimorial 5) 121 54 :=
  upper_step 4 11 121 57 3
    (by decide) prime_4 upper_4_121 lower_4_11

theorem upper_6_121 : Upper (oddPrimorial 6) 121 53 :=
  upper_step 5 13 121 54 1
    (by decide) prime_5 upper_5_121 lower_5_9

theorem upper_7_121 : Upper (oddPrimorial 7) 121 53 :=
  upper_step 6 17 121 53 0
    (by decide) prime_6 upper_6_121 (lower_trivial (oddPrimorial 6) 7)

theorem upper_8_121 : Upper (oddPrimorial 8) 121 53 :=
  upper_step 7 19 121 53 0
    (by decide) prime_7 upper_7_121 (lower_trivial (oddPrimorial 7) 6)

theorem upper_9_121 : Upper (oddPrimorial 9) 121 53 :=
  upper_step 8 23 121 53 0
    (by decide) prime_8 upper_8_121 (lower_trivial (oddPrimorial 8) 5)

theorem upper_10_121 : Upper (oddPrimorial 10) 121 53 :=
  upper_step 9 29 121 53 0
    (by decide) prime_9 upper_9_121 (lower_trivial (oddPrimorial 9) 4)

theorem upper_11_121 : Upper (oddPrimorial 11) 121 53 :=
  upper_step 10 31 121 53 0
    (by decide) prime_10 upper_10_121 (lower_trivial (oddPrimorial 10) 3)

theorem upper_12_121 : Upper (oddPrimorial 12) 121 53 :=
  upper_step 11 37 121 53 0
    (by decide) prime_11 upper_11_121 (lower_trivial (oddPrimorial 11) 3)

theorem upper_13_121 : Upper (oddPrimorial 13) 121 53 :=
  upper_step 12 41 121 53 0
    (by decide) prime_12 upper_12_121 (lower_trivial (oddPrimorial 12) 2)

theorem upper_14_121 : Upper (oddPrimorial 14) 121 53 :=
  upper_step 13 43 121 53 0
    (by decide) prime_13 upper_13_121 (lower_trivial (oddPrimorial 13) 2)

theorem upper_15_121 : Upper (oddPrimorial 15) 121 53 :=
  upper_step 14 47 121 53 0
    (by decide) prime_14 upper_14_121 (lower_trivial (oddPrimorial 14) 2)

theorem upper_16_121 : Upper (oddPrimorial 16) 121 53 :=
  upper_step 15 53 121 53 0
    (by decide) prime_15 upper_15_121 (lower_trivial (oddPrimorial 15) 2)

theorem upper_17_121 : Upper (oddPrimorial 17) 121 53 :=
  upper_step 16 59 121 53 0
    (by decide) prime_16 upper_16_121 (lower_trivial (oddPrimorial 16) 2)

theorem upper_18_121 : Upper (oddPrimorial 18) 121 53 :=
  upper_step 17 61 121 53 0
    (by decide) prime_17 upper_17_121 (lower_trivial (oddPrimorial 17) 1)

theorem upper_19_121 : Upper (oddPrimorial 19) 121 53 :=
  upper_step 18 67 121 53 0
    (by decide) prime_18 upper_18_121 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_121 : Upper (oddPrimorial 20) 121 53 :=
  upper_step 19 71 121 53 0
    (by decide) prime_19 upper_19_121 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_121 : Upper (oddPrimorial 21) 121 53 :=
  upper_step 20 73 121 53 0
    (by decide) prime_20 upper_20_121 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_121 : Upper (oddPrimorial 22) 121 53 :=
  upper_step 21 79 121 53 0
    (by decide) prime_21 upper_21_121 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_121 : Upper (oddPrimorial 23) 121 53 :=
  upper_step 22 83 121 53 0
    (by decide) prime_22 upper_22_121 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_121 : Upper (oddPrimorial 24) 121 53 :=
  upper_step 23 89 121 53 0
    (by decide) prime_23 upper_23_121 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_121 : Upper (oddPrimorial 25) 121 53 :=
  upper_step 24 97 121 53 0
    (by decide) prime_24 upper_24_121 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_121 : Upper (oddPrimorial 26) 121 53 :=
  upper_step 25 101 121 53 0
    (by decide) prime_25 upper_25_121 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_121 : Upper (oddPrimorial 27) 121 53 :=
  upper_step 26 103 121 53 0
    (by decide) prime_26 upper_26_121 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_121 : Upper (oddPrimorial 28) 121 53 :=
  upper_step 27 107 121 53 0
    (by decide) prime_27 upper_27_121 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_121 : Upper (oddPrimorial 29) 121 53 :=
  upper_step 28 109 121 53 0
    (by decide) prime_28 upper_28_121 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_121 : Upper (oddPrimorial 30) 121 53 :=
  upper_step 29 113 121 53 0
    (by decide) prime_29 upper_29_121 (lower_trivial (oddPrimorial 29) 1)

theorem lower_4_105 : Lower (oddPrimorial 4) 105 48 :=
  lower_base 105 0 wheel_lower_0

theorem lower_5_105 : Lower (oddPrimorial 5) 105 42 :=
  lower_step 4 11 105 48 6
    (by decide) prime_4 lower_4_105 upper_4_10

theorem lower_6_105 : Lower (oddPrimorial 6) 105 36 :=
  lower_step 5 13 105 42 6
    (by decide) prime_5 lower_5_105 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_9)

theorem lower_7_105 : Lower (oddPrimorial 7) 105 31 :=
  lower_step 6 17 105 36 5
    (by decide) prime_6 lower_6_105 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_7)

theorem lower_8_105 : Lower (oddPrimorial 8) 105 27 :=
  lower_step 7 19 105 31 4
    (by decide) prime_7 lower_7_105 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_6)

theorem lower_9_105 : Lower (oddPrimorial 9) 105 23 :=
  lower_step 8 23 105 27 4
    (by decide) prime_8 lower_8_105 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_5)

theorem upper_4_105 : Upper (oddPrimorial 4) 105 48 :=
  upper_base 105 0 wheel_upper_0

theorem upper_5_105 : Upper (oddPrimorial 5) 105 46 :=
  upper_step 4 11 105 48 2
    (by decide) prime_4 upper_4_105 lower_4_9

theorem upper_6_105 : Upper (oddPrimorial 6) 105 45 :=
  upper_step 5 13 105 46 1
    (by decide) prime_5 upper_5_105 lower_5_8

theorem upper_7_105 : Upper (oddPrimorial 7) 105 45 :=
  upper_step 6 17 105 45 0
    (by decide) prime_6 upper_6_105 (lower_trivial (oddPrimorial 6) 6)

theorem upper_8_105 : Upper (oddPrimorial 8) 105 45 :=
  upper_step 7 19 105 45 0
    (by decide) prime_7 upper_7_105 (lower_trivial (oddPrimorial 7) 5)

theorem upper_9_105 : Upper (oddPrimorial 9) 105 45 :=
  upper_step 8 23 105 45 0
    (by decide) prime_8 upper_8_105 (lower_trivial (oddPrimorial 8) 4)

theorem upper_10_105 : Upper (oddPrimorial 10) 105 45 :=
  upper_step 9 29 105 45 0
    (by decide) prime_9 upper_9_105 (lower_trivial (oddPrimorial 9) 3)

theorem upper_11_105 : Upper (oddPrimorial 11) 105 45 :=
  upper_step 10 31 105 45 0
    (by decide) prime_10 upper_10_105 (lower_trivial (oddPrimorial 10) 3)

theorem upper_12_105 : Upper (oddPrimorial 12) 105 45 :=
  upper_step 11 37 105 45 0
    (by decide) prime_11 upper_11_105 (lower_trivial (oddPrimorial 11) 2)

theorem upper_13_105 : Upper (oddPrimorial 13) 105 45 :=
  upper_step 12 41 105 45 0
    (by decide) prime_12 upper_12_105 (lower_trivial (oddPrimorial 12) 2)

theorem upper_14_105 : Upper (oddPrimorial 14) 105 45 :=
  upper_step 13 43 105 45 0
    (by decide) prime_13 upper_13_105 (lower_trivial (oddPrimorial 13) 2)

theorem upper_15_105 : Upper (oddPrimorial 15) 105 45 :=
  upper_step 14 47 105 45 0
    (by decide) prime_14 upper_14_105 (lower_trivial (oddPrimorial 14) 2)

theorem upper_16_105 : Upper (oddPrimorial 16) 105 45 :=
  upper_step 15 53 105 45 0
    (by decide) prime_15 upper_15_105 (lower_trivial (oddPrimorial 15) 1)

theorem upper_17_105 : Upper (oddPrimorial 17) 105 45 :=
  upper_step 16 59 105 45 0
    (by decide) prime_16 upper_16_105 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_105 : Upper (oddPrimorial 18) 105 45 :=
  upper_step 17 61 105 45 0
    (by decide) prime_17 upper_17_105 (lower_trivial (oddPrimorial 17) 1)

theorem upper_19_105 : Upper (oddPrimorial 19) 105 45 :=
  upper_step 18 67 105 45 0
    (by decide) prime_18 upper_18_105 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_105 : Upper (oddPrimorial 20) 105 45 :=
  upper_step 19 71 105 45 0
    (by decide) prime_19 upper_19_105 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_105 : Upper (oddPrimorial 21) 105 45 :=
  upper_step 20 73 105 45 0
    (by decide) prime_20 upper_20_105 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_105 : Upper (oddPrimorial 22) 105 45 :=
  upper_step 21 79 105 45 0
    (by decide) prime_21 upper_21_105 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_105 : Upper (oddPrimorial 23) 105 45 :=
  upper_step 22 83 105 45 0
    (by decide) prime_22 upper_22_105 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_105 : Upper (oddPrimorial 24) 105 45 :=
  upper_step 23 89 105 45 0
    (by decide) prime_23 upper_23_105 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_105 : Upper (oddPrimorial 25) 105 45 :=
  upper_step 24 97 105 45 0
    (by decide) prime_24 upper_24_105 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_105 : Upper (oddPrimorial 26) 105 45 :=
  upper_step 25 101 105 45 0
    (by decide) prime_25 upper_25_105 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_105 : Upper (oddPrimorial 27) 105 45 :=
  upper_step 26 103 105 45 0
    (by decide) prime_26 upper_26_105 (lower_trivial (oddPrimorial 26) 1)

theorem lower_4_113 : Lower (oddPrimorial 4) 113 50 :=
  lower_base 113 2 wheel_lower_8

theorem lower_5_113 : Lower (oddPrimorial 5) 113 43 :=
  lower_step 4 11 113 50 7
    (by decide) prime_4 lower_4_113 upper_4_11

theorem upper_4_113 : Upper (oddPrimorial 4) 113 53 :=
  upper_base 113 5 wheel_upper_8

theorem upper_5_113 : Upper (oddPrimorial 5) 113 51 :=
  upper_step 4 11 113 53 2
    (by decide) prime_4 upper_4_113 lower_4_10

theorem upper_6_113 : Upper (oddPrimorial 6) 113 50 :=
  upper_step 5 13 113 51 1
    (by decide) prime_5 upper_5_113 lower_5_8

theorem upper_7_113 : Upper (oddPrimorial 7) 113 50 :=
  upper_step 6 17 113 50 0
    (by decide) prime_6 upper_6_113 (lower_trivial (oddPrimorial 6) 6)

theorem upper_8_113 : Upper (oddPrimorial 8) 113 50 :=
  upper_step 7 19 113 50 0
    (by decide) prime_7 upper_7_113 (lower_trivial (oddPrimorial 7) 5)

theorem upper_9_113 : Upper (oddPrimorial 9) 113 50 :=
  upper_step 8 23 113 50 0
    (by decide) prime_8 upper_8_113 (lower_trivial (oddPrimorial 8) 4)

theorem upper_10_113 : Upper (oddPrimorial 10) 113 50 :=
  upper_step 9 29 113 50 0
    (by decide) prime_9 upper_9_113 (lower_trivial (oddPrimorial 9) 3)

theorem upper_11_113 : Upper (oddPrimorial 11) 113 50 :=
  upper_step 10 31 113 50 0
    (by decide) prime_10 upper_10_113 (lower_trivial (oddPrimorial 10) 3)

theorem upper_12_113 : Upper (oddPrimorial 12) 113 50 :=
  upper_step 11 37 113 50 0
    (by decide) prime_11 upper_11_113 (lower_trivial (oddPrimorial 11) 3)

theorem upper_13_113 : Upper (oddPrimorial 13) 113 50 :=
  upper_step 12 41 113 50 0
    (by decide) prime_12 upper_12_113 (lower_trivial (oddPrimorial 12) 2)

theorem upper_14_113 : Upper (oddPrimorial 14) 113 50 :=
  upper_step 13 43 113 50 0
    (by decide) prime_13 upper_13_113 (lower_trivial (oddPrimorial 13) 2)

theorem upper_15_113 : Upper (oddPrimorial 15) 113 50 :=
  upper_step 14 47 113 50 0
    (by decide) prime_14 upper_14_113 (lower_trivial (oddPrimorial 14) 2)

theorem upper_16_113 : Upper (oddPrimorial 16) 113 50 :=
  upper_step 15 53 113 50 0
    (by decide) prime_15 upper_15_113 (lower_trivial (oddPrimorial 15) 2)

theorem upper_17_113 : Upper (oddPrimorial 17) 113 50 :=
  upper_step 16 59 113 50 0
    (by decide) prime_16 upper_16_113 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_113 : Upper (oddPrimorial 18) 113 50 :=
  upper_step 17 61 113 50 0
    (by decide) prime_17 upper_17_113 (lower_trivial (oddPrimorial 17) 1)

theorem upper_19_113 : Upper (oddPrimorial 19) 113 50 :=
  upper_step 18 67 113 50 0
    (by decide) prime_18 upper_18_113 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_113 : Upper (oddPrimorial 20) 113 50 :=
  upper_step 19 71 113 50 0
    (by decide) prime_19 upper_19_113 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_113 : Upper (oddPrimorial 21) 113 50 :=
  upper_step 20 73 113 50 0
    (by decide) prime_20 upper_20_113 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_113 : Upper (oddPrimorial 22) 113 50 :=
  upper_step 21 79 113 50 0
    (by decide) prime_21 upper_21_113 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_113 : Upper (oddPrimorial 23) 113 50 :=
  upper_step 22 83 113 50 0
    (by decide) prime_22 upper_22_113 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_113 : Upper (oddPrimorial 24) 113 50 :=
  upper_step 23 89 113 50 0
    (by decide) prime_23 upper_23_113 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_113 : Upper (oddPrimorial 25) 113 50 :=
  upper_step 24 97 113 50 0
    (by decide) prime_24 upper_24_113 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_113 : Upper (oddPrimorial 26) 113 50 :=
  upper_step 25 101 113 50 0
    (by decide) prime_25 upper_25_113 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_113 : Upper (oddPrimorial 27) 113 50 :=
  upper_step 26 103 113 50 0
    (by decide) prime_26 upper_26_113 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_113 : Upper (oddPrimorial 28) 113 50 :=
  upper_step 27 107 113 50 0
    (by decide) prime_27 upper_27_113 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_113 : Upper (oddPrimorial 29) 113 50 :=
  upper_step 28 109 113 50 0
    (by decide) prime_28 upper_28_113 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_113 : Upper (oddPrimorial 30) 113 50 :=
  upper_step 29 113 113 50 0
    (by decide) prime_29 upper_29_113 (lower_trivial (oddPrimorial 29) 1)

theorem lower_4_71 : Lower (oddPrimorial 4) 71 31 :=
  lower_base 71 31 wheel_lower_71

theorem lower_5_71 : Lower (oddPrimorial 5) 71 26 :=
  lower_step 4 11 71 31 5
    (by decide) prime_4 lower_4_71 upper_4_7

theorem lower_6_71 : Lower (oddPrimorial 6) 71 22 :=
  lower_step 5 13 71 26 4
    (by decide) prime_5 lower_5_71 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_6)

theorem lower_7_71 : Lower (oddPrimorial 7) 71 18 :=
  lower_step 6 17 71 22 4
    (by decide) prime_6 lower_6_71 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_5)

theorem lower_8_71 : Lower (oddPrimorial 8) 71 15 :=
  lower_step 7 19 71 18 3
    (by decide) prime_7 lower_7_71 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_4)

theorem lower_9_71 : Lower (oddPrimorial 9) 71 12 :=
  lower_step 8 23 71 15 3
    (by decide) prime_8 lower_8_71 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_4)

theorem lower_10_71 : Lower (oddPrimorial 10) 71 10 :=
  lower_step 9 29 71 12 2
    (by decide) prime_9 lower_9_71 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_3)

theorem lower_11_71 : Lower (oddPrimorial 11) 71 8 :=
  lower_step 10 31 71 10 2
    (by decide) prime_10 lower_10_71 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 10 by decide)) upper_4_3)

theorem lower_12_71 : Lower (oddPrimorial 12) 71 6 :=
  lower_step 11 37 71 8 2
    (by decide) prime_11 lower_11_71 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 11 by decide)) upper_4_2)

theorem lower_13_71 : Lower (oddPrimorial 13) 71 4 :=
  lower_step 12 41 71 6 2
    (by decide) prime_12 lower_12_71 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 12 by decide)) upper_4_2)

theorem lower_14_71 : Lower (oddPrimorial 14) 71 2 :=
  lower_step 13 43 71 4 2
    (by decide) prime_13 lower_13_71 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 13 by decide)) upper_4_2)

theorem upper_4_71 : Upper (oddPrimorial 4) 71 34 :=
  upper_base 71 34 wheel_upper_71

theorem upper_5_71 : Upper (oddPrimorial 5) 71 33 :=
  upper_step 4 11 71 34 1
    (by decide) prime_4 upper_4_71 lower_4_6

theorem upper_6_71 : Upper (oddPrimorial 6) 71 33 :=
  upper_step 5 13 71 33 0
    (by decide) prime_5 upper_5_71 (lower_trivial (oddPrimorial 5) 5)

theorem upper_7_71 : Upper (oddPrimorial 7) 71 33 :=
  upper_step 6 17 71 33 0
    (by decide) prime_6 upper_6_71 (lower_trivial (oddPrimorial 6) 4)

theorem upper_8_71 : Upper (oddPrimorial 8) 71 33 :=
  upper_step 7 19 71 33 0
    (by decide) prime_7 upper_7_71 (lower_trivial (oddPrimorial 7) 3)

theorem upper_9_71 : Upper (oddPrimorial 9) 71 33 :=
  upper_step 8 23 71 33 0
    (by decide) prime_8 upper_8_71 (lower_trivial (oddPrimorial 8) 3)

theorem upper_10_71 : Upper (oddPrimorial 10) 71 33 :=
  upper_step 9 29 71 33 0
    (by decide) prime_9 upper_9_71 (lower_trivial (oddPrimorial 9) 2)

theorem upper_11_71 : Upper (oddPrimorial 11) 71 33 :=
  upper_step 10 31 71 33 0
    (by decide) prime_10 upper_10_71 (lower_trivial (oddPrimorial 10) 2)

theorem upper_12_71 : Upper (oddPrimorial 12) 71 33 :=
  upper_step 11 37 71 33 0
    (by decide) prime_11 upper_11_71 (lower_trivial (oddPrimorial 11) 1)

theorem upper_13_71 : Upper (oddPrimorial 13) 71 33 :=
  upper_step 12 41 71 33 0
    (by decide) prime_12 upper_12_71 (lower_trivial (oddPrimorial 12) 1)

theorem upper_14_71 : Upper (oddPrimorial 14) 71 33 :=
  upper_step 13 43 71 33 0
    (by decide) prime_13 upper_13_71 (lower_trivial (oddPrimorial 13) 1)

theorem upper_15_71 : Upper (oddPrimorial 15) 71 33 :=
  upper_step 14 47 71 33 0
    (by decide) prime_14 upper_14_71 (lower_trivial (oddPrimorial 14) 1)

theorem upper_16_71 : Upper (oddPrimorial 16) 71 33 :=
  upper_step 15 53 71 33 0
    (by decide) prime_15 upper_15_71 (lower_trivial (oddPrimorial 15) 1)

theorem upper_17_71 : Upper (oddPrimorial 17) 71 33 :=
  upper_step 16 59 71 33 0
    (by decide) prime_16 upper_16_71 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_71 : Upper (oddPrimorial 18) 71 33 :=
  upper_step 17 61 71 33 0
    (by decide) prime_17 upper_17_71 (lower_trivial (oddPrimorial 17) 1)

theorem upper_19_71 : Upper (oddPrimorial 19) 71 33 :=
  upper_step 18 67 71 33 0
    (by decide) prime_18 upper_18_71 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_71 : Upper (oddPrimorial 20) 71 33 :=
  upper_step 19 71 71 33 0
    (by decide) prime_19 upper_19_71 (lower_trivial (oddPrimorial 19) 1)

theorem lower_4_104 : Lower (oddPrimorial 4) 104 47 :=
  lower_base 104 47 wheel_lower_104

theorem lower_5_104 : Lower (oddPrimorial 5) 104 41 :=
  lower_step 4 11 104 47 6
    (by decide) prime_4 lower_4_104 upper_4_10

theorem lower_6_104 : Lower (oddPrimorial 6) 104 36 :=
  lower_step 5 13 104 41 5
    (by decide) prime_5 lower_5_104 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_8)

theorem lower_7_104 : Lower (oddPrimorial 7) 104 31 :=
  lower_step 6 17 104 36 5
    (by decide) prime_6 lower_6_104 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_7)

theorem upper_4_104 : Upper (oddPrimorial 4) 104 48 :=
  upper_base 104 48 wheel_upper_104

theorem upper_5_104 : Upper (oddPrimorial 5) 104 46 :=
  upper_step 4 11 104 48 2
    (by decide) prime_4 upper_4_104 lower_4_9

theorem upper_6_104 : Upper (oddPrimorial 6) 104 45 :=
  upper_step 5 13 104 46 1
    (by decide) prime_5 upper_5_104 lower_5_8

theorem upper_7_104 : Upper (oddPrimorial 7) 104 45 :=
  upper_step 6 17 104 45 0
    (by decide) prime_6 upper_6_104 (lower_trivial (oddPrimorial 6) 6)

theorem upper_8_104 : Upper (oddPrimorial 8) 104 45 :=
  upper_step 7 19 104 45 0
    (by decide) prime_7 upper_7_104 (lower_trivial (oddPrimorial 7) 5)

theorem upper_9_104 : Upper (oddPrimorial 9) 104 45 :=
  upper_step 8 23 104 45 0
    (by decide) prime_8 upper_8_104 (lower_trivial (oddPrimorial 8) 4)

theorem upper_10_104 : Upper (oddPrimorial 10) 104 45 :=
  upper_step 9 29 104 45 0
    (by decide) prime_9 upper_9_104 (lower_trivial (oddPrimorial 9) 3)

theorem upper_11_104 : Upper (oddPrimorial 11) 104 45 :=
  upper_step 10 31 104 45 0
    (by decide) prime_10 upper_10_104 (lower_trivial (oddPrimorial 10) 3)

theorem upper_12_104 : Upper (oddPrimorial 12) 104 45 :=
  upper_step 11 37 104 45 0
    (by decide) prime_11 upper_11_104 (lower_trivial (oddPrimorial 11) 2)

theorem upper_13_104 : Upper (oddPrimorial 13) 104 45 :=
  upper_step 12 41 104 45 0
    (by decide) prime_12 upper_12_104 (lower_trivial (oddPrimorial 12) 2)

theorem upper_14_104 : Upper (oddPrimorial 14) 104 45 :=
  upper_step 13 43 104 45 0
    (by decide) prime_13 upper_13_104 (lower_trivial (oddPrimorial 13) 2)

theorem upper_15_104 : Upper (oddPrimorial 15) 104 45 :=
  upper_step 14 47 104 45 0
    (by decide) prime_14 upper_14_104 (lower_trivial (oddPrimorial 14) 2)

theorem upper_16_104 : Upper (oddPrimorial 16) 104 45 :=
  upper_step 15 53 104 45 0
    (by decide) prime_15 upper_15_104 (lower_trivial (oddPrimorial 15) 1)

theorem upper_17_104 : Upper (oddPrimorial 17) 104 45 :=
  upper_step 16 59 104 45 0
    (by decide) prime_16 upper_16_104 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_104 : Upper (oddPrimorial 18) 104 45 :=
  upper_step 17 61 104 45 0
    (by decide) prime_17 upper_17_104 (lower_trivial (oddPrimorial 17) 1)

theorem upper_19_104 : Upper (oddPrimorial 19) 104 45 :=
  upper_step 18 67 104 45 0
    (by decide) prime_18 upper_18_104 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_104 : Upper (oddPrimorial 20) 104 45 :=
  upper_step 19 71 104 45 0
    (by decide) prime_19 upper_19_104 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_104 : Upper (oddPrimorial 21) 104 45 :=
  upper_step 20 73 104 45 0
    (by decide) prime_20 upper_20_104 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_104 : Upper (oddPrimorial 22) 104 45 :=
  upper_step 21 79 104 45 0
    (by decide) prime_21 upper_21_104 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_104 : Upper (oddPrimorial 23) 104 45 :=
  upper_step 22 83 104 45 0
    (by decide) prime_22 upper_22_104 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_104 : Upper (oddPrimorial 24) 104 45 :=
  upper_step 23 89 104 45 0
    (by decide) prime_23 upper_23_104 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_104 : Upper (oddPrimorial 25) 104 45 :=
  upper_step 24 97 104 45 0
    (by decide) prime_24 upper_24_104 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_104 : Upper (oddPrimorial 26) 104 45 :=
  upper_step 25 101 104 45 0
    (by decide) prime_25 upper_25_104 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_104 : Upper (oddPrimorial 27) 104 45 :=
  upper_step 26 103 104 45 0
    (by decide) prime_26 upper_26_104 (lower_trivial (oddPrimorial 26) 1)

theorem lower_4_86 : Lower (oddPrimorial 4) 86 37 :=
  lower_base 86 37 wheel_lower_86

theorem lower_5_86 : Lower (oddPrimorial 5) 86 32 :=
  lower_step 4 11 86 37 5
    (by decide) prime_4 lower_4_86 upper_4_8

theorem lower_6_86 : Lower (oddPrimorial 6) 86 27 :=
  lower_step 5 13 86 32 5
    (by decide) prime_5 lower_5_86 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_7)

theorem lower_7_86 : Lower (oddPrimorial 7) 86 23 :=
  lower_step 6 17 86 27 4
    (by decide) prime_6 lower_6_86 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_6)

theorem lower_8_86 : Lower (oddPrimorial 8) 86 19 :=
  lower_step 7 19 86 23 4
    (by decide) prime_7 lower_7_86 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_5)

theorem lower_9_86 : Lower (oddPrimorial 9) 86 16 :=
  lower_step 8 23 86 19 3
    (by decide) prime_8 lower_8_86 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_4)

theorem lower_10_86 : Lower (oddPrimorial 10) 86 14 :=
  lower_step 9 29 86 16 2
    (by decide) prime_9 lower_9_86 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_3)

theorem upper_4_86 : Upper (oddPrimorial 4) 86 41 :=
  upper_base 86 41 wheel_upper_86

theorem upper_5_86 : Upper (oddPrimorial 5) 86 39 :=
  upper_step 4 11 86 41 2
    (by decide) prime_4 upper_4_86 lower_4_7

theorem upper_6_86 : Upper (oddPrimorial 6) 86 39 :=
  upper_step 5 13 86 39 0
    (by decide) prime_5 upper_5_86 (lower_trivial (oddPrimorial 5) 6)

theorem upper_7_86 : Upper (oddPrimorial 7) 86 39 :=
  upper_step 6 17 86 39 0
    (by decide) prime_6 upper_6_86 (lower_trivial (oddPrimorial 6) 5)

theorem upper_8_86 : Upper (oddPrimorial 8) 86 39 :=
  upper_step 7 19 86 39 0
    (by decide) prime_7 upper_7_86 (lower_trivial (oddPrimorial 7) 4)

theorem upper_9_86 : Upper (oddPrimorial 9) 86 39 :=
  upper_step 8 23 86 39 0
    (by decide) prime_8 upper_8_86 (lower_trivial (oddPrimorial 8) 3)

theorem upper_10_86 : Upper (oddPrimorial 10) 86 39 :=
  upper_step 9 29 86 39 0
    (by decide) prime_9 upper_9_86 (lower_trivial (oddPrimorial 9) 2)

theorem upper_11_86 : Upper (oddPrimorial 11) 86 39 :=
  upper_step 10 31 86 39 0
    (by decide) prime_10 upper_10_86 (lower_trivial (oddPrimorial 10) 2)

theorem upper_12_86 : Upper (oddPrimorial 12) 86 39 :=
  upper_step 11 37 86 39 0
    (by decide) prime_11 upper_11_86 (lower_trivial (oddPrimorial 11) 2)

theorem upper_13_86 : Upper (oddPrimorial 13) 86 39 :=
  upper_step 12 41 86 39 0
    (by decide) prime_12 upper_12_86 (lower_trivial (oddPrimorial 12) 2)

theorem upper_14_86 : Upper (oddPrimorial 14) 86 39 :=
  upper_step 13 43 86 39 0
    (by decide) prime_13 upper_13_86 (lower_trivial (oddPrimorial 13) 2)

theorem upper_15_86 : Upper (oddPrimorial 15) 86 39 :=
  upper_step 14 47 86 39 0
    (by decide) prime_14 upper_14_86 (lower_trivial (oddPrimorial 14) 1)

theorem upper_16_86 : Upper (oddPrimorial 16) 86 39 :=
  upper_step 15 53 86 39 0
    (by decide) prime_15 upper_15_86 (lower_trivial (oddPrimorial 15) 1)

theorem upper_17_86 : Upper (oddPrimorial 17) 86 39 :=
  upper_step 16 59 86 39 0
    (by decide) prime_16 upper_16_86 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_86 : Upper (oddPrimorial 18) 86 39 :=
  upper_step 17 61 86 39 0
    (by decide) prime_17 upper_17_86 (lower_trivial (oddPrimorial 17) 1)

theorem upper_19_86 : Upper (oddPrimorial 19) 86 39 :=
  upper_step 18 67 86 39 0
    (by decide) prime_18 upper_18_86 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_86 : Upper (oddPrimorial 20) 86 39 :=
  upper_step 19 71 86 39 0
    (by decide) prime_19 upper_19_86 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_86 : Upper (oddPrimorial 21) 86 39 :=
  upper_step 20 73 86 39 0
    (by decide) prime_20 upper_20_86 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_86 : Upper (oddPrimorial 22) 86 39 :=
  upper_step 21 79 86 39 0
    (by decide) prime_21 upper_21_86 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_86 : Upper (oddPrimorial 23) 86 39 :=
  upper_step 22 83 86 39 0
    (by decide) prime_22 upper_22_86 (lower_trivial (oddPrimorial 22) 1)

theorem upper_4_119 : Upper (oddPrimorial 4) 119 56 :=
  upper_base 119 8 wheel_upper_14

theorem upper_5_119 : Upper (oddPrimorial 5) 119 54 :=
  upper_step 4 11 119 56 2
    (by decide) prime_4 upper_4_119 lower_4_10

theorem upper_6_119 : Upper (oddPrimorial 6) 119 53 :=
  upper_step 5 13 119 54 1
    (by decide) prime_5 upper_5_119 lower_5_9

theorem upper_7_119 : Upper (oddPrimorial 7) 119 53 :=
  upper_step 6 17 119 53 0
    (by decide) prime_6 upper_6_119 (lower_trivial (oddPrimorial 6) 7)

theorem upper_8_119 : Upper (oddPrimorial 8) 119 53 :=
  upper_step 7 19 119 53 0
    (by decide) prime_7 upper_7_119 (lower_trivial (oddPrimorial 7) 6)

theorem upper_9_119 : Upper (oddPrimorial 9) 119 53 :=
  upper_step 8 23 119 53 0
    (by decide) prime_8 upper_8_119 (lower_trivial (oddPrimorial 8) 5)

theorem upper_10_119 : Upper (oddPrimorial 10) 119 53 :=
  upper_step 9 29 119 53 0
    (by decide) prime_9 upper_9_119 (lower_trivial (oddPrimorial 9) 4)

theorem upper_11_119 : Upper (oddPrimorial 11) 119 53 :=
  upper_step 10 31 119 53 0
    (by decide) prime_10 upper_10_119 (lower_trivial (oddPrimorial 10) 3)

theorem upper_12_119 : Upper (oddPrimorial 12) 119 53 :=
  upper_step 11 37 119 53 0
    (by decide) prime_11 upper_11_119 (lower_trivial (oddPrimorial 11) 3)

theorem upper_13_119 : Upper (oddPrimorial 13) 119 53 :=
  upper_step 12 41 119 53 0
    (by decide) prime_12 upper_12_119 (lower_trivial (oddPrimorial 12) 2)

theorem upper_14_119 : Upper (oddPrimorial 14) 119 53 :=
  upper_step 13 43 119 53 0
    (by decide) prime_13 upper_13_119 (lower_trivial (oddPrimorial 13) 2)

theorem upper_15_119 : Upper (oddPrimorial 15) 119 53 :=
  upper_step 14 47 119 53 0
    (by decide) prime_14 upper_14_119 (lower_trivial (oddPrimorial 14) 2)

theorem upper_16_119 : Upper (oddPrimorial 16) 119 53 :=
  upper_step 15 53 119 53 0
    (by decide) prime_15 upper_15_119 (lower_trivial (oddPrimorial 15) 2)

theorem upper_17_119 : Upper (oddPrimorial 17) 119 53 :=
  upper_step 16 59 119 53 0
    (by decide) prime_16 upper_16_119 (lower_trivial (oddPrimorial 16) 2)

theorem upper_18_119 : Upper (oddPrimorial 18) 119 53 :=
  upper_step 17 61 119 53 0
    (by decide) prime_17 upper_17_119 (lower_trivial (oddPrimorial 17) 1)

theorem upper_19_119 : Upper (oddPrimorial 19) 119 53 :=
  upper_step 18 67 119 53 0
    (by decide) prime_18 upper_18_119 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_119 : Upper (oddPrimorial 20) 119 53 :=
  upper_step 19 71 119 53 0
    (by decide) prime_19 upper_19_119 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_119 : Upper (oddPrimorial 21) 119 53 :=
  upper_step 20 73 119 53 0
    (by decide) prime_20 upper_20_119 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_119 : Upper (oddPrimorial 22) 119 53 :=
  upper_step 21 79 119 53 0
    (by decide) prime_21 upper_21_119 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_119 : Upper (oddPrimorial 23) 119 53 :=
  upper_step 22 83 119 53 0
    (by decide) prime_22 upper_22_119 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_119 : Upper (oddPrimorial 24) 119 53 :=
  upper_step 23 89 119 53 0
    (by decide) prime_23 upper_23_119 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_119 : Upper (oddPrimorial 25) 119 53 :=
  upper_step 24 97 119 53 0
    (by decide) prime_24 upper_24_119 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_119 : Upper (oddPrimorial 26) 119 53 :=
  upper_step 25 101 119 53 0
    (by decide) prime_25 upper_25_119 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_119 : Upper (oddPrimorial 27) 119 53 :=
  upper_step 26 103 119 53 0
    (by decide) prime_26 upper_26_119 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_119 : Upper (oddPrimorial 28) 119 53 :=
  upper_step 27 107 119 53 0
    (by decide) prime_27 upper_27_119 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_119 : Upper (oddPrimorial 29) 119 53 :=
  upper_step 28 109 119 53 0
    (by decide) prime_28 upper_28_119 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_119 : Upper (oddPrimorial 30) 119 53 :=
  upper_step 29 113 119 53 0
    (by decide) prime_29 upper_29_119 (lower_trivial (oddPrimorial 29) 1)

theorem upper_4_111 : Upper (oddPrimorial 4) 111 52 :=
  upper_base 111 4 wheel_upper_6

theorem upper_5_111 : Upper (oddPrimorial 5) 111 50 :=
  upper_step 4 11 111 52 2
    (by decide) prime_4 upper_4_111 lower_4_10

theorem upper_6_111 : Upper (oddPrimorial 6) 111 49 :=
  upper_step 5 13 111 50 1
    (by decide) prime_5 upper_5_111 lower_5_8

theorem upper_7_111 : Upper (oddPrimorial 7) 111 49 :=
  upper_step 6 17 111 49 0
    (by decide) prime_6 upper_6_111 (lower_trivial (oddPrimorial 6) 6)

theorem upper_8_111 : Upper (oddPrimorial 8) 111 49 :=
  upper_step 7 19 111 49 0
    (by decide) prime_7 upper_7_111 (lower_trivial (oddPrimorial 7) 5)

theorem upper_9_111 : Upper (oddPrimorial 9) 111 49 :=
  upper_step 8 23 111 49 0
    (by decide) prime_8 upper_8_111 (lower_trivial (oddPrimorial 8) 4)

theorem upper_10_111 : Upper (oddPrimorial 10) 111 49 :=
  upper_step 9 29 111 49 0
    (by decide) prime_9 upper_9_111 (lower_trivial (oddPrimorial 9) 3)

theorem upper_11_111 : Upper (oddPrimorial 11) 111 49 :=
  upper_step 10 31 111 49 0
    (by decide) prime_10 upper_10_111 (lower_trivial (oddPrimorial 10) 3)

theorem upper_12_111 : Upper (oddPrimorial 12) 111 49 :=
  upper_step 11 37 111 49 0
    (by decide) prime_11 upper_11_111 (lower_trivial (oddPrimorial 11) 3)

theorem upper_13_111 : Upper (oddPrimorial 13) 111 49 :=
  upper_step 12 41 111 49 0
    (by decide) prime_12 upper_12_111 (lower_trivial (oddPrimorial 12) 2)

theorem upper_14_111 : Upper (oddPrimorial 14) 111 49 :=
  upper_step 13 43 111 49 0
    (by decide) prime_13 upper_13_111 (lower_trivial (oddPrimorial 13) 2)

theorem upper_15_111 : Upper (oddPrimorial 15) 111 49 :=
  upper_step 14 47 111 49 0
    (by decide) prime_14 upper_14_111 (lower_trivial (oddPrimorial 14) 2)

theorem upper_16_111 : Upper (oddPrimorial 16) 111 49 :=
  upper_step 15 53 111 49 0
    (by decide) prime_15 upper_15_111 (lower_trivial (oddPrimorial 15) 2)

theorem upper_17_111 : Upper (oddPrimorial 17) 111 49 :=
  upper_step 16 59 111 49 0
    (by decide) prime_16 upper_16_111 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_111 : Upper (oddPrimorial 18) 111 49 :=
  upper_step 17 61 111 49 0
    (by decide) prime_17 upper_17_111 (lower_trivial (oddPrimorial 17) 1)

theorem upper_19_111 : Upper (oddPrimorial 19) 111 49 :=
  upper_step 18 67 111 49 0
    (by decide) prime_18 upper_18_111 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_111 : Upper (oddPrimorial 20) 111 49 :=
  upper_step 19 71 111 49 0
    (by decide) prime_19 upper_19_111 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_111 : Upper (oddPrimorial 21) 111 49 :=
  upper_step 20 73 111 49 0
    (by decide) prime_20 upper_20_111 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_111 : Upper (oddPrimorial 22) 111 49 :=
  upper_step 21 79 111 49 0
    (by decide) prime_21 upper_21_111 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_111 : Upper (oddPrimorial 23) 111 49 :=
  upper_step 22 83 111 49 0
    (by decide) prime_22 upper_22_111 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_111 : Upper (oddPrimorial 24) 111 49 :=
  upper_step 23 89 111 49 0
    (by decide) prime_23 upper_23_111 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_111 : Upper (oddPrimorial 25) 111 49 :=
  upper_step 24 97 111 49 0
    (by decide) prime_24 upper_24_111 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_111 : Upper (oddPrimorial 26) 111 49 :=
  upper_step 25 101 111 49 0
    (by decide) prime_25 upper_25_111 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_111 : Upper (oddPrimorial 27) 111 49 :=
  upper_step 26 103 111 49 0
    (by decide) prime_26 upper_26_111 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_111 : Upper (oddPrimorial 28) 111 49 :=
  upper_step 27 107 111 49 0
    (by decide) prime_27 upper_27_111 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_111 : Upper (oddPrimorial 29) 111 49 :=
  upper_step 28 109 111 49 0
    (by decide) prime_28 upper_28_111 (lower_trivial (oddPrimorial 28) 1)

theorem lower_4_79 : Lower (oddPrimorial 4) 79 34 :=
  lower_base 79 34 wheel_lower_79

theorem lower_5_79 : Lower (oddPrimorial 5) 79 29 :=
  lower_step 4 11 79 34 5
    (by decide) prime_4 lower_4_79 upper_4_8

theorem lower_6_79 : Lower (oddPrimorial 6) 79 24 :=
  lower_step 5 13 79 29 5
    (by decide) prime_5 lower_5_79 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_7)

theorem lower_7_79 : Lower (oddPrimorial 7) 79 20 :=
  lower_step 6 17 79 24 4
    (by decide) prime_6 lower_6_79 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_5)

theorem lower_8_79 : Lower (oddPrimorial 8) 79 16 :=
  lower_step 7 19 79 20 4
    (by decide) prime_7 lower_7_79 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_5)

theorem lower_9_79 : Lower (oddPrimorial 9) 79 13 :=
  lower_step 8 23 79 16 3
    (by decide) prime_8 lower_8_79 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_4)

theorem upper_4_79 : Upper (oddPrimorial 4) 79 38 :=
  upper_base 79 38 wheel_upper_79

theorem upper_5_79 : Upper (oddPrimorial 5) 79 36 :=
  upper_step 4 11 79 38 2
    (by decide) prime_4 upper_4_79 lower_4_7

theorem upper_6_79 : Upper (oddPrimorial 6) 79 36 :=
  upper_step 5 13 79 36 0
    (by decide) prime_5 upper_5_79 (lower_trivial (oddPrimorial 5) 6)

theorem upper_7_79 : Upper (oddPrimorial 7) 79 36 :=
  upper_step 6 17 79 36 0
    (by decide) prime_6 upper_6_79 (lower_trivial (oddPrimorial 6) 4)

theorem upper_8_79 : Upper (oddPrimorial 8) 79 36 :=
  upper_step 7 19 79 36 0
    (by decide) prime_7 upper_7_79 (lower_trivial (oddPrimorial 7) 4)

theorem upper_9_79 : Upper (oddPrimorial 9) 79 36 :=
  upper_step 8 23 79 36 0
    (by decide) prime_8 upper_8_79 (lower_trivial (oddPrimorial 8) 3)

theorem upper_10_79 : Upper (oddPrimorial 10) 79 36 :=
  upper_step 9 29 79 36 0
    (by decide) prime_9 upper_9_79 (lower_trivial (oddPrimorial 9) 2)

theorem upper_11_79 : Upper (oddPrimorial 11) 79 36 :=
  upper_step 10 31 79 36 0
    (by decide) prime_10 upper_10_79 (lower_trivial (oddPrimorial 10) 2)

theorem upper_12_79 : Upper (oddPrimorial 12) 79 36 :=
  upper_step 11 37 79 36 0
    (by decide) prime_11 upper_11_79 (lower_trivial (oddPrimorial 11) 2)

theorem upper_13_79 : Upper (oddPrimorial 13) 79 36 :=
  upper_step 12 41 79 36 0
    (by decide) prime_12 upper_12_79 (lower_trivial (oddPrimorial 12) 1)

theorem upper_14_79 : Upper (oddPrimorial 14) 79 36 :=
  upper_step 13 43 79 36 0
    (by decide) prime_13 upper_13_79 (lower_trivial (oddPrimorial 13) 1)

theorem upper_15_79 : Upper (oddPrimorial 15) 79 36 :=
  upper_step 14 47 79 36 0
    (by decide) prime_14 upper_14_79 (lower_trivial (oddPrimorial 14) 1)

theorem upper_16_79 : Upper (oddPrimorial 16) 79 36 :=
  upper_step 15 53 79 36 0
    (by decide) prime_15 upper_15_79 (lower_trivial (oddPrimorial 15) 1)

theorem upper_17_79 : Upper (oddPrimorial 17) 79 36 :=
  upper_step 16 59 79 36 0
    (by decide) prime_16 upper_16_79 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_79 : Upper (oddPrimorial 18) 79 36 :=
  upper_step 17 61 79 36 0
    (by decide) prime_17 upper_17_79 (lower_trivial (oddPrimorial 17) 1)

theorem upper_19_79 : Upper (oddPrimorial 19) 79 36 :=
  upper_step 18 67 79 36 0
    (by decide) prime_18 upper_18_79 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_79 : Upper (oddPrimorial 20) 79 36 :=
  upper_step 19 71 79 36 0
    (by decide) prime_19 upper_19_79 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_79 : Upper (oddPrimorial 21) 79 36 :=
  upper_step 20 73 79 36 0
    (by decide) prime_20 upper_20_79 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_79 : Upper (oddPrimorial 22) 79 36 :=
  upper_step 21 79 79 36 0
    (by decide) prime_21 upper_21_79 (lower_trivial (oddPrimorial 21) 1)

theorem upper_4_83 : Upper (oddPrimorial 4) 83 39 :=
  upper_base 83 39 wheel_upper_83

theorem lower_4_83 : Lower (oddPrimorial 4) 83 36 :=
  lower_base 83 36 wheel_lower_83

theorem lower_5_83 : Lower (oddPrimorial 5) 83 31 :=
  lower_step 4 11 83 36 5
    (by decide) prime_4 lower_4_83 upper_4_8

theorem lower_6_83 : Lower (oddPrimorial 6) 83 26 :=
  lower_step 5 13 83 31 5
    (by decide) prime_5 lower_5_83 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_7)

theorem upper_5_83 : Upper (oddPrimorial 5) 83 37 :=
  upper_step 4 11 83 39 2
    (by decide) prime_4 upper_4_83 lower_4_7

theorem upper_6_83 : Upper (oddPrimorial 6) 83 37 :=
  upper_step 5 13 83 37 0
    (by decide) prime_5 upper_5_83 (lower_trivial (oddPrimorial 5) 6)

theorem upper_7_83 : Upper (oddPrimorial 7) 83 37 :=
  upper_step 6 17 83 37 0
    (by decide) prime_6 upper_6_83 (lower_trivial (oddPrimorial 6) 4)

theorem upper_8_83 : Upper (oddPrimorial 8) 83 37 :=
  upper_step 7 19 83 37 0
    (by decide) prime_7 upper_7_83 (lower_trivial (oddPrimorial 7) 4)

theorem upper_9_83 : Upper (oddPrimorial 9) 83 37 :=
  upper_step 8 23 83 37 0
    (by decide) prime_8 upper_8_83 (lower_trivial (oddPrimorial 8) 3)

theorem upper_10_83 : Upper (oddPrimorial 10) 83 37 :=
  upper_step 9 29 83 37 0
    (by decide) prime_9 upper_9_83 (lower_trivial (oddPrimorial 9) 2)

theorem upper_11_83 : Upper (oddPrimorial 11) 83 37 :=
  upper_step 10 31 83 37 0
    (by decide) prime_10 upper_10_83 (lower_trivial (oddPrimorial 10) 2)

theorem upper_12_83 : Upper (oddPrimorial 12) 83 37 :=
  upper_step 11 37 83 37 0
    (by decide) prime_11 upper_11_83 (lower_trivial (oddPrimorial 11) 2)

theorem upper_13_83 : Upper (oddPrimorial 13) 83 37 :=
  upper_step 12 41 83 37 0
    (by decide) prime_12 upper_12_83 (lower_trivial (oddPrimorial 12) 2)

theorem upper_14_83 : Upper (oddPrimorial 14) 83 37 :=
  upper_step 13 43 83 37 0
    (by decide) prime_13 upper_13_83 (lower_trivial (oddPrimorial 13) 1)

theorem upper_15_83 : Upper (oddPrimorial 15) 83 37 :=
  upper_step 14 47 83 37 0
    (by decide) prime_14 upper_14_83 (lower_trivial (oddPrimorial 14) 1)

theorem upper_16_83 : Upper (oddPrimorial 16) 83 37 :=
  upper_step 15 53 83 37 0
    (by decide) prime_15 upper_15_83 (lower_trivial (oddPrimorial 15) 1)

theorem upper_17_83 : Upper (oddPrimorial 17) 83 37 :=
  upper_step 16 59 83 37 0
    (by decide) prime_16 upper_16_83 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_83 : Upper (oddPrimorial 18) 83 37 :=
  upper_step 17 61 83 37 0
    (by decide) prime_17 upper_17_83 (lower_trivial (oddPrimorial 17) 1)

theorem upper_19_83 : Upper (oddPrimorial 19) 83 37 :=
  upper_step 18 67 83 37 0
    (by decide) prime_18 upper_18_83 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_83 : Upper (oddPrimorial 20) 83 37 :=
  upper_step 19 71 83 37 0
    (by decide) prime_19 upper_19_83 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_83 : Upper (oddPrimorial 21) 83 37 :=
  upper_step 20 73 83 37 0
    (by decide) prime_20 upper_20_83 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_83 : Upper (oddPrimorial 22) 83 37 :=
  upper_step 21 79 83 37 0
    (by decide) prime_21 upper_21_83 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_83 : Upper (oddPrimorial 23) 83 37 :=
  upper_step 22 83 83 37 0
    (by decide) prime_22 upper_22_83 (lower_trivial (oddPrimorial 22) 1)

theorem lower_4_58 : Lower (oddPrimorial 4) 58 25 :=
  lower_base 58 25 wheel_lower_58

theorem lower_5_58 : Lower (oddPrimorial 5) 58 21 :=
  lower_step 4 11 58 25 4
    (by decide) prime_4 lower_4_58 upper_4_6

theorem lower_6_58 : Lower (oddPrimorial 6) 58 17 :=
  lower_step 5 13 58 21 4
    (by decide) prime_5 lower_5_58 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_5)

theorem lower_7_58 : Lower (oddPrimorial 7) 58 14 :=
  lower_step 6 17 58 17 3
    (by decide) prime_6 lower_6_58 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_4)

theorem lower_8_58 : Lower (oddPrimorial 8) 58 11 :=
  lower_step 7 19 58 14 3
    (by decide) prime_7 lower_7_58 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_4)

theorem lower_9_58 : Lower (oddPrimorial 9) 58 9 :=
  lower_step 8 23 58 11 2
    (by decide) prime_8 lower_8_58 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_3)

theorem lower_10_58 : Lower (oddPrimorial 10) 58 7 :=
  lower_step 9 29 58 9 2
    (by decide) prime_9 lower_9_58 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_2)

theorem lower_11_58 : Lower (oddPrimorial 11) 58 5 :=
  lower_step 10 31 58 7 2
    (by decide) prime_10 lower_10_58 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 10 by decide)) upper_4_2)

theorem lower_12_58 : Lower (oddPrimorial 12) 58 3 :=
  lower_step 11 37 58 5 2
    (by decide) prime_11 lower_11_58 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 11 by decide)) upper_4_2)

theorem lower_13_58 : Lower (oddPrimorial 13) 58 1 :=
  lower_step 12 41 58 3 2
    (by decide) prime_12 lower_12_58 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 12 by decide)) upper_4_2)

theorem upper_4_58 : Upper (oddPrimorial 4) 58 28 :=
  upper_base 58 28 wheel_upper_58

theorem upper_5_58 : Upper (oddPrimorial 5) 58 27 :=
  upper_step 4 11 58 28 1
    (by decide) prime_4 upper_4_58 lower_4_5

theorem upper_6_58 : Upper (oddPrimorial 6) 58 27 :=
  upper_step 5 13 58 27 0
    (by decide) prime_5 upper_5_58 (lower_trivial (oddPrimorial 5) 4)

theorem upper_7_58 : Upper (oddPrimorial 7) 58 27 :=
  upper_step 6 17 58 27 0
    (by decide) prime_6 upper_6_58 (lower_trivial (oddPrimorial 6) 3)

theorem upper_8_58 : Upper (oddPrimorial 8) 58 27 :=
  upper_step 7 19 58 27 0
    (by decide) prime_7 upper_7_58 (lower_trivial (oddPrimorial 7) 3)

theorem upper_9_58 : Upper (oddPrimorial 9) 58 27 :=
  upper_step 8 23 58 27 0
    (by decide) prime_8 upper_8_58 (lower_trivial (oddPrimorial 8) 2)

theorem upper_10_58 : Upper (oddPrimorial 10) 58 27 :=
  upper_step 9 29 58 27 0
    (by decide) prime_9 upper_9_58 (lower_trivial (oddPrimorial 9) 2)

theorem upper_11_58 : Upper (oddPrimorial 11) 58 27 :=
  upper_step 10 31 58 27 0
    (by decide) prime_10 upper_10_58 (lower_trivial (oddPrimorial 10) 1)

theorem upper_12_58 : Upper (oddPrimorial 12) 58 27 :=
  upper_step 11 37 58 27 0
    (by decide) prime_11 upper_11_58 (lower_trivial (oddPrimorial 11) 1)

theorem upper_13_58 : Upper (oddPrimorial 13) 58 27 :=
  upper_step 12 41 58 27 0
    (by decide) prime_12 upper_12_58 (lower_trivial (oddPrimorial 12) 1)

theorem upper_14_58 : Upper (oddPrimorial 14) 58 27 :=
  upper_step 13 43 58 27 0
    (by decide) prime_13 upper_13_58 (lower_trivial (oddPrimorial 13) 1)

theorem upper_15_58 : Upper (oddPrimorial 15) 58 27 :=
  upper_step 14 47 58 27 0
    (by decide) prime_14 upper_14_58 (lower_trivial (oddPrimorial 14) 1)

theorem upper_16_58 : Upper (oddPrimorial 16) 58 27 :=
  upper_step 15 53 58 27 0
    (by decide) prime_15 upper_15_58 (lower_trivial (oddPrimorial 15) 1)

theorem upper_4_63 : Upper (oddPrimorial 4) 63 30 :=
  upper_base 63 30 wheel_upper_63

theorem lower_4_63 : Lower (oddPrimorial 4) 63 28 :=
  lower_base 63 28 wheel_lower_63

theorem lower_5_63 : Lower (oddPrimorial 5) 63 24 :=
  lower_step 4 11 63 28 4
    (by decide) prime_4 lower_4_63 upper_4_6

theorem lower_6_63 : Lower (oddPrimorial 6) 63 20 :=
  lower_step 5 13 63 24 4
    (by decide) prime_5 lower_5_63 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_5)

theorem lower_7_63 : Lower (oddPrimorial 7) 63 17 :=
  lower_step 6 17 63 20 3
    (by decide) prime_6 lower_6_63 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_4)

theorem lower_8_63 : Lower (oddPrimorial 8) 63 14 :=
  lower_step 7 19 63 17 3
    (by decide) prime_7 lower_7_63 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_4)

theorem lower_9_63 : Lower (oddPrimorial 9) 63 12 :=
  lower_step 8 23 63 14 2
    (by decide) prime_8 lower_8_63 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_3)

theorem lower_10_63 : Lower (oddPrimorial 10) 63 10 :=
  lower_step 9 29 63 12 2
    (by decide) prime_9 lower_9_63 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_3)

theorem upper_5_63 : Upper (oddPrimorial 5) 63 29 :=
  upper_step 4 11 63 30 1
    (by decide) prime_4 upper_4_63 lower_4_5

theorem upper_6_63 : Upper (oddPrimorial 6) 63 29 :=
  upper_step 5 13 63 29 0
    (by decide) prime_5 upper_5_63 (lower_trivial (oddPrimorial 5) 4)

theorem upper_7_63 : Upper (oddPrimorial 7) 63 29 :=
  upper_step 6 17 63 29 0
    (by decide) prime_6 upper_6_63 (lower_trivial (oddPrimorial 6) 3)

theorem upper_8_63 : Upper (oddPrimorial 8) 63 29 :=
  upper_step 7 19 63 29 0
    (by decide) prime_7 upper_7_63 (lower_trivial (oddPrimorial 7) 3)

theorem upper_9_63 : Upper (oddPrimorial 9) 63 29 :=
  upper_step 8 23 63 29 0
    (by decide) prime_8 upper_8_63 (lower_trivial (oddPrimorial 8) 2)

theorem upper_10_63 : Upper (oddPrimorial 10) 63 29 :=
  upper_step 9 29 63 29 0
    (by decide) prime_9 upper_9_63 (lower_trivial (oddPrimorial 9) 2)

theorem upper_11_63 : Upper (oddPrimorial 11) 63 29 :=
  upper_step 10 31 63 29 0
    (by decide) prime_10 upper_10_63 (lower_trivial (oddPrimorial 10) 2)

theorem upper_12_63 : Upper (oddPrimorial 12) 63 29 :=
  upper_step 11 37 63 29 0
    (by decide) prime_11 upper_11_63 (lower_trivial (oddPrimorial 11) 1)

theorem upper_13_63 : Upper (oddPrimorial 13) 63 29 :=
  upper_step 12 41 63 29 0
    (by decide) prime_12 upper_12_63 (lower_trivial (oddPrimorial 12) 1)

theorem upper_14_63 : Upper (oddPrimorial 14) 63 29 :=
  upper_step 13 43 63 29 0
    (by decide) prime_13 upper_13_63 (lower_trivial (oddPrimorial 13) 1)

theorem upper_15_63 : Upper (oddPrimorial 15) 63 29 :=
  upper_step 14 47 63 29 0
    (by decide) prime_14 upper_14_63 (lower_trivial (oddPrimorial 14) 1)

theorem upper_16_63 : Upper (oddPrimorial 16) 63 29 :=
  upper_step 15 53 63 29 0
    (by decide) prime_15 upper_15_63 (lower_trivial (oddPrimorial 15) 1)

theorem upper_17_63 : Upper (oddPrimorial 17) 63 29 :=
  upper_step 16 59 63 29 0
    (by decide) prime_16 upper_16_63 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_63 : Upper (oddPrimorial 18) 63 29 :=
  upper_step 17 61 63 29 0
    (by decide) prime_17 upper_17_63 (lower_trivial (oddPrimorial 17) 1)

theorem lower_4_56 : Lower (oddPrimorial 4) 56 24 :=
  lower_base 56 24 wheel_lower_56

theorem lower_5_56 : Lower (oddPrimorial 5) 56 20 :=
  lower_step 4 11 56 24 4
    (by decide) prime_4 lower_4_56 upper_4_6

theorem lower_6_56 : Lower (oddPrimorial 6) 56 16 :=
  lower_step 5 13 56 20 4
    (by decide) prime_5 lower_5_56 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_5)

theorem lower_7_56 : Lower (oddPrimorial 7) 56 13 :=
  lower_step 6 17 56 16 3
    (by decide) prime_6 lower_6_56 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_4)

theorem lower_8_56 : Lower (oddPrimorial 8) 56 11 :=
  lower_step 7 19 56 13 2
    (by decide) prime_7 lower_7_56 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_3)

theorem lower_9_56 : Lower (oddPrimorial 9) 56 9 :=
  lower_step 8 23 56 11 2
    (by decide) prime_8 lower_8_56 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_3)

theorem lower_10_56 : Lower (oddPrimorial 10) 56 7 :=
  lower_step 9 29 56 9 2
    (by decide) prime_9 lower_9_56 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_2)

theorem lower_11_56 : Lower (oddPrimorial 11) 56 5 :=
  lower_step 10 31 56 7 2
    (by decide) prime_10 lower_10_56 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 10 by decide)) upper_4_2)

theorem lower_12_56 : Lower (oddPrimorial 12) 56 3 :=
  lower_step 11 37 56 5 2
    (by decide) prime_11 lower_11_56 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 11 by decide)) upper_4_2)

theorem upper_4_56 : Upper (oddPrimorial 4) 56 27 :=
  upper_base 56 27 wheel_upper_56

theorem upper_5_56 : Upper (oddPrimorial 5) 56 26 :=
  upper_step 4 11 56 27 1
    (by decide) prime_4 upper_4_56 lower_4_5

theorem upper_6_56 : Upper (oddPrimorial 6) 56 26 :=
  upper_step 5 13 56 26 0
    (by decide) prime_5 upper_5_56 (lower_trivial (oddPrimorial 5) 4)

theorem upper_7_56 : Upper (oddPrimorial 7) 56 26 :=
  upper_step 6 17 56 26 0
    (by decide) prime_6 upper_6_56 (lower_trivial (oddPrimorial 6) 3)

theorem upper_8_56 : Upper (oddPrimorial 8) 56 26 :=
  upper_step 7 19 56 26 0
    (by decide) prime_7 upper_7_56 (lower_trivial (oddPrimorial 7) 2)

theorem upper_9_56 : Upper (oddPrimorial 9) 56 26 :=
  upper_step 8 23 56 26 0
    (by decide) prime_8 upper_8_56 (lower_trivial (oddPrimorial 8) 2)

theorem upper_10_56 : Upper (oddPrimorial 10) 56 26 :=
  upper_step 9 29 56 26 0
    (by decide) prime_9 upper_9_56 (lower_trivial (oddPrimorial 9) 1)

theorem upper_11_56 : Upper (oddPrimorial 11) 56 26 :=
  upper_step 10 31 56 26 0
    (by decide) prime_10 upper_10_56 (lower_trivial (oddPrimorial 10) 1)

theorem upper_12_56 : Upper (oddPrimorial 12) 56 26 :=
  upper_step 11 37 56 26 0
    (by decide) prime_11 upper_11_56 (lower_trivial (oddPrimorial 11) 1)

theorem upper_13_56 : Upper (oddPrimorial 13) 56 26 :=
  upper_step 12 41 56 26 0
    (by decide) prime_12 upper_12_56 (lower_trivial (oddPrimorial 12) 1)

theorem upper_14_56 : Upper (oddPrimorial 14) 56 26 :=
  upper_step 13 43 56 26 0
    (by decide) prime_13 upper_13_56 (lower_trivial (oddPrimorial 13) 1)

theorem upper_15_56 : Upper (oddPrimorial 15) 56 26 :=
  upper_step 14 47 56 26 0
    (by decide) prime_14 upper_14_56 (lower_trivial (oddPrimorial 14) 1)

theorem upper_16_56 : Upper (oddPrimorial 16) 56 26 :=
  upper_step 15 53 56 26 0
    (by decide) prime_15 upper_15_56 (lower_trivial (oddPrimorial 15) 1)

theorem upper_4_52 : Upper (oddPrimorial 4) 52 26 :=
  upper_base 52 26 wheel_upper_52

theorem lower_4_52 : Lower (oddPrimorial 4) 52 22 :=
  lower_base 52 22 wheel_lower_52

theorem lower_5_52 : Lower (oddPrimorial 5) 52 18 :=
  lower_step 4 11 52 22 4
    (by decide) prime_4 lower_4_52 upper_4_5

theorem lower_6_52 : Lower (oddPrimorial 6) 52 15 :=
  lower_step 5 13 52 18 3
    (by decide) prime_5 lower_5_52 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_4)

theorem lower_7_52 : Lower (oddPrimorial 7) 52 12 :=
  lower_step 6 17 52 15 3
    (by decide) prime_6 lower_6_52 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_4)

theorem lower_8_52 : Lower (oddPrimorial 8) 52 10 :=
  lower_step 7 19 52 12 2
    (by decide) prime_7 lower_7_52 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_3)

theorem lower_9_52 : Lower (oddPrimorial 9) 52 8 :=
  lower_step 8 23 52 10 2
    (by decide) prime_8 lower_8_52 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_3)

theorem lower_10_52 : Lower (oddPrimorial 10) 52 6 :=
  lower_step 9 29 52 8 2
    (by decide) prime_9 lower_9_52 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_2)

theorem lower_11_52 : Lower (oddPrimorial 11) 52 4 :=
  lower_step 10 31 52 6 2
    (by decide) prime_10 lower_10_52 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 10 by decide)) upper_4_2)

theorem lower_12_52 : Lower (oddPrimorial 12) 52 2 :=
  lower_step 11 37 52 4 2
    (by decide) prime_11 lower_11_52 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 11 by decide)) upper_4_2)

theorem upper_5_52 : Upper (oddPrimorial 5) 52 26 :=
  upper_step 4 11 52 26 0
    (by decide) prime_4 upper_4_52 (lower_trivial (oddPrimorial 4) 4)

theorem upper_6_52 : Upper (oddPrimorial 6) 52 26 :=
  upper_step 5 13 52 26 0
    (by decide) prime_5 upper_5_52 (lower_trivial (oddPrimorial 5) 4)

theorem upper_7_52 : Upper (oddPrimorial 7) 52 26 :=
  upper_step 6 17 52 26 0
    (by decide) prime_6 upper_6_52 (lower_trivial (oddPrimorial 6) 3)

theorem upper_8_52 : Upper (oddPrimorial 8) 52 26 :=
  upper_step 7 19 52 26 0
    (by decide) prime_7 upper_7_52 (lower_trivial (oddPrimorial 7) 2)

theorem upper_9_52 : Upper (oddPrimorial 9) 52 26 :=
  upper_step 8 23 52 26 0
    (by decide) prime_8 upper_8_52 (lower_trivial (oddPrimorial 8) 2)

theorem upper_10_52 : Upper (oddPrimorial 10) 52 26 :=
  upper_step 9 29 52 26 0
    (by decide) prime_9 upper_9_52 (lower_trivial (oddPrimorial 9) 1)

theorem upper_11_52 : Upper (oddPrimorial 11) 52 26 :=
  upper_step 10 31 52 26 0
    (by decide) prime_10 upper_10_52 (lower_trivial (oddPrimorial 10) 1)

theorem upper_12_52 : Upper (oddPrimorial 12) 52 26 :=
  upper_step 11 37 52 26 0
    (by decide) prime_11 upper_11_52 (lower_trivial (oddPrimorial 11) 1)

theorem upper_13_52 : Upper (oddPrimorial 13) 52 26 :=
  upper_step 12 41 52 26 0
    (by decide) prime_12 upper_12_52 (lower_trivial (oddPrimorial 12) 1)

theorem upper_14_52 : Upper (oddPrimorial 14) 52 26 :=
  upper_step 13 43 52 26 0
    (by decide) prime_13 upper_13_52 (lower_trivial (oddPrimorial 13) 1)

theorem upper_15_52 : Upper (oddPrimorial 15) 52 26 :=
  upper_step 14 47 52 26 0
    (by decide) prime_14 upper_14_52 (lower_trivial (oddPrimorial 14) 1)

theorem upper_4_93 : Upper (oddPrimorial 4) 93 44 :=
  upper_base 93 44 wheel_upper_93

theorem upper_5_93 : Upper (oddPrimorial 5) 93 42 :=
  upper_step 4 11 93 44 2
    (by decide) prime_4 upper_4_93 lower_4_8

theorem upper_6_93 : Upper (oddPrimorial 6) 93 41 :=
  upper_step 5 13 93 42 1
    (by decide) prime_5 upper_5_93 lower_5_7

theorem upper_7_93 : Upper (oddPrimorial 7) 93 41 :=
  upper_step 6 17 93 41 0
    (by decide) prime_6 upper_6_93 (lower_trivial (oddPrimorial 6) 5)

theorem upper_8_93 : Upper (oddPrimorial 8) 93 41 :=
  upper_step 7 19 93 41 0
    (by decide) prime_7 upper_7_93 (lower_trivial (oddPrimorial 7) 4)

theorem upper_9_93 : Upper (oddPrimorial 9) 93 41 :=
  upper_step 8 23 93 41 0
    (by decide) prime_8 upper_8_93 (lower_trivial (oddPrimorial 8) 4)

theorem upper_10_93 : Upper (oddPrimorial 10) 93 41 :=
  upper_step 9 29 93 41 0
    (by decide) prime_9 upper_9_93 (lower_trivial (oddPrimorial 9) 3)

theorem upper_11_93 : Upper (oddPrimorial 11) 93 41 :=
  upper_step 10 31 93 41 0
    (by decide) prime_10 upper_10_93 (lower_trivial (oddPrimorial 10) 3)

theorem upper_12_93 : Upper (oddPrimorial 12) 93 41 :=
  upper_step 11 37 93 41 0
    (by decide) prime_11 upper_11_93 (lower_trivial (oddPrimorial 11) 2)

theorem upper_13_93 : Upper (oddPrimorial 13) 93 41 :=
  upper_step 12 41 93 41 0
    (by decide) prime_12 upper_12_93 (lower_trivial (oddPrimorial 12) 2)

theorem upper_14_93 : Upper (oddPrimorial 14) 93 41 :=
  upper_step 13 43 93 41 0
    (by decide) prime_13 upper_13_93 (lower_trivial (oddPrimorial 13) 2)

theorem upper_15_93 : Upper (oddPrimorial 15) 93 41 :=
  upper_step 14 47 93 41 0
    (by decide) prime_14 upper_14_93 (lower_trivial (oddPrimorial 14) 1)

theorem upper_16_93 : Upper (oddPrimorial 16) 93 41 :=
  upper_step 15 53 93 41 0
    (by decide) prime_15 upper_15_93 (lower_trivial (oddPrimorial 15) 1)

theorem upper_17_93 : Upper (oddPrimorial 17) 93 41 :=
  upper_step 16 59 93 41 0
    (by decide) prime_16 upper_16_93 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_93 : Upper (oddPrimorial 18) 93 41 :=
  upper_step 17 61 93 41 0
    (by decide) prime_17 upper_17_93 (lower_trivial (oddPrimorial 17) 1)

theorem upper_19_93 : Upper (oddPrimorial 19) 93 41 :=
  upper_step 18 67 93 41 0
    (by decide) prime_18 upper_18_93 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_93 : Upper (oddPrimorial 20) 93 41 :=
  upper_step 19 71 93 41 0
    (by decide) prime_19 upper_19_93 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_93 : Upper (oddPrimorial 21) 93 41 :=
  upper_step 20 73 93 41 0
    (by decide) prime_20 upper_20_93 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_93 : Upper (oddPrimorial 22) 93 41 :=
  upper_step 21 79 93 41 0
    (by decide) prime_21 upper_21_93 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_93 : Upper (oddPrimorial 23) 93 41 :=
  upper_step 22 83 93 41 0
    (by decide) prime_22 upper_22_93 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_93 : Upper (oddPrimorial 24) 93 41 :=
  upper_step 23 89 93 41 0
    (by decide) prime_23 upper_23_93 (lower_trivial (oddPrimorial 23) 1)

theorem upper_4_32 : Upper (oddPrimorial 4) 32 17 :=
  upper_base 32 17 wheel_upper_32

theorem upper_5_32 : Upper (oddPrimorial 5) 32 17 :=
  upper_step 4 11 32 17 0
    (by decide) prime_4 upper_4_32 (lower_trivial (oddPrimorial 4) 2)

theorem lower_4_32 : Lower (oddPrimorial 4) 32 13 :=
  lower_base 32 13 wheel_lower_32

theorem lower_5_32 : Lower (oddPrimorial 5) 32 11 :=
  lower_step 4 11 32 13 2
    (by decide) prime_4 lower_4_32 upper_4_3

theorem lower_6_32 : Lower (oddPrimorial 6) 32 9 :=
  lower_step 5 13 32 11 2
    (by decide) prime_5 lower_5_32 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_3)

theorem lower_7_32 : Lower (oddPrimorial 7) 32 7 :=
  lower_step 6 17 32 9 2
    (by decide) prime_6 lower_6_32 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_2)

theorem lower_8_32 : Lower (oddPrimorial 8) 32 5 :=
  lower_step 7 19 32 7 2
    (by decide) prime_7 lower_7_32 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_2)

theorem lower_9_32 : Lower (oddPrimorial 9) 32 3 :=
  lower_step 8 23 32 5 2
    (by decide) prime_8 lower_8_32 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_2)

theorem lower_10_32 : Lower (oddPrimorial 10) 32 1 :=
  lower_step 9 29 32 3 2
    (by decide) prime_9 lower_9_32 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_2)

theorem upper_4_31 : Upper (oddPrimorial 4) 31 16 :=
  upper_base 31 16 wheel_upper_31

theorem upper_5_31 : Upper (oddPrimorial 5) 31 16 :=
  upper_step 4 11 31 16 0
    (by decide) prime_4 upper_4_31 (lower_trivial (oddPrimorial 4) 2)

theorem upper_6_31 : Upper (oddPrimorial 6) 31 16 :=
  upper_step 5 13 31 16 0
    (by decide) prime_5 upper_5_31 (lower_trivial (oddPrimorial 5) 2)

theorem lower_4_31 : Lower (oddPrimorial 4) 31 12 :=
  lower_base 31 12 wheel_lower_31

theorem lower_5_31 : Lower (oddPrimorial 5) 31 10 :=
  lower_step 4 11 31 12 2
    (by decide) prime_4 lower_4_31 upper_4_3

theorem lower_6_31 : Lower (oddPrimorial 6) 31 8 :=
  lower_step 5 13 31 10 2
    (by decide) prime_5 lower_5_31 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_3)

theorem lower_7_31 : Lower (oddPrimorial 7) 31 6 :=
  lower_step 6 17 31 8 2
    (by decide) prime_6 lower_6_31 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_2)

theorem lower_8_31 : Lower (oddPrimorial 8) 31 4 :=
  lower_step 7 19 31 6 2
    (by decide) prime_7 lower_7_31 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_2)

theorem upper_4_18 : Upper (oddPrimorial 4) 18 10 :=
  upper_base 18 10 wheel_upper_18

theorem upper_5_18 : Upper (oddPrimorial 5) 18 10 :=
  upper_step 4 11 18 10 0
    (by decide) prime_4 upper_4_18 (lower_trivial (oddPrimorial 4) 1)

theorem upper_6_18 : Upper (oddPrimorial 6) 18 10 :=
  upper_step 5 13 18 10 0
    (by decide) prime_5 upper_5_18 (lower_trivial (oddPrimorial 5) 1)

theorem upper_7_18 : Upper (oddPrimorial 7) 18 10 :=
  upper_step 6 17 18 10 0
    (by decide) prime_6 upper_6_18 (lower_trivial (oddPrimorial 6) 1)

theorem lower_4_18 : Lower (oddPrimorial 4) 18 7 :=
  lower_base 18 7 wheel_lower_18

theorem lower_5_18 : Lower (oddPrimorial 5) 18 5 :=
  lower_step 4 11 18 7 2
    (by decide) prime_4 lower_4_18 upper_4_2

theorem lower_6_18 : Lower (oddPrimorial 6) 18 3 :=
  lower_step 5 13 18 5 2
    (by decide) prime_5 lower_5_18 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_2)

theorem lower_7_18 : Lower (oddPrimorial 7) 18 1 :=
  lower_step 6 17 18 3 2
    (by decide) prime_6 lower_6_18 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_2)

theorem upper_4_23 : Upper (oddPrimorial 4) 23 12 :=
  upper_base 23 12 wheel_upper_23

theorem upper_5_23 : Upper (oddPrimorial 5) 23 12 :=
  upper_step 4 11 23 12 0
    (by decide) prime_4 upper_4_23 (lower_trivial (oddPrimorial 4) 2)

theorem upper_6_23 : Upper (oddPrimorial 6) 23 12 :=
  upper_step 5 13 23 12 0
    (by decide) prime_5 upper_5_23 (lower_trivial (oddPrimorial 5) 1)

theorem lower_4_23 : Lower (oddPrimorial 4) 23 9 :=
  lower_base 23 9 wheel_lower_23

theorem lower_5_23 : Lower (oddPrimorial 5) 23 7 :=
  lower_step 4 11 23 9 2
    (by decide) prime_4 lower_4_23 upper_4_3

theorem lower_6_23 : Lower (oddPrimorial 6) 23 5 :=
  lower_step 5 13 23 7 2
    (by decide) prime_5 lower_5_23 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_2)

theorem lower_7_23 : Lower (oddPrimorial 7) 23 3 :=
  lower_step 6 17 23 5 2
    (by decide) prime_6 lower_6_23 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_2)

theorem lower_8_23 : Lower (oddPrimorial 8) 23 1 :=
  lower_step 7 19 23 3 2
    (by decide) prime_7 lower_7_23 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_2)

theorem upper_4_34 : Upper (oddPrimorial 4) 34 17 :=
  upper_base 34 17 wheel_upper_34

theorem lower_4_34 : Lower (oddPrimorial 4) 34 14 :=
  lower_base 34 14 wheel_lower_34

theorem lower_5_34 : Lower (oddPrimorial 5) 34 11 :=
  lower_step 4 11 34 14 3
    (by decide) prime_4 lower_4_34 upper_4_4

theorem lower_6_34 : Lower (oddPrimorial 6) 34 9 :=
  lower_step 5 13 34 11 2
    (by decide) prime_5 lower_5_34 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_3)

theorem lower_7_34 : Lower (oddPrimorial 7) 34 7 :=
  lower_step 6 17 34 9 2
    (by decide) prime_6 lower_6_34 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_2)

theorem lower_8_34 : Lower (oddPrimorial 8) 34 5 :=
  lower_step 7 19 34 7 2
    (by decide) prime_7 lower_7_34 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_2)

theorem lower_9_34 : Lower (oddPrimorial 9) 34 3 :=
  lower_step 8 23 34 5 2
    (by decide) prime_8 lower_8_34 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_2)

theorem lower_10_34 : Lower (oddPrimorial 10) 34 1 :=
  lower_step 9 29 34 3 2
    (by decide) prime_9 lower_9_34 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_2)

theorem upper_4_35 : Upper (oddPrimorial 4) 35 18 :=
  upper_base 35 18 wheel_upper_35

theorem upper_5_35 : Upper (oddPrimorial 5) 35 18 :=
  upper_step 4 11 35 18 0
    (by decide) prime_4 upper_4_35 (lower_trivial (oddPrimorial 4) 3)

theorem lower_4_35 : Lower (oddPrimorial 4) 35 15 :=
  lower_base 35 15 wheel_lower_35

theorem lower_5_35 : Lower (oddPrimorial 5) 35 12 :=
  lower_step 4 11 35 15 3
    (by decide) prime_4 lower_4_35 upper_4_4

theorem lower_6_35 : Lower (oddPrimorial 6) 35 10 :=
  lower_step 5 13 35 12 2
    (by decide) prime_5 lower_5_35 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_3)

theorem lower_7_35 : Lower (oddPrimorial 7) 35 8 :=
  lower_step 6 17 35 10 2
    (by decide) prime_6 lower_6_35 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_3)

theorem lower_8_35 : Lower (oddPrimorial 8) 35 6 :=
  lower_step 7 19 35 8 2
    (by decide) prime_7 lower_7_35 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_2)

theorem upper_4_19 : Upper (oddPrimorial 4) 19 11 :=
  upper_base 19 11 wheel_upper_19

theorem upper_5_19 : Upper (oddPrimorial 5) 19 11 :=
  upper_step 4 11 19 11 0
    (by decide) prime_4 upper_4_19 (lower_trivial (oddPrimorial 4) 1)

theorem upper_6_19 : Upper (oddPrimorial 6) 19 11 :=
  upper_step 5 13 19 11 0
    (by decide) prime_5 upper_5_19 (lower_trivial (oddPrimorial 5) 1)

theorem lower_4_19 : Lower (oddPrimorial 4) 19 7 :=
  lower_base 19 7 wheel_lower_19

theorem lower_5_19 : Lower (oddPrimorial 5) 19 5 :=
  lower_step 4 11 19 7 2
    (by decide) prime_4 lower_4_19 upper_4_2

theorem lower_6_19 : Lower (oddPrimorial 6) 19 3 :=
  lower_step 5 13 19 5 2
    (by decide) prime_5 lower_5_19 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_2)

theorem lower_7_19 : Lower (oddPrimorial 7) 19 1 :=
  lower_step 6 17 19 3 2
    (by decide) prime_6 lower_6_19 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_2)

theorem upper_4_22 : Upper (oddPrimorial 4) 22 12 :=
  upper_base 22 12 wheel_upper_22

theorem upper_5_22 : Upper (oddPrimorial 5) 22 12 :=
  upper_step 4 11 22 12 0
    (by decide) prime_4 upper_4_22 (lower_trivial (oddPrimorial 4) 2)

theorem lower_4_22 : Lower (oddPrimorial 4) 22 9 :=
  lower_base 22 9 wheel_lower_22

theorem lower_5_22 : Lower (oddPrimorial 5) 22 7 :=
  lower_step 4 11 22 9 2
    (by decide) prime_4 lower_4_22 upper_4_2

theorem lower_6_22 : Lower (oddPrimorial 6) 22 5 :=
  lower_step 5 13 22 7 2
    (by decide) prime_5 lower_5_22 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_2)

theorem lower_7_22 : Lower (oddPrimorial 7) 22 3 :=
  lower_step 6 17 22 5 2
    (by decide) prime_6 lower_6_22 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_2)

theorem lower_8_22 : Lower (oddPrimorial 8) 22 1 :=
  lower_step 7 19 22 3 2
    (by decide) prime_7 lower_7_22 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_2)

theorem upper_4_14 : Upper (oddPrimorial 4) 14 8 :=
  upper_base 14 8 wheel_upper_14

theorem upper_5_14 : Upper (oddPrimorial 5) 14 8 :=
  upper_step 4 11 14 8 0
    (by decide) prime_4 upper_4_14 (lower_trivial (oddPrimorial 4) 1)

theorem upper_6_14 : Upper (oddPrimorial 6) 14 8 :=
  upper_step 5 13 14 8 0
    (by decide) prime_5 upper_5_14 (lower_trivial (oddPrimorial 5) 1)

theorem lower_4_14 : Lower (oddPrimorial 4) 14 5 :=
  lower_base 14 5 wheel_lower_14

theorem lower_5_14 : Lower (oddPrimorial 5) 14 3 :=
  lower_step 4 11 14 5 2
    (by decide) prime_4 lower_4_14 upper_4_2

theorem lower_6_14 : Lower (oddPrimorial 6) 14 1 :=
  lower_step 5 13 14 3 2
    (by decide) prime_5 lower_5_14 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_2)

theorem upper_4_12 : Upper (oddPrimorial 4) 12 7 :=
  upper_base 12 7 wheel_upper_12

theorem upper_5_12 : Upper (oddPrimorial 5) 12 7 :=
  upper_step 4 11 12 7 0
    (by decide) prime_4 upper_4_12 (lower_trivial (oddPrimorial 4) 1)

theorem lower_4_12 : Lower (oddPrimorial 4) 12 4 :=
  lower_base 12 4 wheel_lower_12

theorem lower_5_12 : Lower (oddPrimorial 5) 12 2 :=
  lower_step 4 11 12 4 2
    (by decide) prime_4 lower_4_12 upper_4_2

theorem lower_6_12 : Lower (oddPrimorial 6) 12 1 :=
  lower_step 5 13 12 2 1
    (by decide) prime_5 lower_5_12 (upper_trivial (oddPrimorial 5) 1)

end JacobsthalH612
