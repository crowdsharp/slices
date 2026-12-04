import H612.Sieve0_0
import H612.Sieve0_1
import H612.Sieve0_2
import H612.Sieve0_3


namespace JacobsthalH612
open JacobsthalFormal

theorem lower_4_110 : Lower (oddPrimorial 4) 110 49 :=
  lower_base 110 1 wheel_lower_5

theorem lower_5_110 : Lower (oddPrimorial 5) 110 43 :=
  lower_step 4 11 110 49 6
    (by decide) prime_4 lower_4_110 upper_4_10

theorem lower_6_110 : Lower (oddPrimorial 6) 110 37 :=
  lower_step 5 13 110 43 6
    (by decide) prime_5 lower_5_110 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_9)

theorem lower_7_110 : Lower (oddPrimorial 7) 110 32 :=
  lower_step 6 17 110 37 5
    (by decide) prime_6 lower_6_110 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_7)

theorem lower_8_110 : Lower (oddPrimorial 8) 110 28 :=
  lower_step 7 19 110 32 4
    (by decide) prime_7 lower_7_110 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_6)

theorem lower_9_110 : Lower (oddPrimorial 9) 110 24 :=
  lower_step 8 23 110 28 4
    (by decide) prime_8 lower_8_110 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_5)

theorem lower_10_110 : Lower (oddPrimorial 10) 110 21 :=
  lower_step 9 29 110 24 3
    (by decide) prime_9 lower_9_110 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_4)

theorem lower_11_110 : Lower (oddPrimorial 11) 110 18 :=
  lower_step 10 31 110 21 3
    (by decide) prime_10 lower_10_110 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 10 by decide)) upper_4_4)

theorem lower_12_110 : Lower (oddPrimorial 12) 110 16 :=
  lower_step 11 37 110 18 2
    (by decide) prime_11 lower_11_110 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 11 by decide)) upper_4_3)

theorem lower_13_110 : Lower (oddPrimorial 13) 110 14 :=
  lower_step 12 41 110 16 2
    (by decide) prime_12 lower_12_110 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 12 by decide)) upper_4_3)

theorem upper_4_110 : Upper (oddPrimorial 4) 110 52 :=
  upper_base 110 4 wheel_upper_5

theorem upper_5_110 : Upper (oddPrimorial 5) 110 50 :=
  upper_step 4 11 110 52 2
    (by decide) prime_4 upper_4_110 lower_4_10

theorem upper_6_110 : Upper (oddPrimorial 6) 110 49 :=
  upper_step 5 13 110 50 1
    (by decide) prime_5 upper_5_110 lower_5_8

theorem upper_7_110 : Upper (oddPrimorial 7) 110 49 :=
  upper_step 6 17 110 49 0
    (by decide) prime_6 upper_6_110 (lower_trivial (oddPrimorial 6) 6)

theorem upper_8_110 : Upper (oddPrimorial 8) 110 49 :=
  upper_step 7 19 110 49 0
    (by decide) prime_7 upper_7_110 (lower_trivial (oddPrimorial 7) 5)

theorem upper_9_110 : Upper (oddPrimorial 9) 110 49 :=
  upper_step 8 23 110 49 0
    (by decide) prime_8 upper_8_110 (lower_trivial (oddPrimorial 8) 4)

theorem upper_10_110 : Upper (oddPrimorial 10) 110 49 :=
  upper_step 9 29 110 49 0
    (by decide) prime_9 upper_9_110 (lower_trivial (oddPrimorial 9) 3)

theorem upper_11_110 : Upper (oddPrimorial 11) 110 49 :=
  upper_step 10 31 110 49 0
    (by decide) prime_10 upper_10_110 (lower_trivial (oddPrimorial 10) 3)

theorem upper_12_110 : Upper (oddPrimorial 12) 110 49 :=
  upper_step 11 37 110 49 0
    (by decide) prime_11 upper_11_110 (lower_trivial (oddPrimorial 11) 2)

theorem upper_13_110 : Upper (oddPrimorial 13) 110 49 :=
  upper_step 12 41 110 49 0
    (by decide) prime_12 upper_12_110 (lower_trivial (oddPrimorial 12) 2)

theorem upper_14_110 : Upper (oddPrimorial 14) 110 49 :=
  upper_step 13 43 110 49 0
    (by decide) prime_13 upper_13_110 (lower_trivial (oddPrimorial 13) 2)

theorem upper_15_110 : Upper (oddPrimorial 15) 110 49 :=
  upper_step 14 47 110 49 0
    (by decide) prime_14 upper_14_110 (lower_trivial (oddPrimorial 14) 2)

theorem upper_16_110 : Upper (oddPrimorial 16) 110 49 :=
  upper_step 15 53 110 49 0
    (by decide) prime_15 upper_15_110 (lower_trivial (oddPrimorial 15) 2)

theorem upper_17_110 : Upper (oddPrimorial 17) 110 49 :=
  upper_step 16 59 110 49 0
    (by decide) prime_16 upper_16_110 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_110 : Upper (oddPrimorial 18) 110 49 :=
  upper_step 17 61 110 49 0
    (by decide) prime_17 upper_17_110 (lower_trivial (oddPrimorial 17) 1)

theorem upper_19_110 : Upper (oddPrimorial 19) 110 49 :=
  upper_step 18 67 110 49 0
    (by decide) prime_18 upper_18_110 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_110 : Upper (oddPrimorial 20) 110 49 :=
  upper_step 19 71 110 49 0
    (by decide) prime_19 upper_19_110 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_110 : Upper (oddPrimorial 21) 110 49 :=
  upper_step 20 73 110 49 0
    (by decide) prime_20 upper_20_110 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_110 : Upper (oddPrimorial 22) 110 49 :=
  upper_step 21 79 110 49 0
    (by decide) prime_21 upper_21_110 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_110 : Upper (oddPrimorial 23) 110 49 :=
  upper_step 22 83 110 49 0
    (by decide) prime_22 upper_22_110 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_110 : Upper (oddPrimorial 24) 110 49 :=
  upper_step 23 89 110 49 0
    (by decide) prime_23 upper_23_110 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_110 : Upper (oddPrimorial 25) 110 49 :=
  upper_step 24 97 110 49 0
    (by decide) prime_24 upper_24_110 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_110 : Upper (oddPrimorial 26) 110 49 :=
  upper_step 25 101 110 49 0
    (by decide) prime_25 upper_25_110 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_110 : Upper (oddPrimorial 27) 110 49 :=
  upper_step 26 103 110 49 0
    (by decide) prime_26 upper_26_110 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_110 : Upper (oddPrimorial 28) 110 49 :=
  upper_step 27 107 110 49 0
    (by decide) prime_27 upper_27_110 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_110 : Upper (oddPrimorial 29) 110 49 :=
  upper_step 28 109 110 49 0
    (by decide) prime_28 upper_28_110 (lower_trivial (oddPrimorial 28) 1)

theorem lower_4_89 : Lower (oddPrimorial 4) 89 39 :=
  lower_base 89 39 wheel_lower_89

theorem lower_5_89 : Lower (oddPrimorial 5) 89 33 :=
  lower_step 4 11 89 39 6
    (by decide) prime_4 lower_4_89 upper_4_9

theorem lower_6_89 : Lower (oddPrimorial 6) 89 28 :=
  lower_step 5 13 89 33 5
    (by decide) prime_5 lower_5_89 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_7)

theorem lower_7_89 : Lower (oddPrimorial 7) 89 24 :=
  lower_step 6 17 89 28 4
    (by decide) prime_6 lower_6_89 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_6)

theorem lower_8_89 : Lower (oddPrimorial 8) 89 20 :=
  lower_step 7 19 89 24 4
    (by decide) prime_7 lower_7_89 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_5)

theorem lower_9_89 : Lower (oddPrimorial 9) 89 17 :=
  lower_step 8 23 89 20 3
    (by decide) prime_8 lower_8_89 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_4)

theorem lower_10_89 : Lower (oddPrimorial 10) 89 14 :=
  lower_step 9 29 89 17 3
    (by decide) prime_9 lower_9_89 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_4)

theorem lower_11_89 : Lower (oddPrimorial 11) 89 12 :=
  lower_step 10 31 89 14 2
    (by decide) prime_10 lower_10_89 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 10 by decide)) upper_4_3)

theorem lower_12_89 : Lower (oddPrimorial 12) 89 10 :=
  lower_step 11 37 89 12 2
    (by decide) prime_11 lower_11_89 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 11 by decide)) upper_4_3)

theorem lower_13_89 : Lower (oddPrimorial 13) 89 8 :=
  lower_step 12 41 89 10 2
    (by decide) prime_12 lower_12_89 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 12 by decide)) upper_4_3)

theorem lower_14_89 : Lower (oddPrimorial 14) 89 6 :=
  lower_step 13 43 89 8 2
    (by decide) prime_13 lower_13_89 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 13 by decide)) upper_4_3)

theorem upper_4_89 : Upper (oddPrimorial 4) 89 42 :=
  upper_base 89 42 wheel_upper_89

theorem upper_5_89 : Upper (oddPrimorial 5) 89 40 :=
  upper_step 4 11 89 42 2
    (by decide) prime_4 upper_4_89 lower_4_8

theorem upper_6_89 : Upper (oddPrimorial 6) 89 40 :=
  upper_step 5 13 89 40 0
    (by decide) prime_5 upper_5_89 (lower_trivial (oddPrimorial 5) 6)

theorem upper_7_89 : Upper (oddPrimorial 7) 89 40 :=
  upper_step 6 17 89 40 0
    (by decide) prime_6 upper_6_89 (lower_trivial (oddPrimorial 6) 5)

theorem upper_8_89 : Upper (oddPrimorial 8) 89 40 :=
  upper_step 7 19 89 40 0
    (by decide) prime_7 upper_7_89 (lower_trivial (oddPrimorial 7) 4)

theorem upper_9_89 : Upper (oddPrimorial 9) 89 40 :=
  upper_step 8 23 89 40 0
    (by decide) prime_8 upper_8_89 (lower_trivial (oddPrimorial 8) 3)

theorem upper_10_89 : Upper (oddPrimorial 10) 89 40 :=
  upper_step 9 29 89 40 0
    (by decide) prime_9 upper_9_89 (lower_trivial (oddPrimorial 9) 3)

theorem upper_11_89 : Upper (oddPrimorial 11) 89 40 :=
  upper_step 10 31 89 40 0
    (by decide) prime_10 upper_10_89 (lower_trivial (oddPrimorial 10) 2)

theorem upper_12_89 : Upper (oddPrimorial 12) 89 40 :=
  upper_step 11 37 89 40 0
    (by decide) prime_11 upper_11_89 (lower_trivial (oddPrimorial 11) 2)

theorem upper_13_89 : Upper (oddPrimorial 13) 89 40 :=
  upper_step 12 41 89 40 0
    (by decide) prime_12 upper_12_89 (lower_trivial (oddPrimorial 12) 2)

theorem upper_14_89 : Upper (oddPrimorial 14) 89 40 :=
  upper_step 13 43 89 40 0
    (by decide) prime_13 upper_13_89 (lower_trivial (oddPrimorial 13) 2)

theorem upper_15_89 : Upper (oddPrimorial 15) 89 40 :=
  upper_step 14 47 89 40 0
    (by decide) prime_14 upper_14_89 (lower_trivial (oddPrimorial 14) 1)

theorem upper_16_89 : Upper (oddPrimorial 16) 89 40 :=
  upper_step 15 53 89 40 0
    (by decide) prime_15 upper_15_89 (lower_trivial (oddPrimorial 15) 1)

theorem upper_17_89 : Upper (oddPrimorial 17) 89 40 :=
  upper_step 16 59 89 40 0
    (by decide) prime_16 upper_16_89 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_89 : Upper (oddPrimorial 18) 89 40 :=
  upper_step 17 61 89 40 0
    (by decide) prime_17 upper_17_89 (lower_trivial (oddPrimorial 17) 1)

theorem upper_19_89 : Upper (oddPrimorial 19) 89 40 :=
  upper_step 18 67 89 40 0
    (by decide) prime_18 upper_18_89 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_89 : Upper (oddPrimorial 20) 89 40 :=
  upper_step 19 71 89 40 0
    (by decide) prime_19 upper_19_89 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_89 : Upper (oddPrimorial 21) 89 40 :=
  upper_step 20 73 89 40 0
    (by decide) prime_20 upper_20_89 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_89 : Upper (oddPrimorial 22) 89 40 :=
  upper_step 21 79 89 40 0
    (by decide) prime_21 upper_21_89 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_89 : Upper (oddPrimorial 23) 89 40 :=
  upper_step 22 83 89 40 0
    (by decide) prime_22 upper_22_89 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_89 : Upper (oddPrimorial 24) 89 40 :=
  upper_step 23 89 89 40 0
    (by decide) prime_23 upper_23_89 (lower_trivial (oddPrimorial 23) 1)

theorem lower_4_109 : Lower (oddPrimorial 4) 109 48 :=
  lower_base 109 0 wheel_lower_4

theorem lower_5_109 : Lower (oddPrimorial 5) 109 42 :=
  lower_step 4 11 109 48 6
    (by decide) prime_4 lower_4_109 upper_4_10

theorem lower_6_109 : Lower (oddPrimorial 6) 109 36 :=
  lower_step 5 13 109 42 6
    (by decide) prime_5 lower_5_109 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_9)

theorem lower_7_109 : Lower (oddPrimorial 7) 109 31 :=
  lower_step 6 17 109 36 5
    (by decide) prime_6 lower_6_109 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_7)

theorem lower_8_109 : Lower (oddPrimorial 8) 109 27 :=
  lower_step 7 19 109 31 4
    (by decide) prime_7 lower_7_109 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_6)

theorem upper_4_109 : Upper (oddPrimorial 4) 109 51 :=
  upper_base 109 3 wheel_upper_4

theorem upper_5_109 : Upper (oddPrimorial 5) 109 49 :=
  upper_step 4 11 109 51 2
    (by decide) prime_4 upper_4_109 lower_4_9

theorem upper_6_109 : Upper (oddPrimorial 6) 109 48 :=
  upper_step 5 13 109 49 1
    (by decide) prime_5 upper_5_109 lower_5_8

theorem upper_7_109 : Upper (oddPrimorial 7) 109 48 :=
  upper_step 6 17 109 48 0
    (by decide) prime_6 upper_6_109 (lower_trivial (oddPrimorial 6) 6)

theorem upper_8_109 : Upper (oddPrimorial 8) 109 48 :=
  upper_step 7 19 109 48 0
    (by decide) prime_7 upper_7_109 (lower_trivial (oddPrimorial 7) 5)

theorem upper_9_109 : Upper (oddPrimorial 9) 109 48 :=
  upper_step 8 23 109 48 0
    (by decide) prime_8 upper_8_109 (lower_trivial (oddPrimorial 8) 4)

theorem upper_10_109 : Upper (oddPrimorial 10) 109 48 :=
  upper_step 9 29 109 48 0
    (by decide) prime_9 upper_9_109 (lower_trivial (oddPrimorial 9) 3)

theorem upper_11_109 : Upper (oddPrimorial 11) 109 48 :=
  upper_step 10 31 109 48 0
    (by decide) prime_10 upper_10_109 (lower_trivial (oddPrimorial 10) 3)

theorem upper_12_109 : Upper (oddPrimorial 12) 109 48 :=
  upper_step 11 37 109 48 0
    (by decide) prime_11 upper_11_109 (lower_trivial (oddPrimorial 11) 2)

theorem upper_13_109 : Upper (oddPrimorial 13) 109 48 :=
  upper_step 12 41 109 48 0
    (by decide) prime_12 upper_12_109 (lower_trivial (oddPrimorial 12) 2)

theorem upper_14_109 : Upper (oddPrimorial 14) 109 48 :=
  upper_step 13 43 109 48 0
    (by decide) prime_13 upper_13_109 (lower_trivial (oddPrimorial 13) 2)

theorem upper_15_109 : Upper (oddPrimorial 15) 109 48 :=
  upper_step 14 47 109 48 0
    (by decide) prime_14 upper_14_109 (lower_trivial (oddPrimorial 14) 2)

theorem upper_16_109 : Upper (oddPrimorial 16) 109 48 :=
  upper_step 15 53 109 48 0
    (by decide) prime_15 upper_15_109 (lower_trivial (oddPrimorial 15) 2)

theorem upper_17_109 : Upper (oddPrimorial 17) 109 48 :=
  upper_step 16 59 109 48 0
    (by decide) prime_16 upper_16_109 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_109 : Upper (oddPrimorial 18) 109 48 :=
  upper_step 17 61 109 48 0
    (by decide) prime_17 upper_17_109 (lower_trivial (oddPrimorial 17) 1)

theorem upper_19_109 : Upper (oddPrimorial 19) 109 48 :=
  upper_step 18 67 109 48 0
    (by decide) prime_18 upper_18_109 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_109 : Upper (oddPrimorial 20) 109 48 :=
  upper_step 19 71 109 48 0
    (by decide) prime_19 upper_19_109 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_109 : Upper (oddPrimorial 21) 109 48 :=
  upper_step 20 73 109 48 0
    (by decide) prime_20 upper_20_109 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_109 : Upper (oddPrimorial 22) 109 48 :=
  upper_step 21 79 109 48 0
    (by decide) prime_21 upper_21_109 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_109 : Upper (oddPrimorial 23) 109 48 :=
  upper_step 22 83 109 48 0
    (by decide) prime_22 upper_22_109 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_109 : Upper (oddPrimorial 24) 109 48 :=
  upper_step 23 89 109 48 0
    (by decide) prime_23 upper_23_109 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_109 : Upper (oddPrimorial 25) 109 48 :=
  upper_step 24 97 109 48 0
    (by decide) prime_24 upper_24_109 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_109 : Upper (oddPrimorial 26) 109 48 :=
  upper_step 25 101 109 48 0
    (by decide) prime_25 upper_25_109 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_109 : Upper (oddPrimorial 27) 109 48 :=
  upper_step 26 103 109 48 0
    (by decide) prime_26 upper_26_109 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_109 : Upper (oddPrimorial 28) 109 48 :=
  upper_step 27 107 109 48 0
    (by decide) prime_27 upper_27_109 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_109 : Upper (oddPrimorial 29) 109 48 :=
  upper_step 28 109 109 48 0
    (by decide) prime_28 upper_28_109 (lower_trivial (oddPrimorial 28) 1)

theorem upper_4_92 : Upper (oddPrimorial 4) 92 44 :=
  upper_base 92 44 wheel_upper_92

theorem lower_4_92 : Lower (oddPrimorial 4) 92 41 :=
  lower_base 92 41 wheel_lower_92

theorem lower_5_92 : Lower (oddPrimorial 5) 92 35 :=
  lower_step 4 11 92 41 6
    (by decide) prime_4 lower_4_92 upper_4_9

theorem lower_6_92 : Lower (oddPrimorial 6) 92 30 :=
  lower_step 5 13 92 35 5
    (by decide) prime_5 lower_5_92 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_8)

theorem lower_7_92 : Lower (oddPrimorial 7) 92 26 :=
  lower_step 6 17 92 30 4
    (by decide) prime_6 lower_6_92 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_6)

theorem lower_8_92 : Lower (oddPrimorial 8) 92 22 :=
  lower_step 7 19 92 26 4
    (by decide) prime_7 lower_7_92 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_5)

theorem lower_9_92 : Lower (oddPrimorial 9) 92 19 :=
  lower_step 8 23 92 22 3
    (by decide) prime_8 lower_8_92 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_4)

theorem lower_10_92 : Lower (oddPrimorial 10) 92 16 :=
  lower_step 9 29 92 19 3
    (by decide) prime_9 lower_9_92 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_4)

theorem lower_11_92 : Lower (oddPrimorial 11) 92 14 :=
  lower_step 10 31 92 16 2
    (by decide) prime_10 lower_10_92 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 10 by decide)) upper_4_3)

theorem lower_12_92 : Lower (oddPrimorial 12) 92 12 :=
  lower_step 11 37 92 14 2
    (by decide) prime_11 lower_11_92 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 11 by decide)) upper_4_3)

theorem upper_5_92 : Upper (oddPrimorial 5) 92 42 :=
  upper_step 4 11 92 44 2
    (by decide) prime_4 upper_4_92 lower_4_8

theorem upper_6_92 : Upper (oddPrimorial 6) 92 41 :=
  upper_step 5 13 92 42 1
    (by decide) prime_5 upper_5_92 lower_5_7

theorem upper_7_92 : Upper (oddPrimorial 7) 92 41 :=
  upper_step 6 17 92 41 0
    (by decide) prime_6 upper_6_92 (lower_trivial (oddPrimorial 6) 5)

theorem upper_8_92 : Upper (oddPrimorial 8) 92 41 :=
  upper_step 7 19 92 41 0
    (by decide) prime_7 upper_7_92 (lower_trivial (oddPrimorial 7) 4)

theorem upper_9_92 : Upper (oddPrimorial 9) 92 41 :=
  upper_step 8 23 92 41 0
    (by decide) prime_8 upper_8_92 (lower_trivial (oddPrimorial 8) 4)

theorem upper_10_92 : Upper (oddPrimorial 10) 92 41 :=
  upper_step 9 29 92 41 0
    (by decide) prime_9 upper_9_92 (lower_trivial (oddPrimorial 9) 3)

theorem upper_11_92 : Upper (oddPrimorial 11) 92 41 :=
  upper_step 10 31 92 41 0
    (by decide) prime_10 upper_10_92 (lower_trivial (oddPrimorial 10) 2)

theorem upper_12_92 : Upper (oddPrimorial 12) 92 41 :=
  upper_step 11 37 92 41 0
    (by decide) prime_11 upper_11_92 (lower_trivial (oddPrimorial 11) 2)

theorem upper_13_92 : Upper (oddPrimorial 13) 92 41 :=
  upper_step 12 41 92 41 0
    (by decide) prime_12 upper_12_92 (lower_trivial (oddPrimorial 12) 2)

theorem upper_14_92 : Upper (oddPrimorial 14) 92 41 :=
  upper_step 13 43 92 41 0
    (by decide) prime_13 upper_13_92 (lower_trivial (oddPrimorial 13) 2)

theorem upper_15_92 : Upper (oddPrimorial 15) 92 41 :=
  upper_step 14 47 92 41 0
    (by decide) prime_14 upper_14_92 (lower_trivial (oddPrimorial 14) 1)

theorem upper_16_92 : Upper (oddPrimorial 16) 92 41 :=
  upper_step 15 53 92 41 0
    (by decide) prime_15 upper_15_92 (lower_trivial (oddPrimorial 15) 1)

theorem upper_17_92 : Upper (oddPrimorial 17) 92 41 :=
  upper_step 16 59 92 41 0
    (by decide) prime_16 upper_16_92 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_92 : Upper (oddPrimorial 18) 92 41 :=
  upper_step 17 61 92 41 0
    (by decide) prime_17 upper_17_92 (lower_trivial (oddPrimorial 17) 1)

theorem upper_19_92 : Upper (oddPrimorial 19) 92 41 :=
  upper_step 18 67 92 41 0
    (by decide) prime_18 upper_18_92 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_92 : Upper (oddPrimorial 20) 92 41 :=
  upper_step 19 71 92 41 0
    (by decide) prime_19 upper_19_92 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_92 : Upper (oddPrimorial 21) 92 41 :=
  upper_step 20 73 92 41 0
    (by decide) prime_20 upper_20_92 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_92 : Upper (oddPrimorial 22) 92 41 :=
  upper_step 21 79 92 41 0
    (by decide) prime_21 upper_21_92 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_92 : Upper (oddPrimorial 23) 92 41 :=
  upper_step 22 83 92 41 0
    (by decide) prime_22 upper_22_92 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_92 : Upper (oddPrimorial 24) 92 41 :=
  upper_step 23 89 92 41 0
    (by decide) prime_23 upper_23_92 (lower_trivial (oddPrimorial 23) 1)

theorem lower_4_99 : Lower (oddPrimorial 4) 99 44 :=
  lower_base 99 44 wheel_lower_99

theorem lower_5_99 : Lower (oddPrimorial 5) 99 38 :=
  lower_step 4 11 99 44 6
    (by decide) prime_4 lower_4_99 upper_4_9

theorem lower_6_99 : Lower (oddPrimorial 6) 99 33 :=
  lower_step 5 13 99 38 5
    (by decide) prime_5 lower_5_99 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_8)

theorem lower_7_99 : Lower (oddPrimorial 7) 99 29 :=
  lower_step 6 17 99 33 4
    (by decide) prime_6 lower_6_99 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_6)

theorem lower_8_99 : Lower (oddPrimorial 8) 99 25 :=
  lower_step 7 19 99 29 4
    (by decide) prime_7 lower_7_99 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_6)

theorem lower_9_99 : Lower (oddPrimorial 9) 99 21 :=
  lower_step 8 23 99 25 4
    (by decide) prime_8 lower_8_99 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_5)

theorem lower_10_99 : Lower (oddPrimorial 10) 99 18 :=
  lower_step 9 29 99 21 3
    (by decide) prime_9 lower_9_99 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_4)

theorem lower_11_99 : Lower (oddPrimorial 11) 99 15 :=
  lower_step 10 31 99 18 3
    (by decide) prime_10 lower_10_99 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 10 by decide)) upper_4_4)

theorem upper_4_99 : Upper (oddPrimorial 4) 99 47 :=
  upper_base 99 47 wheel_upper_99

theorem upper_5_99 : Upper (oddPrimorial 5) 99 45 :=
  upper_step 4 11 99 47 2
    (by decide) prime_4 upper_4_99 lower_4_9

theorem upper_6_99 : Upper (oddPrimorial 6) 99 44 :=
  upper_step 5 13 99 45 1
    (by decide) prime_5 upper_5_99 lower_5_7

theorem upper_7_99 : Upper (oddPrimorial 7) 99 44 :=
  upper_step 6 17 99 44 0
    (by decide) prime_6 upper_6_99 (lower_trivial (oddPrimorial 6) 5)

theorem upper_8_99 : Upper (oddPrimorial 8) 99 44 :=
  upper_step 7 19 99 44 0
    (by decide) prime_7 upper_7_99 (lower_trivial (oddPrimorial 7) 5)

theorem upper_9_99 : Upper (oddPrimorial 9) 99 44 :=
  upper_step 8 23 99 44 0
    (by decide) prime_8 upper_8_99 (lower_trivial (oddPrimorial 8) 4)

theorem upper_10_99 : Upper (oddPrimorial 10) 99 44 :=
  upper_step 9 29 99 44 0
    (by decide) prime_9 upper_9_99 (lower_trivial (oddPrimorial 9) 3)

theorem upper_11_99 : Upper (oddPrimorial 11) 99 44 :=
  upper_step 10 31 99 44 0
    (by decide) prime_10 upper_10_99 (lower_trivial (oddPrimorial 10) 3)

theorem upper_12_99 : Upper (oddPrimorial 12) 99 44 :=
  upper_step 11 37 99 44 0
    (by decide) prime_11 upper_11_99 (lower_trivial (oddPrimorial 11) 2)

theorem upper_13_99 : Upper (oddPrimorial 13) 99 44 :=
  upper_step 12 41 99 44 0
    (by decide) prime_12 upper_12_99 (lower_trivial (oddPrimorial 12) 2)

theorem upper_14_99 : Upper (oddPrimorial 14) 99 44 :=
  upper_step 13 43 99 44 0
    (by decide) prime_13 upper_13_99 (lower_trivial (oddPrimorial 13) 2)

theorem upper_15_99 : Upper (oddPrimorial 15) 99 44 :=
  upper_step 14 47 99 44 0
    (by decide) prime_14 upper_14_99 (lower_trivial (oddPrimorial 14) 2)

theorem upper_16_99 : Upper (oddPrimorial 16) 99 44 :=
  upper_step 15 53 99 44 0
    (by decide) prime_15 upper_15_99 (lower_trivial (oddPrimorial 15) 1)

theorem upper_17_99 : Upper (oddPrimorial 17) 99 44 :=
  upper_step 16 59 99 44 0
    (by decide) prime_16 upper_16_99 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_99 : Upper (oddPrimorial 18) 99 44 :=
  upper_step 17 61 99 44 0
    (by decide) prime_17 upper_17_99 (lower_trivial (oddPrimorial 17) 1)

theorem upper_19_99 : Upper (oddPrimorial 19) 99 44 :=
  upper_step 18 67 99 44 0
    (by decide) prime_18 upper_18_99 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_99 : Upper (oddPrimorial 20) 99 44 :=
  upper_step 19 71 99 44 0
    (by decide) prime_19 upper_19_99 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_99 : Upper (oddPrimorial 21) 99 44 :=
  upper_step 20 73 99 44 0
    (by decide) prime_20 upper_20_99 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_99 : Upper (oddPrimorial 22) 99 44 :=
  upper_step 21 79 99 44 0
    (by decide) prime_21 upper_21_99 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_99 : Upper (oddPrimorial 23) 99 44 :=
  upper_step 22 83 99 44 0
    (by decide) prime_22 upper_22_99 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_99 : Upper (oddPrimorial 24) 99 44 :=
  upper_step 23 89 99 44 0
    (by decide) prime_23 upper_23_99 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_99 : Upper (oddPrimorial 25) 99 44 :=
  upper_step 24 97 99 44 0
    (by decide) prime_24 upper_24_99 (lower_trivial (oddPrimorial 24) 1)

theorem lower_4_120 : Lower (oddPrimorial 4) 120 54 :=
  lower_base 120 6 wheel_lower_15

theorem lower_5_120 : Lower (oddPrimorial 5) 120 47 :=
  lower_step 4 11 120 54 7
    (by decide) prime_4 lower_4_120 upper_4_11

theorem lower_6_120 : Lower (oddPrimorial 6) 120 41 :=
  lower_step 5 13 120 47 6
    (by decide) prime_5 lower_5_120 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_10)

theorem upper_4_120 : Upper (oddPrimorial 4) 120 56 :=
  upper_base 120 8 wheel_upper_15

theorem upper_5_120 : Upper (oddPrimorial 5) 120 54 :=
  upper_step 4 11 120 56 2
    (by decide) prime_4 upper_4_120 lower_4_10

theorem upper_6_120 : Upper (oddPrimorial 6) 120 53 :=
  upper_step 5 13 120 54 1
    (by decide) prime_5 upper_5_120 lower_5_9

theorem upper_7_120 : Upper (oddPrimorial 7) 120 53 :=
  upper_step 6 17 120 53 0
    (by decide) prime_6 upper_6_120 (lower_trivial (oddPrimorial 6) 7)

theorem upper_8_120 : Upper (oddPrimorial 8) 120 53 :=
  upper_step 7 19 120 53 0
    (by decide) prime_7 upper_7_120 (lower_trivial (oddPrimorial 7) 6)

theorem upper_9_120 : Upper (oddPrimorial 9) 120 53 :=
  upper_step 8 23 120 53 0
    (by decide) prime_8 upper_8_120 (lower_trivial (oddPrimorial 8) 5)

theorem upper_10_120 : Upper (oddPrimorial 10) 120 53 :=
  upper_step 9 29 120 53 0
    (by decide) prime_9 upper_9_120 (lower_trivial (oddPrimorial 9) 4)

theorem upper_11_120 : Upper (oddPrimorial 11) 120 53 :=
  upper_step 10 31 120 53 0
    (by decide) prime_10 upper_10_120 (lower_trivial (oddPrimorial 10) 3)

theorem upper_12_120 : Upper (oddPrimorial 12) 120 53 :=
  upper_step 11 37 120 53 0
    (by decide) prime_11 upper_11_120 (lower_trivial (oddPrimorial 11) 3)

theorem upper_13_120 : Upper (oddPrimorial 13) 120 53 :=
  upper_step 12 41 120 53 0
    (by decide) prime_12 upper_12_120 (lower_trivial (oddPrimorial 12) 2)

theorem upper_14_120 : Upper (oddPrimorial 14) 120 53 :=
  upper_step 13 43 120 53 0
    (by decide) prime_13 upper_13_120 (lower_trivial (oddPrimorial 13) 2)

theorem upper_15_120 : Upper (oddPrimorial 15) 120 53 :=
  upper_step 14 47 120 53 0
    (by decide) prime_14 upper_14_120 (lower_trivial (oddPrimorial 14) 2)

theorem upper_16_120 : Upper (oddPrimorial 16) 120 53 :=
  upper_step 15 53 120 53 0
    (by decide) prime_15 upper_15_120 (lower_trivial (oddPrimorial 15) 2)

theorem upper_17_120 : Upper (oddPrimorial 17) 120 53 :=
  upper_step 16 59 120 53 0
    (by decide) prime_16 upper_16_120 (lower_trivial (oddPrimorial 16) 2)

theorem upper_18_120 : Upper (oddPrimorial 18) 120 53 :=
  upper_step 17 61 120 53 0
    (by decide) prime_17 upper_17_120 (lower_trivial (oddPrimorial 17) 1)

theorem upper_19_120 : Upper (oddPrimorial 19) 120 53 :=
  upper_step 18 67 120 53 0
    (by decide) prime_18 upper_18_120 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_120 : Upper (oddPrimorial 20) 120 53 :=
  upper_step 19 71 120 53 0
    (by decide) prime_19 upper_19_120 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_120 : Upper (oddPrimorial 21) 120 53 :=
  upper_step 20 73 120 53 0
    (by decide) prime_20 upper_20_120 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_120 : Upper (oddPrimorial 22) 120 53 :=
  upper_step 21 79 120 53 0
    (by decide) prime_21 upper_21_120 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_120 : Upper (oddPrimorial 23) 120 53 :=
  upper_step 22 83 120 53 0
    (by decide) prime_22 upper_22_120 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_120 : Upper (oddPrimorial 24) 120 53 :=
  upper_step 23 89 120 53 0
    (by decide) prime_23 upper_23_120 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_120 : Upper (oddPrimorial 25) 120 53 :=
  upper_step 24 97 120 53 0
    (by decide) prime_24 upper_24_120 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_120 : Upper (oddPrimorial 26) 120 53 :=
  upper_step 25 101 120 53 0
    (by decide) prime_25 upper_25_120 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_120 : Upper (oddPrimorial 27) 120 53 :=
  upper_step 26 103 120 53 0
    (by decide) prime_26 upper_26_120 (lower_trivial (oddPrimorial 26) 1)

theorem upper_28_120 : Upper (oddPrimorial 28) 120 53 :=
  upper_step 27 107 120 53 0
    (by decide) prime_27 upper_27_120 (lower_trivial (oddPrimorial 27) 1)

theorem upper_29_120 : Upper (oddPrimorial 29) 120 53 :=
  upper_step 28 109 120 53 0
    (by decide) prime_28 upper_28_120 (lower_trivial (oddPrimorial 28) 1)

theorem upper_30_120 : Upper (oddPrimorial 30) 120 53 :=
  upper_step 29 113 120 53 0
    (by decide) prime_29 upper_29_120 (lower_trivial (oddPrimorial 29) 1)

theorem lower_4_73 : Lower (oddPrimorial 4) 73 31 :=
  lower_base 73 31 wheel_lower_73

theorem lower_5_73 : Lower (oddPrimorial 5) 73 26 :=
  lower_step 4 11 73 31 5
    (by decide) prime_4 lower_4_73 upper_4_7

theorem lower_6_73 : Lower (oddPrimorial 6) 73 22 :=
  lower_step 5 13 73 26 4
    (by decide) prime_5 lower_5_73 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_6)

theorem lower_7_73 : Lower (oddPrimorial 7) 73 18 :=
  lower_step 6 17 73 22 4
    (by decide) prime_6 lower_6_73 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_5)

theorem lower_8_73 : Lower (oddPrimorial 8) 73 15 :=
  lower_step 7 19 73 18 3
    (by decide) prime_7 lower_7_73 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_4)

theorem lower_9_73 : Lower (oddPrimorial 9) 73 12 :=
  lower_step 8 23 73 15 3
    (by decide) prime_8 lower_8_73 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_4)

theorem lower_10_73 : Lower (oddPrimorial 10) 73 10 :=
  lower_step 9 29 73 12 2
    (by decide) prime_9 lower_9_73 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_3)

theorem lower_11_73 : Lower (oddPrimorial 11) 73 8 :=
  lower_step 10 31 73 10 2
    (by decide) prime_10 lower_10_73 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 10 by decide)) upper_4_3)

theorem lower_12_73 : Lower (oddPrimorial 12) 73 6 :=
  lower_step 11 37 73 8 2
    (by decide) prime_11 lower_11_73 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 11 by decide)) upper_4_2)

theorem lower_13_73 : Lower (oddPrimorial 13) 73 4 :=
  lower_step 12 41 73 6 2
    (by decide) prime_12 lower_12_73 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 12 by decide)) upper_4_2)

theorem upper_4_73 : Upper (oddPrimorial 4) 73 35 :=
  upper_base 73 35 wheel_upper_73

theorem upper_5_73 : Upper (oddPrimorial 5) 73 34 :=
  upper_step 4 11 73 35 1
    (by decide) prime_4 upper_4_73 lower_4_6

theorem upper_6_73 : Upper (oddPrimorial 6) 73 34 :=
  upper_step 5 13 73 34 0
    (by decide) prime_5 upper_5_73 (lower_trivial (oddPrimorial 5) 5)

theorem upper_7_73 : Upper (oddPrimorial 7) 73 34 :=
  upper_step 6 17 73 34 0
    (by decide) prime_6 upper_6_73 (lower_trivial (oddPrimorial 6) 4)

theorem upper_8_73 : Upper (oddPrimorial 8) 73 34 :=
  upper_step 7 19 73 34 0
    (by decide) prime_7 upper_7_73 (lower_trivial (oddPrimorial 7) 3)

theorem upper_9_73 : Upper (oddPrimorial 9) 73 34 :=
  upper_step 8 23 73 34 0
    (by decide) prime_8 upper_8_73 (lower_trivial (oddPrimorial 8) 3)

theorem upper_10_73 : Upper (oddPrimorial 10) 73 34 :=
  upper_step 9 29 73 34 0
    (by decide) prime_9 upper_9_73 (lower_trivial (oddPrimorial 9) 2)

theorem upper_11_73 : Upper (oddPrimorial 11) 73 34 :=
  upper_step 10 31 73 34 0
    (by decide) prime_10 upper_10_73 (lower_trivial (oddPrimorial 10) 2)

theorem upper_12_73 : Upper (oddPrimorial 12) 73 34 :=
  upper_step 11 37 73 34 0
    (by decide) prime_11 upper_11_73 (lower_trivial (oddPrimorial 11) 1)

theorem upper_13_73 : Upper (oddPrimorial 13) 73 34 :=
  upper_step 12 41 73 34 0
    (by decide) prime_12 upper_12_73 (lower_trivial (oddPrimorial 12) 1)

theorem upper_14_73 : Upper (oddPrimorial 14) 73 34 :=
  upper_step 13 43 73 34 0
    (by decide) prime_13 upper_13_73 (lower_trivial (oddPrimorial 13) 1)

theorem upper_15_73 : Upper (oddPrimorial 15) 73 34 :=
  upper_step 14 47 73 34 0
    (by decide) prime_14 upper_14_73 (lower_trivial (oddPrimorial 14) 1)

theorem upper_16_73 : Upper (oddPrimorial 16) 73 34 :=
  upper_step 15 53 73 34 0
    (by decide) prime_15 upper_15_73 (lower_trivial (oddPrimorial 15) 1)

theorem upper_17_73 : Upper (oddPrimorial 17) 73 34 :=
  upper_step 16 59 73 34 0
    (by decide) prime_16 upper_16_73 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_73 : Upper (oddPrimorial 18) 73 34 :=
  upper_step 17 61 73 34 0
    (by decide) prime_17 upper_17_73 (lower_trivial (oddPrimorial 17) 1)

theorem upper_19_73 : Upper (oddPrimorial 19) 73 34 :=
  upper_step 18 67 73 34 0
    (by decide) prime_18 upper_18_73 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_73 : Upper (oddPrimorial 20) 73 34 :=
  upper_step 19 71 73 34 0
    (by decide) prime_19 upper_19_73 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_73 : Upper (oddPrimorial 21) 73 34 :=
  upper_step 20 73 73 34 0
    (by decide) prime_20 upper_20_73 (lower_trivial (oddPrimorial 20) 1)

theorem lower_4_76 : Lower (oddPrimorial 4) 76 33 :=
  lower_base 76 33 wheel_lower_76

theorem lower_5_76 : Lower (oddPrimorial 5) 76 28 :=
  lower_step 4 11 76 33 5
    (by decide) prime_4 lower_4_76 upper_4_7

theorem lower_6_76 : Lower (oddPrimorial 6) 76 24 :=
  lower_step 5 13 76 28 4
    (by decide) prime_5 lower_5_76 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_6)

theorem lower_7_76 : Lower (oddPrimorial 7) 76 20 :=
  lower_step 6 17 76 24 4
    (by decide) prime_6 lower_6_76 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_5)

theorem lower_8_76 : Lower (oddPrimorial 8) 76 17 :=
  lower_step 7 19 76 20 3
    (by decide) prime_7 lower_7_76 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_4)

theorem lower_9_76 : Lower (oddPrimorial 9) 76 14 :=
  lower_step 8 23 76 17 3
    (by decide) prime_8 lower_8_76 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_4)

theorem lower_10_76 : Lower (oddPrimorial 10) 76 12 :=
  lower_step 9 29 76 14 2
    (by decide) prime_9 lower_9_76 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_3)

theorem lower_11_76 : Lower (oddPrimorial 11) 76 10 :=
  lower_step 10 31 76 12 2
    (by decide) prime_10 lower_10_76 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 10 by decide)) upper_4_3)

theorem lower_12_76 : Lower (oddPrimorial 12) 76 8 :=
  lower_step 11 37 76 10 2
    (by decide) prime_11 lower_11_76 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 11 by decide)) upper_4_3)

theorem upper_4_76 : Upper (oddPrimorial 4) 76 36 :=
  upper_base 76 36 wheel_upper_76

theorem upper_5_76 : Upper (oddPrimorial 5) 76 35 :=
  upper_step 4 11 76 36 1
    (by decide) prime_4 upper_4_76 lower_4_6

theorem upper_6_76 : Upper (oddPrimorial 6) 76 35 :=
  upper_step 5 13 76 35 0
    (by decide) prime_5 upper_5_76 (lower_trivial (oddPrimorial 5) 5)

theorem upper_7_76 : Upper (oddPrimorial 7) 76 35 :=
  upper_step 6 17 76 35 0
    (by decide) prime_6 upper_6_76 (lower_trivial (oddPrimorial 6) 4)

theorem upper_8_76 : Upper (oddPrimorial 8) 76 35 :=
  upper_step 7 19 76 35 0
    (by decide) prime_7 upper_7_76 (lower_trivial (oddPrimorial 7) 4)

theorem upper_9_76 : Upper (oddPrimorial 9) 76 35 :=
  upper_step 8 23 76 35 0
    (by decide) prime_8 upper_8_76 (lower_trivial (oddPrimorial 8) 3)

theorem upper_10_76 : Upper (oddPrimorial 10) 76 35 :=
  upper_step 9 29 76 35 0
    (by decide) prime_9 upper_9_76 (lower_trivial (oddPrimorial 9) 2)

theorem upper_11_76 : Upper (oddPrimorial 11) 76 35 :=
  upper_step 10 31 76 35 0
    (by decide) prime_10 upper_10_76 (lower_trivial (oddPrimorial 10) 2)

theorem upper_12_76 : Upper (oddPrimorial 12) 76 35 :=
  upper_step 11 37 76 35 0
    (by decide) prime_11 upper_11_76 (lower_trivial (oddPrimorial 11) 2)

theorem upper_13_76 : Upper (oddPrimorial 13) 76 35 :=
  upper_step 12 41 76 35 0
    (by decide) prime_12 upper_12_76 (lower_trivial (oddPrimorial 12) 1)

theorem upper_14_76 : Upper (oddPrimorial 14) 76 35 :=
  upper_step 13 43 76 35 0
    (by decide) prime_13 upper_13_76 (lower_trivial (oddPrimorial 13) 1)

theorem upper_15_76 : Upper (oddPrimorial 15) 76 35 :=
  upper_step 14 47 76 35 0
    (by decide) prime_14 upper_14_76 (lower_trivial (oddPrimorial 14) 1)

theorem upper_16_76 : Upper (oddPrimorial 16) 76 35 :=
  upper_step 15 53 76 35 0
    (by decide) prime_15 upper_15_76 (lower_trivial (oddPrimorial 15) 1)

theorem upper_17_76 : Upper (oddPrimorial 17) 76 35 :=
  upper_step 16 59 76 35 0
    (by decide) prime_16 upper_16_76 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_76 : Upper (oddPrimorial 18) 76 35 :=
  upper_step 17 61 76 35 0
    (by decide) prime_17 upper_17_76 (lower_trivial (oddPrimorial 17) 1)

theorem upper_19_76 : Upper (oddPrimorial 19) 76 35 :=
  upper_step 18 67 76 35 0
    (by decide) prime_18 upper_18_76 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_76 : Upper (oddPrimorial 20) 76 35 :=
  upper_step 19 71 76 35 0
    (by decide) prime_19 upper_19_76 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_76 : Upper (oddPrimorial 21) 76 35 :=
  upper_step 20 73 76 35 0
    (by decide) prime_20 upper_20_76 (lower_trivial (oddPrimorial 20) 1)

theorem lower_4_67 : Lower (oddPrimorial 4) 67 29 :=
  lower_base 67 29 wheel_lower_67

theorem lower_5_67 : Lower (oddPrimorial 5) 67 24 :=
  lower_step 4 11 67 29 5
    (by decide) prime_4 lower_4_67 upper_4_7

theorem lower_6_67 : Lower (oddPrimorial 6) 67 20 :=
  lower_step 5 13 67 24 4
    (by decide) prime_5 lower_5_67 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_6)

theorem lower_7_67 : Lower (oddPrimorial 7) 67 17 :=
  lower_step 6 17 67 20 3
    (by decide) prime_6 lower_6_67 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_4)

theorem lower_8_67 : Lower (oddPrimorial 8) 67 14 :=
  lower_step 7 19 67 17 3
    (by decide) prime_7 lower_7_67 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_4)

theorem lower_9_67 : Lower (oddPrimorial 9) 67 12 :=
  lower_step 8 23 67 14 2
    (by decide) prime_8 lower_8_67 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_3)

theorem lower_10_67 : Lower (oddPrimorial 10) 67 10 :=
  lower_step 9 29 67 12 2
    (by decide) prime_9 lower_9_67 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_3)

theorem lower_11_67 : Lower (oddPrimorial 11) 67 8 :=
  lower_step 10 31 67 10 2
    (by decide) prime_10 lower_10_67 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 10 by decide)) upper_4_3)

theorem lower_12_67 : Lower (oddPrimorial 12) 67 6 :=
  lower_step 11 37 67 8 2
    (by decide) prime_11 lower_11_67 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 11 by decide)) upper_4_2)

theorem lower_13_67 : Lower (oddPrimorial 13) 67 4 :=
  lower_step 12 41 67 6 2
    (by decide) prime_12 lower_12_67 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 12 by decide)) upper_4_2)

theorem lower_14_67 : Lower (oddPrimorial 14) 67 2 :=
  lower_step 13 43 67 4 2
    (by decide) prime_13 lower_13_67 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 13 by decide)) upper_4_2)

theorem upper_4_67 : Upper (oddPrimorial 4) 67 32 :=
  upper_base 67 32 wheel_upper_67

theorem upper_5_67 : Upper (oddPrimorial 5) 67 31 :=
  upper_step 4 11 67 32 1
    (by decide) prime_4 upper_4_67 lower_4_6

theorem upper_6_67 : Upper (oddPrimorial 6) 67 31 :=
  upper_step 5 13 67 31 0
    (by decide) prime_5 upper_5_67 (lower_trivial (oddPrimorial 5) 5)

theorem upper_7_67 : Upper (oddPrimorial 7) 67 31 :=
  upper_step 6 17 67 31 0
    (by decide) prime_6 upper_6_67 (lower_trivial (oddPrimorial 6) 3)

theorem upper_8_67 : Upper (oddPrimorial 8) 67 31 :=
  upper_step 7 19 67 31 0
    (by decide) prime_7 upper_7_67 (lower_trivial (oddPrimorial 7) 3)

theorem upper_9_67 : Upper (oddPrimorial 9) 67 31 :=
  upper_step 8 23 67 31 0
    (by decide) prime_8 upper_8_67 (lower_trivial (oddPrimorial 8) 2)

theorem upper_10_67 : Upper (oddPrimorial 10) 67 31 :=
  upper_step 9 29 67 31 0
    (by decide) prime_9 upper_9_67 (lower_trivial (oddPrimorial 9) 2)

theorem upper_11_67 : Upper (oddPrimorial 11) 67 31 :=
  upper_step 10 31 67 31 0
    (by decide) prime_10 upper_10_67 (lower_trivial (oddPrimorial 10) 2)

theorem upper_12_67 : Upper (oddPrimorial 12) 67 31 :=
  upper_step 11 37 67 31 0
    (by decide) prime_11 upper_11_67 (lower_trivial (oddPrimorial 11) 1)

theorem upper_13_67 : Upper (oddPrimorial 13) 67 31 :=
  upper_step 12 41 67 31 0
    (by decide) prime_12 upper_12_67 (lower_trivial (oddPrimorial 12) 1)

theorem upper_14_67 : Upper (oddPrimorial 14) 67 31 :=
  upper_step 13 43 67 31 0
    (by decide) prime_13 upper_13_67 (lower_trivial (oddPrimorial 13) 1)

theorem upper_15_67 : Upper (oddPrimorial 15) 67 31 :=
  upper_step 14 47 67 31 0
    (by decide) prime_14 upper_14_67 (lower_trivial (oddPrimorial 14) 1)

theorem upper_16_67 : Upper (oddPrimorial 16) 67 31 :=
  upper_step 15 53 67 31 0
    (by decide) prime_15 upper_15_67 (lower_trivial (oddPrimorial 15) 1)

theorem upper_17_67 : Upper (oddPrimorial 17) 67 31 :=
  upper_step 16 59 67 31 0
    (by decide) prime_16 upper_16_67 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_67 : Upper (oddPrimorial 18) 67 31 :=
  upper_step 17 61 67 31 0
    (by decide) prime_17 upper_17_67 (lower_trivial (oddPrimorial 17) 1)

theorem upper_19_67 : Upper (oddPrimorial 19) 67 31 :=
  upper_step 18 67 67 31 0
    (by decide) prime_18 upper_18_67 (lower_trivial (oddPrimorial 18) 1)

theorem lower_4_100 : Lower (oddPrimorial 4) 100 44 :=
  lower_base 100 44 wheel_lower_100

theorem lower_5_100 : Lower (oddPrimorial 5) 100 38 :=
  lower_step 4 11 100 44 6
    (by decide) prime_4 lower_4_100 upper_4_10

theorem lower_6_100 : Lower (oddPrimorial 6) 100 33 :=
  lower_step 5 13 100 38 5
    (by decide) prime_5 lower_5_100 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_8)

theorem lower_7_100 : Lower (oddPrimorial 7) 100 29 :=
  lower_step 6 17 100 33 4
    (by decide) prime_6 lower_6_100 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_6)

theorem lower_8_100 : Lower (oddPrimorial 8) 100 25 :=
  lower_step 7 19 100 29 4
    (by decide) prime_7 lower_7_100 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_6)

theorem upper_4_100 : Upper (oddPrimorial 4) 100 47 :=
  upper_base 100 47 wheel_upper_100

theorem upper_5_100 : Upper (oddPrimorial 5) 100 45 :=
  upper_step 4 11 100 47 2
    (by decide) prime_4 upper_4_100 lower_4_9

theorem upper_6_100 : Upper (oddPrimorial 6) 100 44 :=
  upper_step 5 13 100 45 1
    (by decide) prime_5 upper_5_100 lower_5_7

theorem upper_7_100 : Upper (oddPrimorial 7) 100 44 :=
  upper_step 6 17 100 44 0
    (by decide) prime_6 upper_6_100 (lower_trivial (oddPrimorial 6) 5)

theorem upper_8_100 : Upper (oddPrimorial 8) 100 44 :=
  upper_step 7 19 100 44 0
    (by decide) prime_7 upper_7_100 (lower_trivial (oddPrimorial 7) 5)

theorem upper_9_100 : Upper (oddPrimorial 9) 100 44 :=
  upper_step 8 23 100 44 0
    (by decide) prime_8 upper_8_100 (lower_trivial (oddPrimorial 8) 4)

theorem upper_10_100 : Upper (oddPrimorial 10) 100 44 :=
  upper_step 9 29 100 44 0
    (by decide) prime_9 upper_9_100 (lower_trivial (oddPrimorial 9) 3)

theorem upper_11_100 : Upper (oddPrimorial 11) 100 44 :=
  upper_step 10 31 100 44 0
    (by decide) prime_10 upper_10_100 (lower_trivial (oddPrimorial 10) 3)

theorem upper_12_100 : Upper (oddPrimorial 12) 100 44 :=
  upper_step 11 37 100 44 0
    (by decide) prime_11 upper_11_100 (lower_trivial (oddPrimorial 11) 2)

theorem upper_13_100 : Upper (oddPrimorial 13) 100 44 :=
  upper_step 12 41 100 44 0
    (by decide) prime_12 upper_12_100 (lower_trivial (oddPrimorial 12) 2)

theorem upper_14_100 : Upper (oddPrimorial 14) 100 44 :=
  upper_step 13 43 100 44 0
    (by decide) prime_13 upper_13_100 (lower_trivial (oddPrimorial 13) 2)

theorem upper_15_100 : Upper (oddPrimorial 15) 100 44 :=
  upper_step 14 47 100 44 0
    (by decide) prime_14 upper_14_100 (lower_trivial (oddPrimorial 14) 2)

theorem upper_16_100 : Upper (oddPrimorial 16) 100 44 :=
  upper_step 15 53 100 44 0
    (by decide) prime_15 upper_15_100 (lower_trivial (oddPrimorial 15) 1)

theorem upper_17_100 : Upper (oddPrimorial 17) 100 44 :=
  upper_step 16 59 100 44 0
    (by decide) prime_16 upper_16_100 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_100 : Upper (oddPrimorial 18) 100 44 :=
  upper_step 17 61 100 44 0
    (by decide) prime_17 upper_17_100 (lower_trivial (oddPrimorial 17) 1)

theorem upper_19_100 : Upper (oddPrimorial 19) 100 44 :=
  upper_step 18 67 100 44 0
    (by decide) prime_18 upper_18_100 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_100 : Upper (oddPrimorial 20) 100 44 :=
  upper_step 19 71 100 44 0
    (by decide) prime_19 upper_19_100 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_100 : Upper (oddPrimorial 21) 100 44 :=
  upper_step 20 73 100 44 0
    (by decide) prime_20 upper_20_100 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_100 : Upper (oddPrimorial 22) 100 44 :=
  upper_step 21 79 100 44 0
    (by decide) prime_21 upper_21_100 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_100 : Upper (oddPrimorial 23) 100 44 :=
  upper_step 22 83 100 44 0
    (by decide) prime_22 upper_22_100 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_100 : Upper (oddPrimorial 24) 100 44 :=
  upper_step 23 89 100 44 0
    (by decide) prime_23 upper_23_100 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_100 : Upper (oddPrimorial 25) 100 44 :=
  upper_step 24 97 100 44 0
    (by decide) prime_24 upper_24_100 (lower_trivial (oddPrimorial 24) 1)

theorem lower_4_65 : Lower (oddPrimorial 4) 65 28 :=
  lower_base 65 28 wheel_lower_65

theorem lower_5_65 : Lower (oddPrimorial 5) 65 24 :=
  lower_step 4 11 65 28 4
    (by decide) prime_4 lower_4_65 upper_4_6

theorem lower_6_65 : Lower (oddPrimorial 6) 65 20 :=
  lower_step 5 13 65 24 4
    (by decide) prime_5 lower_5_65 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_5)

theorem lower_7_65 : Lower (oddPrimorial 7) 65 17 :=
  lower_step 6 17 65 20 3
    (by decide) prime_6 lower_6_65 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_4)

theorem lower_8_65 : Lower (oddPrimorial 8) 65 14 :=
  lower_step 7 19 65 17 3
    (by decide) prime_7 lower_7_65 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_4)

theorem lower_9_65 : Lower (oddPrimorial 9) 65 12 :=
  lower_step 8 23 65 14 2
    (by decide) prime_8 lower_8_65 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_3)

theorem lower_10_65 : Lower (oddPrimorial 10) 65 10 :=
  lower_step 9 29 65 12 2
    (by decide) prime_9 lower_9_65 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_3)

theorem lower_11_65 : Lower (oddPrimorial 11) 65 8 :=
  lower_step 10 31 65 10 2
    (by decide) prime_10 lower_10_65 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 10 by decide)) upper_4_3)

theorem lower_12_65 : Lower (oddPrimorial 12) 65 6 :=
  lower_step 11 37 65 8 2
    (by decide) prime_11 lower_11_65 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 11 by decide)) upper_4_2)

theorem lower_13_65 : Lower (oddPrimorial 13) 65 4 :=
  lower_step 12 41 65 6 2
    (by decide) prime_12 lower_12_65 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 12 by decide)) upper_4_2)

theorem lower_14_65 : Lower (oddPrimorial 14) 65 2 :=
  lower_step 13 43 65 4 2
    (by decide) prime_13 lower_13_65 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 13 by decide)) upper_4_2)

theorem upper_4_65 : Upper (oddPrimorial 4) 65 31 :=
  upper_base 65 31 wheel_upper_65

theorem upper_5_65 : Upper (oddPrimorial 5) 65 30 :=
  upper_step 4 11 65 31 1
    (by decide) prime_4 upper_4_65 lower_4_5

theorem upper_6_65 : Upper (oddPrimorial 6) 65 30 :=
  upper_step 5 13 65 30 0
    (by decide) prime_5 upper_5_65 (lower_trivial (oddPrimorial 5) 5)

theorem upper_7_65 : Upper (oddPrimorial 7) 65 30 :=
  upper_step 6 17 65 30 0
    (by decide) prime_6 upper_6_65 (lower_trivial (oddPrimorial 6) 3)

theorem upper_8_65 : Upper (oddPrimorial 8) 65 30 :=
  upper_step 7 19 65 30 0
    (by decide) prime_7 upper_7_65 (lower_trivial (oddPrimorial 7) 3)

theorem upper_9_65 : Upper (oddPrimorial 9) 65 30 :=
  upper_step 8 23 65 30 0
    (by decide) prime_8 upper_8_65 (lower_trivial (oddPrimorial 8) 2)

theorem upper_10_65 : Upper (oddPrimorial 10) 65 30 :=
  upper_step 9 29 65 30 0
    (by decide) prime_9 upper_9_65 (lower_trivial (oddPrimorial 9) 2)

theorem upper_11_65 : Upper (oddPrimorial 11) 65 30 :=
  upper_step 10 31 65 30 0
    (by decide) prime_10 upper_10_65 (lower_trivial (oddPrimorial 10) 2)

theorem upper_12_65 : Upper (oddPrimorial 12) 65 30 :=
  upper_step 11 37 65 30 0
    (by decide) prime_11 upper_11_65 (lower_trivial (oddPrimorial 11) 1)

theorem upper_13_65 : Upper (oddPrimorial 13) 65 30 :=
  upper_step 12 41 65 30 0
    (by decide) prime_12 upper_12_65 (lower_trivial (oddPrimorial 12) 1)

theorem upper_14_65 : Upper (oddPrimorial 14) 65 30 :=
  upper_step 13 43 65 30 0
    (by decide) prime_13 upper_13_65 (lower_trivial (oddPrimorial 13) 1)

theorem upper_15_65 : Upper (oddPrimorial 15) 65 30 :=
  upper_step 14 47 65 30 0
    (by decide) prime_14 upper_14_65 (lower_trivial (oddPrimorial 14) 1)

theorem upper_16_65 : Upper (oddPrimorial 16) 65 30 :=
  upper_step 15 53 65 30 0
    (by decide) prime_15 upper_15_65 (lower_trivial (oddPrimorial 15) 1)

theorem upper_17_65 : Upper (oddPrimorial 17) 65 30 :=
  upper_step 16 59 65 30 0
    (by decide) prime_16 upper_16_65 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_65 : Upper (oddPrimorial 18) 65 30 :=
  upper_step 17 61 65 30 0
    (by decide) prime_17 upper_17_65 (lower_trivial (oddPrimorial 17) 1)

theorem lower_4_69 : Lower (oddPrimorial 4) 69 30 :=
  lower_base 69 30 wheel_lower_69

theorem lower_5_69 : Lower (oddPrimorial 5) 69 25 :=
  lower_step 4 11 69 30 5
    (by decide) prime_4 lower_4_69 upper_4_7

theorem lower_6_69 : Lower (oddPrimorial 6) 69 21 :=
  lower_step 5 13 69 25 4
    (by decide) prime_5 lower_5_69 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_6)

theorem lower_7_69 : Lower (oddPrimorial 7) 69 17 :=
  lower_step 6 17 69 21 4
    (by decide) prime_6 lower_6_69 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_5)

theorem lower_8_69 : Lower (oddPrimorial 8) 69 14 :=
  lower_step 7 19 69 17 3
    (by decide) prime_7 lower_7_69 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_4)

theorem lower_9_69 : Lower (oddPrimorial 9) 69 12 :=
  lower_step 8 23 69 14 2
    (by decide) prime_8 lower_8_69 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_3)

theorem lower_10_69 : Lower (oddPrimorial 10) 69 10 :=
  lower_step 9 29 69 12 2
    (by decide) prime_9 lower_9_69 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_3)

theorem lower_11_69 : Lower (oddPrimorial 11) 69 8 :=
  lower_step 10 31 69 10 2
    (by decide) prime_10 lower_10_69 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 10 by decide)) upper_4_3)

theorem lower_12_69 : Lower (oddPrimorial 12) 69 6 :=
  lower_step 11 37 69 8 2
    (by decide) prime_11 lower_11_69 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 11 by decide)) upper_4_2)

theorem upper_4_69 : Upper (oddPrimorial 4) 69 33 :=
  upper_base 69 33 wheel_upper_69

theorem upper_5_69 : Upper (oddPrimorial 5) 69 32 :=
  upper_step 4 11 69 33 1
    (by decide) prime_4 upper_4_69 lower_4_6

theorem upper_6_69 : Upper (oddPrimorial 6) 69 32 :=
  upper_step 5 13 69 32 0
    (by decide) prime_5 upper_5_69 (lower_trivial (oddPrimorial 5) 5)

theorem upper_7_69 : Upper (oddPrimorial 7) 69 32 :=
  upper_step 6 17 69 32 0
    (by decide) prime_6 upper_6_69 (lower_trivial (oddPrimorial 6) 4)

theorem upper_8_69 : Upper (oddPrimorial 8) 69 32 :=
  upper_step 7 19 69 32 0
    (by decide) prime_7 upper_7_69 (lower_trivial (oddPrimorial 7) 3)

theorem upper_9_69 : Upper (oddPrimorial 9) 69 32 :=
  upper_step 8 23 69 32 0
    (by decide) prime_8 upper_8_69 (lower_trivial (oddPrimorial 8) 3)

theorem upper_10_69 : Upper (oddPrimorial 10) 69 32 :=
  upper_step 9 29 69 32 0
    (by decide) prime_9 upper_9_69 (lower_trivial (oddPrimorial 9) 2)

theorem upper_11_69 : Upper (oddPrimorial 11) 69 32 :=
  upper_step 10 31 69 32 0
    (by decide) prime_10 upper_10_69 (lower_trivial (oddPrimorial 10) 2)

theorem upper_12_69 : Upper (oddPrimorial 12) 69 32 :=
  upper_step 11 37 69 32 0
    (by decide) prime_11 upper_11_69 (lower_trivial (oddPrimorial 11) 1)

theorem upper_13_69 : Upper (oddPrimorial 13) 69 32 :=
  upper_step 12 41 69 32 0
    (by decide) prime_12 upper_12_69 (lower_trivial (oddPrimorial 12) 1)

theorem upper_14_69 : Upper (oddPrimorial 14) 69 32 :=
  upper_step 13 43 69 32 0
    (by decide) prime_13 upper_13_69 (lower_trivial (oddPrimorial 13) 1)

theorem upper_15_69 : Upper (oddPrimorial 15) 69 32 :=
  upper_step 14 47 69 32 0
    (by decide) prime_14 upper_14_69 (lower_trivial (oddPrimorial 14) 1)

theorem upper_16_69 : Upper (oddPrimorial 16) 69 32 :=
  upper_step 15 53 69 32 0
    (by decide) prime_15 upper_15_69 (lower_trivial (oddPrimorial 15) 1)

theorem upper_17_69 : Upper (oddPrimorial 17) 69 32 :=
  upper_step 16 59 69 32 0
    (by decide) prime_16 upper_16_69 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_69 : Upper (oddPrimorial 18) 69 32 :=
  upper_step 17 61 69 32 0
    (by decide) prime_17 upper_17_69 (lower_trivial (oddPrimorial 17) 1)

theorem upper_19_69 : Upper (oddPrimorial 19) 69 32 :=
  upper_step 18 67 69 32 0
    (by decide) prime_18 upper_18_69 (lower_trivial (oddPrimorial 18) 1)

theorem lower_4_106 : Lower (oddPrimorial 4) 106 48 :=
  lower_base 106 0 wheel_lower_1

theorem upper_4_106 : Upper (oddPrimorial 4) 106 49 :=
  upper_base 106 1 wheel_upper_1

theorem upper_5_106 : Upper (oddPrimorial 5) 106 47 :=
  upper_step 4 11 106 49 2
    (by decide) prime_4 upper_4_106 lower_4_9

theorem upper_6_106 : Upper (oddPrimorial 6) 106 46 :=
  upper_step 5 13 106 47 1
    (by decide) prime_5 upper_5_106 lower_5_8

theorem upper_7_106 : Upper (oddPrimorial 7) 106 46 :=
  upper_step 6 17 106 46 0
    (by decide) prime_6 upper_6_106 (lower_trivial (oddPrimorial 6) 6)

theorem upper_8_106 : Upper (oddPrimorial 8) 106 46 :=
  upper_step 7 19 106 46 0
    (by decide) prime_7 upper_7_106 (lower_trivial (oddPrimorial 7) 5)

theorem upper_9_106 : Upper (oddPrimorial 9) 106 46 :=
  upper_step 8 23 106 46 0
    (by decide) prime_8 upper_8_106 (lower_trivial (oddPrimorial 8) 4)

theorem upper_10_106 : Upper (oddPrimorial 10) 106 46 :=
  upper_step 9 29 106 46 0
    (by decide) prime_9 upper_9_106 (lower_trivial (oddPrimorial 9) 3)

theorem upper_11_106 : Upper (oddPrimorial 11) 106 46 :=
  upper_step 10 31 106 46 0
    (by decide) prime_10 upper_10_106 (lower_trivial (oddPrimorial 10) 3)

theorem upper_12_106 : Upper (oddPrimorial 12) 106 46 :=
  upper_step 11 37 106 46 0
    (by decide) prime_11 upper_11_106 (lower_trivial (oddPrimorial 11) 2)

theorem upper_13_106 : Upper (oddPrimorial 13) 106 46 :=
  upper_step 12 41 106 46 0
    (by decide) prime_12 upper_12_106 (lower_trivial (oddPrimorial 12) 2)

theorem upper_14_106 : Upper (oddPrimorial 14) 106 46 :=
  upper_step 13 43 106 46 0
    (by decide) prime_13 upper_13_106 (lower_trivial (oddPrimorial 13) 2)

theorem upper_15_106 : Upper (oddPrimorial 15) 106 46 :=
  upper_step 14 47 106 46 0
    (by decide) prime_14 upper_14_106 (lower_trivial (oddPrimorial 14) 2)

theorem upper_16_106 : Upper (oddPrimorial 16) 106 46 :=
  upper_step 15 53 106 46 0
    (by decide) prime_15 upper_15_106 (lower_trivial (oddPrimorial 15) 2)

theorem upper_17_106 : Upper (oddPrimorial 17) 106 46 :=
  upper_step 16 59 106 46 0
    (by decide) prime_16 upper_16_106 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_106 : Upper (oddPrimorial 18) 106 46 :=
  upper_step 17 61 106 46 0
    (by decide) prime_17 upper_17_106 (lower_trivial (oddPrimorial 17) 1)

theorem upper_19_106 : Upper (oddPrimorial 19) 106 46 :=
  upper_step 18 67 106 46 0
    (by decide) prime_18 upper_18_106 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_106 : Upper (oddPrimorial 20) 106 46 :=
  upper_step 19 71 106 46 0
    (by decide) prime_19 upper_19_106 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_106 : Upper (oddPrimorial 21) 106 46 :=
  upper_step 20 73 106 46 0
    (by decide) prime_20 upper_20_106 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_106 : Upper (oddPrimorial 22) 106 46 :=
  upper_step 21 79 106 46 0
    (by decide) prime_21 upper_21_106 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_106 : Upper (oddPrimorial 23) 106 46 :=
  upper_step 22 83 106 46 0
    (by decide) prime_22 upper_22_106 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_106 : Upper (oddPrimorial 24) 106 46 :=
  upper_step 23 89 106 46 0
    (by decide) prime_23 upper_23_106 (lower_trivial (oddPrimorial 23) 1)

theorem upper_25_106 : Upper (oddPrimorial 25) 106 46 :=
  upper_step 24 97 106 46 0
    (by decide) prime_24 upper_24_106 (lower_trivial (oddPrimorial 24) 1)

theorem upper_26_106 : Upper (oddPrimorial 26) 106 46 :=
  upper_step 25 101 106 46 0
    (by decide) prime_25 upper_25_106 (lower_trivial (oddPrimorial 25) 1)

theorem upper_27_106 : Upper (oddPrimorial 27) 106 46 :=
  upper_step 26 103 106 46 0
    (by decide) prime_26 upper_26_106 (lower_trivial (oddPrimorial 26) 1)

theorem lower_4_95 : Lower (oddPrimorial 4) 95 42 :=
  lower_base 95 42 wheel_lower_95

theorem lower_5_95 : Lower (oddPrimorial 5) 95 36 :=
  lower_step 4 11 95 42 6
    (by decide) prime_4 lower_4_95 upper_4_9

theorem upper_4_95 : Upper (oddPrimorial 4) 95 46 :=
  upper_base 95 46 wheel_upper_95

theorem upper_5_95 : Upper (oddPrimorial 5) 95 44 :=
  upper_step 4 11 95 46 2
    (by decide) prime_4 upper_4_95 lower_4_8

theorem upper_6_95 : Upper (oddPrimorial 6) 95 43 :=
  upper_step 5 13 95 44 1
    (by decide) prime_5 upper_5_95 lower_5_7

theorem upper_7_95 : Upper (oddPrimorial 7) 95 43 :=
  upper_step 6 17 95 43 0
    (by decide) prime_6 upper_6_95 (lower_trivial (oddPrimorial 6) 5)

theorem upper_8_95 : Upper (oddPrimorial 8) 95 43 :=
  upper_step 7 19 95 43 0
    (by decide) prime_7 upper_7_95 (lower_trivial (oddPrimorial 7) 5)

theorem upper_9_95 : Upper (oddPrimorial 9) 95 43 :=
  upper_step 8 23 95 43 0
    (by decide) prime_8 upper_8_95 (lower_trivial (oddPrimorial 8) 4)

theorem upper_10_95 : Upper (oddPrimorial 10) 95 43 :=
  upper_step 9 29 95 43 0
    (by decide) prime_9 upper_9_95 (lower_trivial (oddPrimorial 9) 3)

theorem upper_11_95 : Upper (oddPrimorial 11) 95 43 :=
  upper_step 10 31 95 43 0
    (by decide) prime_10 upper_10_95 (lower_trivial (oddPrimorial 10) 3)

theorem upper_12_95 : Upper (oddPrimorial 12) 95 43 :=
  upper_step 11 37 95 43 0
    (by decide) prime_11 upper_11_95 (lower_trivial (oddPrimorial 11) 2)

theorem upper_13_95 : Upper (oddPrimorial 13) 95 43 :=
  upper_step 12 41 95 43 0
    (by decide) prime_12 upper_12_95 (lower_trivial (oddPrimorial 12) 2)

theorem upper_14_95 : Upper (oddPrimorial 14) 95 43 :=
  upper_step 13 43 95 43 0
    (by decide) prime_13 upper_13_95 (lower_trivial (oddPrimorial 13) 2)

theorem upper_15_95 : Upper (oddPrimorial 15) 95 43 :=
  upper_step 14 47 95 43 0
    (by decide) prime_14 upper_14_95 (lower_trivial (oddPrimorial 14) 2)

theorem upper_16_95 : Upper (oddPrimorial 16) 95 43 :=
  upper_step 15 53 95 43 0
    (by decide) prime_15 upper_15_95 (lower_trivial (oddPrimorial 15) 1)

theorem upper_17_95 : Upper (oddPrimorial 17) 95 43 :=
  upper_step 16 59 95 43 0
    (by decide) prime_16 upper_16_95 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_95 : Upper (oddPrimorial 18) 95 43 :=
  upper_step 17 61 95 43 0
    (by decide) prime_17 upper_17_95 (lower_trivial (oddPrimorial 17) 1)

theorem upper_19_95 : Upper (oddPrimorial 19) 95 43 :=
  upper_step 18 67 95 43 0
    (by decide) prime_18 upper_18_95 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_95 : Upper (oddPrimorial 20) 95 43 :=
  upper_step 19 71 95 43 0
    (by decide) prime_19 upper_19_95 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_95 : Upper (oddPrimorial 21) 95 43 :=
  upper_step 20 73 95 43 0
    (by decide) prime_20 upper_20_95 (lower_trivial (oddPrimorial 20) 1)

theorem upper_22_95 : Upper (oddPrimorial 22) 95 43 :=
  upper_step 21 79 95 43 0
    (by decide) prime_21 upper_21_95 (lower_trivial (oddPrimorial 21) 1)

theorem upper_23_95 : Upper (oddPrimorial 23) 95 43 :=
  upper_step 22 83 95 43 0
    (by decide) prime_22 upper_22_95 (lower_trivial (oddPrimorial 22) 1)

theorem upper_24_95 : Upper (oddPrimorial 24) 95 43 :=
  upper_step 23 89 95 43 0
    (by decide) prime_23 upper_23_95 (lower_trivial (oddPrimorial 23) 1)

theorem upper_4_51 : Upper (oddPrimorial 4) 51 25 :=
  upper_base 51 25 wheel_upper_51

theorem lower_4_51 : Lower (oddPrimorial 4) 51 22 :=
  lower_base 51 22 wheel_lower_51

theorem lower_5_51 : Lower (oddPrimorial 5) 51 18 :=
  lower_step 4 11 51 22 4
    (by decide) prime_4 lower_4_51 upper_4_5

theorem lower_6_51 : Lower (oddPrimorial 6) 51 15 :=
  lower_step 5 13 51 18 3
    (by decide) prime_5 lower_5_51 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_4)

theorem lower_7_51 : Lower (oddPrimorial 7) 51 13 :=
  lower_step 6 17 51 15 2
    (by decide) prime_6 lower_6_51 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_3)

theorem lower_8_51 : Lower (oddPrimorial 8) 51 11 :=
  lower_step 7 19 51 13 2
    (by decide) prime_7 lower_7_51 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_3)

theorem lower_9_51 : Lower (oddPrimorial 9) 51 9 :=
  lower_step 8 23 51 11 2
    (by decide) prime_8 lower_8_51 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_3)

theorem lower_10_51 : Lower (oddPrimorial 10) 51 7 :=
  lower_step 9 29 51 9 2
    (by decide) prime_9 lower_9_51 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_2)

theorem lower_11_51 : Lower (oddPrimorial 11) 51 5 :=
  lower_step 10 31 51 7 2
    (by decide) prime_10 lower_10_51 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 10 by decide)) upper_4_2)

theorem lower_12_51 : Lower (oddPrimorial 12) 51 3 :=
  lower_step 11 37 51 5 2
    (by decide) prime_11 lower_11_51 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 11 by decide)) upper_4_2)

theorem lower_13_51 : Lower (oddPrimorial 13) 51 1 :=
  lower_step 12 41 51 3 2
    (by decide) prime_12 lower_12_51 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 12 by decide)) upper_4_2)

theorem upper_5_51 : Upper (oddPrimorial 5) 51 25 :=
  upper_step 4 11 51 25 0
    (by decide) prime_4 upper_4_51 (lower_trivial (oddPrimorial 4) 4)

theorem upper_6_51 : Upper (oddPrimorial 6) 51 25 :=
  upper_step 5 13 51 25 0
    (by decide) prime_5 upper_5_51 (lower_trivial (oddPrimorial 5) 3)

theorem upper_7_51 : Upper (oddPrimorial 7) 51 25 :=
  upper_step 6 17 51 25 0
    (by decide) prime_6 upper_6_51 (lower_trivial (oddPrimorial 6) 3)

theorem upper_8_51 : Upper (oddPrimorial 8) 51 25 :=
  upper_step 7 19 51 25 0
    (by decide) prime_7 upper_7_51 (lower_trivial (oddPrimorial 7) 2)

theorem upper_9_51 : Upper (oddPrimorial 9) 51 25 :=
  upper_step 8 23 51 25 0
    (by decide) prime_8 upper_8_51 (lower_trivial (oddPrimorial 8) 2)

theorem upper_10_51 : Upper (oddPrimorial 10) 51 25 :=
  upper_step 9 29 51 25 0
    (by decide) prime_9 upper_9_51 (lower_trivial (oddPrimorial 9) 1)

theorem upper_11_51 : Upper (oddPrimorial 11) 51 25 :=
  upper_step 10 31 51 25 0
    (by decide) prime_10 upper_10_51 (lower_trivial (oddPrimorial 10) 1)

theorem upper_12_51 : Upper (oddPrimorial 12) 51 25 :=
  upper_step 11 37 51 25 0
    (by decide) prime_11 upper_11_51 (lower_trivial (oddPrimorial 11) 1)

theorem upper_13_51 : Upper (oddPrimorial 13) 51 25 :=
  upper_step 12 41 51 25 0
    (by decide) prime_12 upper_12_51 (lower_trivial (oddPrimorial 12) 1)

theorem upper_14_51 : Upper (oddPrimorial 14) 51 25 :=
  upper_step 13 43 51 25 0
    (by decide) prime_13 upper_13_51 (lower_trivial (oddPrimorial 13) 1)

theorem upper_15_51 : Upper (oddPrimorial 15) 51 25 :=
  upper_step 14 47 51 25 0
    (by decide) prime_14 upper_14_51 (lower_trivial (oddPrimorial 14) 1)

theorem lower_4_75 : Lower (oddPrimorial 4) 75 33 :=
  lower_base 75 33 wheel_lower_75

theorem lower_5_75 : Lower (oddPrimorial 5) 75 28 :=
  lower_step 4 11 75 33 5
    (by decide) prime_4 lower_4_75 upper_4_7

theorem lower_6_75 : Lower (oddPrimorial 6) 75 24 :=
  lower_step 5 13 75 28 4
    (by decide) prime_5 lower_5_75 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_6)

theorem lower_7_75 : Lower (oddPrimorial 7) 75 20 :=
  lower_step 6 17 75 24 4
    (by decide) prime_6 lower_6_75 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_5)

theorem upper_4_75 : Upper (oddPrimorial 4) 75 36 :=
  upper_base 75 36 wheel_upper_75

theorem upper_5_75 : Upper (oddPrimorial 5) 75 35 :=
  upper_step 4 11 75 36 1
    (by decide) prime_4 upper_4_75 lower_4_6

theorem upper_6_75 : Upper (oddPrimorial 6) 75 35 :=
  upper_step 5 13 75 35 0
    (by decide) prime_5 upper_5_75 (lower_trivial (oddPrimorial 5) 5)

theorem upper_7_75 : Upper (oddPrimorial 7) 75 35 :=
  upper_step 6 17 75 35 0
    (by decide) prime_6 upper_6_75 (lower_trivial (oddPrimorial 6) 4)

theorem upper_8_75 : Upper (oddPrimorial 8) 75 35 :=
  upper_step 7 19 75 35 0
    (by decide) prime_7 upper_7_75 (lower_trivial (oddPrimorial 7) 3)

theorem upper_9_75 : Upper (oddPrimorial 9) 75 35 :=
  upper_step 8 23 75 35 0
    (by decide) prime_8 upper_8_75 (lower_trivial (oddPrimorial 8) 3)

theorem upper_10_75 : Upper (oddPrimorial 10) 75 35 :=
  upper_step 9 29 75 35 0
    (by decide) prime_9 upper_9_75 (lower_trivial (oddPrimorial 9) 2)

theorem upper_11_75 : Upper (oddPrimorial 11) 75 35 :=
  upper_step 10 31 75 35 0
    (by decide) prime_10 upper_10_75 (lower_trivial (oddPrimorial 10) 2)

theorem upper_12_75 : Upper (oddPrimorial 12) 75 35 :=
  upper_step 11 37 75 35 0
    (by decide) prime_11 upper_11_75 (lower_trivial (oddPrimorial 11) 2)

theorem upper_13_75 : Upper (oddPrimorial 13) 75 35 :=
  upper_step 12 41 75 35 0
    (by decide) prime_12 upper_12_75 (lower_trivial (oddPrimorial 12) 1)

theorem upper_14_75 : Upper (oddPrimorial 14) 75 35 :=
  upper_step 13 43 75 35 0
    (by decide) prime_13 upper_13_75 (lower_trivial (oddPrimorial 13) 1)

theorem upper_15_75 : Upper (oddPrimorial 15) 75 35 :=
  upper_step 14 47 75 35 0
    (by decide) prime_14 upper_14_75 (lower_trivial (oddPrimorial 14) 1)

theorem upper_16_75 : Upper (oddPrimorial 16) 75 35 :=
  upper_step 15 53 75 35 0
    (by decide) prime_15 upper_15_75 (lower_trivial (oddPrimorial 15) 1)

theorem upper_17_75 : Upper (oddPrimorial 17) 75 35 :=
  upper_step 16 59 75 35 0
    (by decide) prime_16 upper_16_75 (lower_trivial (oddPrimorial 16) 1)

theorem upper_18_75 : Upper (oddPrimorial 18) 75 35 :=
  upper_step 17 61 75 35 0
    (by decide) prime_17 upper_17_75 (lower_trivial (oddPrimorial 17) 1)

theorem upper_19_75 : Upper (oddPrimorial 19) 75 35 :=
  upper_step 18 67 75 35 0
    (by decide) prime_18 upper_18_75 (lower_trivial (oddPrimorial 18) 1)

theorem upper_20_75 : Upper (oddPrimorial 20) 75 35 :=
  upper_step 19 71 75 35 0
    (by decide) prime_19 upper_19_75 (lower_trivial (oddPrimorial 19) 1)

theorem upper_21_75 : Upper (oddPrimorial 21) 75 35 :=
  upper_step 20 73 75 35 0
    (by decide) prime_20 upper_20_75 (lower_trivial (oddPrimorial 20) 1)

theorem lower_4_53 : Lower (oddPrimorial 4) 53 22 :=
  lower_base 53 22 wheel_lower_53

theorem lower_5_53 : Lower (oddPrimorial 5) 53 18 :=
  lower_step 4 11 53 22 4
    (by decide) prime_4 lower_4_53 upper_4_5

theorem lower_6_53 : Lower (oddPrimorial 6) 53 14 :=
  lower_step 5 13 53 18 4
    (by decide) prime_5 lower_5_53 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_5)

theorem lower_7_53 : Lower (oddPrimorial 7) 53 11 :=
  lower_step 6 17 53 14 3
    (by decide) prime_6 lower_6_53 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_4)

theorem lower_8_53 : Lower (oddPrimorial 8) 53 9 :=
  lower_step 7 19 53 11 2
    (by decide) prime_7 lower_7_53 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_3)

theorem lower_9_53 : Lower (oddPrimorial 9) 53 7 :=
  lower_step 8 23 53 9 2
    (by decide) prime_8 lower_8_53 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_3)

theorem lower_10_53 : Lower (oddPrimorial 10) 53 5 :=
  lower_step 9 29 53 7 2
    (by decide) prime_9 lower_9_53 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_2)

theorem lower_11_53 : Lower (oddPrimorial 11) 53 3 :=
  lower_step 10 31 53 5 2
    (by decide) prime_10 lower_10_53 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 10 by decide)) upper_4_2)

theorem upper_4_53 : Upper (oddPrimorial 4) 53 26 :=
  upper_base 53 26 wheel_upper_53

theorem upper_5_53 : Upper (oddPrimorial 5) 53 26 :=
  upper_step 4 11 53 26 0
    (by decide) prime_4 upper_4_53 (lower_trivial (oddPrimorial 4) 4)

theorem upper_6_53 : Upper (oddPrimorial 6) 53 26 :=
  upper_step 5 13 53 26 0
    (by decide) prime_5 upper_5_53 (lower_trivial (oddPrimorial 5) 4)

theorem upper_7_53 : Upper (oddPrimorial 7) 53 26 :=
  upper_step 6 17 53 26 0
    (by decide) prime_6 upper_6_53 (lower_trivial (oddPrimorial 6) 3)

theorem upper_8_53 : Upper (oddPrimorial 8) 53 26 :=
  upper_step 7 19 53 26 0
    (by decide) prime_7 upper_7_53 (lower_trivial (oddPrimorial 7) 2)

theorem upper_9_53 : Upper (oddPrimorial 9) 53 26 :=
  upper_step 8 23 53 26 0
    (by decide) prime_8 upper_8_53 (lower_trivial (oddPrimorial 8) 2)

theorem upper_10_53 : Upper (oddPrimorial 10) 53 26 :=
  upper_step 9 29 53 26 0
    (by decide) prime_9 upper_9_53 (lower_trivial (oddPrimorial 9) 1)

theorem upper_11_53 : Upper (oddPrimorial 11) 53 26 :=
  upper_step 10 31 53 26 0
    (by decide) prime_10 upper_10_53 (lower_trivial (oddPrimorial 10) 1)

theorem upper_12_53 : Upper (oddPrimorial 12) 53 26 :=
  upper_step 11 37 53 26 0
    (by decide) prime_11 upper_11_53 (lower_trivial (oddPrimorial 11) 1)

theorem upper_13_53 : Upper (oddPrimorial 13) 53 26 :=
  upper_step 12 41 53 26 0
    (by decide) prime_12 upper_12_53 (lower_trivial (oddPrimorial 12) 1)

theorem upper_14_53 : Upper (oddPrimorial 14) 53 26 :=
  upper_step 13 43 53 26 0
    (by decide) prime_13 upper_13_53 (lower_trivial (oddPrimorial 13) 1)

theorem upper_15_53 : Upper (oddPrimorial 15) 53 26 :=
  upper_step 14 47 53 26 0
    (by decide) prime_14 upper_14_53 (lower_trivial (oddPrimorial 14) 1)

theorem upper_16_53 : Upper (oddPrimorial 16) 53 26 :=
  upper_step 15 53 53 26 0
    (by decide) prime_15 upper_15_53 (lower_trivial (oddPrimorial 15) 1)

theorem lower_4_57 : Lower (oddPrimorial 4) 57 24 :=
  lower_base 57 24 wheel_lower_57

theorem lower_5_57 : Lower (oddPrimorial 5) 57 20 :=
  lower_step 4 11 57 24 4
    (by decide) prime_4 lower_4_57 upper_4_6

theorem lower_6_57 : Lower (oddPrimorial 6) 57 16 :=
  lower_step 5 13 57 20 4
    (by decide) prime_5 lower_5_57 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_5)

theorem upper_4_57 : Upper (oddPrimorial 4) 57 27 :=
  upper_base 57 27 wheel_upper_57

theorem upper_5_57 : Upper (oddPrimorial 5) 57 26 :=
  upper_step 4 11 57 27 1
    (by decide) prime_4 upper_4_57 lower_4_5

theorem upper_6_57 : Upper (oddPrimorial 6) 57 26 :=
  upper_step 5 13 57 26 0
    (by decide) prime_5 upper_5_57 (lower_trivial (oddPrimorial 5) 4)

theorem upper_7_57 : Upper (oddPrimorial 7) 57 26 :=
  upper_step 6 17 57 26 0
    (by decide) prime_6 upper_6_57 (lower_trivial (oddPrimorial 6) 3)

theorem upper_8_57 : Upper (oddPrimorial 8) 57 26 :=
  upper_step 7 19 57 26 0
    (by decide) prime_7 upper_7_57 (lower_trivial (oddPrimorial 7) 3)

theorem upper_9_57 : Upper (oddPrimorial 9) 57 26 :=
  upper_step 8 23 57 26 0
    (by decide) prime_8 upper_8_57 (lower_trivial (oddPrimorial 8) 2)

theorem upper_10_57 : Upper (oddPrimorial 10) 57 26 :=
  upper_step 9 29 57 26 0
    (by decide) prime_9 upper_9_57 (lower_trivial (oddPrimorial 9) 1)

theorem upper_11_57 : Upper (oddPrimorial 11) 57 26 :=
  upper_step 10 31 57 26 0
    (by decide) prime_10 upper_10_57 (lower_trivial (oddPrimorial 10) 1)

theorem upper_12_57 : Upper (oddPrimorial 12) 57 26 :=
  upper_step 11 37 57 26 0
    (by decide) prime_11 upper_11_57 (lower_trivial (oddPrimorial 11) 1)

theorem upper_13_57 : Upper (oddPrimorial 13) 57 26 :=
  upper_step 12 41 57 26 0
    (by decide) prime_12 upper_12_57 (lower_trivial (oddPrimorial 12) 1)

theorem upper_14_57 : Upper (oddPrimorial 14) 57 26 :=
  upper_step 13 43 57 26 0
    (by decide) prime_13 upper_13_57 (lower_trivial (oddPrimorial 13) 1)

theorem upper_15_57 : Upper (oddPrimorial 15) 57 26 :=
  upper_step 14 47 57 26 0
    (by decide) prime_14 upper_14_57 (lower_trivial (oddPrimorial 14) 1)

theorem upper_16_57 : Upper (oddPrimorial 16) 57 26 :=
  upper_step 15 53 57 26 0
    (by decide) prime_15 upper_15_57 (lower_trivial (oddPrimorial 15) 1)

theorem upper_4_44 : Upper (oddPrimorial 4) 44 22 :=
  upper_base 44 22 wheel_upper_44

theorem upper_5_44 : Upper (oddPrimorial 5) 44 22 :=
  upper_step 4 11 44 22 0
    (by decide) prime_4 upper_4_44 (lower_trivial (oddPrimorial 4) 4)

theorem lower_4_44 : Lower (oddPrimorial 4) 44 18 :=
  lower_base 44 18 wheel_lower_44

theorem lower_5_44 : Lower (oddPrimorial 5) 44 15 :=
  lower_step 4 11 44 18 3
    (by decide) prime_4 lower_4_44 upper_4_4

theorem lower_6_44 : Lower (oddPrimorial 6) 44 12 :=
  lower_step 5 13 44 15 3
    (by decide) prime_5 lower_5_44 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_4)

theorem lower_7_44 : Lower (oddPrimorial 7) 44 10 :=
  lower_step 6 17 44 12 2
    (by decide) prime_6 lower_6_44 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_3)

theorem lower_8_44 : Lower (oddPrimorial 8) 44 8 :=
  lower_step 7 19 44 10 2
    (by decide) prime_7 lower_7_44 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_3)

theorem lower_9_44 : Lower (oddPrimorial 9) 44 6 :=
  lower_step 8 23 44 8 2
    (by decide) prime_8 lower_8_44 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_2)

theorem lower_10_44 : Lower (oddPrimorial 10) 44 4 :=
  lower_step 9 29 44 6 2
    (by decide) prime_9 lower_9_44 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_2)

theorem lower_11_44 : Lower (oddPrimorial 11) 44 2 :=
  lower_step 10 31 44 4 2
    (by decide) prime_10 lower_10_44 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 10 by decide)) upper_4_2)

theorem upper_4_43 : Upper (oddPrimorial 4) 43 21 :=
  upper_base 43 21 wheel_upper_43

theorem lower_4_43 : Lower (oddPrimorial 4) 43 18 :=
  lower_base 43 18 wheel_lower_43

theorem lower_5_43 : Lower (oddPrimorial 5) 43 15 :=
  lower_step 4 11 43 18 3
    (by decide) prime_4 lower_4_43 upper_4_4

theorem lower_6_43 : Lower (oddPrimorial 6) 43 12 :=
  lower_step 5 13 43 15 3
    (by decide) prime_5 lower_5_43 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_4)

theorem lower_7_43 : Lower (oddPrimorial 7) 43 10 :=
  lower_step 6 17 43 12 2
    (by decide) prime_6 lower_6_43 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_3)

theorem lower_8_43 : Lower (oddPrimorial 8) 43 8 :=
  lower_step 7 19 43 10 2
    (by decide) prime_7 lower_7_43 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_3)

theorem lower_9_43 : Lower (oddPrimorial 9) 43 6 :=
  lower_step 8 23 43 8 2
    (by decide) prime_8 lower_8_43 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_2)

theorem lower_10_43 : Lower (oddPrimorial 10) 43 4 :=
  lower_step 9 29 43 6 2
    (by decide) prime_9 lower_9_43 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_2)

theorem lower_11_43 : Lower (oddPrimorial 11) 43 2 :=
  lower_step 10 31 43 4 2
    (by decide) prime_10 lower_10_43 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 10 by decide)) upper_4_2)

theorem upper_4_24 : Upper (oddPrimorial 4) 24 12 :=
  upper_base 24 12 wheel_upper_24

theorem upper_5_24 : Upper (oddPrimorial 5) 24 12 :=
  upper_step 4 11 24 12 0
    (by decide) prime_4 upper_4_24 (lower_trivial (oddPrimorial 4) 2)

theorem upper_6_24 : Upper (oddPrimorial 6) 24 12 :=
  upper_step 5 13 24 12 0
    (by decide) prime_5 upper_5_24 (lower_trivial (oddPrimorial 5) 1)

theorem lower_4_24 : Lower (oddPrimorial 4) 24 9 :=
  lower_base 24 9 wheel_lower_24

theorem lower_5_24 : Lower (oddPrimorial 5) 24 7 :=
  lower_step 4 11 24 9 2
    (by decide) prime_4 lower_4_24 upper_4_3

theorem lower_6_24 : Lower (oddPrimorial 6) 24 5 :=
  lower_step 5 13 24 7 2
    (by decide) prime_5 lower_5_24 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_2)

theorem lower_7_24 : Lower (oddPrimorial 7) 24 3 :=
  lower_step 6 17 24 5 2
    (by decide) prime_6 lower_6_24 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_2)

theorem lower_8_24 : Lower (oddPrimorial 8) 24 1 :=
  lower_step 7 19 24 3 2
    (by decide) prime_7 lower_7_24 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_2)

theorem upper_4_30 : Upper (oddPrimorial 4) 30 15 :=
  upper_base 30 15 wheel_upper_30

theorem upper_5_30 : Upper (oddPrimorial 5) 30 15 :=
  upper_step 4 11 30 15 0
    (by decide) prime_4 upper_4_30 (lower_trivial (oddPrimorial 4) 2)

theorem lower_4_30 : Lower (oddPrimorial 4) 30 12 :=
  lower_base 30 12 wheel_lower_30

theorem lower_5_30 : Lower (oddPrimorial 5) 30 10 :=
  lower_step 4 11 30 12 2
    (by decide) prime_4 lower_4_30 upper_4_3

theorem lower_6_30 : Lower (oddPrimorial 6) 30 8 :=
  lower_step 5 13 30 10 2
    (by decide) prime_5 lower_5_30 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_3)

theorem lower_7_30 : Lower (oddPrimorial 7) 30 6 :=
  lower_step 6 17 30 8 2
    (by decide) prime_6 lower_6_30 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_2)

theorem lower_8_30 : Lower (oddPrimorial 8) 30 4 :=
  lower_step 7 19 30 6 2
    (by decide) prime_7 lower_7_30 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_2)

theorem lower_9_30 : Lower (oddPrimorial 9) 30 2 :=
  lower_step 8 23 30 4 2
    (by decide) prime_8 lower_8_30 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_2)

theorem upper_4_28 : Upper (oddPrimorial 4) 28 14 :=
  upper_base 28 14 wheel_upper_28

theorem upper_5_28 : Upper (oddPrimorial 5) 28 14 :=
  upper_step 4 11 28 14 0
    (by decide) prime_4 upper_4_28 (lower_trivial (oddPrimorial 4) 2)

theorem lower_4_28 : Lower (oddPrimorial 4) 28 11 :=
  lower_base 28 11 wheel_lower_28

theorem lower_5_28 : Lower (oddPrimorial 5) 28 9 :=
  lower_step 4 11 28 11 2
    (by decide) prime_4 lower_4_28 upper_4_3

theorem lower_6_28 : Lower (oddPrimorial 6) 28 7 :=
  lower_step 5 13 28 9 2
    (by decide) prime_5 lower_5_28 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_3)

theorem lower_7_28 : Lower (oddPrimorial 7) 28 5 :=
  lower_step 6 17 28 7 2
    (by decide) prime_6 lower_6_28 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_2)

theorem lower_8_28 : Lower (oddPrimorial 8) 28 3 :=
  lower_step 7 19 28 5 2
    (by decide) prime_7 lower_7_28 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_2)

theorem lower_9_28 : Lower (oddPrimorial 9) 28 1 :=
  lower_step 8 23 28 3 2
    (by decide) prime_8 lower_8_28 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_2)

theorem upper_4_42 : Upper (oddPrimorial 4) 42 20 :=
  upper_base 42 20 wheel_upper_42

theorem lower_4_42 : Lower (oddPrimorial 4) 42 18 :=
  lower_base 42 18 wheel_lower_42

theorem lower_5_42 : Lower (oddPrimorial 5) 42 15 :=
  lower_step 4 11 42 18 3
    (by decide) prime_4 lower_4_42 upper_4_4

theorem lower_6_42 : Lower (oddPrimorial 6) 42 12 :=
  lower_step 5 13 42 15 3
    (by decide) prime_5 lower_5_42 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_4)

theorem lower_7_42 : Lower (oddPrimorial 7) 42 10 :=
  lower_step 6 17 42 12 2
    (by decide) prime_6 lower_6_42 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_3)

theorem lower_8_42 : Lower (oddPrimorial 8) 42 8 :=
  lower_step 7 19 42 10 2
    (by decide) prime_7 lower_7_42 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_3)

theorem lower_9_42 : Lower (oddPrimorial 9) 42 6 :=
  lower_step 8 23 42 8 2
    (by decide) prime_8 lower_8_42 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_2)

theorem upper_4_25 : Upper (oddPrimorial 4) 25 13 :=
  upper_base 25 13 wheel_upper_25

theorem upper_5_25 : Upper (oddPrimorial 5) 25 13 :=
  upper_step 4 11 25 13 0
    (by decide) prime_4 upper_4_25 (lower_trivial (oddPrimorial 4) 2)

theorem lower_4_25 : Lower (oddPrimorial 4) 25 10 :=
  lower_base 25 10 wheel_lower_25

theorem lower_5_25 : Lower (oddPrimorial 5) 25 8 :=
  lower_step 4 11 25 10 2
    (by decide) prime_4 lower_4_25 upper_4_3

theorem lower_6_25 : Lower (oddPrimorial 6) 25 6 :=
  lower_step 5 13 25 8 2
    (by decide) prime_5 lower_5_25 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_2)

theorem lower_7_25 : Lower (oddPrimorial 7) 25 4 :=
  lower_step 6 17 25 6 2
    (by decide) prime_6 lower_6_25 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_2)

theorem lower_8_25 : Lower (oddPrimorial 8) 25 2 :=
  lower_step 7 19 25 4 2
    (by decide) prime_7 lower_7_25 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_2)

theorem upper_4_27 : Upper (oddPrimorial 4) 27 14 :=
  upper_base 27 14 wheel_upper_27

theorem lower_4_27 : Lower (oddPrimorial 4) 27 11 :=
  lower_base 27 11 wheel_lower_27

theorem lower_5_27 : Lower (oddPrimorial 5) 27 9 :=
  lower_step 4 11 27 11 2
    (by decide) prime_4 lower_4_27 upper_4_3

theorem lower_6_27 : Lower (oddPrimorial 6) 27 7 :=
  lower_step 5 13 27 9 2
    (by decide) prime_5 lower_5_27 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_3)

theorem lower_7_27 : Lower (oddPrimorial 7) 27 5 :=
  lower_step 6 17 27 7 2
    (by decide) prime_6 lower_6_27 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_2)

theorem lower_8_27 : Lower (oddPrimorial 8) 27 3 :=
  lower_step 7 19 27 5 2
    (by decide) prime_7 lower_7_27 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_2)

theorem lower_9_27 : Lower (oddPrimorial 9) 27 1 :=
  lower_step 8 23 27 3 2
    (by decide) prime_8 lower_8_27 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_2)

theorem lower_4_36 : Lower (oddPrimorial 4) 36 15 :=
  lower_base 36 15 wheel_lower_36

theorem lower_5_36 : Lower (oddPrimorial 5) 36 12 :=
  lower_step 4 11 36 15 3
    (by decide) prime_4 lower_4_36 upper_4_4

theorem lower_6_36 : Lower (oddPrimorial 6) 36 10 :=
  lower_step 5 13 36 12 2
    (by decide) prime_5 lower_5_36 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_3)

theorem lower_7_36 : Lower (oddPrimorial 7) 36 8 :=
  lower_step 6 17 36 10 2
    (by decide) prime_6 lower_6_36 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_3)

theorem lower_8_36 : Lower (oddPrimorial 8) 36 6 :=
  lower_step 7 19 36 8 2
    (by decide) prime_7 lower_7_36 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_2)

theorem lower_9_36 : Lower (oddPrimorial 9) 36 4 :=
  lower_step 8 23 36 6 2
    (by decide) prime_8 lower_8_36 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_2)

theorem lower_10_36 : Lower (oddPrimorial 10) 36 2 :=
  lower_step 9 29 36 4 2
    (by decide) prime_9 lower_9_36 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 9 by decide)) upper_4_2)

theorem lower_4_49 : Lower (oddPrimorial 4) 49 21 :=
  lower_base 49 21 wheel_lower_49

theorem lower_5_49 : Lower (oddPrimorial 5) 49 17 :=
  lower_step 4 11 49 21 4
    (by decide) prime_4 lower_4_49 upper_4_5

theorem lower_6_49 : Lower (oddPrimorial 6) 49 14 :=
  lower_step 5 13 49 17 3
    (by decide) prime_5 lower_5_49 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 5 by decide)) upper_4_4)

theorem lower_7_49 : Lower (oddPrimorial 7) 49 12 :=
  lower_step 6 17 49 14 2
    (by decide) prime_6 lower_6_49 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 6 by decide)) upper_4_3)

theorem lower_8_49 : Lower (oddPrimorial 8) 49 10 :=
  lower_step 7 19 49 12 2
    (by decide) prime_7 lower_7_49 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 7 by decide)) upper_4_3)

theorem lower_9_49 : Lower (oddPrimorial 9) 49 8 :=
  lower_step 8 23 49 10 2
    (by decide) prime_8 lower_8_49 (upper_divisor_mono (oddPrimorial_dvd (show 4 ≤ 8 by decide)) upper_4_3)

end JacobsthalH612
