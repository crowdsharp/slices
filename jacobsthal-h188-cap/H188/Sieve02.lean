import H188.Sieve01


namespace JacobsthalH188
open JacobsthalFormal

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

theorem upper_32_92 : Upper (oddPrimorial 32) 92 40 :=
  upper_divisor_mono (oddPrimorial_dvd (show 24 ≤ 32 by decide)) upper_24_92

theorem lower_33_12492 : Lower (oddPrimorial 33) 12492 2180 :=
  lower_step 32 137 12492 2220 40
    (by decide) prime_32 lower_32_12492 upper_32_92

theorem upper_6_90 : Upper (oddPrimorial 6) 90 38 :=
  upper_base 90 38 wheel_upper_90

theorem upper_7_90 : Upper (oddPrimorial 7) 90 38 :=
  upper_step 6 17 90 38 0
    (by decide) prime_6 upper_6_90 lower_6_5

theorem upper_8_90 : Upper (oddPrimorial 8) 90 38 :=
  upper_step 7 19 90 38 0
    (by decide) prime_7 upper_7_90 lower_7_4

theorem lower_8_3 : Lower (oddPrimorial 8) 3 0 :=
  lower_trivial _ _

theorem upper_9_90 : Upper (oddPrimorial 9) 90 38 :=
  upper_step 8 23 90 38 0
    (by decide) prime_8 upper_8_90 lower_8_3

theorem upper_10_90 : Upper (oddPrimorial 10) 90 38 :=
  upper_step 9 29 90 38 0
    (by decide) prime_9 upper_9_90 lower_9_3

theorem upper_11_90 : Upper (oddPrimorial 11) 90 38 :=
  upper_step 10 31 90 38 0
    (by decide) prime_10 upper_10_90 lower_10_2

theorem upper_12_90 : Upper (oddPrimorial 12) 90 38 :=
  upper_step 11 37 90 38 0
    (by decide) prime_11 upper_11_90 lower_11_2

theorem upper_13_90 : Upper (oddPrimorial 13) 90 38 :=
  upper_step 12 41 90 38 0
    (by decide) prime_12 upper_12_90 lower_12_2

theorem upper_14_90 : Upper (oddPrimorial 14) 90 38 :=
  upper_step 13 43 90 38 0
    (by decide) prime_13 upper_13_90 lower_13_2

theorem upper_15_90 : Upper (oddPrimorial 15) 90 38 :=
  upper_step 14 47 90 38 0
    (by decide) prime_14 upper_14_90 lower_14_1

theorem upper_16_90 : Upper (oddPrimorial 16) 90 38 :=
  upper_step 15 53 90 38 0
    (by decide) prime_15 upper_15_90 lower_15_1

theorem upper_17_90 : Upper (oddPrimorial 17) 90 38 :=
  upper_step 16 59 90 38 0
    (by decide) prime_16 upper_16_90 lower_16_1

theorem upper_18_90 : Upper (oddPrimorial 18) 90 38 :=
  upper_step 17 61 90 38 0
    (by decide) prime_17 upper_17_90 lower_17_1

theorem upper_19_90 : Upper (oddPrimorial 19) 90 38 :=
  upper_step 18 67 90 38 0
    (by decide) prime_18 upper_18_90 lower_18_1

theorem upper_20_90 : Upper (oddPrimorial 20) 90 38 :=
  upper_step 19 71 90 38 0
    (by decide) prime_19 upper_19_90 lower_19_1

theorem upper_21_90 : Upper (oddPrimorial 21) 90 38 :=
  upper_step 20 73 90 38 0
    (by decide) prime_20 upper_20_90 lower_20_1

theorem upper_22_90 : Upper (oddPrimorial 22) 90 38 :=
  upper_step 21 79 90 38 0
    (by decide) prime_21 upper_21_90 lower_21_1

theorem upper_23_90 : Upper (oddPrimorial 23) 90 38 :=
  upper_step 22 83 90 38 0
    (by decide) prime_22 upper_22_90 lower_22_1

theorem upper_24_90 : Upper (oddPrimorial 24) 90 38 :=
  upper_step 23 89 90 38 0
    (by decide) prime_23 upper_23_90 lower_23_1

theorem upper_33_90 : Upper (oddPrimorial 33) 90 38 :=
  upper_divisor_mono (oddPrimorial_dvd (show 24 ≤ 33 by decide)) upper_24_90

theorem lower_34_12492 : Lower (oddPrimorial 34) 12492 2142 :=
  lower_step 33 139 12492 2180 38
    (by decide) prime_33 lower_33_12492 upper_33_90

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

theorem lower_9_2 : Lower (oddPrimorial 9) 2 0 :=
  lower_trivial _ _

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

theorem lower_13_1 : Lower (oddPrimorial 13) 1 0 :=
  lower_trivial _ _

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

theorem upper_34_84 : Upper (oddPrimorial 34) 84 36 :=
  upper_divisor_mono (oddPrimorial_dvd (show 23 ≤ 34 by decide)) upper_23_84

theorem lower_35_12492 : Lower (oddPrimorial 35) 12492 2106 :=
  lower_step 34 149 12492 2142 36
    (by decide) prime_34 lower_34_12492 upper_34_84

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

theorem upper_35_83 : Upper (oddPrimorial 35) 83 36 :=
  upper_divisor_mono (oddPrimorial_dvd (show 23 ≤ 35 by decide)) upper_23_83

theorem lower_36_12492 : Lower (oddPrimorial 36) 12492 2070 :=
  lower_step 35 151 12492 2106 36
    (by decide) prime_35 lower_35_12492 upper_35_83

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

theorem lower_12_1 : Lower (oddPrimorial 12) 1 0 :=
  lower_trivial _ _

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

theorem upper_36_80 : Upper (oddPrimorial 36) 80 35 :=
  upper_divisor_mono (oddPrimorial_dvd (show 22 ≤ 36 by decide)) upper_22_80

theorem lower_37_12492 : Lower (oddPrimorial 37) 12492 2035 :=
  lower_step 36 157 12492 2070 35
    (by decide) prime_36 lower_36_12492 upper_36_80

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

theorem upper_37_77 : Upper (oddPrimorial 37) 77 33 :=
  upper_divisor_mono (oddPrimorial_dvd (show 21 ≤ 37 by decide)) upper_21_77

theorem lower_38_12492 : Lower (oddPrimorial 38) 12492 2002 :=
  lower_step 37 163 12492 2035 33
    (by decide) prime_37 lower_37_12492 upper_37_77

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

theorem upper_38_75 : Upper (oddPrimorial 38) 75 32 :=
  upper_divisor_mono (oddPrimorial_dvd (show 21 ≤ 38 by decide)) upper_21_75

theorem lower_39_12492 : Lower (oddPrimorial 39) 12492 1970 :=
  lower_step 38 167 12492 2002 32
    (by decide) prime_38 lower_38_12492 upper_38_75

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

theorem upper_16_73 : Upper (oddPrimorial 16) 73 31 :=
  upper_step 15 53 73 31 0
    (by decide) prime_15 upper_15_73 lower_15_1

theorem upper_17_73 : Upper (oddPrimorial 17) 73 31 :=
  upper_step 16 59 73 31 0
    (by decide) prime_16 upper_16_73 lower_16_1

theorem upper_18_73 : Upper (oddPrimorial 18) 73 31 :=
  upper_step 17 61 73 31 0
    (by decide) prime_17 upper_17_73 lower_17_1

theorem upper_19_73 : Upper (oddPrimorial 19) 73 31 :=
  upper_step 18 67 73 31 0
    (by decide) prime_18 upper_18_73 lower_18_1

theorem upper_20_73 : Upper (oddPrimorial 20) 73 31 :=
  upper_step 19 71 73 31 0
    (by decide) prime_19 upper_19_73 lower_19_1

theorem upper_21_73 : Upper (oddPrimorial 21) 73 31 :=
  upper_step 20 73 73 31 0
    (by decide) prime_20 upper_20_73 lower_20_1

theorem upper_39_73 : Upper (oddPrimorial 39) 73 31 :=
  upper_divisor_mono (oddPrimorial_dvd (show 21 ≤ 39 by decide)) upper_21_73

theorem lower_40_12492 : Lower (oddPrimorial 40) 12492 1939 :=
  lower_step 39 173 12492 1970 31
    (by decide) prime_39 lower_39_12492 upper_39_73

theorem upper_6_70 : Upper (oddPrimorial 6) 70 30 :=
  upper_base 70 30 wheel_upper_70

theorem upper_7_70 : Upper (oddPrimorial 7) 70 30 :=
  upper_step 6 17 70 30 0
    (by decide) prime_6 upper_6_70 lower_6_4

theorem upper_8_70 : Upper (oddPrimorial 8) 70 30 :=
  upper_step 7 19 70 30 0
    (by decide) prime_7 upper_7_70 lower_7_3

theorem upper_9_70 : Upper (oddPrimorial 9) 70 30 :=
  upper_step 8 23 70 30 0
    (by decide) prime_8 upper_8_70 lower_8_3

theorem upper_10_70 : Upper (oddPrimorial 10) 70 30 :=
  upper_step 9 29 70 30 0
    (by decide) prime_9 upper_9_70 lower_9_2

theorem upper_11_70 : Upper (oddPrimorial 11) 70 30 :=
  upper_step 10 31 70 30 0
    (by decide) prime_10 upper_10_70 lower_10_2

theorem upper_12_70 : Upper (oddPrimorial 12) 70 30 :=
  upper_step 11 37 70 30 0
    (by decide) prime_11 upper_11_70 lower_11_1

theorem upper_13_70 : Upper (oddPrimorial 13) 70 30 :=
  upper_step 12 41 70 30 0
    (by decide) prime_12 upper_12_70 lower_12_1

theorem upper_14_70 : Upper (oddPrimorial 14) 70 30 :=
  upper_step 13 43 70 30 0
    (by decide) prime_13 upper_13_70 lower_13_1

theorem upper_15_70 : Upper (oddPrimorial 15) 70 30 :=
  upper_step 14 47 70 30 0
    (by decide) prime_14 upper_14_70 lower_14_1

theorem upper_16_70 : Upper (oddPrimorial 16) 70 30 :=
  upper_step 15 53 70 30 0
    (by decide) prime_15 upper_15_70 lower_15_1

theorem upper_17_70 : Upper (oddPrimorial 17) 70 30 :=
  upper_step 16 59 70 30 0
    (by decide) prime_16 upper_16_70 lower_16_1

theorem upper_18_70 : Upper (oddPrimorial 18) 70 30 :=
  upper_step 17 61 70 30 0
    (by decide) prime_17 upper_17_70 lower_17_1

theorem upper_19_70 : Upper (oddPrimorial 19) 70 30 :=
  upper_step 18 67 70 30 0
    (by decide) prime_18 upper_18_70 lower_18_1

theorem upper_40_70 : Upper (oddPrimorial 40) 70 30 :=
  upper_divisor_mono (oddPrimorial_dvd (show 19 ≤ 40 by decide)) upper_19_70

theorem lower_41_12492 : Lower (oddPrimorial 41) 12492 1909 :=
  lower_step 40 179 12492 1939 30
    (by decide) prime_40 lower_40_12492 upper_40_70

theorem upper_41_70 : Upper (oddPrimorial 41) 70 30 :=
  upper_divisor_mono (oddPrimorial_dvd (show 19 ≤ 41 by decide)) upper_19_70

theorem lower_42_12492 : Lower (oddPrimorial 42) 12492 1879 :=
  lower_step 41 181 12492 1909 30
    (by decide) prime_41 lower_41_12492 upper_41_70

theorem upper_6_66 : Upper (oddPrimorial 6) 66 29 :=
  upper_base 66 29 wheel_upper_66

theorem lower_6_3 : Lower (oddPrimorial 6) 3 0 :=
  lower_trivial _ _

theorem upper_7_66 : Upper (oddPrimorial 7) 66 29 :=
  upper_step 6 17 66 29 0
    (by decide) prime_6 upper_6_66 lower_6_3

theorem upper_8_66 : Upper (oddPrimorial 8) 66 29 :=
  upper_step 7 19 66 29 0
    (by decide) prime_7 upper_7_66 lower_7_3

theorem lower_8_2 : Lower (oddPrimorial 8) 2 0 :=
  lower_trivial _ _

theorem upper_9_66 : Upper (oddPrimorial 9) 66 29 :=
  upper_step 8 23 66 29 0
    (by decide) prime_8 upper_8_66 lower_8_2

theorem upper_10_66 : Upper (oddPrimorial 10) 66 29 :=
  upper_step 9 29 66 29 0
    (by decide) prime_9 upper_9_66 lower_9_2

theorem upper_11_66 : Upper (oddPrimorial 11) 66 29 :=
  upper_step 10 31 66 29 0
    (by decide) prime_10 upper_10_66 lower_10_2

theorem upper_12_66 : Upper (oddPrimorial 12) 66 29 :=
  upper_step 11 37 66 29 0
    (by decide) prime_11 upper_11_66 lower_11_1

theorem upper_13_66 : Upper (oddPrimorial 13) 66 29 :=
  upper_step 12 41 66 29 0
    (by decide) prime_12 upper_12_66 lower_12_1

theorem upper_14_66 : Upper (oddPrimorial 14) 66 29 :=
  upper_step 13 43 66 29 0
    (by decide) prime_13 upper_13_66 lower_13_1

theorem upper_15_66 : Upper (oddPrimorial 15) 66 29 :=
  upper_step 14 47 66 29 0
    (by decide) prime_14 upper_14_66 lower_14_1

theorem upper_16_66 : Upper (oddPrimorial 16) 66 29 :=
  upper_step 15 53 66 29 0
    (by decide) prime_15 upper_15_66 lower_15_1

theorem upper_17_66 : Upper (oddPrimorial 17) 66 29 :=
  upper_step 16 59 66 29 0
    (by decide) prime_16 upper_16_66 lower_16_1

theorem upper_18_66 : Upper (oddPrimorial 18) 66 29 :=
  upper_step 17 61 66 29 0
    (by decide) prime_17 upper_17_66 lower_17_1

theorem upper_42_66 : Upper (oddPrimorial 42) 66 29 :=
  upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 42 by decide)) upper_18_66

theorem lower_43_12492 : Lower (oddPrimorial 43) 12492 1850 :=
  lower_step 42 191 12492 1879 29
    (by decide) prime_42 lower_42_12492 upper_42_66

theorem upper_6_65 : Upper (oddPrimorial 6) 65 28 :=
  upper_base 65 28 wheel_upper_65

theorem upper_7_65 : Upper (oddPrimorial 7) 65 28 :=
  upper_step 6 17 65 28 0
    (by decide) prime_6 upper_6_65 lower_6_3

theorem upper_8_65 : Upper (oddPrimorial 8) 65 28 :=
  upper_step 7 19 65 28 0
    (by decide) prime_7 upper_7_65 lower_7_3

theorem upper_9_65 : Upper (oddPrimorial 9) 65 28 :=
  upper_step 8 23 65 28 0
    (by decide) prime_8 upper_8_65 lower_8_2

theorem upper_10_65 : Upper (oddPrimorial 10) 65 28 :=
  upper_step 9 29 65 28 0
    (by decide) prime_9 upper_9_65 lower_9_2

theorem upper_11_65 : Upper (oddPrimorial 11) 65 28 :=
  upper_step 10 31 65 28 0
    (by decide) prime_10 upper_10_65 lower_10_2

theorem upper_12_65 : Upper (oddPrimorial 12) 65 28 :=
  upper_step 11 37 65 28 0
    (by decide) prime_11 upper_11_65 lower_11_1

theorem upper_13_65 : Upper (oddPrimorial 13) 65 28 :=
  upper_step 12 41 65 28 0
    (by decide) prime_12 upper_12_65 lower_12_1

theorem upper_14_65 : Upper (oddPrimorial 14) 65 28 :=
  upper_step 13 43 65 28 0
    (by decide) prime_13 upper_13_65 lower_13_1

theorem upper_15_65 : Upper (oddPrimorial 15) 65 28 :=
  upper_step 14 47 65 28 0
    (by decide) prime_14 upper_14_65 lower_14_1

theorem upper_16_65 : Upper (oddPrimorial 16) 65 28 :=
  upper_step 15 53 65 28 0
    (by decide) prime_15 upper_15_65 lower_15_1

theorem upper_17_65 : Upper (oddPrimorial 17) 65 28 :=
  upper_step 16 59 65 28 0
    (by decide) prime_16 upper_16_65 lower_16_1

theorem upper_18_65 : Upper (oddPrimorial 18) 65 28 :=
  upper_step 17 61 65 28 0
    (by decide) prime_17 upper_17_65 lower_17_1

theorem upper_43_65 : Upper (oddPrimorial 43) 65 28 :=
  upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 43 by decide)) upper_18_65

theorem lower_44_12492 : Lower (oddPrimorial 44) 12492 1822 :=
  lower_step 43 193 12492 1850 28
    (by decide) prime_43 lower_43_12492 upper_43_65

theorem upper_6_64 : Upper (oddPrimorial 6) 64 28 :=
  upper_base 64 28 wheel_upper_64

theorem upper_7_64 : Upper (oddPrimorial 7) 64 28 :=
  upper_step 6 17 64 28 0
    (by decide) prime_6 upper_6_64 lower_6_3

theorem upper_8_64 : Upper (oddPrimorial 8) 64 28 :=
  upper_step 7 19 64 28 0
    (by decide) prime_7 upper_7_64 lower_7_3

theorem upper_9_64 : Upper (oddPrimorial 9) 64 28 :=
  upper_step 8 23 64 28 0
    (by decide) prime_8 upper_8_64 lower_8_2

theorem upper_10_64 : Upper (oddPrimorial 10) 64 28 :=
  upper_step 9 29 64 28 0
    (by decide) prime_9 upper_9_64 lower_9_2

theorem upper_11_64 : Upper (oddPrimorial 11) 64 28 :=
  upper_step 10 31 64 28 0
    (by decide) prime_10 upper_10_64 lower_10_2

theorem upper_12_64 : Upper (oddPrimorial 12) 64 28 :=
  upper_step 11 37 64 28 0
    (by decide) prime_11 upper_11_64 lower_11_1

theorem upper_13_64 : Upper (oddPrimorial 13) 64 28 :=
  upper_step 12 41 64 28 0
    (by decide) prime_12 upper_12_64 lower_12_1

theorem upper_14_64 : Upper (oddPrimorial 14) 64 28 :=
  upper_step 13 43 64 28 0
    (by decide) prime_13 upper_13_64 lower_13_1

theorem upper_15_64 : Upper (oddPrimorial 15) 64 28 :=
  upper_step 14 47 64 28 0
    (by decide) prime_14 upper_14_64 lower_14_1

theorem upper_16_64 : Upper (oddPrimorial 16) 64 28 :=
  upper_step 15 53 64 28 0
    (by decide) prime_15 upper_15_64 lower_15_1

theorem upper_17_64 : Upper (oddPrimorial 17) 64 28 :=
  upper_step 16 59 64 28 0
    (by decide) prime_16 upper_16_64 lower_16_1

theorem upper_18_64 : Upper (oddPrimorial 18) 64 28 :=
  upper_step 17 61 64 28 0
    (by decide) prime_17 upper_17_64 lower_17_1

theorem upper_44_64 : Upper (oddPrimorial 44) 64 28 :=
  upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 44 by decide)) upper_18_64

theorem lower_45_12492 : Lower (oddPrimorial 45) 12492 1794 :=
  lower_step 44 197 12492 1822 28
    (by decide) prime_44 lower_44_12492 upper_44_64

theorem upper_6_63 : Upper (oddPrimorial 6) 63 28 :=
  upper_base 63 28 wheel_upper_63

theorem upper_7_63 : Upper (oddPrimorial 7) 63 28 :=
  upper_step 6 17 63 28 0
    (by decide) prime_6 upper_6_63 lower_6_3

theorem upper_8_63 : Upper (oddPrimorial 8) 63 28 :=
  upper_step 7 19 63 28 0
    (by decide) prime_7 upper_7_63 lower_7_3

theorem upper_9_63 : Upper (oddPrimorial 9) 63 28 :=
  upper_step 8 23 63 28 0
    (by decide) prime_8 upper_8_63 lower_8_2

theorem upper_10_63 : Upper (oddPrimorial 10) 63 28 :=
  upper_step 9 29 63 28 0
    (by decide) prime_9 upper_9_63 lower_9_2

theorem upper_11_63 : Upper (oddPrimorial 11) 63 28 :=
  upper_step 10 31 63 28 0
    (by decide) prime_10 upper_10_63 lower_10_2

theorem upper_12_63 : Upper (oddPrimorial 12) 63 28 :=
  upper_step 11 37 63 28 0
    (by decide) prime_11 upper_11_63 lower_11_1

theorem upper_13_63 : Upper (oddPrimorial 13) 63 28 :=
  upper_step 12 41 63 28 0
    (by decide) prime_12 upper_12_63 lower_12_1

theorem upper_14_63 : Upper (oddPrimorial 14) 63 28 :=
  upper_step 13 43 63 28 0
    (by decide) prime_13 upper_13_63 lower_13_1

theorem upper_15_63 : Upper (oddPrimorial 15) 63 28 :=
  upper_step 14 47 63 28 0
    (by decide) prime_14 upper_14_63 lower_14_1

theorem upper_16_63 : Upper (oddPrimorial 16) 63 28 :=
  upper_step 15 53 63 28 0
    (by decide) prime_15 upper_15_63 lower_15_1

theorem upper_17_63 : Upper (oddPrimorial 17) 63 28 :=
  upper_step 16 59 63 28 0
    (by decide) prime_16 upper_16_63 lower_16_1

theorem upper_18_63 : Upper (oddPrimorial 18) 63 28 :=
  upper_step 17 61 63 28 0
    (by decide) prime_17 upper_17_63 lower_17_1

theorem upper_45_63 : Upper (oddPrimorial 45) 63 28 :=
  upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 45 by decide)) upper_18_63

theorem lower_46_12492 : Lower (oddPrimorial 46) 12492 1766 :=
  lower_step 45 199 12492 1794 28
    (by decide) prime_45 lower_45_12492 upper_45_63

theorem upper_6_60 : Upper (oddPrimorial 6) 60 26 :=
  upper_base 60 26 wheel_upper_60

theorem upper_7_60 : Upper (oddPrimorial 7) 60 26 :=
  upper_step 6 17 60 26 0
    (by decide) prime_6 upper_6_60 lower_6_3

theorem upper_8_60 : Upper (oddPrimorial 8) 60 26 :=
  upper_step 7 19 60 26 0
    (by decide) prime_7 upper_7_60 lower_7_3

theorem upper_9_60 : Upper (oddPrimorial 9) 60 26 :=
  upper_step 8 23 60 26 0
    (by decide) prime_8 upper_8_60 lower_8_2

theorem upper_10_60 : Upper (oddPrimorial 10) 60 26 :=
  upper_step 9 29 60 26 0
    (by decide) prime_9 upper_9_60 lower_9_2

theorem lower_10_1 : Lower (oddPrimorial 10) 1 0 :=
  lower_trivial _ _

theorem upper_11_60 : Upper (oddPrimorial 11) 60 26 :=
  upper_step 10 31 60 26 0
    (by decide) prime_10 upper_10_60 lower_10_1

theorem upper_12_60 : Upper (oddPrimorial 12) 60 26 :=
  upper_step 11 37 60 26 0
    (by decide) prime_11 upper_11_60 lower_11_1

theorem upper_13_60 : Upper (oddPrimorial 13) 60 26 :=
  upper_step 12 41 60 26 0
    (by decide) prime_12 upper_12_60 lower_12_1

theorem upper_14_60 : Upper (oddPrimorial 14) 60 26 :=
  upper_step 13 43 60 26 0
    (by decide) prime_13 upper_13_60 lower_13_1

theorem upper_15_60 : Upper (oddPrimorial 15) 60 26 :=
  upper_step 14 47 60 26 0
    (by decide) prime_14 upper_14_60 lower_14_1

theorem upper_16_60 : Upper (oddPrimorial 16) 60 26 :=
  upper_step 15 53 60 26 0
    (by decide) prime_15 upper_15_60 lower_15_1

theorem upper_17_60 : Upper (oddPrimorial 17) 60 26 :=
  upper_step 16 59 60 26 0
    (by decide) prime_16 upper_16_60 lower_16_1

theorem upper_46_60 : Upper (oddPrimorial 46) 60 26 :=
  upper_divisor_mono (oddPrimorial_dvd (show 17 ≤ 46 by decide)) upper_17_60

theorem lower_47_12492 : Lower (oddPrimorial 47) 12492 1740 :=
  lower_step 46 211 12492 1766 26
    (by decide) prime_46 lower_46_12492 upper_46_60

theorem upper_6_57 : Upper (oddPrimorial 6) 57 25 :=
  upper_base 57 25 wheel_upper_57

theorem upper_7_57 : Upper (oddPrimorial 7) 57 25 :=
  upper_step 6 17 57 25 0
    (by decide) prime_6 upper_6_57 lower_6_3

theorem upper_8_57 : Upper (oddPrimorial 8) 57 25 :=
  upper_step 7 19 57 25 0
    (by decide) prime_7 upper_7_57 lower_7_3

theorem upper_9_57 : Upper (oddPrimorial 9) 57 25 :=
  upper_step 8 23 57 25 0
    (by decide) prime_8 upper_8_57 lower_8_2

theorem lower_9_1 : Lower (oddPrimorial 9) 1 0 :=
  lower_trivial _ _

theorem upper_10_57 : Upper (oddPrimorial 10) 57 25 :=
  upper_step 9 29 57 25 0
    (by decide) prime_9 upper_9_57 lower_9_1

end JacobsthalH188
