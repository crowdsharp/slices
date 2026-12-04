import H434.Sieve20


namespace JacobsthalH434
open JacobsthalFormal

theorem upper_10_102 : Upper (oddPrimorial 10) 102 45 :=
  upper_step 9 29 102 45 0
    (by decide) prime_9 upper_9_102 lower_9_3

theorem upper_11_102 : Upper (oddPrimorial 11) 102 45 :=
  upper_step 10 31 102 45 0
    (by decide) prime_10 upper_10_102 lower_10_3

theorem upper_12_102 : Upper (oddPrimorial 12) 102 45 :=
  upper_step 11 37 102 45 0
    (by decide) prime_11 upper_11_102 lower_11_2

theorem upper_13_102 : Upper (oddPrimorial 13) 102 45 :=
  upper_step 12 41 102 45 0
    (by decide) prime_12 upper_12_102 lower_12_2

theorem upper_14_102 : Upper (oddPrimorial 14) 102 45 :=
  upper_step 13 43 102 45 0
    (by decide) prime_13 upper_13_102 lower_13_2

theorem upper_15_102 : Upper (oddPrimorial 15) 102 45 :=
  upper_step 14 47 102 45 0
    (by decide) prime_14 upper_14_102 lower_14_2

theorem upper_16_102 : Upper (oddPrimorial 16) 102 45 :=
  upper_step 15 53 102 45 0
    (by decide) prime_15 upper_15_102 lower_15_1

theorem upper_17_102 : Upper (oddPrimorial 17) 102 45 :=
  upper_step 16 59 102 45 0
    (by decide) prime_16 upper_16_102 lower_16_1

theorem upper_18_102 : Upper (oddPrimorial 18) 102 45 :=
  upper_step 17 61 102 45 0
    (by decide) prime_17 upper_17_102 lower_17_1

theorem upper_19_102 : Upper (oddPrimorial 19) 102 45 :=
  upper_step 18 67 102 45 0
    (by decide) prime_18 upper_18_102 lower_18_1

theorem upper_20_102 : Upper (oddPrimorial 20) 102 45 :=
  upper_step 19 71 102 45 0
    (by decide) prime_19 upper_19_102 lower_19_1

theorem upper_21_102 : Upper (oddPrimorial 21) 102 45 :=
  upper_step 20 73 102 45 0
    (by decide) prime_20 upper_20_102 lower_20_1

theorem upper_22_102 : Upper (oddPrimorial 22) 102 45 :=
  upper_step 21 79 102 45 0
    (by decide) prime_21 upper_21_102 lower_21_1

theorem upper_23_102 : Upper (oddPrimorial 23) 102 45 :=
  upper_step 22 83 102 45 0
    (by decide) prime_22 upper_22_102 lower_22_1

theorem upper_24_102 : Upper (oddPrimorial 24) 102 45 :=
  upper_step 23 89 102 45 0
    (by decide) prime_23 upper_23_102 lower_23_1

theorem upper_25_102 : Upper (oddPrimorial 25) 102 45 :=
  upper_step 24 97 102 45 0
    (by decide) prime_24 upper_24_102 lower_24_1

theorem upper_26_102 : Upper (oddPrimorial 26) 102 45 :=
  upper_step 25 101 102 45 0
    (by decide) prime_25 upper_25_102 lower_25_1

theorem upper_146_102 : Upper (oddPrimorial 146) 102 45 :=
  upper_divisor_mono (oddPrimorial_dvd (show 26 ≤ 146 by decide)) upper_26_102

theorem lower_147_86553 : Lower (oddPrimorial 147) 86553 6916 :=
  lower_step 146 853 86553 6961 45
    (by decide) prime_146 lower_146_86553 upper_146_102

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

theorem upper_147_101 : Upper (oddPrimorial 147) 101 44 :=
  upper_divisor_mono (oddPrimorial_dvd (show 26 ≤ 147 by decide)) upper_26_101

theorem lower_148_86553 : Lower (oddPrimorial 148) 86553 6872 :=
  lower_step 147 857 86553 6916 44
    (by decide) prime_147 lower_147_86553 upper_147_101

theorem upper_148_101 : Upper (oddPrimorial 148) 101 44 :=
  upper_divisor_mono (oddPrimorial_dvd (show 26 ≤ 148 by decide)) upper_26_101

theorem lower_149_86553 : Lower (oddPrimorial 149) 86553 6828 :=
  lower_step 148 859 86553 6872 44
    (by decide) prime_148 lower_148_86553 upper_148_101

theorem upper_149_101 : Upper (oddPrimorial 149) 101 44 :=
  upper_divisor_mono (oddPrimorial_dvd (show 26 ≤ 149 by decide)) upper_26_101

theorem lower_150_86553 : Lower (oddPrimorial 150) 86553 6784 :=
  lower_step 149 863 86553 6828 44
    (by decide) prime_149 lower_149_86553 upper_149_101

theorem upper_6_99 : Upper (oddPrimorial 6) 99 44 :=
  upper_base 99 44 wheel_upper_99

theorem upper_7_99 : Upper (oddPrimorial 7) 99 44 :=
  upper_step 6 17 99 44 0
    (by decide) prime_6 upper_6_99 lower_6_5

theorem upper_8_99 : Upper (oddPrimorial 8) 99 44 :=
  upper_step 7 19 99 44 0
    (by decide) prime_7 upper_7_99 lower_7_5

theorem upper_9_99 : Upper (oddPrimorial 9) 99 44 :=
  upper_step 8 23 99 44 0
    (by decide) prime_8 upper_8_99 lower_8_4

theorem upper_10_99 : Upper (oddPrimorial 10) 99 44 :=
  upper_step 9 29 99 44 0
    (by decide) prime_9 upper_9_99 lower_9_3

theorem upper_11_99 : Upper (oddPrimorial 11) 99 44 :=
  upper_step 10 31 99 44 0
    (by decide) prime_10 upper_10_99 lower_10_3

theorem upper_12_99 : Upper (oddPrimorial 12) 99 44 :=
  upper_step 11 37 99 44 0
    (by decide) prime_11 upper_11_99 lower_11_2

theorem upper_13_99 : Upper (oddPrimorial 13) 99 44 :=
  upper_step 12 41 99 44 0
    (by decide) prime_12 upper_12_99 lower_12_2

theorem upper_14_99 : Upper (oddPrimorial 14) 99 44 :=
  upper_step 13 43 99 44 0
    (by decide) prime_13 upper_13_99 lower_13_2

theorem upper_15_99 : Upper (oddPrimorial 15) 99 44 :=
  upper_step 14 47 99 44 0
    (by decide) prime_14 upper_14_99 lower_14_2

theorem upper_16_99 : Upper (oddPrimorial 16) 99 44 :=
  upper_step 15 53 99 44 0
    (by decide) prime_15 upper_15_99 lower_15_1

theorem upper_17_99 : Upper (oddPrimorial 17) 99 44 :=
  upper_step 16 59 99 44 0
    (by decide) prime_16 upper_16_99 lower_16_1

theorem upper_18_99 : Upper (oddPrimorial 18) 99 44 :=
  upper_step 17 61 99 44 0
    (by decide) prime_17 upper_17_99 lower_17_1

theorem upper_19_99 : Upper (oddPrimorial 19) 99 44 :=
  upper_step 18 67 99 44 0
    (by decide) prime_18 upper_18_99 lower_18_1

theorem upper_20_99 : Upper (oddPrimorial 20) 99 44 :=
  upper_step 19 71 99 44 0
    (by decide) prime_19 upper_19_99 lower_19_1

theorem upper_21_99 : Upper (oddPrimorial 21) 99 44 :=
  upper_step 20 73 99 44 0
    (by decide) prime_20 upper_20_99 lower_20_1

theorem upper_22_99 : Upper (oddPrimorial 22) 99 44 :=
  upper_step 21 79 99 44 0
    (by decide) prime_21 upper_21_99 lower_21_1

theorem upper_23_99 : Upper (oddPrimorial 23) 99 44 :=
  upper_step 22 83 99 44 0
    (by decide) prime_22 upper_22_99 lower_22_1

theorem upper_24_99 : Upper (oddPrimorial 24) 99 44 :=
  upper_step 23 89 99 44 0
    (by decide) prime_23 upper_23_99 lower_23_1

theorem upper_25_99 : Upper (oddPrimorial 25) 99 44 :=
  upper_step 24 97 99 44 0
    (by decide) prime_24 upper_24_99 lower_24_1

theorem upper_150_99 : Upper (oddPrimorial 150) 99 44 :=
  upper_divisor_mono (oddPrimorial_dvd (show 25 ≤ 150 by decide)) upper_25_99

theorem lower_151_86553 : Lower (oddPrimorial 151) 86553 6740 :=
  lower_step 150 877 86553 6784 44
    (by decide) prime_150 lower_150_86553 upper_150_99

theorem upper_151_99 : Upper (oddPrimorial 151) 99 44 :=
  upper_divisor_mono (oddPrimorial_dvd (show 25 ≤ 151 by decide)) upper_25_99

theorem lower_152_86553 : Lower (oddPrimorial 152) 86553 6696 :=
  lower_step 151 881 86553 6740 44
    (by decide) prime_151 lower_151_86553 upper_151_99

theorem upper_152_99 : Upper (oddPrimorial 152) 99 44 :=
  upper_divisor_mono (oddPrimorial_dvd (show 25 ≤ 152 by decide)) upper_25_99

theorem lower_153_86553 : Lower (oddPrimorial 153) 86553 6652 :=
  lower_step 152 883 86553 6696 44
    (by decide) prime_152 lower_152_86553 upper_152_99

theorem upper_6_98 : Upper (oddPrimorial 6) 98 43 :=
  upper_base 98 43 wheel_upper_98

theorem upper_7_98 : Upper (oddPrimorial 7) 98 43 :=
  upper_step 6 17 98 43 0
    (by decide) prime_6 upper_6_98 lower_6_5

theorem upper_8_98 : Upper (oddPrimorial 8) 98 43 :=
  upper_step 7 19 98 43 0
    (by decide) prime_7 upper_7_98 lower_7_5

theorem upper_9_98 : Upper (oddPrimorial 9) 98 43 :=
  upper_step 8 23 98 43 0
    (by decide) prime_8 upper_8_98 lower_8_4

theorem upper_10_98 : Upper (oddPrimorial 10) 98 43 :=
  upper_step 9 29 98 43 0
    (by decide) prime_9 upper_9_98 lower_9_3

theorem upper_11_98 : Upper (oddPrimorial 11) 98 43 :=
  upper_step 10 31 98 43 0
    (by decide) prime_10 upper_10_98 lower_10_3

theorem upper_12_98 : Upper (oddPrimorial 12) 98 43 :=
  upper_step 11 37 98 43 0
    (by decide) prime_11 upper_11_98 lower_11_2

theorem upper_13_98 : Upper (oddPrimorial 13) 98 43 :=
  upper_step 12 41 98 43 0
    (by decide) prime_12 upper_12_98 lower_12_2

theorem upper_14_98 : Upper (oddPrimorial 14) 98 43 :=
  upper_step 13 43 98 43 0
    (by decide) prime_13 upper_13_98 lower_13_2

theorem upper_15_98 : Upper (oddPrimorial 15) 98 43 :=
  upper_step 14 47 98 43 0
    (by decide) prime_14 upper_14_98 lower_14_2

theorem upper_16_98 : Upper (oddPrimorial 16) 98 43 :=
  upper_step 15 53 98 43 0
    (by decide) prime_15 upper_15_98 lower_15_1

theorem upper_17_98 : Upper (oddPrimorial 17) 98 43 :=
  upper_step 16 59 98 43 0
    (by decide) prime_16 upper_16_98 lower_16_1

theorem upper_18_98 : Upper (oddPrimorial 18) 98 43 :=
  upper_step 17 61 98 43 0
    (by decide) prime_17 upper_17_98 lower_17_1

theorem upper_19_98 : Upper (oddPrimorial 19) 98 43 :=
  upper_step 18 67 98 43 0
    (by decide) prime_18 upper_18_98 lower_18_1

theorem upper_20_98 : Upper (oddPrimorial 20) 98 43 :=
  upper_step 19 71 98 43 0
    (by decide) prime_19 upper_19_98 lower_19_1

theorem upper_21_98 : Upper (oddPrimorial 21) 98 43 :=
  upper_step 20 73 98 43 0
    (by decide) prime_20 upper_20_98 lower_20_1

theorem upper_22_98 : Upper (oddPrimorial 22) 98 43 :=
  upper_step 21 79 98 43 0
    (by decide) prime_21 upper_21_98 lower_21_1

theorem upper_23_98 : Upper (oddPrimorial 23) 98 43 :=
  upper_step 22 83 98 43 0
    (by decide) prime_22 upper_22_98 lower_22_1

theorem upper_24_98 : Upper (oddPrimorial 24) 98 43 :=
  upper_step 23 89 98 43 0
    (by decide) prime_23 upper_23_98 lower_23_1

theorem upper_25_98 : Upper (oddPrimorial 25) 98 43 :=
  upper_step 24 97 98 43 0
    (by decide) prime_24 upper_24_98 lower_24_1

theorem upper_153_98 : Upper (oddPrimorial 153) 98 43 :=
  upper_divisor_mono (oddPrimorial_dvd (show 25 ≤ 153 by decide)) upper_25_98

theorem lower_154_86553 : Lower (oddPrimorial 154) 86553 6609 :=
  lower_step 153 887 86553 6652 43
    (by decide) prime_153 lower_153_86553 upper_153_98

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

theorem upper_154_96 : Upper (oddPrimorial 154) 96 42 :=
  upper_divisor_mono (oddPrimorial_dvd (show 24 ≤ 154 by decide)) upper_24_96

theorem lower_155_86553 : Lower (oddPrimorial 155) 86553 6567 :=
  lower_step 154 907 86553 6609 42
    (by decide) prime_154 lower_154_86553 upper_154_96

theorem upper_155_96 : Upper (oddPrimorial 155) 96 42 :=
  upper_divisor_mono (oddPrimorial_dvd (show 24 ≤ 155 by decide)) upper_24_96

theorem lower_156_86553 : Lower (oddPrimorial 156) 86553 6525 :=
  lower_step 155 911 86553 6567 42
    (by decide) prime_155 lower_155_86553 upper_155_96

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

theorem upper_156_95 : Upper (oddPrimorial 156) 95 42 :=
  upper_divisor_mono (oddPrimorial_dvd (show 24 ≤ 156 by decide)) upper_24_95

theorem lower_157_86553 : Lower (oddPrimorial 157) 86553 6483 :=
  lower_step 156 919 86553 6525 42
    (by decide) prime_156 lower_156_86553 upper_156_95

theorem upper_6_94 : Upper (oddPrimorial 6) 94 42 :=
  upper_base 94 42 wheel_upper_94

theorem upper_7_94 : Upper (oddPrimorial 7) 94 42 :=
  upper_step 6 17 94 42 0
    (by decide) prime_6 upper_6_94 lower_6_5

theorem lower_7_4 : Lower (oddPrimorial 7) 4 0 :=
  lower_trivial _ _

theorem upper_8_94 : Upper (oddPrimorial 8) 94 42 :=
  upper_step 7 19 94 42 0
    (by decide) prime_7 upper_7_94 lower_7_4

theorem upper_9_94 : Upper (oddPrimorial 9) 94 42 :=
  upper_step 8 23 94 42 0
    (by decide) prime_8 upper_8_94 lower_8_4

theorem upper_10_94 : Upper (oddPrimorial 10) 94 42 :=
  upper_step 9 29 94 42 0
    (by decide) prime_9 upper_9_94 lower_9_3

theorem upper_11_94 : Upper (oddPrimorial 11) 94 42 :=
  upper_step 10 31 94 42 0
    (by decide) prime_10 upper_10_94 lower_10_3

theorem upper_12_94 : Upper (oddPrimorial 12) 94 42 :=
  upper_step 11 37 94 42 0
    (by decide) prime_11 upper_11_94 lower_11_2

theorem upper_13_94 : Upper (oddPrimorial 13) 94 42 :=
  upper_step 12 41 94 42 0
    (by decide) prime_12 upper_12_94 lower_12_2

theorem upper_14_94 : Upper (oddPrimorial 14) 94 42 :=
  upper_step 13 43 94 42 0
    (by decide) prime_13 upper_13_94 lower_13_2

theorem upper_15_94 : Upper (oddPrimorial 15) 94 42 :=
  upper_step 14 47 94 42 0
    (by decide) prime_14 upper_14_94 lower_14_2

theorem upper_16_94 : Upper (oddPrimorial 16) 94 42 :=
  upper_step 15 53 94 42 0
    (by decide) prime_15 upper_15_94 lower_15_1

theorem upper_17_94 : Upper (oddPrimorial 17) 94 42 :=
  upper_step 16 59 94 42 0
    (by decide) prime_16 upper_16_94 lower_16_1

theorem upper_18_94 : Upper (oddPrimorial 18) 94 42 :=
  upper_step 17 61 94 42 0
    (by decide) prime_17 upper_17_94 lower_17_1

theorem upper_19_94 : Upper (oddPrimorial 19) 94 42 :=
  upper_step 18 67 94 42 0
    (by decide) prime_18 upper_18_94 lower_18_1

theorem upper_20_94 : Upper (oddPrimorial 20) 94 42 :=
  upper_step 19 71 94 42 0
    (by decide) prime_19 upper_19_94 lower_19_1

theorem upper_21_94 : Upper (oddPrimorial 21) 94 42 :=
  upper_step 20 73 94 42 0
    (by decide) prime_20 upper_20_94 lower_20_1

theorem upper_22_94 : Upper (oddPrimorial 22) 94 42 :=
  upper_step 21 79 94 42 0
    (by decide) prime_21 upper_21_94 lower_21_1

theorem upper_23_94 : Upper (oddPrimorial 23) 94 42 :=
  upper_step 22 83 94 42 0
    (by decide) prime_22 upper_22_94 lower_22_1

theorem upper_24_94 : Upper (oddPrimorial 24) 94 42 :=
  upper_step 23 89 94 42 0
    (by decide) prime_23 upper_23_94 lower_23_1

theorem upper_157_94 : Upper (oddPrimorial 157) 94 42 :=
  upper_divisor_mono (oddPrimorial_dvd (show 24 ≤ 157 by decide)) upper_24_94

theorem lower_158_86553 : Lower (oddPrimorial 158) 86553 6441 :=
  lower_step 157 929 86553 6483 42
    (by decide) prime_157 lower_157_86553 upper_157_94

theorem upper_6_93 : Upper (oddPrimorial 6) 93 41 :=
  upper_base 93 41 wheel_upper_93

theorem upper_7_93 : Upper (oddPrimorial 7) 93 41 :=
  upper_step 6 17 93 41 0
    (by decide) prime_6 upper_6_93 lower_6_5

theorem upper_8_93 : Upper (oddPrimorial 8) 93 41 :=
  upper_step 7 19 93 41 0
    (by decide) prime_7 upper_7_93 lower_7_4

theorem upper_9_93 : Upper (oddPrimorial 9) 93 41 :=
  upper_step 8 23 93 41 0
    (by decide) prime_8 upper_8_93 lower_8_4

theorem upper_10_93 : Upper (oddPrimorial 10) 93 41 :=
  upper_step 9 29 93 41 0
    (by decide) prime_9 upper_9_93 lower_9_3

theorem upper_11_93 : Upper (oddPrimorial 11) 93 41 :=
  upper_step 10 31 93 41 0
    (by decide) prime_10 upper_10_93 lower_10_3

theorem upper_12_93 : Upper (oddPrimorial 12) 93 41 :=
  upper_step 11 37 93 41 0
    (by decide) prime_11 upper_11_93 lower_11_2

theorem upper_13_93 : Upper (oddPrimorial 13) 93 41 :=
  upper_step 12 41 93 41 0
    (by decide) prime_12 upper_12_93 lower_12_2

theorem upper_14_93 : Upper (oddPrimorial 14) 93 41 :=
  upper_step 13 43 93 41 0
    (by decide) prime_13 upper_13_93 lower_13_2

theorem lower_14_1 : Lower (oddPrimorial 14) 1 0 :=
  lower_trivial _ _

theorem upper_15_93 : Upper (oddPrimorial 15) 93 41 :=
  upper_step 14 47 93 41 0
    (by decide) prime_14 upper_14_93 lower_14_1

theorem upper_16_93 : Upper (oddPrimorial 16) 93 41 :=
  upper_step 15 53 93 41 0
    (by decide) prime_15 upper_15_93 lower_15_1

theorem upper_17_93 : Upper (oddPrimorial 17) 93 41 :=
  upper_step 16 59 93 41 0
    (by decide) prime_16 upper_16_93 lower_16_1

theorem upper_18_93 : Upper (oddPrimorial 18) 93 41 :=
  upper_step 17 61 93 41 0
    (by decide) prime_17 upper_17_93 lower_17_1

theorem upper_19_93 : Upper (oddPrimorial 19) 93 41 :=
  upper_step 18 67 93 41 0
    (by decide) prime_18 upper_18_93 lower_18_1

theorem upper_20_93 : Upper (oddPrimorial 20) 93 41 :=
  upper_step 19 71 93 41 0
    (by decide) prime_19 upper_19_93 lower_19_1

theorem upper_21_93 : Upper (oddPrimorial 21) 93 41 :=
  upper_step 20 73 93 41 0
    (by decide) prime_20 upper_20_93 lower_20_1

theorem upper_22_93 : Upper (oddPrimorial 22) 93 41 :=
  upper_step 21 79 93 41 0
    (by decide) prime_21 upper_21_93 lower_21_1

theorem upper_23_93 : Upper (oddPrimorial 23) 93 41 :=
  upper_step 22 83 93 41 0
    (by decide) prime_22 upper_22_93 lower_22_1

theorem upper_24_93 : Upper (oddPrimorial 24) 93 41 :=
  upper_step 23 89 93 41 0
    (by decide) prime_23 upper_23_93 lower_23_1

theorem upper_158_93 : Upper (oddPrimorial 158) 93 41 :=
  upper_divisor_mono (oddPrimorial_dvd (show 24 ≤ 158 by decide)) upper_24_93

theorem lower_159_86553 : Lower (oddPrimorial 159) 86553 6400 :=
  lower_step 158 937 86553 6441 41
    (by decide) prime_158 lower_158_86553 upper_158_93

theorem upper_6_92 : Upper (oddPrimorial 6) 92 41 :=
  upper_base 92 41 wheel_upper_92

theorem upper_7_92 : Upper (oddPrimorial 7) 92 41 :=
  upper_step 6 17 92 41 0
    (by decide) prime_6 upper_6_92 lower_6_5

theorem upper_8_92 : Upper (oddPrimorial 8) 92 41 :=
  upper_step 7 19 92 41 0
    (by decide) prime_7 upper_7_92 lower_7_4

theorem upper_9_92 : Upper (oddPrimorial 9) 92 41 :=
  upper_step 8 23 92 41 0
    (by decide) prime_8 upper_8_92 lower_8_4

theorem upper_10_92 : Upper (oddPrimorial 10) 92 41 :=
  upper_step 9 29 92 41 0
    (by decide) prime_9 upper_9_92 lower_9_3

theorem lower_10_2 : Lower (oddPrimorial 10) 2 0 :=
  lower_trivial _ _

theorem upper_11_92 : Upper (oddPrimorial 11) 92 41 :=
  upper_step 10 31 92 41 0
    (by decide) prime_10 upper_10_92 lower_10_2

theorem upper_12_92 : Upper (oddPrimorial 12) 92 41 :=
  upper_step 11 37 92 41 0
    (by decide) prime_11 upper_11_92 lower_11_2

theorem upper_13_92 : Upper (oddPrimorial 13) 92 41 :=
  upper_step 12 41 92 41 0
    (by decide) prime_12 upper_12_92 lower_12_2

theorem upper_14_92 : Upper (oddPrimorial 14) 92 41 :=
  upper_step 13 43 92 41 0
    (by decide) prime_13 upper_13_92 lower_13_2

theorem upper_15_92 : Upper (oddPrimorial 15) 92 41 :=
  upper_step 14 47 92 41 0
    (by decide) prime_14 upper_14_92 lower_14_1

theorem upper_16_92 : Upper (oddPrimorial 16) 92 41 :=
  upper_step 15 53 92 41 0
    (by decide) prime_15 upper_15_92 lower_15_1

theorem upper_17_92 : Upper (oddPrimorial 17) 92 41 :=
  upper_step 16 59 92 41 0
    (by decide) prime_16 upper_16_92 lower_16_1

theorem upper_18_92 : Upper (oddPrimorial 18) 92 41 :=
  upper_step 17 61 92 41 0
    (by decide) prime_17 upper_17_92 lower_17_1

theorem upper_19_92 : Upper (oddPrimorial 19) 92 41 :=
  upper_step 18 67 92 41 0
    (by decide) prime_18 upper_18_92 lower_18_1

theorem upper_20_92 : Upper (oddPrimorial 20) 92 41 :=
  upper_step 19 71 92 41 0
    (by decide) prime_19 upper_19_92 lower_19_1

theorem upper_21_92 : Upper (oddPrimorial 21) 92 41 :=
  upper_step 20 73 92 41 0
    (by decide) prime_20 upper_20_92 lower_20_1

theorem upper_22_92 : Upper (oddPrimorial 22) 92 41 :=
  upper_step 21 79 92 41 0
    (by decide) prime_21 upper_21_92 lower_21_1

theorem upper_23_92 : Upper (oddPrimorial 23) 92 41 :=
  upper_step 22 83 92 41 0
    (by decide) prime_22 upper_22_92 lower_22_1

theorem upper_24_92 : Upper (oddPrimorial 24) 92 41 :=
  upper_step 23 89 92 41 0
    (by decide) prime_23 upper_23_92 lower_23_1

theorem upper_159_92 : Upper (oddPrimorial 159) 92 41 :=
  upper_divisor_mono (oddPrimorial_dvd (show 24 ≤ 159 by decide)) upper_24_92

theorem lower_160_86553 : Lower (oddPrimorial 160) 86553 6359 :=
  lower_step 159 941 86553 6400 41
    (by decide) prime_159 lower_159_86553 upper_159_92

theorem upper_160_92 : Upper (oddPrimorial 160) 92 41 :=
  upper_divisor_mono (oddPrimorial_dvd (show 24 ≤ 160 by decide)) upper_24_92

theorem lower_161_86553 : Lower (oddPrimorial 161) 86553 6318 :=
  lower_step 160 947 86553 6359 41
    (by decide) prime_160 lower_160_86553 upper_160_92

theorem upper_6_91 : Upper (oddPrimorial 6) 91 40 :=
  upper_base 91 40 wheel_upper_91

theorem upper_7_91 : Upper (oddPrimorial 7) 91 40 :=
  upper_step 6 17 91 40 0
    (by decide) prime_6 upper_6_91 lower_6_5

theorem upper_8_91 : Upper (oddPrimorial 8) 91 40 :=
  upper_step 7 19 91 40 0
    (by decide) prime_7 upper_7_91 lower_7_4

theorem lower_8_3 : Lower (oddPrimorial 8) 3 0 :=
  lower_trivial _ _

theorem upper_9_91 : Upper (oddPrimorial 9) 91 40 :=
  upper_step 8 23 91 40 0
    (by decide) prime_8 upper_8_91 lower_8_3

theorem upper_10_91 : Upper (oddPrimorial 10) 91 40 :=
  upper_step 9 29 91 40 0
    (by decide) prime_9 upper_9_91 lower_9_3

theorem upper_11_91 : Upper (oddPrimorial 11) 91 40 :=
  upper_step 10 31 91 40 0
    (by decide) prime_10 upper_10_91 lower_10_2

theorem upper_12_91 : Upper (oddPrimorial 12) 91 40 :=
  upper_step 11 37 91 40 0
    (by decide) prime_11 upper_11_91 lower_11_2

theorem upper_13_91 : Upper (oddPrimorial 13) 91 40 :=
  upper_step 12 41 91 40 0
    (by decide) prime_12 upper_12_91 lower_12_2

theorem upper_14_91 : Upper (oddPrimorial 14) 91 40 :=
  upper_step 13 43 91 40 0
    (by decide) prime_13 upper_13_91 lower_13_2

theorem upper_15_91 : Upper (oddPrimorial 15) 91 40 :=
  upper_step 14 47 91 40 0
    (by decide) prime_14 upper_14_91 lower_14_1

theorem upper_16_91 : Upper (oddPrimorial 16) 91 40 :=
  upper_step 15 53 91 40 0
    (by decide) prime_15 upper_15_91 lower_15_1

theorem upper_17_91 : Upper (oddPrimorial 17) 91 40 :=
  upper_step 16 59 91 40 0
    (by decide) prime_16 upper_16_91 lower_16_1

theorem upper_18_91 : Upper (oddPrimorial 18) 91 40 :=
  upper_step 17 61 91 40 0
    (by decide) prime_17 upper_17_91 lower_17_1

theorem upper_19_91 : Upper (oddPrimorial 19) 91 40 :=
  upper_step 18 67 91 40 0
    (by decide) prime_18 upper_18_91 lower_18_1

theorem upper_20_91 : Upper (oddPrimorial 20) 91 40 :=
  upper_step 19 71 91 40 0
    (by decide) prime_19 upper_19_91 lower_19_1

theorem upper_21_91 : Upper (oddPrimorial 21) 91 40 :=
  upper_step 20 73 91 40 0
    (by decide) prime_20 upper_20_91 lower_20_1

theorem upper_22_91 : Upper (oddPrimorial 22) 91 40 :=
  upper_step 21 79 91 40 0
    (by decide) prime_21 upper_21_91 lower_21_1

theorem upper_23_91 : Upper (oddPrimorial 23) 91 40 :=
  upper_step 22 83 91 40 0
    (by decide) prime_22 upper_22_91 lower_22_1

theorem upper_24_91 : Upper (oddPrimorial 24) 91 40 :=
  upper_step 23 89 91 40 0
    (by decide) prime_23 upper_23_91 lower_23_1

theorem upper_161_91 : Upper (oddPrimorial 161) 91 40 :=
  upper_divisor_mono (oddPrimorial_dvd (show 24 ≤ 161 by decide)) upper_24_91

theorem lower_162_86553 : Lower (oddPrimorial 162) 86553 6278 :=
  lower_step 161 953 86553 6318 40
    (by decide) prime_161 lower_161_86553 upper_161_91

theorem upper_6_90 : Upper (oddPrimorial 6) 90 38 :=
  upper_base 90 38 wheel_upper_90

theorem upper_7_90 : Upper (oddPrimorial 7) 90 38 :=
  upper_step 6 17 90 38 0
    (by decide) prime_6 upper_6_90 lower_6_5

theorem upper_8_90 : Upper (oddPrimorial 8) 90 38 :=
  upper_step 7 19 90 38 0
    (by decide) prime_7 upper_7_90 lower_7_4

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

theorem upper_162_90 : Upper (oddPrimorial 162) 90 38 :=
  upper_divisor_mono (oddPrimorial_dvd (show 24 ≤ 162 by decide)) upper_24_90

theorem lower_163_86553 : Lower (oddPrimorial 163) 86553 6240 :=
  lower_step 162 967 86553 6278 38
    (by decide) prime_162 lower_162_86553 upper_162_90

end JacobsthalH434
