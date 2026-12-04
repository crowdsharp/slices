import H434.Sieve21


namespace JacobsthalH434
open JacobsthalFormal

theorem upper_163_90 : Upper (oddPrimorial 163) 90 38 :=
  upper_divisor_mono (oddPrimorial_dvd (show 24 ≤ 163 by decide)) upper_24_90

theorem lower_164_86553 : Lower (oddPrimorial 164) 86553 6202 :=
  lower_step 163 971 86553 6240 38
    (by decide) prime_163 lower_163_86553 upper_163_90

theorem upper_6_89 : Upper (oddPrimorial 6) 89 38 :=
  upper_base 89 38 wheel_upper_89

theorem upper_7_89 : Upper (oddPrimorial 7) 89 38 :=
  upper_step 6 17 89 38 0
    (by decide) prime_6 upper_6_89 lower_6_5

theorem upper_8_89 : Upper (oddPrimorial 8) 89 38 :=
  upper_step 7 19 89 38 0
    (by decide) prime_7 upper_7_89 lower_7_4

theorem upper_9_89 : Upper (oddPrimorial 9) 89 38 :=
  upper_step 8 23 89 38 0
    (by decide) prime_8 upper_8_89 lower_8_3

theorem upper_10_89 : Upper (oddPrimorial 10) 89 38 :=
  upper_step 9 29 89 38 0
    (by decide) prime_9 upper_9_89 lower_9_3

theorem upper_11_89 : Upper (oddPrimorial 11) 89 38 :=
  upper_step 10 31 89 38 0
    (by decide) prime_10 upper_10_89 lower_10_2

theorem upper_12_89 : Upper (oddPrimorial 12) 89 38 :=
  upper_step 11 37 89 38 0
    (by decide) prime_11 upper_11_89 lower_11_2

theorem upper_13_89 : Upper (oddPrimorial 13) 89 38 :=
  upper_step 12 41 89 38 0
    (by decide) prime_12 upper_12_89 lower_12_2

theorem upper_14_89 : Upper (oddPrimorial 14) 89 38 :=
  upper_step 13 43 89 38 0
    (by decide) prime_13 upper_13_89 lower_13_2

theorem upper_15_89 : Upper (oddPrimorial 15) 89 38 :=
  upper_step 14 47 89 38 0
    (by decide) prime_14 upper_14_89 lower_14_1

theorem upper_16_89 : Upper (oddPrimorial 16) 89 38 :=
  upper_step 15 53 89 38 0
    (by decide) prime_15 upper_15_89 lower_15_1

theorem upper_17_89 : Upper (oddPrimorial 17) 89 38 :=
  upper_step 16 59 89 38 0
    (by decide) prime_16 upper_16_89 lower_16_1

theorem upper_18_89 : Upper (oddPrimorial 18) 89 38 :=
  upper_step 17 61 89 38 0
    (by decide) prime_17 upper_17_89 lower_17_1

theorem upper_19_89 : Upper (oddPrimorial 19) 89 38 :=
  upper_step 18 67 89 38 0
    (by decide) prime_18 upper_18_89 lower_18_1

theorem upper_20_89 : Upper (oddPrimorial 20) 89 38 :=
  upper_step 19 71 89 38 0
    (by decide) prime_19 upper_19_89 lower_19_1

theorem upper_21_89 : Upper (oddPrimorial 21) 89 38 :=
  upper_step 20 73 89 38 0
    (by decide) prime_20 upper_20_89 lower_20_1

theorem upper_22_89 : Upper (oddPrimorial 22) 89 38 :=
  upper_step 21 79 89 38 0
    (by decide) prime_21 upper_21_89 lower_21_1

theorem upper_23_89 : Upper (oddPrimorial 23) 89 38 :=
  upper_step 22 83 89 38 0
    (by decide) prime_22 upper_22_89 lower_22_1

theorem upper_24_89 : Upper (oddPrimorial 24) 89 38 :=
  upper_step 23 89 89 38 0
    (by decide) prime_23 upper_23_89 lower_23_1

theorem upper_164_89 : Upper (oddPrimorial 164) 89 38 :=
  upper_divisor_mono (oddPrimorial_dvd (show 24 ≤ 164 by decide)) upper_24_89

theorem lower_165_86553 : Lower (oddPrimorial 165) 86553 6164 :=
  lower_step 164 977 86553 6202 38
    (by decide) prime_164 lower_164_86553 upper_164_89

theorem upper_165_89 : Upper (oddPrimorial 165) 89 38 :=
  upper_divisor_mono (oddPrimorial_dvd (show 24 ≤ 165 by decide)) upper_24_89

theorem lower_166_86553 : Lower (oddPrimorial 166) 86553 6126 :=
  lower_step 165 983 86553 6164 38
    (by decide) prime_165 lower_165_86553 upper_165_89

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

theorem upper_166_88 : Upper (oddPrimorial 166) 88 38 :=
  upper_divisor_mono (oddPrimorial_dvd (show 23 ≤ 166 by decide)) upper_23_88

theorem lower_167_86553 : Lower (oddPrimorial 167) 86553 6088 :=
  lower_step 166 991 86553 6126 38
    (by decide) prime_166 lower_166_86553 upper_166_88

theorem upper_6_87 : Upper (oddPrimorial 6) 87 37 :=
  upper_base 87 37 wheel_upper_87

theorem upper_7_87 : Upper (oddPrimorial 7) 87 37 :=
  upper_step 6 17 87 37 0
    (by decide) prime_6 upper_6_87 lower_6_5

theorem upper_8_87 : Upper (oddPrimorial 8) 87 37 :=
  upper_step 7 19 87 37 0
    (by decide) prime_7 upper_7_87 lower_7_4

theorem upper_9_87 : Upper (oddPrimorial 9) 87 37 :=
  upper_step 8 23 87 37 0
    (by decide) prime_8 upper_8_87 lower_8_3

theorem upper_10_87 : Upper (oddPrimorial 10) 87 37 :=
  upper_step 9 29 87 37 0
    (by decide) prime_9 upper_9_87 lower_9_3

theorem upper_11_87 : Upper (oddPrimorial 11) 87 37 :=
  upper_step 10 31 87 37 0
    (by decide) prime_10 upper_10_87 lower_10_2

theorem upper_12_87 : Upper (oddPrimorial 12) 87 37 :=
  upper_step 11 37 87 37 0
    (by decide) prime_11 upper_11_87 lower_11_2

theorem upper_13_87 : Upper (oddPrimorial 13) 87 37 :=
  upper_step 12 41 87 37 0
    (by decide) prime_12 upper_12_87 lower_12_2

theorem upper_14_87 : Upper (oddPrimorial 14) 87 37 :=
  upper_step 13 43 87 37 0
    (by decide) prime_13 upper_13_87 lower_13_2

theorem upper_15_87 : Upper (oddPrimorial 15) 87 37 :=
  upper_step 14 47 87 37 0
    (by decide) prime_14 upper_14_87 lower_14_1

theorem upper_16_87 : Upper (oddPrimorial 16) 87 37 :=
  upper_step 15 53 87 37 0
    (by decide) prime_15 upper_15_87 lower_15_1

theorem upper_17_87 : Upper (oddPrimorial 17) 87 37 :=
  upper_step 16 59 87 37 0
    (by decide) prime_16 upper_16_87 lower_16_1

theorem upper_18_87 : Upper (oddPrimorial 18) 87 37 :=
  upper_step 17 61 87 37 0
    (by decide) prime_17 upper_17_87 lower_17_1

theorem upper_19_87 : Upper (oddPrimorial 19) 87 37 :=
  upper_step 18 67 87 37 0
    (by decide) prime_18 upper_18_87 lower_18_1

theorem upper_20_87 : Upper (oddPrimorial 20) 87 37 :=
  upper_step 19 71 87 37 0
    (by decide) prime_19 upper_19_87 lower_19_1

theorem upper_21_87 : Upper (oddPrimorial 21) 87 37 :=
  upper_step 20 73 87 37 0
    (by decide) prime_20 upper_20_87 lower_20_1

theorem upper_22_87 : Upper (oddPrimorial 22) 87 37 :=
  upper_step 21 79 87 37 0
    (by decide) prime_21 upper_21_87 lower_21_1

theorem upper_23_87 : Upper (oddPrimorial 23) 87 37 :=
  upper_step 22 83 87 37 0
    (by decide) prime_22 upper_22_87 lower_22_1

theorem upper_167_87 : Upper (oddPrimorial 167) 87 37 :=
  upper_divisor_mono (oddPrimorial_dvd (show 23 ≤ 167 by decide)) upper_23_87

theorem lower_168_86553 : Lower (oddPrimorial 168) 86553 6051 :=
  lower_step 167 997 86553 6088 37
    (by decide) prime_167 lower_167_86553 upper_167_87

theorem upper_6_86 : Upper (oddPrimorial 6) 86 37 :=
  upper_base 86 37 wheel_upper_86

theorem upper_7_86 : Upper (oddPrimorial 7) 86 37 :=
  upper_step 6 17 86 37 0
    (by decide) prime_6 upper_6_86 lower_6_5

theorem upper_8_86 : Upper (oddPrimorial 8) 86 37 :=
  upper_step 7 19 86 37 0
    (by decide) prime_7 upper_7_86 lower_7_4

theorem upper_9_86 : Upper (oddPrimorial 9) 86 37 :=
  upper_step 8 23 86 37 0
    (by decide) prime_8 upper_8_86 lower_8_3

theorem lower_9_2 : Lower (oddPrimorial 9) 2 0 :=
  lower_trivial _ _

theorem upper_10_86 : Upper (oddPrimorial 10) 86 37 :=
  upper_step 9 29 86 37 0
    (by decide) prime_9 upper_9_86 lower_9_2

theorem upper_11_86 : Upper (oddPrimorial 11) 86 37 :=
  upper_step 10 31 86 37 0
    (by decide) prime_10 upper_10_86 lower_10_2

theorem upper_12_86 : Upper (oddPrimorial 12) 86 37 :=
  upper_step 11 37 86 37 0
    (by decide) prime_11 upper_11_86 lower_11_2

theorem upper_13_86 : Upper (oddPrimorial 13) 86 37 :=
  upper_step 12 41 86 37 0
    (by decide) prime_12 upper_12_86 lower_12_2

theorem upper_14_86 : Upper (oddPrimorial 14) 86 37 :=
  upper_step 13 43 86 37 0
    (by decide) prime_13 upper_13_86 lower_13_2

theorem upper_15_86 : Upper (oddPrimorial 15) 86 37 :=
  upper_step 14 47 86 37 0
    (by decide) prime_14 upper_14_86 lower_14_1

theorem upper_16_86 : Upper (oddPrimorial 16) 86 37 :=
  upper_step 15 53 86 37 0
    (by decide) prime_15 upper_15_86 lower_15_1

theorem upper_17_86 : Upper (oddPrimorial 17) 86 37 :=
  upper_step 16 59 86 37 0
    (by decide) prime_16 upper_16_86 lower_16_1

theorem upper_18_86 : Upper (oddPrimorial 18) 86 37 :=
  upper_step 17 61 86 37 0
    (by decide) prime_17 upper_17_86 lower_17_1

theorem upper_19_86 : Upper (oddPrimorial 19) 86 37 :=
  upper_step 18 67 86 37 0
    (by decide) prime_18 upper_18_86 lower_18_1

theorem upper_20_86 : Upper (oddPrimorial 20) 86 37 :=
  upper_step 19 71 86 37 0
    (by decide) prime_19 upper_19_86 lower_19_1

theorem upper_21_86 : Upper (oddPrimorial 21) 86 37 :=
  upper_step 20 73 86 37 0
    (by decide) prime_20 upper_20_86 lower_20_1

theorem upper_22_86 : Upper (oddPrimorial 22) 86 37 :=
  upper_step 21 79 86 37 0
    (by decide) prime_21 upper_21_86 lower_21_1

theorem upper_23_86 : Upper (oddPrimorial 23) 86 37 :=
  upper_step 22 83 86 37 0
    (by decide) prime_22 upper_22_86 lower_22_1

theorem upper_168_86 : Upper (oddPrimorial 168) 86 37 :=
  upper_divisor_mono (oddPrimorial_dvd (show 23 ≤ 168 by decide)) upper_23_86

theorem lower_169_86553 : Lower (oddPrimorial 169) 86553 6014 :=
  lower_step 168 1009 86553 6051 37
    (by decide) prime_168 lower_168_86553 upper_168_86

theorem upper_169_86 : Upper (oddPrimorial 169) 86 37 :=
  upper_divisor_mono (oddPrimorial_dvd (show 23 ≤ 169 by decide)) upper_23_86

theorem lower_170_86553 : Lower (oddPrimorial 170) 86553 5977 :=
  lower_step 169 1013 86553 6014 37
    (by decide) prime_169 lower_169_86553 upper_169_86

theorem upper_6_85 : Upper (oddPrimorial 6) 85 38 :=
  upper_base 85 38 wheel_upper_85

theorem upper_7_85 : Upper (oddPrimorial 7) 85 38 :=
  upper_step 6 17 85 38 0
    (by decide) prime_6 upper_6_85 lower_6_5

theorem upper_8_85 : Upper (oddPrimorial 8) 85 38 :=
  upper_step 7 19 85 38 0
    (by decide) prime_7 upper_7_85 lower_7_4

theorem upper_9_85 : Upper (oddPrimorial 9) 85 38 :=
  upper_step 8 23 85 38 0
    (by decide) prime_8 upper_8_85 lower_8_3

theorem upper_10_85 : Upper (oddPrimorial 10) 85 38 :=
  upper_step 9 29 85 38 0
    (by decide) prime_9 upper_9_85 lower_9_2

theorem upper_11_85 : Upper (oddPrimorial 11) 85 38 :=
  upper_step 10 31 85 38 0
    (by decide) prime_10 upper_10_85 lower_10_2

theorem upper_12_85 : Upper (oddPrimorial 12) 85 38 :=
  upper_step 11 37 85 38 0
    (by decide) prime_11 upper_11_85 lower_11_2

theorem upper_13_85 : Upper (oddPrimorial 13) 85 38 :=
  upper_step 12 41 85 38 0
    (by decide) prime_12 upper_12_85 lower_12_2

theorem lower_13_1 : Lower (oddPrimorial 13) 1 0 :=
  lower_trivial _ _

theorem upper_14_85 : Upper (oddPrimorial 14) 85 38 :=
  upper_step 13 43 85 38 0
    (by decide) prime_13 upper_13_85 lower_13_1

theorem upper_15_85 : Upper (oddPrimorial 15) 85 38 :=
  upper_step 14 47 85 38 0
    (by decide) prime_14 upper_14_85 lower_14_1

theorem upper_16_85 : Upper (oddPrimorial 16) 85 38 :=
  upper_step 15 53 85 38 0
    (by decide) prime_15 upper_15_85 lower_15_1

theorem upper_17_85 : Upper (oddPrimorial 17) 85 38 :=
  upper_step 16 59 85 38 0
    (by decide) prime_16 upper_16_85 lower_16_1

theorem upper_18_85 : Upper (oddPrimorial 18) 85 38 :=
  upper_step 17 61 85 38 0
    (by decide) prime_17 upper_17_85 lower_17_1

theorem upper_19_85 : Upper (oddPrimorial 19) 85 38 :=
  upper_step 18 67 85 38 0
    (by decide) prime_18 upper_18_85 lower_18_1

theorem upper_20_85 : Upper (oddPrimorial 20) 85 38 :=
  upper_step 19 71 85 38 0
    (by decide) prime_19 upper_19_85 lower_19_1

theorem upper_21_85 : Upper (oddPrimorial 21) 85 38 :=
  upper_step 20 73 85 38 0
    (by decide) prime_20 upper_20_85 lower_20_1

theorem upper_22_85 : Upper (oddPrimorial 22) 85 38 :=
  upper_step 21 79 85 38 0
    (by decide) prime_21 upper_21_85 lower_21_1

theorem upper_23_85 : Upper (oddPrimorial 23) 85 38 :=
  upper_step 22 83 85 38 0
    (by decide) prime_22 upper_22_85 lower_22_1

theorem upper_170_85 : Upper (oddPrimorial 170) 85 38 :=
  upper_divisor_mono (oddPrimorial_dvd (show 23 ≤ 170 by decide)) upper_23_85

theorem lower_171_86553 : Lower (oddPrimorial 171) 86553 5939 :=
  lower_step 170 1019 86553 5977 38
    (by decide) prime_170 lower_170_86553 upper_170_85

theorem upper_171_85 : Upper (oddPrimorial 171) 85 38 :=
  upper_divisor_mono (oddPrimorial_dvd (show 23 ≤ 171 by decide)) upper_23_85

theorem lower_172_86553 : Lower (oddPrimorial 172) 86553 5901 :=
  lower_step 171 1021 86553 5939 38
    (by decide) prime_171 lower_171_86553 upper_171_85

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

theorem upper_172_84 : Upper (oddPrimorial 172) 84 36 :=
  upper_divisor_mono (oddPrimorial_dvd (show 23 ≤ 172 by decide)) upper_23_84

theorem lower_173_86553 : Lower (oddPrimorial 173) 86553 5865 :=
  lower_step 172 1031 86553 5901 36
    (by decide) prime_172 lower_172_86553 upper_172_84

theorem upper_173_84 : Upper (oddPrimorial 173) 84 36 :=
  upper_divisor_mono (oddPrimorial_dvd (show 23 ≤ 173 by decide)) upper_23_84

theorem lower_174_86553 : Lower (oddPrimorial 174) 86553 5829 :=
  lower_step 173 1033 86553 5865 36
    (by decide) prime_173 lower_173_86553 upper_173_84

theorem upper_174_84 : Upper (oddPrimorial 174) 84 36 :=
  upper_divisor_mono (oddPrimorial_dvd (show 23 ≤ 174 by decide)) upper_23_84

theorem lower_175_86553 : Lower (oddPrimorial 175) 86553 5793 :=
  lower_step 174 1039 86553 5829 36
    (by decide) prime_174 lower_174_86553 upper_174_84

theorem upper_6_83 : Upper (oddPrimorial 6) 83 37 :=
  upper_base 83 37 wheel_upper_83

theorem upper_7_83 : Upper (oddPrimorial 7) 83 37 :=
  upper_step 6 17 83 37 0
    (by decide) prime_6 upper_6_83 lower_6_4

theorem upper_8_83 : Upper (oddPrimorial 8) 83 37 :=
  upper_step 7 19 83 37 0
    (by decide) prime_7 upper_7_83 lower_7_4

theorem upper_9_83 : Upper (oddPrimorial 9) 83 37 :=
  upper_step 8 23 83 37 0
    (by decide) prime_8 upper_8_83 lower_8_3

theorem upper_10_83 : Upper (oddPrimorial 10) 83 37 :=
  upper_step 9 29 83 37 0
    (by decide) prime_9 upper_9_83 lower_9_2

theorem upper_11_83 : Upper (oddPrimorial 11) 83 37 :=
  upper_step 10 31 83 37 0
    (by decide) prime_10 upper_10_83 lower_10_2

theorem upper_12_83 : Upper (oddPrimorial 12) 83 37 :=
  upper_step 11 37 83 37 0
    (by decide) prime_11 upper_11_83 lower_11_2

theorem upper_13_83 : Upper (oddPrimorial 13) 83 37 :=
  upper_step 12 41 83 37 0
    (by decide) prime_12 upper_12_83 lower_12_2

theorem upper_14_83 : Upper (oddPrimorial 14) 83 37 :=
  upper_step 13 43 83 37 0
    (by decide) prime_13 upper_13_83 lower_13_1

theorem upper_15_83 : Upper (oddPrimorial 15) 83 37 :=
  upper_step 14 47 83 37 0
    (by decide) prime_14 upper_14_83 lower_14_1

theorem upper_16_83 : Upper (oddPrimorial 16) 83 37 :=
  upper_step 15 53 83 37 0
    (by decide) prime_15 upper_15_83 lower_15_1

theorem upper_17_83 : Upper (oddPrimorial 17) 83 37 :=
  upper_step 16 59 83 37 0
    (by decide) prime_16 upper_16_83 lower_16_1

theorem upper_18_83 : Upper (oddPrimorial 18) 83 37 :=
  upper_step 17 61 83 37 0
    (by decide) prime_17 upper_17_83 lower_17_1

theorem upper_19_83 : Upper (oddPrimorial 19) 83 37 :=
  upper_step 18 67 83 37 0
    (by decide) prime_18 upper_18_83 lower_18_1

theorem upper_20_83 : Upper (oddPrimorial 20) 83 37 :=
  upper_step 19 71 83 37 0
    (by decide) prime_19 upper_19_83 lower_19_1

theorem upper_21_83 : Upper (oddPrimorial 21) 83 37 :=
  upper_step 20 73 83 37 0
    (by decide) prime_20 upper_20_83 lower_20_1

theorem upper_22_83 : Upper (oddPrimorial 22) 83 37 :=
  upper_step 21 79 83 37 0
    (by decide) prime_21 upper_21_83 lower_21_1

theorem upper_23_83 : Upper (oddPrimorial 23) 83 37 :=
  upper_step 22 83 83 37 0
    (by decide) prime_22 upper_22_83 lower_22_1

theorem upper_175_83 : Upper (oddPrimorial 175) 83 37 :=
  upper_divisor_mono (oddPrimorial_dvd (show 23 ≤ 175 by decide)) upper_23_83

theorem lower_176_86553 : Lower (oddPrimorial 176) 86553 5756 :=
  lower_step 175 1049 86553 5793 37
    (by decide) prime_175 lower_175_86553 upper_175_83

theorem upper_176_83 : Upper (oddPrimorial 176) 83 37 :=
  upper_divisor_mono (oddPrimorial_dvd (show 23 ≤ 176 by decide)) upper_23_83

theorem lower_177_86553 : Lower (oddPrimorial 177) 86553 5719 :=
  lower_step 176 1051 86553 5756 37
    (by decide) prime_176 lower_176_86553 upper_176_83

theorem upper_6_82 : Upper (oddPrimorial 6) 82 37 :=
  upper_base 82 37 wheel_upper_82

theorem upper_7_82 : Upper (oddPrimorial 7) 82 37 :=
  upper_step 6 17 82 37 0
    (by decide) prime_6 upper_6_82 lower_6_4

theorem upper_8_82 : Upper (oddPrimorial 8) 82 37 :=
  upper_step 7 19 82 37 0
    (by decide) prime_7 upper_7_82 lower_7_4

theorem upper_9_82 : Upper (oddPrimorial 9) 82 37 :=
  upper_step 8 23 82 37 0
    (by decide) prime_8 upper_8_82 lower_8_3

theorem upper_10_82 : Upper (oddPrimorial 10) 82 37 :=
  upper_step 9 29 82 37 0
    (by decide) prime_9 upper_9_82 lower_9_2

theorem upper_11_82 : Upper (oddPrimorial 11) 82 37 :=
  upper_step 10 31 82 37 0
    (by decide) prime_10 upper_10_82 lower_10_2

theorem upper_12_82 : Upper (oddPrimorial 12) 82 37 :=
  upper_step 11 37 82 37 0
    (by decide) prime_11 upper_11_82 lower_11_2

theorem upper_13_82 : Upper (oddPrimorial 13) 82 37 :=
  upper_step 12 41 82 37 0
    (by decide) prime_12 upper_12_82 lower_12_2

theorem upper_14_82 : Upper (oddPrimorial 14) 82 37 :=
  upper_step 13 43 82 37 0
    (by decide) prime_13 upper_13_82 lower_13_1

theorem upper_15_82 : Upper (oddPrimorial 15) 82 37 :=
  upper_step 14 47 82 37 0
    (by decide) prime_14 upper_14_82 lower_14_1

theorem upper_16_82 : Upper (oddPrimorial 16) 82 37 :=
  upper_step 15 53 82 37 0
    (by decide) prime_15 upper_15_82 lower_15_1

theorem upper_17_82 : Upper (oddPrimorial 17) 82 37 :=
  upper_step 16 59 82 37 0
    (by decide) prime_16 upper_16_82 lower_16_1

theorem upper_18_82 : Upper (oddPrimorial 18) 82 37 :=
  upper_step 17 61 82 37 0
    (by decide) prime_17 upper_17_82 lower_17_1

theorem upper_19_82 : Upper (oddPrimorial 19) 82 37 :=
  upper_step 18 67 82 37 0
    (by decide) prime_18 upper_18_82 lower_18_1

theorem upper_20_82 : Upper (oddPrimorial 20) 82 37 :=
  upper_step 19 71 82 37 0
    (by decide) prime_19 upper_19_82 lower_19_1

theorem upper_21_82 : Upper (oddPrimorial 21) 82 37 :=
  upper_step 20 73 82 37 0
    (by decide) prime_20 upper_20_82 lower_20_1

theorem upper_22_82 : Upper (oddPrimorial 22) 82 37 :=
  upper_step 21 79 82 37 0
    (by decide) prime_21 upper_21_82 lower_21_1

theorem upper_177_82 : Upper (oddPrimorial 177) 82 37 :=
  upper_divisor_mono (oddPrimorial_dvd (show 22 ≤ 177 by decide)) upper_22_82

theorem lower_178_86553 : Lower (oddPrimorial 178) 86553 5682 :=
  lower_step 177 1061 86553 5719 37
    (by decide) prime_177 lower_177_86553 upper_177_82

theorem upper_178_82 : Upper (oddPrimorial 178) 82 37 :=
  upper_divisor_mono (oddPrimorial_dvd (show 22 ≤ 178 by decide)) upper_22_82

theorem lower_179_86553 : Lower (oddPrimorial 179) 86553 5645 :=
  lower_step 178 1063 86553 5682 37
    (by decide) prime_178 lower_178_86553 upper_178_82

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

theorem upper_179_81 : Upper (oddPrimorial 179) 81 35 :=
  upper_divisor_mono (oddPrimorial_dvd (show 22 ≤ 179 by decide)) upper_22_81

theorem lower_180_86553 : Lower (oddPrimorial 180) 86553 5610 :=
  lower_step 179 1069 86553 5645 35
    (by decide) prime_179 lower_179_86553 upper_179_81

theorem upper_6_80 : Upper (oddPrimorial 6) 80 36 :=
  upper_base 80 36 wheel_upper_80

theorem upper_7_80 : Upper (oddPrimorial 7) 80 36 :=
  upper_step 6 17 80 36 0
    (by decide) prime_6 upper_6_80 lower_6_4

theorem upper_8_80 : Upper (oddPrimorial 8) 80 36 :=
  upper_step 7 19 80 36 0
    (by decide) prime_7 upper_7_80 lower_7_4

theorem upper_9_80 : Upper (oddPrimorial 9) 80 36 :=
  upper_step 8 23 80 36 0
    (by decide) prime_8 upper_8_80 lower_8_3

theorem upper_10_80 : Upper (oddPrimorial 10) 80 36 :=
  upper_step 9 29 80 36 0
    (by decide) prime_9 upper_9_80 lower_9_2

theorem upper_11_80 : Upper (oddPrimorial 11) 80 36 :=
  upper_step 10 31 80 36 0
    (by decide) prime_10 upper_10_80 lower_10_2

theorem upper_12_80 : Upper (oddPrimorial 12) 80 36 :=
  upper_step 11 37 80 36 0
    (by decide) prime_11 upper_11_80 lower_11_2

theorem upper_13_80 : Upper (oddPrimorial 13) 80 36 :=
  upper_step 12 41 80 36 0
    (by decide) prime_12 upper_12_80 lower_12_1

theorem upper_14_80 : Upper (oddPrimorial 14) 80 36 :=
  upper_step 13 43 80 36 0
    (by decide) prime_13 upper_13_80 lower_13_1

theorem upper_15_80 : Upper (oddPrimorial 15) 80 36 :=
  upper_step 14 47 80 36 0
    (by decide) prime_14 upper_14_80 lower_14_1

theorem upper_16_80 : Upper (oddPrimorial 16) 80 36 :=
  upper_step 15 53 80 36 0
    (by decide) prime_15 upper_15_80 lower_15_1

theorem upper_17_80 : Upper (oddPrimorial 17) 80 36 :=
  upper_step 16 59 80 36 0
    (by decide) prime_16 upper_16_80 lower_16_1

theorem upper_18_80 : Upper (oddPrimorial 18) 80 36 :=
  upper_step 17 61 80 36 0
    (by decide) prime_17 upper_17_80 lower_17_1

theorem upper_19_80 : Upper (oddPrimorial 19) 80 36 :=
  upper_step 18 67 80 36 0
    (by decide) prime_18 upper_18_80 lower_18_1

theorem upper_20_80 : Upper (oddPrimorial 20) 80 36 :=
  upper_step 19 71 80 36 0
    (by decide) prime_19 upper_19_80 lower_19_1

theorem upper_21_80 : Upper (oddPrimorial 21) 80 36 :=
  upper_step 20 73 80 36 0
    (by decide) prime_20 upper_20_80 lower_20_1

theorem upper_22_80 : Upper (oddPrimorial 22) 80 36 :=
  upper_step 21 79 80 36 0
    (by decide) prime_21 upper_21_80 lower_21_1

theorem upper_180_80 : Upper (oddPrimorial 180) 80 36 :=
  upper_divisor_mono (oddPrimorial_dvd (show 22 ≤ 180 by decide)) upper_22_80

theorem lower_181_86553 : Lower (oddPrimorial 181) 86553 5574 :=
  lower_step 180 1087 86553 5610 36
    (by decide) prime_180 lower_180_86553 upper_180_80

theorem upper_181_80 : Upper (oddPrimorial 181) 80 36 :=
  upper_divisor_mono (oddPrimorial_dvd (show 22 ≤ 181 by decide)) upper_22_80

theorem lower_182_86553 : Lower (oddPrimorial 182) 86553 5538 :=
  lower_step 181 1091 86553 5574 36
    (by decide) prime_181 lower_181_86553 upper_181_80

theorem upper_182_80 : Upper (oddPrimorial 182) 80 36 :=
  upper_divisor_mono (oddPrimorial_dvd (show 22 ≤ 182 by decide)) upper_22_80

theorem lower_183_86553 : Lower (oddPrimorial 183) 86553 5502 :=
  lower_step 182 1093 86553 5538 36
    (by decide) prime_182 lower_182_86553 upper_182_80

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

theorem upper_183_79 : Upper (oddPrimorial 183) 79 34 :=
  upper_divisor_mono (oddPrimorial_dvd (show 22 ≤ 183 by decide)) upper_22_79

theorem lower_184_86553 : Lower (oddPrimorial 184) 86553 5468 :=
  lower_step 183 1097 86553 5502 34
    (by decide) prime_183 lower_183_86553 upper_183_79

theorem upper_184_79 : Upper (oddPrimorial 184) 79 34 :=
  upper_divisor_mono (oddPrimorial_dvd (show 22 ≤ 184 by decide)) upper_22_79

theorem lower_185_86553 : Lower (oddPrimorial 185) 86553 5434 :=
  lower_step 184 1103 86553 5468 34
    (by decide) prime_184 lower_184_86553 upper_184_79

theorem upper_185_79 : Upper (oddPrimorial 185) 79 34 :=
  upper_divisor_mono (oddPrimorial_dvd (show 22 ≤ 185 by decide)) upper_22_79

theorem lower_186_86553 : Lower (oddPrimorial 186) 86553 5400 :=
  lower_step 185 1109 86553 5434 34
    (by decide) prime_185 lower_185_86553 upper_185_79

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

end JacobsthalH434
