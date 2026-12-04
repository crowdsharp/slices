import H434.Sieve22


namespace JacobsthalH434
open JacobsthalFormal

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

theorem upper_186_78 : Upper (oddPrimorial 186) 78 33 :=
  upper_divisor_mono (oddPrimorial_dvd (show 21 ≤ 186 by decide)) upper_21_78

theorem lower_187_86553 : Lower (oddPrimorial 187) 86553 5367 :=
  lower_step 186 1117 86553 5400 33
    (by decide) prime_186 lower_186_86553 upper_186_78

theorem upper_187_78 : Upper (oddPrimorial 187) 78 33 :=
  upper_divisor_mono (oddPrimorial_dvd (show 21 ≤ 187 by decide)) upper_21_78

theorem lower_188_86553 : Lower (oddPrimorial 188) 86553 5334 :=
  lower_step 187 1123 86553 5367 33
    (by decide) prime_187 lower_187_86553 upper_187_78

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

theorem upper_188_77 : Upper (oddPrimorial 188) 77 33 :=
  upper_divisor_mono (oddPrimorial_dvd (show 21 ≤ 188 by decide)) upper_21_77

theorem lower_189_86553 : Lower (oddPrimorial 189) 86553 5301 :=
  lower_step 188 1129 86553 5334 33
    (by decide) prime_188 lower_188_86553 upper_188_77

theorem upper_6_76 : Upper (oddPrimorial 6) 76 34 :=
  upper_base 76 34 wheel_upper_76

theorem upper_7_76 : Upper (oddPrimorial 7) 76 34 :=
  upper_step 6 17 76 34 0
    (by decide) prime_6 upper_6_76 lower_6_4

theorem upper_8_76 : Upper (oddPrimorial 8) 76 34 :=
  upper_step 7 19 76 34 0
    (by decide) prime_7 upper_7_76 lower_7_4

theorem upper_9_76 : Upper (oddPrimorial 9) 76 34 :=
  upper_step 8 23 76 34 0
    (by decide) prime_8 upper_8_76 lower_8_3

theorem upper_10_76 : Upper (oddPrimorial 10) 76 34 :=
  upper_step 9 29 76 34 0
    (by decide) prime_9 upper_9_76 lower_9_2

theorem upper_11_76 : Upper (oddPrimorial 11) 76 34 :=
  upper_step 10 31 76 34 0
    (by decide) prime_10 upper_10_76 lower_10_2

theorem upper_12_76 : Upper (oddPrimorial 12) 76 34 :=
  upper_step 11 37 76 34 0
    (by decide) prime_11 upper_11_76 lower_11_2

theorem upper_13_76 : Upper (oddPrimorial 13) 76 34 :=
  upper_step 12 41 76 34 0
    (by decide) prime_12 upper_12_76 lower_12_1

theorem upper_14_76 : Upper (oddPrimorial 14) 76 34 :=
  upper_step 13 43 76 34 0
    (by decide) prime_13 upper_13_76 lower_13_1

theorem upper_15_76 : Upper (oddPrimorial 15) 76 34 :=
  upper_step 14 47 76 34 0
    (by decide) prime_14 upper_14_76 lower_14_1

theorem upper_16_76 : Upper (oddPrimorial 16) 76 34 :=
  upper_step 15 53 76 34 0
    (by decide) prime_15 upper_15_76 lower_15_1

theorem upper_17_76 : Upper (oddPrimorial 17) 76 34 :=
  upper_step 16 59 76 34 0
    (by decide) prime_16 upper_16_76 lower_16_1

theorem upper_18_76 : Upper (oddPrimorial 18) 76 34 :=
  upper_step 17 61 76 34 0
    (by decide) prime_17 upper_17_76 lower_17_1

theorem upper_19_76 : Upper (oddPrimorial 19) 76 34 :=
  upper_step 18 67 76 34 0
    (by decide) prime_18 upper_18_76 lower_18_1

theorem upper_20_76 : Upper (oddPrimorial 20) 76 34 :=
  upper_step 19 71 76 34 0
    (by decide) prime_19 upper_19_76 lower_19_1

theorem upper_21_76 : Upper (oddPrimorial 21) 76 34 :=
  upper_step 20 73 76 34 0
    (by decide) prime_20 upper_20_76 lower_20_1

theorem upper_189_76 : Upper (oddPrimorial 189) 76 34 :=
  upper_divisor_mono (oddPrimorial_dvd (show 21 ≤ 189 by decide)) upper_21_76

theorem lower_190_86553 : Lower (oddPrimorial 190) 86553 5267 :=
  lower_step 189 1151 86553 5301 34
    (by decide) prime_189 lower_189_86553 upper_189_76

theorem upper_190_76 : Upper (oddPrimorial 190) 76 34 :=
  upper_divisor_mono (oddPrimorial_dvd (show 21 ≤ 190 by decide)) upper_21_76

theorem lower_191_86553 : Lower (oddPrimorial 191) 86553 5233 :=
  lower_step 190 1153 86553 5267 34
    (by decide) prime_190 lower_190_86553 upper_190_76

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

theorem upper_191_75 : Upper (oddPrimorial 191) 75 32 :=
  upper_divisor_mono (oddPrimorial_dvd (show 21 ≤ 191 by decide)) upper_21_75

theorem lower_192_86553 : Lower (oddPrimorial 192) 86553 5201 :=
  lower_step 191 1163 86553 5233 32
    (by decide) prime_191 lower_191_86553 upper_191_75

theorem upper_6_74 : Upper (oddPrimorial 6) 74 32 :=
  upper_base 74 32 wheel_upper_74

theorem upper_7_74 : Upper (oddPrimorial 7) 74 32 :=
  upper_step 6 17 74 32 0
    (by decide) prime_6 upper_6_74 lower_6_4

theorem upper_8_74 : Upper (oddPrimorial 8) 74 32 :=
  upper_step 7 19 74 32 0
    (by decide) prime_7 upper_7_74 lower_7_3

theorem upper_9_74 : Upper (oddPrimorial 9) 74 32 :=
  upper_step 8 23 74 32 0
    (by decide) prime_8 upper_8_74 lower_8_3

theorem upper_10_74 : Upper (oddPrimorial 10) 74 32 :=
  upper_step 9 29 74 32 0
    (by decide) prime_9 upper_9_74 lower_9_2

theorem upper_11_74 : Upper (oddPrimorial 11) 74 32 :=
  upper_step 10 31 74 32 0
    (by decide) prime_10 upper_10_74 lower_10_2

theorem upper_12_74 : Upper (oddPrimorial 12) 74 32 :=
  upper_step 11 37 74 32 0
    (by decide) prime_11 upper_11_74 lower_11_2

theorem upper_13_74 : Upper (oddPrimorial 13) 74 32 :=
  upper_step 12 41 74 32 0
    (by decide) prime_12 upper_12_74 lower_12_1

theorem upper_14_74 : Upper (oddPrimorial 14) 74 32 :=
  upper_step 13 43 74 32 0
    (by decide) prime_13 upper_13_74 lower_13_1

theorem upper_15_74 : Upper (oddPrimorial 15) 74 32 :=
  upper_step 14 47 74 32 0
    (by decide) prime_14 upper_14_74 lower_14_1

theorem upper_16_74 : Upper (oddPrimorial 16) 74 32 :=
  upper_step 15 53 74 32 0
    (by decide) prime_15 upper_15_74 lower_15_1

theorem upper_17_74 : Upper (oddPrimorial 17) 74 32 :=
  upper_step 16 59 74 32 0
    (by decide) prime_16 upper_16_74 lower_16_1

theorem upper_18_74 : Upper (oddPrimorial 18) 74 32 :=
  upper_step 17 61 74 32 0
    (by decide) prime_17 upper_17_74 lower_17_1

theorem upper_19_74 : Upper (oddPrimorial 19) 74 32 :=
  upper_step 18 67 74 32 0
    (by decide) prime_18 upper_18_74 lower_18_1

theorem upper_20_74 : Upper (oddPrimorial 20) 74 32 :=
  upper_step 19 71 74 32 0
    (by decide) prime_19 upper_19_74 lower_19_1

theorem upper_21_74 : Upper (oddPrimorial 21) 74 32 :=
  upper_step 20 73 74 32 0
    (by decide) prime_20 upper_20_74 lower_20_1

theorem upper_192_74 : Upper (oddPrimorial 192) 74 32 :=
  upper_divisor_mono (oddPrimorial_dvd (show 21 ≤ 192 by decide)) upper_21_74

theorem lower_193_86553 : Lower (oddPrimorial 193) 86553 5169 :=
  lower_step 192 1171 86553 5201 32
    (by decide) prime_192 lower_192_86553 upper_192_74

theorem upper_193_74 : Upper (oddPrimorial 193) 74 32 :=
  upper_divisor_mono (oddPrimorial_dvd (show 21 ≤ 193 by decide)) upper_21_74

theorem lower_194_86553 : Lower (oddPrimorial 194) 86553 5137 :=
  lower_step 193 1181 86553 5169 32
    (by decide) prime_193 lower_193_86553 upper_193_74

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

theorem upper_194_73 : Upper (oddPrimorial 194) 73 31 :=
  upper_divisor_mono (oddPrimorial_dvd (show 21 ≤ 194 by decide)) upper_21_73

theorem lower_195_86553 : Lower (oddPrimorial 195) 86553 5106 :=
  lower_step 194 1187 86553 5137 31
    (by decide) prime_194 lower_194_86553 upper_194_73

theorem upper_195_73 : Upper (oddPrimorial 195) 73 31 :=
  upper_divisor_mono (oddPrimorial_dvd (show 21 ≤ 195 by decide)) upper_21_73

theorem lower_196_86553 : Lower (oddPrimorial 196) 86553 5075 :=
  lower_step 195 1193 86553 5106 31
    (by decide) prime_195 lower_195_86553 upper_195_73

theorem upper_196_73 : Upper (oddPrimorial 196) 73 31 :=
  upper_divisor_mono (oddPrimorial_dvd (show 21 ≤ 196 by decide)) upper_21_73

theorem lower_197_86553 : Lower (oddPrimorial 197) 86553 5044 :=
  lower_step 196 1201 86553 5075 31
    (by decide) prime_196 lower_196_86553 upper_196_73

theorem upper_6_72 : Upper (oddPrimorial 6) 72 32 :=
  upper_base 72 32 wheel_upper_72

theorem upper_7_72 : Upper (oddPrimorial 7) 72 32 :=
  upper_step 6 17 72 32 0
    (by decide) prime_6 upper_6_72 lower_6_4

theorem upper_8_72 : Upper (oddPrimorial 8) 72 32 :=
  upper_step 7 19 72 32 0
    (by decide) prime_7 upper_7_72 lower_7_3

theorem upper_9_72 : Upper (oddPrimorial 9) 72 32 :=
  upper_step 8 23 72 32 0
    (by decide) prime_8 upper_8_72 lower_8_3

theorem upper_10_72 : Upper (oddPrimorial 10) 72 32 :=
  upper_step 9 29 72 32 0
    (by decide) prime_9 upper_9_72 lower_9_2

theorem upper_11_72 : Upper (oddPrimorial 11) 72 32 :=
  upper_step 10 31 72 32 0
    (by decide) prime_10 upper_10_72 lower_10_2

theorem upper_12_72 : Upper (oddPrimorial 12) 72 32 :=
  upper_step 11 37 72 32 0
    (by decide) prime_11 upper_11_72 lower_11_1

theorem upper_13_72 : Upper (oddPrimorial 13) 72 32 :=
  upper_step 12 41 72 32 0
    (by decide) prime_12 upper_12_72 lower_12_1

theorem upper_14_72 : Upper (oddPrimorial 14) 72 32 :=
  upper_step 13 43 72 32 0
    (by decide) prime_13 upper_13_72 lower_13_1

theorem upper_15_72 : Upper (oddPrimorial 15) 72 32 :=
  upper_step 14 47 72 32 0
    (by decide) prime_14 upper_14_72 lower_14_1

theorem upper_16_72 : Upper (oddPrimorial 16) 72 32 :=
  upper_step 15 53 72 32 0
    (by decide) prime_15 upper_15_72 lower_15_1

theorem upper_17_72 : Upper (oddPrimorial 17) 72 32 :=
  upper_step 16 59 72 32 0
    (by decide) prime_16 upper_16_72 lower_16_1

theorem upper_18_72 : Upper (oddPrimorial 18) 72 32 :=
  upper_step 17 61 72 32 0
    (by decide) prime_17 upper_17_72 lower_17_1

theorem upper_19_72 : Upper (oddPrimorial 19) 72 32 :=
  upper_step 18 67 72 32 0
    (by decide) prime_18 upper_18_72 lower_18_1

theorem upper_20_72 : Upper (oddPrimorial 20) 72 32 :=
  upper_step 19 71 72 32 0
    (by decide) prime_19 upper_19_72 lower_19_1

theorem upper_197_72 : Upper (oddPrimorial 197) 72 32 :=
  upper_divisor_mono (oddPrimorial_dvd (show 20 ≤ 197 by decide)) upper_20_72

theorem lower_198_86553 : Lower (oddPrimorial 198) 86553 5012 :=
  lower_step 197 1213 86553 5044 32
    (by decide) prime_197 lower_197_86553 upper_197_72

theorem upper_198_72 : Upper (oddPrimorial 198) 72 32 :=
  upper_divisor_mono (oddPrimorial_dvd (show 20 ≤ 198 by decide)) upper_20_72

theorem lower_199_86553 : Lower (oddPrimorial 199) 86553 4980 :=
  lower_step 198 1217 86553 5012 32
    (by decide) prime_198 lower_198_86553 upper_198_72

theorem upper_6_71 : Upper (oddPrimorial 6) 71 32 :=
  upper_base 71 32 wheel_upper_71

theorem upper_7_71 : Upper (oddPrimorial 7) 71 32 :=
  upper_step 6 17 71 32 0
    (by decide) prime_6 upper_6_71 lower_6_4

theorem upper_8_71 : Upper (oddPrimorial 8) 71 32 :=
  upper_step 7 19 71 32 0
    (by decide) prime_7 upper_7_71 lower_7_3

theorem upper_9_71 : Upper (oddPrimorial 9) 71 32 :=
  upper_step 8 23 71 32 0
    (by decide) prime_8 upper_8_71 lower_8_3

theorem upper_10_71 : Upper (oddPrimorial 10) 71 32 :=
  upper_step 9 29 71 32 0
    (by decide) prime_9 upper_9_71 lower_9_2

theorem upper_11_71 : Upper (oddPrimorial 11) 71 32 :=
  upper_step 10 31 71 32 0
    (by decide) prime_10 upper_10_71 lower_10_2

theorem upper_12_71 : Upper (oddPrimorial 12) 71 32 :=
  upper_step 11 37 71 32 0
    (by decide) prime_11 upper_11_71 lower_11_1

theorem upper_13_71 : Upper (oddPrimorial 13) 71 32 :=
  upper_step 12 41 71 32 0
    (by decide) prime_12 upper_12_71 lower_12_1

theorem upper_14_71 : Upper (oddPrimorial 14) 71 32 :=
  upper_step 13 43 71 32 0
    (by decide) prime_13 upper_13_71 lower_13_1

theorem upper_15_71 : Upper (oddPrimorial 15) 71 32 :=
  upper_step 14 47 71 32 0
    (by decide) prime_14 upper_14_71 lower_14_1

theorem upper_16_71 : Upper (oddPrimorial 16) 71 32 :=
  upper_step 15 53 71 32 0
    (by decide) prime_15 upper_15_71 lower_15_1

theorem upper_17_71 : Upper (oddPrimorial 17) 71 32 :=
  upper_step 16 59 71 32 0
    (by decide) prime_16 upper_16_71 lower_16_1

theorem upper_18_71 : Upper (oddPrimorial 18) 71 32 :=
  upper_step 17 61 71 32 0
    (by decide) prime_17 upper_17_71 lower_17_1

theorem upper_19_71 : Upper (oddPrimorial 19) 71 32 :=
  upper_step 18 67 71 32 0
    (by decide) prime_18 upper_18_71 lower_18_1

theorem upper_20_71 : Upper (oddPrimorial 20) 71 32 :=
  upper_step 19 71 71 32 0
    (by decide) prime_19 upper_19_71 lower_19_1

theorem upper_199_71 : Upper (oddPrimorial 199) 71 32 :=
  upper_divisor_mono (oddPrimorial_dvd (show 20 ≤ 199 by decide)) upper_20_71

theorem lower_200_86553 : Lower (oddPrimorial 200) 86553 4948 :=
  lower_step 199 1223 86553 4980 32
    (by decide) prime_199 lower_199_86553 upper_199_71

theorem upper_200_71 : Upper (oddPrimorial 200) 71 32 :=
  upper_divisor_mono (oddPrimorial_dvd (show 20 ≤ 200 by decide)) upper_20_71

theorem lower_201_86553 : Lower (oddPrimorial 201) 86553 4916 :=
  lower_step 200 1229 86553 4948 32
    (by decide) prime_200 lower_200_86553 upper_200_71

theorem upper_201_71 : Upper (oddPrimorial 201) 71 32 :=
  upper_divisor_mono (oddPrimorial_dvd (show 20 ≤ 201 by decide)) upper_20_71

theorem lower_202_86553 : Lower (oddPrimorial 202) 86553 4884 :=
  lower_step 201 1231 86553 4916 32
    (by decide) prime_201 lower_201_86553 upper_201_71

theorem upper_6_70 : Upper (oddPrimorial 6) 70 31 :=
  upper_base 70 31 wheel_upper_70

theorem upper_7_70 : Upper (oddPrimorial 7) 70 31 :=
  upper_step 6 17 70 31 0
    (by decide) prime_6 upper_6_70 lower_6_4

theorem upper_8_70 : Upper (oddPrimorial 8) 70 31 :=
  upper_step 7 19 70 31 0
    (by decide) prime_7 upper_7_70 lower_7_3

theorem upper_9_70 : Upper (oddPrimorial 9) 70 31 :=
  upper_step 8 23 70 31 0
    (by decide) prime_8 upper_8_70 lower_8_3

theorem upper_10_70 : Upper (oddPrimorial 10) 70 31 :=
  upper_step 9 29 70 31 0
    (by decide) prime_9 upper_9_70 lower_9_2

theorem upper_11_70 : Upper (oddPrimorial 11) 70 31 :=
  upper_step 10 31 70 31 0
    (by decide) prime_10 upper_10_70 lower_10_2

theorem upper_12_70 : Upper (oddPrimorial 12) 70 31 :=
  upper_step 11 37 70 31 0
    (by decide) prime_11 upper_11_70 lower_11_1

theorem upper_13_70 : Upper (oddPrimorial 13) 70 31 :=
  upper_step 12 41 70 31 0
    (by decide) prime_12 upper_12_70 lower_12_1

theorem upper_14_70 : Upper (oddPrimorial 14) 70 31 :=
  upper_step 13 43 70 31 0
    (by decide) prime_13 upper_13_70 lower_13_1

theorem upper_15_70 : Upper (oddPrimorial 15) 70 31 :=
  upper_step 14 47 70 31 0
    (by decide) prime_14 upper_14_70 lower_14_1

theorem upper_16_70 : Upper (oddPrimorial 16) 70 31 :=
  upper_step 15 53 70 31 0
    (by decide) prime_15 upper_15_70 lower_15_1

theorem upper_17_70 : Upper (oddPrimorial 17) 70 31 :=
  upper_step 16 59 70 31 0
    (by decide) prime_16 upper_16_70 lower_16_1

theorem upper_18_70 : Upper (oddPrimorial 18) 70 31 :=
  upper_step 17 61 70 31 0
    (by decide) prime_17 upper_17_70 lower_17_1

theorem upper_19_70 : Upper (oddPrimorial 19) 70 31 :=
  upper_step 18 67 70 31 0
    (by decide) prime_18 upper_18_70 lower_18_1

theorem upper_202_70 : Upper (oddPrimorial 202) 70 31 :=
  upper_divisor_mono (oddPrimorial_dvd (show 19 ≤ 202 by decide)) upper_19_70

theorem lower_203_86553 : Lower (oddPrimorial 203) 86553 4853 :=
  lower_step 202 1237 86553 4884 31
    (by decide) prime_202 lower_202_86553 upper_202_70

theorem upper_203_70 : Upper (oddPrimorial 203) 70 31 :=
  upper_divisor_mono (oddPrimorial_dvd (show 19 ≤ 203 by decide)) upper_19_70

theorem lower_204_86553 : Lower (oddPrimorial 204) 86553 4822 :=
  lower_step 203 1249 86553 4853 31
    (by decide) prime_203 lower_203_86553 upper_203_70

theorem upper_6_69 : Upper (oddPrimorial 6) 69 31 :=
  upper_base 69 31 wheel_upper_69

theorem upper_7_69 : Upper (oddPrimorial 7) 69 31 :=
  upper_step 6 17 69 31 0
    (by decide) prime_6 upper_6_69 lower_6_4

theorem upper_8_69 : Upper (oddPrimorial 8) 69 31 :=
  upper_step 7 19 69 31 0
    (by decide) prime_7 upper_7_69 lower_7_3

theorem upper_9_69 : Upper (oddPrimorial 9) 69 31 :=
  upper_step 8 23 69 31 0
    (by decide) prime_8 upper_8_69 lower_8_3

theorem upper_10_69 : Upper (oddPrimorial 10) 69 31 :=
  upper_step 9 29 69 31 0
    (by decide) prime_9 upper_9_69 lower_9_2

theorem upper_11_69 : Upper (oddPrimorial 11) 69 31 :=
  upper_step 10 31 69 31 0
    (by decide) prime_10 upper_10_69 lower_10_2

theorem upper_12_69 : Upper (oddPrimorial 12) 69 31 :=
  upper_step 11 37 69 31 0
    (by decide) prime_11 upper_11_69 lower_11_1

theorem upper_13_69 : Upper (oddPrimorial 13) 69 31 :=
  upper_step 12 41 69 31 0
    (by decide) prime_12 upper_12_69 lower_12_1

theorem upper_14_69 : Upper (oddPrimorial 14) 69 31 :=
  upper_step 13 43 69 31 0
    (by decide) prime_13 upper_13_69 lower_13_1

theorem upper_15_69 : Upper (oddPrimorial 15) 69 31 :=
  upper_step 14 47 69 31 0
    (by decide) prime_14 upper_14_69 lower_14_1

theorem upper_16_69 : Upper (oddPrimorial 16) 69 31 :=
  upper_step 15 53 69 31 0
    (by decide) prime_15 upper_15_69 lower_15_1

theorem upper_17_69 : Upper (oddPrimorial 17) 69 31 :=
  upper_step 16 59 69 31 0
    (by decide) prime_16 upper_16_69 lower_16_1

theorem upper_18_69 : Upper (oddPrimorial 18) 69 31 :=
  upper_step 17 61 69 31 0
    (by decide) prime_17 upper_17_69 lower_17_1

theorem upper_19_69 : Upper (oddPrimorial 19) 69 31 :=
  upper_step 18 67 69 31 0
    (by decide) prime_18 upper_18_69 lower_18_1

theorem upper_204_69 : Upper (oddPrimorial 204) 69 31 :=
  upper_divisor_mono (oddPrimorial_dvd (show 19 ≤ 204 by decide)) upper_19_69

theorem lower_205_86553 : Lower (oddPrimorial 205) 86553 4791 :=
  lower_step 204 1259 86553 4822 31
    (by decide) prime_204 lower_204_86553 upper_204_69

theorem upper_6_68 : Upper (oddPrimorial 6) 68 31 :=
  upper_base 68 31 wheel_upper_68

theorem upper_7_68 : Upper (oddPrimorial 7) 68 31 :=
  upper_step 6 17 68 31 0
    (by decide) prime_6 upper_6_68 lower_6_4

theorem upper_8_68 : Upper (oddPrimorial 8) 68 31 :=
  upper_step 7 19 68 31 0
    (by decide) prime_7 upper_7_68 lower_7_3

theorem lower_8_2 : Lower (oddPrimorial 8) 2 0 :=
  lower_trivial _ _

theorem upper_9_68 : Upper (oddPrimorial 9) 68 31 :=
  upper_step 8 23 68 31 0
    (by decide) prime_8 upper_8_68 lower_8_2

theorem upper_10_68 : Upper (oddPrimorial 10) 68 31 :=
  upper_step 9 29 68 31 0
    (by decide) prime_9 upper_9_68 lower_9_2

theorem upper_11_68 : Upper (oddPrimorial 11) 68 31 :=
  upper_step 10 31 68 31 0
    (by decide) prime_10 upper_10_68 lower_10_2

theorem upper_12_68 : Upper (oddPrimorial 12) 68 31 :=
  upper_step 11 37 68 31 0
    (by decide) prime_11 upper_11_68 lower_11_1

theorem upper_13_68 : Upper (oddPrimorial 13) 68 31 :=
  upper_step 12 41 68 31 0
    (by decide) prime_12 upper_12_68 lower_12_1

theorem upper_14_68 : Upper (oddPrimorial 14) 68 31 :=
  upper_step 13 43 68 31 0
    (by decide) prime_13 upper_13_68 lower_13_1

theorem upper_15_68 : Upper (oddPrimorial 15) 68 31 :=
  upper_step 14 47 68 31 0
    (by decide) prime_14 upper_14_68 lower_14_1

theorem upper_16_68 : Upper (oddPrimorial 16) 68 31 :=
  upper_step 15 53 68 31 0
    (by decide) prime_15 upper_15_68 lower_15_1

theorem upper_17_68 : Upper (oddPrimorial 17) 68 31 :=
  upper_step 16 59 68 31 0
    (by decide) prime_16 upper_16_68 lower_16_1

theorem upper_18_68 : Upper (oddPrimorial 18) 68 31 :=
  upper_step 17 61 68 31 0
    (by decide) prime_17 upper_17_68 lower_17_1

theorem upper_19_68 : Upper (oddPrimorial 19) 68 31 :=
  upper_step 18 67 68 31 0
    (by decide) prime_18 upper_18_68 lower_18_1

theorem upper_205_68 : Upper (oddPrimorial 205) 68 31 :=
  upper_divisor_mono (oddPrimorial_dvd (show 19 ≤ 205 by decide)) upper_19_68

theorem lower_206_86553 : Lower (oddPrimorial 206) 86553 4760 :=
  lower_step 205 1277 86553 4791 31
    (by decide) prime_205 lower_205_86553 upper_205_68

theorem upper_206_68 : Upper (oddPrimorial 206) 68 31 :=
  upper_divisor_mono (oddPrimorial_dvd (show 19 ≤ 206 by decide)) upper_19_68

theorem lower_207_86553 : Lower (oddPrimorial 207) 86553 4729 :=
  lower_step 206 1279 86553 4760 31
    (by decide) prime_206 lower_206_86553 upper_206_68

theorem upper_207_68 : Upper (oddPrimorial 207) 68 31 :=
  upper_divisor_mono (oddPrimorial_dvd (show 19 ≤ 207 by decide)) upper_19_68

theorem lower_208_86553 : Lower (oddPrimorial 208) 86553 4698 :=
  lower_step 207 1283 86553 4729 31
    (by decide) prime_207 lower_207_86553 upper_207_68

theorem upper_208_68 : Upper (oddPrimorial 208) 68 31 :=
  upper_divisor_mono (oddPrimorial_dvd (show 19 ≤ 208 by decide)) upper_19_68

theorem lower_209_86553 : Lower (oddPrimorial 209) 86553 4667 :=
  lower_step 208 1289 86553 4698 31
    (by decide) prime_208 lower_208_86553 upper_208_68

theorem upper_209_68 : Upper (oddPrimorial 209) 68 31 :=
  upper_divisor_mono (oddPrimorial_dvd (show 19 ≤ 209 by decide)) upper_19_68

theorem lower_210_86553 : Lower (oddPrimorial 210) 86553 4636 :=
  lower_step 209 1291 86553 4667 31
    (by decide) prime_209 lower_209_86553 upper_209_68

theorem upper_6_67 : Upper (oddPrimorial 6) 67 30 :=
  upper_base 67 30 wheel_upper_67

theorem lower_6_3 : Lower (oddPrimorial 6) 3 0 :=
  lower_trivial _ _

theorem upper_7_67 : Upper (oddPrimorial 7) 67 30 :=
  upper_step 6 17 67 30 0
    (by decide) prime_6 upper_6_67 lower_6_3

theorem upper_8_67 : Upper (oddPrimorial 8) 67 30 :=
  upper_step 7 19 67 30 0
    (by decide) prime_7 upper_7_67 lower_7_3

theorem upper_9_67 : Upper (oddPrimorial 9) 67 30 :=
  upper_step 8 23 67 30 0
    (by decide) prime_8 upper_8_67 lower_8_2

theorem upper_10_67 : Upper (oddPrimorial 10) 67 30 :=
  upper_step 9 29 67 30 0
    (by decide) prime_9 upper_9_67 lower_9_2

theorem upper_11_67 : Upper (oddPrimorial 11) 67 30 :=
  upper_step 10 31 67 30 0
    (by decide) prime_10 upper_10_67 lower_10_2

theorem upper_12_67 : Upper (oddPrimorial 12) 67 30 :=
  upper_step 11 37 67 30 0
    (by decide) prime_11 upper_11_67 lower_11_1

theorem upper_13_67 : Upper (oddPrimorial 13) 67 30 :=
  upper_step 12 41 67 30 0
    (by decide) prime_12 upper_12_67 lower_12_1

theorem upper_14_67 : Upper (oddPrimorial 14) 67 30 :=
  upper_step 13 43 67 30 0
    (by decide) prime_13 upper_13_67 lower_13_1

theorem upper_15_67 : Upper (oddPrimorial 15) 67 30 :=
  upper_step 14 47 67 30 0
    (by decide) prime_14 upper_14_67 lower_14_1

theorem upper_16_67 : Upper (oddPrimorial 16) 67 30 :=
  upper_step 15 53 67 30 0
    (by decide) prime_15 upper_15_67 lower_15_1

theorem upper_17_67 : Upper (oddPrimorial 17) 67 30 :=
  upper_step 16 59 67 30 0
    (by decide) prime_16 upper_16_67 lower_16_1

theorem upper_18_67 : Upper (oddPrimorial 18) 67 30 :=
  upper_step 17 61 67 30 0
    (by decide) prime_17 upper_17_67 lower_17_1

theorem upper_19_67 : Upper (oddPrimorial 19) 67 30 :=
  upper_step 18 67 67 30 0
    (by decide) prime_18 upper_18_67 lower_18_1

theorem upper_210_67 : Upper (oddPrimorial 210) 67 30 :=
  upper_divisor_mono (oddPrimorial_dvd (show 19 ≤ 210 by decide)) upper_19_67

theorem lower_211_86553 : Lower (oddPrimorial 211) 86553 4606 :=
  lower_step 210 1297 86553 4636 30
    (by decide) prime_210 lower_210_86553 upper_210_67

theorem upper_211_67 : Upper (oddPrimorial 211) 67 30 :=
  upper_divisor_mono (oddPrimorial_dvd (show 19 ≤ 211 by decide)) upper_19_67

theorem lower_212_86553 : Lower (oddPrimorial 212) 86553 4576 :=
  lower_step 211 1301 86553 4606 30
    (by decide) prime_211 lower_211_86553 upper_211_67

theorem upper_212_67 : Upper (oddPrimorial 212) 67 30 :=
  upper_divisor_mono (oddPrimorial_dvd (show 19 ≤ 212 by decide)) upper_19_67

theorem lower_213_86553 : Lower (oddPrimorial 213) 86553 4546 :=
  lower_step 212 1303 86553 4576 30
    (by decide) prime_212 lower_212_86553 upper_212_67

theorem upper_213_67 : Upper (oddPrimorial 213) 67 30 :=
  upper_divisor_mono (oddPrimorial_dvd (show 19 ≤ 213 by decide)) upper_19_67

theorem lower_214_86553 : Lower (oddPrimorial 214) 86553 4516 :=
  lower_step 213 1307 86553 4546 30
    (by decide) prime_213 lower_213_86553 upper_213_67

theorem upper_6_66 : Upper (oddPrimorial 6) 66 30 :=
  upper_base 66 30 wheel_upper_66

theorem upper_7_66 : Upper (oddPrimorial 7) 66 30 :=
  upper_step 6 17 66 30 0
    (by decide) prime_6 upper_6_66 lower_6_3

theorem upper_8_66 : Upper (oddPrimorial 8) 66 30 :=
  upper_step 7 19 66 30 0
    (by decide) prime_7 upper_7_66 lower_7_3

theorem upper_9_66 : Upper (oddPrimorial 9) 66 30 :=
  upper_step 8 23 66 30 0
    (by decide) prime_8 upper_8_66 lower_8_2

theorem upper_10_66 : Upper (oddPrimorial 10) 66 30 :=
  upper_step 9 29 66 30 0
    (by decide) prime_9 upper_9_66 lower_9_2

theorem upper_11_66 : Upper (oddPrimorial 11) 66 30 :=
  upper_step 10 31 66 30 0
    (by decide) prime_10 upper_10_66 lower_10_2

theorem upper_12_66 : Upper (oddPrimorial 12) 66 30 :=
  upper_step 11 37 66 30 0
    (by decide) prime_11 upper_11_66 lower_11_1

theorem upper_13_66 : Upper (oddPrimorial 13) 66 30 :=
  upper_step 12 41 66 30 0
    (by decide) prime_12 upper_12_66 lower_12_1

theorem upper_14_66 : Upper (oddPrimorial 14) 66 30 :=
  upper_step 13 43 66 30 0
    (by decide) prime_13 upper_13_66 lower_13_1

theorem upper_15_66 : Upper (oddPrimorial 15) 66 30 :=
  upper_step 14 47 66 30 0
    (by decide) prime_14 upper_14_66 lower_14_1

theorem upper_16_66 : Upper (oddPrimorial 16) 66 30 :=
  upper_step 15 53 66 30 0
    (by decide) prime_15 upper_15_66 lower_15_1

theorem upper_17_66 : Upper (oddPrimorial 17) 66 30 :=
  upper_step 16 59 66 30 0
    (by decide) prime_16 upper_16_66 lower_16_1

theorem upper_18_66 : Upper (oddPrimorial 18) 66 30 :=
  upper_step 17 61 66 30 0
    (by decide) prime_17 upper_17_66 lower_17_1

end JacobsthalH434
