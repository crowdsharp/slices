import H434.Sieve23


namespace JacobsthalH434
open JacobsthalFormal

theorem upper_214_66 : Upper (oddPrimorial 214) 66 30 :=
  upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 214 by decide)) upper_18_66

theorem lower_215_86553 : Lower (oddPrimorial 215) 86553 4486 :=
  lower_step 214 1319 86553 4516 30
    (by decide) prime_214 lower_214_86553 upper_214_66

theorem upper_215_66 : Upper (oddPrimorial 215) 66 30 :=
  upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 215 by decide)) upper_18_66

theorem lower_216_86553 : Lower (oddPrimorial 216) 86553 4456 :=
  lower_step 215 1321 86553 4486 30
    (by decide) prime_215 lower_215_86553 upper_215_66

theorem upper_216_66 : Upper (oddPrimorial 216) 66 30 :=
  upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 216 by decide)) upper_18_66

theorem lower_217_86553 : Lower (oddPrimorial 217) 86553 4426 :=
  lower_step 216 1327 86553 4456 30
    (by decide) prime_216 lower_216_86553 upper_216_66

theorem upper_6_64 : Upper (oddPrimorial 6) 64 29 :=
  upper_base 64 29 wheel_upper_64

theorem upper_7_64 : Upper (oddPrimorial 7) 64 29 :=
  upper_step 6 17 64 29 0
    (by decide) prime_6 upper_6_64 lower_6_3

theorem upper_8_64 : Upper (oddPrimorial 8) 64 29 :=
  upper_step 7 19 64 29 0
    (by decide) prime_7 upper_7_64 lower_7_3

theorem upper_9_64 : Upper (oddPrimorial 9) 64 29 :=
  upper_step 8 23 64 29 0
    (by decide) prime_8 upper_8_64 lower_8_2

theorem upper_10_64 : Upper (oddPrimorial 10) 64 29 :=
  upper_step 9 29 64 29 0
    (by decide) prime_9 upper_9_64 lower_9_2

theorem upper_11_64 : Upper (oddPrimorial 11) 64 29 :=
  upper_step 10 31 64 29 0
    (by decide) prime_10 upper_10_64 lower_10_2

theorem upper_12_64 : Upper (oddPrimorial 12) 64 29 :=
  upper_step 11 37 64 29 0
    (by decide) prime_11 upper_11_64 lower_11_1

theorem upper_13_64 : Upper (oddPrimorial 13) 64 29 :=
  upper_step 12 41 64 29 0
    (by decide) prime_12 upper_12_64 lower_12_1

theorem upper_14_64 : Upper (oddPrimorial 14) 64 29 :=
  upper_step 13 43 64 29 0
    (by decide) prime_13 upper_13_64 lower_13_1

theorem upper_15_64 : Upper (oddPrimorial 15) 64 29 :=
  upper_step 14 47 64 29 0
    (by decide) prime_14 upper_14_64 lower_14_1

theorem upper_16_64 : Upper (oddPrimorial 16) 64 29 :=
  upper_step 15 53 64 29 0
    (by decide) prime_15 upper_15_64 lower_15_1

theorem upper_17_64 : Upper (oddPrimorial 17) 64 29 :=
  upper_step 16 59 64 29 0
    (by decide) prime_16 upper_16_64 lower_16_1

theorem upper_18_64 : Upper (oddPrimorial 18) 64 29 :=
  upper_step 17 61 64 29 0
    (by decide) prime_17 upper_17_64 lower_17_1

theorem upper_217_64 : Upper (oddPrimorial 217) 64 29 :=
  upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 217 by decide)) upper_18_64

theorem lower_218_86553 : Lower (oddPrimorial 218) 86553 4397 :=
  lower_step 217 1361 86553 4426 29
    (by decide) prime_217 lower_217_86553 upper_217_64

theorem upper_218_64 : Upper (oddPrimorial 218) 64 29 :=
  upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 218 by decide)) upper_18_64

theorem lower_219_86553 : Lower (oddPrimorial 219) 86553 4368 :=
  lower_step 218 1367 86553 4397 29
    (by decide) prime_218 lower_218_86553 upper_218_64

theorem upper_219_64 : Upper (oddPrimorial 219) 64 29 :=
  upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 219 by decide)) upper_18_64

theorem lower_220_86553 : Lower (oddPrimorial 220) 86553 4339 :=
  lower_step 219 1373 86553 4368 29
    (by decide) prime_219 lower_219_86553 upper_219_64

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

theorem upper_220_63 : Upper (oddPrimorial 220) 63 28 :=
  upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 220 by decide)) upper_18_63

theorem lower_221_86553 : Lower (oddPrimorial 221) 86553 4311 :=
  lower_step 220 1381 86553 4339 28
    (by decide) prime_220 lower_220_86553 upper_220_63

theorem upper_6_62 : Upper (oddPrimorial 6) 62 28 :=
  upper_base 62 28 wheel_upper_62

theorem upper_7_62 : Upper (oddPrimorial 7) 62 28 :=
  upper_step 6 17 62 28 0
    (by decide) prime_6 upper_6_62 lower_6_3

theorem upper_8_62 : Upper (oddPrimorial 8) 62 28 :=
  upper_step 7 19 62 28 0
    (by decide) prime_7 upper_7_62 lower_7_3

theorem upper_9_62 : Upper (oddPrimorial 9) 62 28 :=
  upper_step 8 23 62 28 0
    (by decide) prime_8 upper_8_62 lower_8_2

theorem upper_10_62 : Upper (oddPrimorial 10) 62 28 :=
  upper_step 9 29 62 28 0
    (by decide) prime_9 upper_9_62 lower_9_2

theorem upper_11_62 : Upper (oddPrimorial 11) 62 28 :=
  upper_step 10 31 62 28 0
    (by decide) prime_10 upper_10_62 lower_10_2

theorem upper_12_62 : Upper (oddPrimorial 12) 62 28 :=
  upper_step 11 37 62 28 0
    (by decide) prime_11 upper_11_62 lower_11_1

theorem upper_13_62 : Upper (oddPrimorial 13) 62 28 :=
  upper_step 12 41 62 28 0
    (by decide) prime_12 upper_12_62 lower_12_1

theorem upper_14_62 : Upper (oddPrimorial 14) 62 28 :=
  upper_step 13 43 62 28 0
    (by decide) prime_13 upper_13_62 lower_13_1

theorem upper_15_62 : Upper (oddPrimorial 15) 62 28 :=
  upper_step 14 47 62 28 0
    (by decide) prime_14 upper_14_62 lower_14_1

theorem upper_16_62 : Upper (oddPrimorial 16) 62 28 :=
  upper_step 15 53 62 28 0
    (by decide) prime_15 upper_15_62 lower_15_1

theorem upper_17_62 : Upper (oddPrimorial 17) 62 28 :=
  upper_step 16 59 62 28 0
    (by decide) prime_16 upper_16_62 lower_16_1

theorem upper_18_62 : Upper (oddPrimorial 18) 62 28 :=
  upper_step 17 61 62 28 0
    (by decide) prime_17 upper_17_62 lower_17_1

theorem upper_221_62 : Upper (oddPrimorial 221) 62 28 :=
  upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 221 by decide)) upper_18_62

theorem lower_222_86553 : Lower (oddPrimorial 222) 86553 4283 :=
  lower_step 221 1399 86553 4311 28
    (by decide) prime_221 lower_221_86553 upper_221_62

theorem upper_222_62 : Upper (oddPrimorial 222) 62 28 :=
  upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 222 by decide)) upper_18_62

theorem lower_223_86553 : Lower (oddPrimorial 223) 86553 4255 :=
  lower_step 222 1409 86553 4283 28
    (by decide) prime_222 lower_222_86553 upper_222_62

theorem upper_6_61 : Upper (oddPrimorial 6) 61 28 :=
  upper_base 61 28 wheel_upper_61

theorem upper_7_61 : Upper (oddPrimorial 7) 61 28 :=
  upper_step 6 17 61 28 0
    (by decide) prime_6 upper_6_61 lower_6_3

theorem upper_8_61 : Upper (oddPrimorial 8) 61 28 :=
  upper_step 7 19 61 28 0
    (by decide) prime_7 upper_7_61 lower_7_3

theorem upper_9_61 : Upper (oddPrimorial 9) 61 28 :=
  upper_step 8 23 61 28 0
    (by decide) prime_8 upper_8_61 lower_8_2

theorem upper_10_61 : Upper (oddPrimorial 10) 61 28 :=
  upper_step 9 29 61 28 0
    (by decide) prime_9 upper_9_61 lower_9_2

theorem lower_10_1 : Lower (oddPrimorial 10) 1 0 :=
  lower_trivial _ _

theorem upper_11_61 : Upper (oddPrimorial 11) 61 28 :=
  upper_step 10 31 61 28 0
    (by decide) prime_10 upper_10_61 lower_10_1

theorem upper_12_61 : Upper (oddPrimorial 12) 61 28 :=
  upper_step 11 37 61 28 0
    (by decide) prime_11 upper_11_61 lower_11_1

theorem upper_13_61 : Upper (oddPrimorial 13) 61 28 :=
  upper_step 12 41 61 28 0
    (by decide) prime_12 upper_12_61 lower_12_1

theorem upper_14_61 : Upper (oddPrimorial 14) 61 28 :=
  upper_step 13 43 61 28 0
    (by decide) prime_13 upper_13_61 lower_13_1

theorem upper_15_61 : Upper (oddPrimorial 15) 61 28 :=
  upper_step 14 47 61 28 0
    (by decide) prime_14 upper_14_61 lower_14_1

theorem upper_16_61 : Upper (oddPrimorial 16) 61 28 :=
  upper_step 15 53 61 28 0
    (by decide) prime_15 upper_15_61 lower_15_1

theorem upper_17_61 : Upper (oddPrimorial 17) 61 28 :=
  upper_step 16 59 61 28 0
    (by decide) prime_16 upper_16_61 lower_16_1

theorem upper_18_61 : Upper (oddPrimorial 18) 61 28 :=
  upper_step 17 61 61 28 0
    (by decide) prime_17 upper_17_61 lower_17_1

theorem upper_223_61 : Upper (oddPrimorial 223) 61 28 :=
  upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 223 by decide)) upper_18_61

theorem lower_224_86553 : Lower (oddPrimorial 224) 86553 4227 :=
  lower_step 223 1423 86553 4255 28
    (by decide) prime_223 lower_223_86553 upper_223_61

theorem upper_224_61 : Upper (oddPrimorial 224) 61 28 :=
  upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 224 by decide)) upper_18_61

theorem lower_225_86553 : Lower (oddPrimorial 225) 86553 4199 :=
  lower_step 224 1427 86553 4227 28
    (by decide) prime_224 lower_224_86553 upper_224_61

theorem upper_225_61 : Upper (oddPrimorial 225) 61 28 :=
  upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 225 by decide)) upper_18_61

theorem lower_226_86553 : Lower (oddPrimorial 226) 86553 4171 :=
  lower_step 225 1429 86553 4199 28
    (by decide) prime_225 lower_225_86553 upper_225_61

theorem upper_226_61 : Upper (oddPrimorial 226) 61 28 :=
  upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 226 by decide)) upper_18_61

theorem lower_227_86553 : Lower (oddPrimorial 227) 86553 4143 :=
  lower_step 226 1433 86553 4171 28
    (by decide) prime_226 lower_226_86553 upper_226_61

theorem upper_227_61 : Upper (oddPrimorial 227) 61 28 :=
  upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 227 by decide)) upper_18_61

theorem lower_228_86553 : Lower (oddPrimorial 228) 86553 4115 :=
  lower_step 227 1439 86553 4143 28
    (by decide) prime_227 lower_227_86553 upper_227_61

theorem upper_6_60 : Upper (oddPrimorial 6) 60 27 :=
  upper_base 60 27 wheel_upper_60

theorem upper_7_60 : Upper (oddPrimorial 7) 60 27 :=
  upper_step 6 17 60 27 0
    (by decide) prime_6 upper_6_60 lower_6_3

theorem upper_8_60 : Upper (oddPrimorial 8) 60 27 :=
  upper_step 7 19 60 27 0
    (by decide) prime_7 upper_7_60 lower_7_3

theorem upper_9_60 : Upper (oddPrimorial 9) 60 27 :=
  upper_step 8 23 60 27 0
    (by decide) prime_8 upper_8_60 lower_8_2

theorem upper_10_60 : Upper (oddPrimorial 10) 60 27 :=
  upper_step 9 29 60 27 0
    (by decide) prime_9 upper_9_60 lower_9_2

theorem upper_11_60 : Upper (oddPrimorial 11) 60 27 :=
  upper_step 10 31 60 27 0
    (by decide) prime_10 upper_10_60 lower_10_1

theorem upper_12_60 : Upper (oddPrimorial 12) 60 27 :=
  upper_step 11 37 60 27 0
    (by decide) prime_11 upper_11_60 lower_11_1

theorem upper_13_60 : Upper (oddPrimorial 13) 60 27 :=
  upper_step 12 41 60 27 0
    (by decide) prime_12 upper_12_60 lower_12_1

theorem upper_14_60 : Upper (oddPrimorial 14) 60 27 :=
  upper_step 13 43 60 27 0
    (by decide) prime_13 upper_13_60 lower_13_1

theorem upper_15_60 : Upper (oddPrimorial 15) 60 27 :=
  upper_step 14 47 60 27 0
    (by decide) prime_14 upper_14_60 lower_14_1

theorem upper_16_60 : Upper (oddPrimorial 16) 60 27 :=
  upper_step 15 53 60 27 0
    (by decide) prime_15 upper_15_60 lower_15_1

theorem upper_17_60 : Upper (oddPrimorial 17) 60 27 :=
  upper_step 16 59 60 27 0
    (by decide) prime_16 upper_16_60 lower_16_1

theorem upper_228_60 : Upper (oddPrimorial 228) 60 27 :=
  upper_divisor_mono (oddPrimorial_dvd (show 17 ≤ 228 by decide)) upper_17_60

theorem lower_229_86553 : Lower (oddPrimorial 229) 86553 4088 :=
  lower_step 228 1447 86553 4115 27
    (by decide) prime_228 lower_228_86553 upper_228_60

theorem upper_229_60 : Upper (oddPrimorial 229) 60 27 :=
  upper_divisor_mono (oddPrimorial_dvd (show 17 ≤ 229 by decide)) upper_17_60

theorem lower_230_86553 : Lower (oddPrimorial 230) 86553 4061 :=
  lower_step 229 1451 86553 4088 27
    (by decide) prime_229 lower_229_86553 upper_229_60

theorem upper_230_60 : Upper (oddPrimorial 230) 60 27 :=
  upper_divisor_mono (oddPrimorial_dvd (show 17 ≤ 230 by decide)) upper_17_60

theorem lower_231_86553 : Lower (oddPrimorial 231) 86553 4034 :=
  lower_step 230 1453 86553 4061 27
    (by decide) prime_230 lower_230_86553 upper_230_60

theorem upper_231_60 : Upper (oddPrimorial 231) 60 27 :=
  upper_divisor_mono (oddPrimorial_dvd (show 17 ≤ 231 by decide)) upper_17_60

theorem lower_232_86553 : Lower (oddPrimorial 232) 86553 4007 :=
  lower_step 231 1459 86553 4034 27
    (by decide) prime_231 lower_231_86553 upper_231_60

theorem upper_6_59 : Upper (oddPrimorial 6) 59 27 :=
  upper_base 59 27 wheel_upper_59

theorem upper_7_59 : Upper (oddPrimorial 7) 59 27 :=
  upper_step 6 17 59 27 0
    (by decide) prime_6 upper_6_59 lower_6_3

theorem upper_8_59 : Upper (oddPrimorial 8) 59 27 :=
  upper_step 7 19 59 27 0
    (by decide) prime_7 upper_7_59 lower_7_3

theorem upper_9_59 : Upper (oddPrimorial 9) 59 27 :=
  upper_step 8 23 59 27 0
    (by decide) prime_8 upper_8_59 lower_8_2

theorem upper_10_59 : Upper (oddPrimorial 10) 59 27 :=
  upper_step 9 29 59 27 0
    (by decide) prime_9 upper_9_59 lower_9_2

theorem upper_11_59 : Upper (oddPrimorial 11) 59 27 :=
  upper_step 10 31 59 27 0
    (by decide) prime_10 upper_10_59 lower_10_1

theorem upper_12_59 : Upper (oddPrimorial 12) 59 27 :=
  upper_step 11 37 59 27 0
    (by decide) prime_11 upper_11_59 lower_11_1

theorem upper_13_59 : Upper (oddPrimorial 13) 59 27 :=
  upper_step 12 41 59 27 0
    (by decide) prime_12 upper_12_59 lower_12_1

theorem upper_14_59 : Upper (oddPrimorial 14) 59 27 :=
  upper_step 13 43 59 27 0
    (by decide) prime_13 upper_13_59 lower_13_1

theorem upper_15_59 : Upper (oddPrimorial 15) 59 27 :=
  upper_step 14 47 59 27 0
    (by decide) prime_14 upper_14_59 lower_14_1

theorem upper_16_59 : Upper (oddPrimorial 16) 59 27 :=
  upper_step 15 53 59 27 0
    (by decide) prime_15 upper_15_59 lower_15_1

theorem upper_17_59 : Upper (oddPrimorial 17) 59 27 :=
  upper_step 16 59 59 27 0
    (by decide) prime_16 upper_16_59 lower_16_1

theorem upper_232_59 : Upper (oddPrimorial 232) 59 27 :=
  upper_divisor_mono (oddPrimorial_dvd (show 17 ≤ 232 by decide)) upper_17_59

theorem lower_233_86553 : Lower (oddPrimorial 233) 86553 3980 :=
  lower_step 232 1471 86553 4007 27
    (by decide) prime_232 lower_232_86553 upper_232_59

theorem upper_233_59 : Upper (oddPrimorial 233) 59 27 :=
  upper_divisor_mono (oddPrimorial_dvd (show 17 ≤ 233 by decide)) upper_17_59

theorem lower_234_86553 : Lower (oddPrimorial 234) 86553 3953 :=
  lower_step 233 1481 86553 3980 27
    (by decide) prime_233 lower_233_86553 upper_233_59

theorem upper_234_59 : Upper (oddPrimorial 234) 59 27 :=
  upper_divisor_mono (oddPrimorial_dvd (show 17 ≤ 234 by decide)) upper_17_59

theorem lower_235_86553 : Lower (oddPrimorial 235) 86553 3926 :=
  lower_step 234 1483 86553 3953 27
    (by decide) prime_234 lower_234_86553 upper_234_59

theorem upper_235_59 : Upper (oddPrimorial 235) 59 27 :=
  upper_divisor_mono (oddPrimorial_dvd (show 17 ≤ 235 by decide)) upper_17_59

theorem lower_236_86553 : Lower (oddPrimorial 236) 86553 3899 :=
  lower_step 235 1487 86553 3926 27
    (by decide) prime_235 lower_235_86553 upper_235_59

theorem upper_236_59 : Upper (oddPrimorial 236) 59 27 :=
  upper_divisor_mono (oddPrimorial_dvd (show 17 ≤ 236 by decide)) upper_17_59

theorem lower_237_86553 : Lower (oddPrimorial 237) 86553 3872 :=
  lower_step 236 1489 86553 3899 27
    (by decide) prime_236 lower_236_86553 upper_236_59

theorem upper_6_58 : Upper (oddPrimorial 6) 58 27 :=
  upper_base 58 27 wheel_upper_58

theorem upper_7_58 : Upper (oddPrimorial 7) 58 27 :=
  upper_step 6 17 58 27 0
    (by decide) prime_6 upper_6_58 lower_6_3

theorem upper_8_58 : Upper (oddPrimorial 8) 58 27 :=
  upper_step 7 19 58 27 0
    (by decide) prime_7 upper_7_58 lower_7_3

theorem upper_9_58 : Upper (oddPrimorial 9) 58 27 :=
  upper_step 8 23 58 27 0
    (by decide) prime_8 upper_8_58 lower_8_2

theorem upper_10_58 : Upper (oddPrimorial 10) 58 27 :=
  upper_step 9 29 58 27 0
    (by decide) prime_9 upper_9_58 lower_9_2

theorem upper_11_58 : Upper (oddPrimorial 11) 58 27 :=
  upper_step 10 31 58 27 0
    (by decide) prime_10 upper_10_58 lower_10_1

theorem upper_12_58 : Upper (oddPrimorial 12) 58 27 :=
  upper_step 11 37 58 27 0
    (by decide) prime_11 upper_11_58 lower_11_1

theorem upper_13_58 : Upper (oddPrimorial 13) 58 27 :=
  upper_step 12 41 58 27 0
    (by decide) prime_12 upper_12_58 lower_12_1

theorem upper_14_58 : Upper (oddPrimorial 14) 58 27 :=
  upper_step 13 43 58 27 0
    (by decide) prime_13 upper_13_58 lower_13_1

theorem upper_15_58 : Upper (oddPrimorial 15) 58 27 :=
  upper_step 14 47 58 27 0
    (by decide) prime_14 upper_14_58 lower_14_1

theorem upper_16_58 : Upper (oddPrimorial 16) 58 27 :=
  upper_step 15 53 58 27 0
    (by decide) prime_15 upper_15_58 lower_15_1

theorem upper_237_58 : Upper (oddPrimorial 237) 58 27 :=
  upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 237 by decide)) upper_16_58

theorem lower_238_86553 : Lower (oddPrimorial 238) 86553 3845 :=
  lower_step 237 1493 86553 3872 27
    (by decide) prime_237 lower_237_86553 upper_237_58

theorem upper_238_58 : Upper (oddPrimorial 238) 58 27 :=
  upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 238 by decide)) upper_16_58

theorem lower_239_86553 : Lower (oddPrimorial 239) 86553 3818 :=
  lower_step 238 1499 86553 3845 27
    (by decide) prime_238 lower_238_86553 upper_238_58

theorem upper_239_58 : Upper (oddPrimorial 239) 58 27 :=
  upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 239 by decide)) upper_16_58

theorem lower_240_86553 : Lower (oddPrimorial 240) 86553 3791 :=
  lower_step 239 1511 86553 3818 27
    (by decide) prime_239 lower_239_86553 upper_239_58

theorem upper_6_57 : Upper (oddPrimorial 6) 57 26 :=
  upper_base 57 26 wheel_upper_57

theorem upper_7_57 : Upper (oddPrimorial 7) 57 26 :=
  upper_step 6 17 57 26 0
    (by decide) prime_6 upper_6_57 lower_6_3

theorem upper_8_57 : Upper (oddPrimorial 8) 57 26 :=
  upper_step 7 19 57 26 0
    (by decide) prime_7 upper_7_57 lower_7_3

theorem upper_9_57 : Upper (oddPrimorial 9) 57 26 :=
  upper_step 8 23 57 26 0
    (by decide) prime_8 upper_8_57 lower_8_2

theorem lower_9_1 : Lower (oddPrimorial 9) 1 0 :=
  lower_trivial _ _

theorem upper_10_57 : Upper (oddPrimorial 10) 57 26 :=
  upper_step 9 29 57 26 0
    (by decide) prime_9 upper_9_57 lower_9_1

theorem upper_11_57 : Upper (oddPrimorial 11) 57 26 :=
  upper_step 10 31 57 26 0
    (by decide) prime_10 upper_10_57 lower_10_1

theorem upper_12_57 : Upper (oddPrimorial 12) 57 26 :=
  upper_step 11 37 57 26 0
    (by decide) prime_11 upper_11_57 lower_11_1

theorem upper_13_57 : Upper (oddPrimorial 13) 57 26 :=
  upper_step 12 41 57 26 0
    (by decide) prime_12 upper_12_57 lower_12_1

theorem upper_14_57 : Upper (oddPrimorial 14) 57 26 :=
  upper_step 13 43 57 26 0
    (by decide) prime_13 upper_13_57 lower_13_1

theorem upper_15_57 : Upper (oddPrimorial 15) 57 26 :=
  upper_step 14 47 57 26 0
    (by decide) prime_14 upper_14_57 lower_14_1

theorem upper_16_57 : Upper (oddPrimorial 16) 57 26 :=
  upper_step 15 53 57 26 0
    (by decide) prime_15 upper_15_57 lower_15_1

theorem upper_240_57 : Upper (oddPrimorial 240) 57 26 :=
  upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 240 by decide)) upper_16_57

theorem lower_241_86553 : Lower (oddPrimorial 241) 86553 3765 :=
  lower_step 240 1523 86553 3791 26
    (by decide) prime_240 lower_240_86553 upper_240_57

theorem upper_241_57 : Upper (oddPrimorial 241) 57 26 :=
  upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 241 by decide)) upper_16_57

theorem lower_242_86553 : Lower (oddPrimorial 242) 86553 3739 :=
  lower_step 241 1531 86553 3765 26
    (by decide) prime_241 lower_241_86553 upper_241_57

theorem upper_242_57 : Upper (oddPrimorial 242) 57 26 :=
  upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 242 by decide)) upper_16_57

theorem lower_243_86553 : Lower (oddPrimorial 243) 86553 3713 :=
  lower_step 242 1543 86553 3739 26
    (by decide) prime_242 lower_242_86553 upper_242_57

theorem upper_6_56 : Upper (oddPrimorial 6) 56 26 :=
  upper_base 56 26 wheel_upper_56

theorem upper_7_56 : Upper (oddPrimorial 7) 56 26 :=
  upper_step 6 17 56 26 0
    (by decide) prime_6 upper_6_56 lower_6_3

theorem lower_7_2 : Lower (oddPrimorial 7) 2 0 :=
  lower_trivial _ _

theorem upper_8_56 : Upper (oddPrimorial 8) 56 26 :=
  upper_step 7 19 56 26 0
    (by decide) prime_7 upper_7_56 lower_7_2

theorem upper_9_56 : Upper (oddPrimorial 9) 56 26 :=
  upper_step 8 23 56 26 0
    (by decide) prime_8 upper_8_56 lower_8_2

theorem upper_10_56 : Upper (oddPrimorial 10) 56 26 :=
  upper_step 9 29 56 26 0
    (by decide) prime_9 upper_9_56 lower_9_1

theorem upper_11_56 : Upper (oddPrimorial 11) 56 26 :=
  upper_step 10 31 56 26 0
    (by decide) prime_10 upper_10_56 lower_10_1

theorem upper_12_56 : Upper (oddPrimorial 12) 56 26 :=
  upper_step 11 37 56 26 0
    (by decide) prime_11 upper_11_56 lower_11_1

theorem upper_13_56 : Upper (oddPrimorial 13) 56 26 :=
  upper_step 12 41 56 26 0
    (by decide) prime_12 upper_12_56 lower_12_1

theorem upper_14_56 : Upper (oddPrimorial 14) 56 26 :=
  upper_step 13 43 56 26 0
    (by decide) prime_13 upper_13_56 lower_13_1

theorem upper_15_56 : Upper (oddPrimorial 15) 56 26 :=
  upper_step 14 47 56 26 0
    (by decide) prime_14 upper_14_56 lower_14_1

theorem upper_16_56 : Upper (oddPrimorial 16) 56 26 :=
  upper_step 15 53 56 26 0
    (by decide) prime_15 upper_15_56 lower_15_1

theorem upper_243_56 : Upper (oddPrimorial 243) 56 26 :=
  upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 243 by decide)) upper_16_56

theorem lower_244_86553 : Lower (oddPrimorial 244) 86553 3687 :=
  lower_step 243 1549 86553 3713 26
    (by decide) prime_243 lower_243_86553 upper_243_56

theorem upper_244_56 : Upper (oddPrimorial 244) 56 26 :=
  upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 244 by decide)) upper_16_56

theorem lower_245_86553 : Lower (oddPrimorial 245) 86553 3661 :=
  lower_step 244 1553 86553 3687 26
    (by decide) prime_244 lower_244_86553 upper_244_56

theorem upper_245_56 : Upper (oddPrimorial 245) 56 26 :=
  upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 245 by decide)) upper_16_56

theorem lower_246_86553 : Lower (oddPrimorial 246) 86553 3635 :=
  lower_step 245 1559 86553 3661 26
    (by decide) prime_245 lower_245_86553 upper_245_56

theorem upper_246_56 : Upper (oddPrimorial 246) 56 26 :=
  upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 246 by decide)) upper_16_56

theorem lower_247_86553 : Lower (oddPrimorial 247) 86553 3609 :=
  lower_step 246 1567 86553 3635 26
    (by decide) prime_246 lower_246_86553 upper_246_56

theorem upper_247_56 : Upper (oddPrimorial 247) 56 26 :=
  upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 247 by decide)) upper_16_56

theorem lower_248_86553 : Lower (oddPrimorial 248) 86553 3583 :=
  lower_step 247 1571 86553 3609 26
    (by decide) prime_247 lower_247_86553 upper_247_56

theorem upper_6_55 : Upper (oddPrimorial 6) 55 26 :=
  upper_base 55 26 wheel_upper_55

theorem upper_7_55 : Upper (oddPrimorial 7) 55 26 :=
  upper_step 6 17 55 26 0
    (by decide) prime_6 upper_6_55 lower_6_3

theorem upper_8_55 : Upper (oddPrimorial 8) 55 26 :=
  upper_step 7 19 55 26 0
    (by decide) prime_7 upper_7_55 lower_7_2

theorem upper_9_55 : Upper (oddPrimorial 9) 55 26 :=
  upper_step 8 23 55 26 0
    (by decide) prime_8 upper_8_55 lower_8_2

theorem upper_10_55 : Upper (oddPrimorial 10) 55 26 :=
  upper_step 9 29 55 26 0
    (by decide) prime_9 upper_9_55 lower_9_1

theorem upper_11_55 : Upper (oddPrimorial 11) 55 26 :=
  upper_step 10 31 55 26 0
    (by decide) prime_10 upper_10_55 lower_10_1

theorem upper_12_55 : Upper (oddPrimorial 12) 55 26 :=
  upper_step 11 37 55 26 0
    (by decide) prime_11 upper_11_55 lower_11_1

theorem upper_13_55 : Upper (oddPrimorial 13) 55 26 :=
  upper_step 12 41 55 26 0
    (by decide) prime_12 upper_12_55 lower_12_1

theorem upper_14_55 : Upper (oddPrimorial 14) 55 26 :=
  upper_step 13 43 55 26 0
    (by decide) prime_13 upper_13_55 lower_13_1

theorem upper_15_55 : Upper (oddPrimorial 15) 55 26 :=
  upper_step 14 47 55 26 0
    (by decide) prime_14 upper_14_55 lower_14_1

theorem upper_16_55 : Upper (oddPrimorial 16) 55 26 :=
  upper_step 15 53 55 26 0
    (by decide) prime_15 upper_15_55 lower_15_1

theorem upper_248_55 : Upper (oddPrimorial 248) 55 26 :=
  upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 248 by decide)) upper_16_55

theorem lower_249_86553 : Lower (oddPrimorial 249) 86553 3557 :=
  lower_step 248 1579 86553 3583 26
    (by decide) prime_248 lower_248_86553 upper_248_55

theorem upper_249_55 : Upper (oddPrimorial 249) 55 26 :=
  upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 249 by decide)) upper_16_55

theorem lower_250_86553 : Lower (oddPrimorial 250) 86553 3531 :=
  lower_step 249 1583 86553 3557 26
    (by decide) prime_249 lower_249_86553 upper_249_55

theorem upper_250_55 : Upper (oddPrimorial 250) 55 26 :=
  upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 250 by decide)) upper_16_55

theorem lower_251_86553 : Lower (oddPrimorial 251) 86553 3505 :=
  lower_step 250 1597 86553 3531 26
    (by decide) prime_250 lower_250_86553 upper_250_55

theorem upper_251_55 : Upper (oddPrimorial 251) 55 26 :=
  upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 251 by decide)) upper_16_55

theorem lower_252_86553 : Lower (oddPrimorial 252) 86553 3479 :=
  lower_step 251 1601 86553 3505 26
    (by decide) prime_251 lower_251_86553 upper_251_55

theorem upper_6_54 : Upper (oddPrimorial 6) 54 25 :=
  upper_base 54 25 wheel_upper_54

theorem upper_7_54 : Upper (oddPrimorial 7) 54 25 :=
  upper_step 6 17 54 25 0
    (by decide) prime_6 upper_6_54 lower_6_3

theorem upper_8_54 : Upper (oddPrimorial 8) 54 25 :=
  upper_step 7 19 54 25 0
    (by decide) prime_7 upper_7_54 lower_7_2

theorem upper_9_54 : Upper (oddPrimorial 9) 54 25 :=
  upper_step 8 23 54 25 0
    (by decide) prime_8 upper_8_54 lower_8_2

theorem upper_10_54 : Upper (oddPrimorial 10) 54 25 :=
  upper_step 9 29 54 25 0
    (by decide) prime_9 upper_9_54 lower_9_1

theorem upper_11_54 : Upper (oddPrimorial 11) 54 25 :=
  upper_step 10 31 54 25 0
    (by decide) prime_10 upper_10_54 lower_10_1

theorem upper_12_54 : Upper (oddPrimorial 12) 54 25 :=
  upper_step 11 37 54 25 0
    (by decide) prime_11 upper_11_54 lower_11_1

theorem upper_13_54 : Upper (oddPrimorial 13) 54 25 :=
  upper_step 12 41 54 25 0
    (by decide) prime_12 upper_12_54 lower_12_1

theorem upper_14_54 : Upper (oddPrimorial 14) 54 25 :=
  upper_step 13 43 54 25 0
    (by decide) prime_13 upper_13_54 lower_13_1

theorem upper_15_54 : Upper (oddPrimorial 15) 54 25 :=
  upper_step 14 47 54 25 0
    (by decide) prime_14 upper_14_54 lower_14_1

theorem upper_16_54 : Upper (oddPrimorial 16) 54 25 :=
  upper_step 15 53 54 25 0
    (by decide) prime_15 upper_15_54 lower_15_1

theorem upper_252_54 : Upper (oddPrimorial 252) 54 25 :=
  upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 252 by decide)) upper_16_54

theorem lower_253_86553 : Lower (oddPrimorial 253) 86553 3454 :=
  lower_step 252 1607 86553 3479 25
    (by decide) prime_252 lower_252_86553 upper_252_54

theorem upper_253_54 : Upper (oddPrimorial 253) 54 25 :=
  upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 253 by decide)) upper_16_54

theorem lower_254_86553 : Lower (oddPrimorial 254) 86553 3429 :=
  lower_step 253 1609 86553 3454 25
    (by decide) prime_253 lower_253_86553 upper_253_54

theorem upper_254_54 : Upper (oddPrimorial 254) 54 25 :=
  upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 254 by decide)) upper_16_54

theorem lower_255_86553 : Lower (oddPrimorial 255) 86553 3404 :=
  lower_step 254 1613 86553 3429 25
    (by decide) prime_254 lower_254_86553 upper_254_54

theorem upper_255_54 : Upper (oddPrimorial 255) 54 25 :=
  upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 255 by decide)) upper_16_54

theorem lower_256_86553 : Lower (oddPrimorial 256) 86553 3379 :=
  lower_step 255 1619 86553 3404 25
    (by decide) prime_255 lower_255_86553 upper_255_54

theorem upper_256_54 : Upper (oddPrimorial 256) 54 25 :=
  upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 256 by decide)) upper_16_54

theorem lower_257_86553 : Lower (oddPrimorial 257) 86553 3354 :=
  lower_step 256 1621 86553 3379 25
    (by decide) prime_256 lower_256_86553 upper_256_54

theorem upper_257_54 : Upper (oddPrimorial 257) 54 25 :=
  upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 257 by decide)) upper_16_54

theorem lower_258_86553 : Lower (oddPrimorial 258) 86553 3329 :=
  lower_step 257 1627 86553 3354 25
    (by decide) prime_257 lower_257_86553 upper_257_54

theorem upper_6_53 : Upper (oddPrimorial 6) 53 25 :=
  upper_base 53 25 wheel_upper_53

theorem upper_7_53 : Upper (oddPrimorial 7) 53 25 :=
  upper_step 6 17 53 25 0
    (by decide) prime_6 upper_6_53 lower_6_3

theorem upper_8_53 : Upper (oddPrimorial 8) 53 25 :=
  upper_step 7 19 53 25 0
    (by decide) prime_7 upper_7_53 lower_7_2

theorem upper_9_53 : Upper (oddPrimorial 9) 53 25 :=
  upper_step 8 23 53 25 0
    (by decide) prime_8 upper_8_53 lower_8_2

theorem upper_10_53 : Upper (oddPrimorial 10) 53 25 :=
  upper_step 9 29 53 25 0
    (by decide) prime_9 upper_9_53 lower_9_1

theorem upper_11_53 : Upper (oddPrimorial 11) 53 25 :=
  upper_step 10 31 53 25 0
    (by decide) prime_10 upper_10_53 lower_10_1

theorem upper_12_53 : Upper (oddPrimorial 12) 53 25 :=
  upper_step 11 37 53 25 0
    (by decide) prime_11 upper_11_53 lower_11_1

theorem upper_13_53 : Upper (oddPrimorial 13) 53 25 :=
  upper_step 12 41 53 25 0
    (by decide) prime_12 upper_12_53 lower_12_1

theorem upper_14_53 : Upper (oddPrimorial 14) 53 25 :=
  upper_step 13 43 53 25 0
    (by decide) prime_13 upper_13_53 lower_13_1

theorem upper_15_53 : Upper (oddPrimorial 15) 53 25 :=
  upper_step 14 47 53 25 0
    (by decide) prime_14 upper_14_53 lower_14_1

theorem upper_16_53 : Upper (oddPrimorial 16) 53 25 :=
  upper_step 15 53 53 25 0
    (by decide) prime_15 upper_15_53 lower_15_1

theorem upper_258_53 : Upper (oddPrimorial 258) 53 25 :=
  upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 258 by decide)) upper_16_53

theorem lower_259_86553 : Lower (oddPrimorial 259) 86553 3304 :=
  lower_step 258 1637 86553 3329 25
    (by decide) prime_258 lower_258_86553 upper_258_53

theorem upper_259_53 : Upper (oddPrimorial 259) 53 25 :=
  upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 259 by decide)) upper_16_53

theorem lower_260_86553 : Lower (oddPrimorial 260) 86553 3279 :=
  lower_step 259 1657 86553 3304 25
    (by decide) prime_259 lower_259_86553 upper_259_53

theorem upper_260_53 : Upper (oddPrimorial 260) 53 25 :=
  upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 260 by decide)) upper_16_53

theorem lower_261_86553 : Lower (oddPrimorial 261) 86553 3254 :=
  lower_step 260 1663 86553 3279 25
    (by decide) prime_260 lower_260_86553 upper_260_53

theorem upper_6_52 : Upper (oddPrimorial 6) 52 25 :=
  upper_base 52 25 wheel_upper_52

theorem upper_7_52 : Upper (oddPrimorial 7) 52 25 :=
  upper_step 6 17 52 25 0
    (by decide) prime_6 upper_6_52 lower_6_3

theorem upper_8_52 : Upper (oddPrimorial 8) 52 25 :=
  upper_step 7 19 52 25 0
    (by decide) prime_7 upper_7_52 lower_7_2

theorem upper_9_52 : Upper (oddPrimorial 9) 52 25 :=
  upper_step 8 23 52 25 0
    (by decide) prime_8 upper_8_52 lower_8_2

theorem upper_10_52 : Upper (oddPrimorial 10) 52 25 :=
  upper_step 9 29 52 25 0
    (by decide) prime_9 upper_9_52 lower_9_1

theorem upper_11_52 : Upper (oddPrimorial 11) 52 25 :=
  upper_step 10 31 52 25 0
    (by decide) prime_10 upper_10_52 lower_10_1

theorem upper_12_52 : Upper (oddPrimorial 12) 52 25 :=
  upper_step 11 37 52 25 0
    (by decide) prime_11 upper_11_52 lower_11_1

theorem upper_13_52 : Upper (oddPrimorial 13) 52 25 :=
  upper_step 12 41 52 25 0
    (by decide) prime_12 upper_12_52 lower_12_1

theorem upper_14_52 : Upper (oddPrimorial 14) 52 25 :=
  upper_step 13 43 52 25 0
    (by decide) prime_13 upper_13_52 lower_13_1

theorem upper_15_52 : Upper (oddPrimorial 15) 52 25 :=
  upper_step 14 47 52 25 0
    (by decide) prime_14 upper_14_52 lower_14_1

theorem upper_261_52 : Upper (oddPrimorial 261) 52 25 :=
  upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 261 by decide)) upper_15_52

end JacobsthalH434
