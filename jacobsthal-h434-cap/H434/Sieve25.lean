import H434.Sieve24


namespace JacobsthalH434
open JacobsthalFormal

theorem lower_262_86553 : Lower (oddPrimorial 262) 86553 3229 :=
  lower_step 261 1667 86553 3254 25
    (by decide) prime_261 lower_261_86553 upper_261_52

theorem upper_262_52 : Upper (oddPrimorial 262) 52 25 :=
  upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 262 by decide)) upper_15_52

theorem lower_263_86553 : Lower (oddPrimorial 263) 86553 3204 :=
  lower_step 262 1669 86553 3229 25
    (by decide) prime_262 lower_262_86553 upper_262_52

theorem upper_263_52 : Upper (oddPrimorial 263) 52 25 :=
  upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 263 by decide)) upper_15_52

theorem lower_264_86553 : Lower (oddPrimorial 264) 86553 3179 :=
  lower_step 263 1693 86553 3204 25
    (by decide) prime_263 lower_263_86553 upper_263_52

theorem upper_264_52 : Upper (oddPrimorial 264) 52 25 :=
  upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 264 by decide)) upper_15_52

theorem lower_265_86553 : Lower (oddPrimorial 265) 86553 3154 :=
  lower_step 264 1697 86553 3179 25
    (by decide) prime_264 lower_264_86553 upper_264_52

theorem upper_6_51 : Upper (oddPrimorial 6) 51 25 :=
  upper_base 51 25 wheel_upper_51

theorem upper_7_51 : Upper (oddPrimorial 7) 51 25 :=
  upper_step 6 17 51 25 0
    (by decide) prime_6 upper_6_51 lower_6_3

theorem upper_8_51 : Upper (oddPrimorial 8) 51 25 :=
  upper_step 7 19 51 25 0
    (by decide) prime_7 upper_7_51 lower_7_2

theorem upper_9_51 : Upper (oddPrimorial 9) 51 25 :=
  upper_step 8 23 51 25 0
    (by decide) prime_8 upper_8_51 lower_8_2

theorem upper_10_51 : Upper (oddPrimorial 10) 51 25 :=
  upper_step 9 29 51 25 0
    (by decide) prime_9 upper_9_51 lower_9_1

theorem upper_11_51 : Upper (oddPrimorial 11) 51 25 :=
  upper_step 10 31 51 25 0
    (by decide) prime_10 upper_10_51 lower_10_1

theorem upper_12_51 : Upper (oddPrimorial 12) 51 25 :=
  upper_step 11 37 51 25 0
    (by decide) prime_11 upper_11_51 lower_11_1

theorem upper_13_51 : Upper (oddPrimorial 13) 51 25 :=
  upper_step 12 41 51 25 0
    (by decide) prime_12 upper_12_51 lower_12_1

theorem upper_14_51 : Upper (oddPrimorial 14) 51 25 :=
  upper_step 13 43 51 25 0
    (by decide) prime_13 upper_13_51 lower_13_1

theorem upper_15_51 : Upper (oddPrimorial 15) 51 25 :=
  upper_step 14 47 51 25 0
    (by decide) prime_14 upper_14_51 lower_14_1

theorem upper_265_51 : Upper (oddPrimorial 265) 51 25 :=
  upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 265 by decide)) upper_15_51

theorem lower_266_86553 : Lower (oddPrimorial 266) 86553 3129 :=
  lower_step 265 1699 86553 3154 25
    (by decide) prime_265 lower_265_86553 upper_265_51

theorem upper_266_51 : Upper (oddPrimorial 266) 51 25 :=
  upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 266 by decide)) upper_15_51

theorem lower_267_86553 : Lower (oddPrimorial 267) 86553 3104 :=
  lower_step 266 1709 86553 3129 25
    (by decide) prime_266 lower_266_86553 upper_266_51

theorem upper_267_51 : Upper (oddPrimorial 267) 51 25 :=
  upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 267 by decide)) upper_15_51

theorem lower_268_86553 : Lower (oddPrimorial 268) 86553 3079 :=
  lower_step 267 1721 86553 3104 25
    (by decide) prime_267 lower_267_86553 upper_267_51

theorem upper_268_51 : Upper (oddPrimorial 268) 51 25 :=
  upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 268 by decide)) upper_15_51

theorem lower_269_86553 : Lower (oddPrimorial 269) 86553 3054 :=
  lower_step 268 1723 86553 3079 25
    (by decide) prime_268 lower_268_86553 upper_268_51

theorem upper_6_50 : Upper (oddPrimorial 6) 50 24 :=
  upper_base 50 24 wheel_upper_50

theorem lower_6_2 : Lower (oddPrimorial 6) 2 0 :=
  lower_trivial _ _

theorem upper_7_50 : Upper (oddPrimorial 7) 50 24 :=
  upper_step 6 17 50 24 0
    (by decide) prime_6 upper_6_50 lower_6_2

theorem upper_8_50 : Upper (oddPrimorial 8) 50 24 :=
  upper_step 7 19 50 24 0
    (by decide) prime_7 upper_7_50 lower_7_2

theorem upper_9_50 : Upper (oddPrimorial 9) 50 24 :=
  upper_step 8 23 50 24 0
    (by decide) prime_8 upper_8_50 lower_8_2

theorem upper_10_50 : Upper (oddPrimorial 10) 50 24 :=
  upper_step 9 29 50 24 0
    (by decide) prime_9 upper_9_50 lower_9_1

theorem upper_11_50 : Upper (oddPrimorial 11) 50 24 :=
  upper_step 10 31 50 24 0
    (by decide) prime_10 upper_10_50 lower_10_1

theorem upper_12_50 : Upper (oddPrimorial 12) 50 24 :=
  upper_step 11 37 50 24 0
    (by decide) prime_11 upper_11_50 lower_11_1

theorem upper_13_50 : Upper (oddPrimorial 13) 50 24 :=
  upper_step 12 41 50 24 0
    (by decide) prime_12 upper_12_50 lower_12_1

theorem upper_14_50 : Upper (oddPrimorial 14) 50 24 :=
  upper_step 13 43 50 24 0
    (by decide) prime_13 upper_13_50 lower_13_1

theorem upper_15_50 : Upper (oddPrimorial 15) 50 24 :=
  upper_step 14 47 50 24 0
    (by decide) prime_14 upper_14_50 lower_14_1

theorem upper_269_50 : Upper (oddPrimorial 269) 50 24 :=
  upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 269 by decide)) upper_15_50

theorem lower_270_86553 : Lower (oddPrimorial 270) 86553 3030 :=
  lower_step 269 1733 86553 3054 24
    (by decide) prime_269 lower_269_86553 upper_269_50

theorem upper_270_50 : Upper (oddPrimorial 270) 50 24 :=
  upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 270 by decide)) upper_15_50

theorem lower_271_86553 : Lower (oddPrimorial 271) 86553 3006 :=
  lower_step 270 1741 86553 3030 24
    (by decide) prime_270 lower_270_86553 upper_270_50

theorem upper_271_50 : Upper (oddPrimorial 271) 50 24 :=
  upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 271 by decide)) upper_15_50

theorem lower_272_86553 : Lower (oddPrimorial 272) 86553 2982 :=
  lower_step 271 1747 86553 3006 24
    (by decide) prime_271 lower_271_86553 upper_271_50

theorem upper_272_50 : Upper (oddPrimorial 272) 50 24 :=
  upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 272 by decide)) upper_15_50

theorem lower_273_86553 : Lower (oddPrimorial 273) 86553 2958 :=
  lower_step 272 1753 86553 2982 24
    (by decide) prime_272 lower_272_86553 upper_272_50

theorem upper_273_50 : Upper (oddPrimorial 273) 50 24 :=
  upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 273 by decide)) upper_15_50

theorem lower_274_86553 : Lower (oddPrimorial 274) 86553 2934 :=
  lower_step 273 1759 86553 2958 24
    (by decide) prime_273 lower_273_86553 upper_273_50

theorem upper_6_49 : Upper (oddPrimorial 6) 49 24 :=
  upper_base 49 24 wheel_upper_49

theorem upper_7_49 : Upper (oddPrimorial 7) 49 24 :=
  upper_step 6 17 49 24 0
    (by decide) prime_6 upper_6_49 lower_6_2

theorem upper_8_49 : Upper (oddPrimorial 8) 49 24 :=
  upper_step 7 19 49 24 0
    (by decide) prime_7 upper_7_49 lower_7_2

theorem upper_9_49 : Upper (oddPrimorial 9) 49 24 :=
  upper_step 8 23 49 24 0
    (by decide) prime_8 upper_8_49 lower_8_2

theorem upper_10_49 : Upper (oddPrimorial 10) 49 24 :=
  upper_step 9 29 49 24 0
    (by decide) prime_9 upper_9_49 lower_9_1

theorem upper_11_49 : Upper (oddPrimorial 11) 49 24 :=
  upper_step 10 31 49 24 0
    (by decide) prime_10 upper_10_49 lower_10_1

theorem upper_12_49 : Upper (oddPrimorial 12) 49 24 :=
  upper_step 11 37 49 24 0
    (by decide) prime_11 upper_11_49 lower_11_1

theorem upper_13_49 : Upper (oddPrimorial 13) 49 24 :=
  upper_step 12 41 49 24 0
    (by decide) prime_12 upper_12_49 lower_12_1

theorem upper_14_49 : Upper (oddPrimorial 14) 49 24 :=
  upper_step 13 43 49 24 0
    (by decide) prime_13 upper_13_49 lower_13_1

theorem upper_15_49 : Upper (oddPrimorial 15) 49 24 :=
  upper_step 14 47 49 24 0
    (by decide) prime_14 upper_14_49 lower_14_1

theorem upper_274_49 : Upper (oddPrimorial 274) 49 24 :=
  upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 274 by decide)) upper_15_49

theorem lower_275_86553 : Lower (oddPrimorial 275) 86553 2910 :=
  lower_step 274 1777 86553 2934 24
    (by decide) prime_274 lower_274_86553 upper_274_49

theorem upper_275_49 : Upper (oddPrimorial 275) 49 24 :=
  upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 275 by decide)) upper_15_49

theorem lower_276_86553 : Lower (oddPrimorial 276) 86553 2886 :=
  lower_step 275 1783 86553 2910 24
    (by decide) prime_275 lower_275_86553 upper_275_49

theorem upper_276_49 : Upper (oddPrimorial 276) 49 24 :=
  upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 276 by decide)) upper_15_49

theorem lower_277_86553 : Lower (oddPrimorial 277) 86553 2862 :=
  lower_step 276 1787 86553 2886 24
    (by decide) prime_276 lower_276_86553 upper_276_49

theorem upper_277_49 : Upper (oddPrimorial 277) 49 24 :=
  upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 277 by decide)) upper_15_49

theorem lower_278_86553 : Lower (oddPrimorial 278) 86553 2838 :=
  lower_step 277 1789 86553 2862 24
    (by decide) prime_277 lower_277_86553 upper_277_49

theorem upper_278_49 : Upper (oddPrimorial 278) 49 24 :=
  upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 278 by decide)) upper_15_49

theorem lower_279_86553 : Lower (oddPrimorial 279) 86553 2814 :=
  lower_step 278 1801 86553 2838 24
    (by decide) prime_278 lower_278_86553 upper_278_49

theorem upper_6_48 : Upper (oddPrimorial 6) 48 23 :=
  upper_base 48 23 wheel_upper_48

theorem upper_7_48 : Upper (oddPrimorial 7) 48 23 :=
  upper_step 6 17 48 23 0
    (by decide) prime_6 upper_6_48 lower_6_2

theorem upper_8_48 : Upper (oddPrimorial 8) 48 23 :=
  upper_step 7 19 48 23 0
    (by decide) prime_7 upper_7_48 lower_7_2

theorem upper_9_48 : Upper (oddPrimorial 9) 48 23 :=
  upper_step 8 23 48 23 0
    (by decide) prime_8 upper_8_48 lower_8_2

theorem upper_10_48 : Upper (oddPrimorial 10) 48 23 :=
  upper_step 9 29 48 23 0
    (by decide) prime_9 upper_9_48 lower_9_1

theorem upper_11_48 : Upper (oddPrimorial 11) 48 23 :=
  upper_step 10 31 48 23 0
    (by decide) prime_10 upper_10_48 lower_10_1

theorem upper_12_48 : Upper (oddPrimorial 12) 48 23 :=
  upper_step 11 37 48 23 0
    (by decide) prime_11 upper_11_48 lower_11_1

theorem upper_13_48 : Upper (oddPrimorial 13) 48 23 :=
  upper_step 12 41 48 23 0
    (by decide) prime_12 upper_12_48 lower_12_1

theorem upper_14_48 : Upper (oddPrimorial 14) 48 23 :=
  upper_step 13 43 48 23 0
    (by decide) prime_13 upper_13_48 lower_13_1

theorem upper_15_48 : Upper (oddPrimorial 15) 48 23 :=
  upper_step 14 47 48 23 0
    (by decide) prime_14 upper_14_48 lower_14_1

theorem upper_279_48 : Upper (oddPrimorial 279) 48 23 :=
  upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 279 by decide)) upper_15_48

theorem lower_280_86553 : Lower (oddPrimorial 280) 86553 2791 :=
  lower_step 279 1811 86553 2814 23
    (by decide) prime_279 lower_279_86553 upper_279_48

theorem upper_280_48 : Upper (oddPrimorial 280) 48 23 :=
  upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 280 by decide)) upper_15_48

theorem lower_281_86553 : Lower (oddPrimorial 281) 86553 2768 :=
  lower_step 280 1823 86553 2791 23
    (by decide) prime_280 lower_280_86553 upper_280_48

theorem upper_281_48 : Upper (oddPrimorial 281) 48 23 :=
  upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 281 by decide)) upper_15_48

theorem lower_282_86553 : Lower (oddPrimorial 282) 86553 2745 :=
  lower_step 281 1831 86553 2768 23
    (by decide) prime_281 lower_281_86553 upper_281_48

theorem upper_6_47 : Upper (oddPrimorial 6) 47 23 :=
  upper_base 47 23 wheel_upper_47

theorem upper_7_47 : Upper (oddPrimorial 7) 47 23 :=
  upper_step 6 17 47 23 0
    (by decide) prime_6 upper_6_47 lower_6_2

theorem upper_8_47 : Upper (oddPrimorial 8) 47 23 :=
  upper_step 7 19 47 23 0
    (by decide) prime_7 upper_7_47 lower_7_2

theorem upper_9_47 : Upper (oddPrimorial 9) 47 23 :=
  upper_step 8 23 47 23 0
    (by decide) prime_8 upper_8_47 lower_8_2

theorem upper_10_47 : Upper (oddPrimorial 10) 47 23 :=
  upper_step 9 29 47 23 0
    (by decide) prime_9 upper_9_47 lower_9_1

theorem upper_11_47 : Upper (oddPrimorial 11) 47 23 :=
  upper_step 10 31 47 23 0
    (by decide) prime_10 upper_10_47 lower_10_1

theorem upper_12_47 : Upper (oddPrimorial 12) 47 23 :=
  upper_step 11 37 47 23 0
    (by decide) prime_11 upper_11_47 lower_11_1

theorem upper_13_47 : Upper (oddPrimorial 13) 47 23 :=
  upper_step 12 41 47 23 0
    (by decide) prime_12 upper_12_47 lower_12_1

theorem upper_14_47 : Upper (oddPrimorial 14) 47 23 :=
  upper_step 13 43 47 23 0
    (by decide) prime_13 upper_13_47 lower_13_1

theorem upper_15_47 : Upper (oddPrimorial 15) 47 23 :=
  upper_step 14 47 47 23 0
    (by decide) prime_14 upper_14_47 lower_14_1

theorem upper_282_47 : Upper (oddPrimorial 282) 47 23 :=
  upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 282 by decide)) upper_15_47

theorem lower_283_86553 : Lower (oddPrimorial 283) 86553 2722 :=
  lower_step 282 1847 86553 2745 23
    (by decide) prime_282 lower_282_86553 upper_282_47

theorem upper_283_47 : Upper (oddPrimorial 283) 47 23 :=
  upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 283 by decide)) upper_15_47

theorem lower_284_86553 : Lower (oddPrimorial 284) 86553 2699 :=
  lower_step 283 1861 86553 2722 23
    (by decide) prime_283 lower_283_86553 upper_283_47

theorem upper_284_47 : Upper (oddPrimorial 284) 47 23 :=
  upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 284 by decide)) upper_15_47

theorem lower_285_86553 : Lower (oddPrimorial 285) 86553 2676 :=
  lower_step 284 1867 86553 2699 23
    (by decide) prime_284 lower_284_86553 upper_284_47

theorem upper_285_47 : Upper (oddPrimorial 285) 47 23 :=
  upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 285 by decide)) upper_15_47

theorem lower_286_86553 : Lower (oddPrimorial 286) 86553 2653 :=
  lower_step 285 1871 86553 2676 23
    (by decide) prime_285 lower_285_86553 upper_285_47

theorem upper_286_47 : Upper (oddPrimorial 286) 47 23 :=
  upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 286 by decide)) upper_15_47

theorem lower_287_86553 : Lower (oddPrimorial 287) 86553 2630 :=
  lower_step 286 1873 86553 2653 23
    (by decide) prime_286 lower_286_86553 upper_286_47

theorem upper_287_47 : Upper (oddPrimorial 287) 47 23 :=
  upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 287 by decide)) upper_15_47

theorem lower_288_86553 : Lower (oddPrimorial 288) 86553 2607 :=
  lower_step 287 1877 86553 2630 23
    (by decide) prime_287 lower_287_86553 upper_287_47

theorem upper_288_47 : Upper (oddPrimorial 288) 47 23 :=
  upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 288 by decide)) upper_15_47

theorem lower_289_86553 : Lower (oddPrimorial 289) 86553 2584 :=
  lower_step 288 1879 86553 2607 23
    (by decide) prime_288 lower_288_86553 upper_288_47

theorem upper_6_46 : Upper (oddPrimorial 6) 46 22 :=
  upper_base 46 22 wheel_upper_46

theorem upper_7_46 : Upper (oddPrimorial 7) 46 22 :=
  upper_step 6 17 46 22 0
    (by decide) prime_6 upper_6_46 lower_6_2

theorem upper_8_46 : Upper (oddPrimorial 8) 46 22 :=
  upper_step 7 19 46 22 0
    (by decide) prime_7 upper_7_46 lower_7_2

theorem upper_9_46 : Upper (oddPrimorial 9) 46 22 :=
  upper_step 8 23 46 22 0
    (by decide) prime_8 upper_8_46 lower_8_2

theorem upper_10_46 : Upper (oddPrimorial 10) 46 22 :=
  upper_step 9 29 46 22 0
    (by decide) prime_9 upper_9_46 lower_9_1

theorem upper_11_46 : Upper (oddPrimorial 11) 46 22 :=
  upper_step 10 31 46 22 0
    (by decide) prime_10 upper_10_46 lower_10_1

theorem upper_12_46 : Upper (oddPrimorial 12) 46 22 :=
  upper_step 11 37 46 22 0
    (by decide) prime_11 upper_11_46 lower_11_1

theorem upper_13_46 : Upper (oddPrimorial 13) 46 22 :=
  upper_step 12 41 46 22 0
    (by decide) prime_12 upper_12_46 lower_12_1

theorem upper_14_46 : Upper (oddPrimorial 14) 46 22 :=
  upper_step 13 43 46 22 0
    (by decide) prime_13 upper_13_46 lower_13_1

theorem upper_289_46 : Upper (oddPrimorial 289) 46 22 :=
  upper_divisor_mono (oddPrimorial_dvd (show 14 ≤ 289 by decide)) upper_14_46

theorem lower_290_86553 : Lower (oddPrimorial 290) 86553 2562 :=
  lower_step 289 1889 86553 2584 22
    (by decide) prime_289 lower_289_86553 upper_289_46

theorem upper_290_46 : Upper (oddPrimorial 290) 46 22 :=
  upper_divisor_mono (oddPrimorial_dvd (show 14 ≤ 290 by decide)) upper_14_46

theorem lower_291_86553 : Lower (oddPrimorial 291) 86553 2540 :=
  lower_step 290 1901 86553 2562 22
    (by decide) prime_290 lower_290_86553 upper_290_46

theorem upper_291_46 : Upper (oddPrimorial 291) 46 22 :=
  upper_divisor_mono (oddPrimorial_dvd (show 14 ≤ 291 by decide)) upper_14_46

theorem lower_292_86553 : Lower (oddPrimorial 292) 86553 2518 :=
  lower_step 291 1907 86553 2540 22
    (by decide) prime_291 lower_291_86553 upper_291_46

theorem upper_292_46 : Upper (oddPrimorial 292) 46 22 :=
  upper_divisor_mono (oddPrimorial_dvd (show 14 ≤ 292 by decide)) upper_14_46

theorem lower_293_86553 : Lower (oddPrimorial 293) 86553 2496 :=
  lower_step 292 1913 86553 2518 22
    (by decide) prime_292 lower_292_86553 upper_292_46

theorem upper_6_45 : Upper (oddPrimorial 6) 45 21 :=
  upper_base 45 21 wheel_upper_45

theorem upper_7_45 : Upper (oddPrimorial 7) 45 21 :=
  upper_step 6 17 45 21 0
    (by decide) prime_6 upper_6_45 lower_6_2

theorem upper_8_45 : Upper (oddPrimorial 8) 45 21 :=
  upper_step 7 19 45 21 0
    (by decide) prime_7 upper_7_45 lower_7_2

theorem lower_8_1 : Lower (oddPrimorial 8) 1 0 :=
  lower_trivial _ _

theorem upper_9_45 : Upper (oddPrimorial 9) 45 21 :=
  upper_step 8 23 45 21 0
    (by decide) prime_8 upper_8_45 lower_8_1

theorem upper_10_45 : Upper (oddPrimorial 10) 45 21 :=
  upper_step 9 29 45 21 0
    (by decide) prime_9 upper_9_45 lower_9_1

theorem upper_11_45 : Upper (oddPrimorial 11) 45 21 :=
  upper_step 10 31 45 21 0
    (by decide) prime_10 upper_10_45 lower_10_1

theorem upper_12_45 : Upper (oddPrimorial 12) 45 21 :=
  upper_step 11 37 45 21 0
    (by decide) prime_11 upper_11_45 lower_11_1

theorem upper_13_45 : Upper (oddPrimorial 13) 45 21 :=
  upper_step 12 41 45 21 0
    (by decide) prime_12 upper_12_45 lower_12_1

theorem upper_14_45 : Upper (oddPrimorial 14) 45 21 :=
  upper_step 13 43 45 21 0
    (by decide) prime_13 upper_13_45 lower_13_1

theorem upper_293_45 : Upper (oddPrimorial 293) 45 21 :=
  upper_divisor_mono (oddPrimorial_dvd (show 14 ≤ 293 by decide)) upper_14_45

theorem lower_294_86553 : Lower (oddPrimorial 294) 86553 2475 :=
  lower_step 293 1931 86553 2496 21
    (by decide) prime_293 lower_293_86553 upper_293_45

theorem upper_294_45 : Upper (oddPrimorial 294) 45 21 :=
  upper_divisor_mono (oddPrimorial_dvd (show 14 ≤ 294 by decide)) upper_14_45

theorem lower_295_86553 : Lower (oddPrimorial 295) 86553 2454 :=
  lower_step 294 1933 86553 2475 21
    (by decide) prime_294 lower_294_86553 upper_294_45

theorem upper_295_45 : Upper (oddPrimorial 295) 45 21 :=
  upper_divisor_mono (oddPrimorial_dvd (show 14 ≤ 295 by decide)) upper_14_45

theorem lower_296_86553 : Lower (oddPrimorial 296) 86553 2433 :=
  lower_step 295 1949 86553 2454 21
    (by decide) prime_295 lower_295_86553 upper_295_45

theorem upper_296_45 : Upper (oddPrimorial 296) 45 21 :=
  upper_divisor_mono (oddPrimorial_dvd (show 14 ≤ 296 by decide)) upper_14_45

theorem lower_297_86553 : Lower (oddPrimorial 297) 86553 2412 :=
  lower_step 296 1951 86553 2433 21
    (by decide) prime_296 lower_296_86553 upper_296_45

theorem upper_6_44 : Upper (oddPrimorial 6) 44 21 :=
  upper_base 44 21 wheel_upper_44

theorem upper_7_44 : Upper (oddPrimorial 7) 44 21 :=
  upper_step 6 17 44 21 0
    (by decide) prime_6 upper_6_44 lower_6_2

theorem upper_8_44 : Upper (oddPrimorial 8) 44 21 :=
  upper_step 7 19 44 21 0
    (by decide) prime_7 upper_7_44 lower_7_2

theorem upper_9_44 : Upper (oddPrimorial 9) 44 21 :=
  upper_step 8 23 44 21 0
    (by decide) prime_8 upper_8_44 lower_8_1

theorem upper_10_44 : Upper (oddPrimorial 10) 44 21 :=
  upper_step 9 29 44 21 0
    (by decide) prime_9 upper_9_44 lower_9_1

theorem upper_11_44 : Upper (oddPrimorial 11) 44 21 :=
  upper_step 10 31 44 21 0
    (by decide) prime_10 upper_10_44 lower_10_1

theorem upper_12_44 : Upper (oddPrimorial 12) 44 21 :=
  upper_step 11 37 44 21 0
    (by decide) prime_11 upper_11_44 lower_11_1

theorem upper_13_44 : Upper (oddPrimorial 13) 44 21 :=
  upper_step 12 41 44 21 0
    (by decide) prime_12 upper_12_44 lower_12_1

theorem upper_14_44 : Upper (oddPrimorial 14) 44 21 :=
  upper_step 13 43 44 21 0
    (by decide) prime_13 upper_13_44 lower_13_1

theorem upper_297_44 : Upper (oddPrimorial 297) 44 21 :=
  upper_divisor_mono (oddPrimorial_dvd (show 14 ≤ 297 by decide)) upper_14_44

theorem lower_298_86553 : Lower (oddPrimorial 298) 86553 2391 :=
  lower_step 297 1973 86553 2412 21
    (by decide) prime_297 lower_297_86553 upper_297_44

theorem upper_298_44 : Upper (oddPrimorial 298) 44 21 :=
  upper_divisor_mono (oddPrimorial_dvd (show 14 ≤ 298 by decide)) upper_14_44

theorem lower_299_86553 : Lower (oddPrimorial 299) 86553 2370 :=
  lower_step 298 1979 86553 2391 21
    (by decide) prime_298 lower_298_86553 upper_298_44

theorem upper_299_44 : Upper (oddPrimorial 299) 44 21 :=
  upper_divisor_mono (oddPrimorial_dvd (show 14 ≤ 299 by decide)) upper_14_44

theorem lower_300_86553 : Lower (oddPrimorial 300) 86553 2349 :=
  lower_step 299 1987 86553 2370 21
    (by decide) prime_299 lower_299_86553 upper_299_44

theorem upper_300_44 : Upper (oddPrimorial 300) 44 21 :=
  upper_divisor_mono (oddPrimorial_dvd (show 14 ≤ 300 by decide)) upper_14_44

theorem lower_301_86553 : Lower (oddPrimorial 301) 86553 2328 :=
  lower_step 300 1993 86553 2349 21
    (by decide) prime_300 lower_300_86553 upper_300_44

theorem upper_301_44 : Upper (oddPrimorial 301) 44 21 :=
  upper_divisor_mono (oddPrimorial_dvd (show 14 ≤ 301 by decide)) upper_14_44

theorem lower_302_86553 : Lower (oddPrimorial 302) 86553 2307 :=
  lower_step 301 1997 86553 2328 21
    (by decide) prime_301 lower_301_86553 upper_301_44

theorem upper_302_44 : Upper (oddPrimorial 302) 44 21 :=
  upper_divisor_mono (oddPrimorial_dvd (show 14 ≤ 302 by decide)) upper_14_44

theorem lower_303_86553 : Lower (oddPrimorial 303) 86553 2286 :=
  lower_step 302 1999 86553 2307 21
    (by decide) prime_302 lower_302_86553 upper_302_44

theorem upper_303_44 : Upper (oddPrimorial 303) 44 21 :=
  upper_divisor_mono (oddPrimorial_dvd (show 14 ≤ 303 by decide)) upper_14_44

theorem lower_304_86553 : Lower (oddPrimorial 304) 86553 2265 :=
  lower_step 303 2003 86553 2286 21
    (by decide) prime_303 lower_303_86553 upper_303_44

theorem upper_304_44 : Upper (oddPrimorial 304) 44 21 :=
  upper_divisor_mono (oddPrimorial_dvd (show 14 ≤ 304 by decide)) upper_14_44

theorem lower_305_86553 : Lower (oddPrimorial 305) 86553 2244 :=
  lower_step 304 2011 86553 2265 21
    (by decide) prime_304 lower_304_86553 upper_304_44

theorem upper_6_43 : Upper (oddPrimorial 6) 43 21 :=
  upper_base 43 21 wheel_upper_43

theorem upper_7_43 : Upper (oddPrimorial 7) 43 21 :=
  upper_step 6 17 43 21 0
    (by decide) prime_6 upper_6_43 lower_6_2

theorem upper_8_43 : Upper (oddPrimorial 8) 43 21 :=
  upper_step 7 19 43 21 0
    (by decide) prime_7 upper_7_43 lower_7_2

theorem upper_9_43 : Upper (oddPrimorial 9) 43 21 :=
  upper_step 8 23 43 21 0
    (by decide) prime_8 upper_8_43 lower_8_1

theorem upper_10_43 : Upper (oddPrimorial 10) 43 21 :=
  upper_step 9 29 43 21 0
    (by decide) prime_9 upper_9_43 lower_9_1

theorem upper_11_43 : Upper (oddPrimorial 11) 43 21 :=
  upper_step 10 31 43 21 0
    (by decide) prime_10 upper_10_43 lower_10_1

theorem upper_12_43 : Upper (oddPrimorial 12) 43 21 :=
  upper_step 11 37 43 21 0
    (by decide) prime_11 upper_11_43 lower_11_1

theorem upper_13_43 : Upper (oddPrimorial 13) 43 21 :=
  upper_step 12 41 43 21 0
    (by decide) prime_12 upper_12_43 lower_12_1

theorem upper_14_43 : Upper (oddPrimorial 14) 43 21 :=
  upper_step 13 43 43 21 0
    (by decide) prime_13 upper_13_43 lower_13_1

theorem upper_305_43 : Upper (oddPrimorial 305) 43 21 :=
  upper_divisor_mono (oddPrimorial_dvd (show 14 ≤ 305 by decide)) upper_14_43

theorem lower_306_86553 : Lower (oddPrimorial 306) 86553 2223 :=
  lower_step 305 2017 86553 2244 21
    (by decide) prime_305 lower_305_86553 upper_305_43

theorem upper_306_43 : Upper (oddPrimorial 306) 43 21 :=
  upper_divisor_mono (oddPrimorial_dvd (show 14 ≤ 306 by decide)) upper_14_43

theorem lower_307_86553 : Lower (oddPrimorial 307) 86553 2202 :=
  lower_step 306 2027 86553 2223 21
    (by decide) prime_306 lower_306_86553 upper_306_43

theorem upper_307_43 : Upper (oddPrimorial 307) 43 21 :=
  upper_divisor_mono (oddPrimorial_dvd (show 14 ≤ 307 by decide)) upper_14_43

theorem lower_308_86553 : Lower (oddPrimorial 308) 86553 2181 :=
  lower_step 307 2029 86553 2202 21
    (by decide) prime_307 lower_307_86553 upper_307_43

theorem upper_308_43 : Upper (oddPrimorial 308) 43 21 :=
  upper_divisor_mono (oddPrimorial_dvd (show 14 ≤ 308 by decide)) upper_14_43

theorem lower_309_86553 : Lower (oddPrimorial 309) 86553 2160 :=
  lower_step 308 2039 86553 2181 21
    (by decide) prime_308 lower_308_86553 upper_308_43

theorem upper_309_43 : Upper (oddPrimorial 309) 43 21 :=
  upper_divisor_mono (oddPrimorial_dvd (show 14 ≤ 309 by decide)) upper_14_43

theorem lower_310_86553 : Lower (oddPrimorial 310) 86553 2139 :=
  lower_step 309 2053 86553 2160 21
    (by decide) prime_309 lower_309_86553 upper_309_43

theorem upper_6_42 : Upper (oddPrimorial 6) 42 20 :=
  upper_base 42 20 wheel_upper_42

theorem upper_7_42 : Upper (oddPrimorial 7) 42 20 :=
  upper_step 6 17 42 20 0
    (by decide) prime_6 upper_6_42 lower_6_2

theorem upper_8_42 : Upper (oddPrimorial 8) 42 20 :=
  upper_step 7 19 42 20 0
    (by decide) prime_7 upper_7_42 lower_7_2

theorem upper_9_42 : Upper (oddPrimorial 9) 42 20 :=
  upper_step 8 23 42 20 0
    (by decide) prime_8 upper_8_42 lower_8_1

theorem upper_10_42 : Upper (oddPrimorial 10) 42 20 :=
  upper_step 9 29 42 20 0
    (by decide) prime_9 upper_9_42 lower_9_1

theorem upper_11_42 : Upper (oddPrimorial 11) 42 20 :=
  upper_step 10 31 42 20 0
    (by decide) prime_10 upper_10_42 lower_10_1

theorem upper_12_42 : Upper (oddPrimorial 12) 42 20 :=
  upper_step 11 37 42 20 0
    (by decide) prime_11 upper_11_42 lower_11_1

theorem upper_13_42 : Upper (oddPrimorial 13) 42 20 :=
  upper_step 12 41 42 20 0
    (by decide) prime_12 upper_12_42 lower_12_1

theorem upper_310_42 : Upper (oddPrimorial 310) 42 20 :=
  upper_divisor_mono (oddPrimorial_dvd (show 13 ≤ 310 by decide)) upper_13_42

theorem lower_311_86553 : Lower (oddPrimorial 311) 86553 2119 :=
  lower_step 310 2063 86553 2139 20
    (by decide) prime_310 lower_310_86553 upper_310_42

theorem upper_311_42 : Upper (oddPrimorial 311) 42 20 :=
  upper_divisor_mono (oddPrimorial_dvd (show 13 ≤ 311 by decide)) upper_13_42

theorem lower_312_86553 : Lower (oddPrimorial 312) 86553 2099 :=
  lower_step 311 2069 86553 2119 20
    (by decide) prime_311 lower_311_86553 upper_311_42

theorem upper_312_42 : Upper (oddPrimorial 312) 42 20 :=
  upper_divisor_mono (oddPrimorial_dvd (show 13 ≤ 312 by decide)) upper_13_42

theorem lower_313_86553 : Lower (oddPrimorial 313) 86553 2079 :=
  lower_step 312 2081 86553 2099 20
    (by decide) prime_312 lower_312_86553 upper_312_42

theorem upper_313_42 : Upper (oddPrimorial 313) 42 20 :=
  upper_divisor_mono (oddPrimorial_dvd (show 13 ≤ 313 by decide)) upper_13_42

theorem lower_314_86553 : Lower (oddPrimorial 314) 86553 2059 :=
  lower_step 313 2083 86553 2079 20
    (by decide) prime_313 lower_313_86553 upper_313_42

theorem upper_314_42 : Upper (oddPrimorial 314) 42 20 :=
  upper_divisor_mono (oddPrimorial_dvd (show 13 ≤ 314 by decide)) upper_13_42

theorem lower_315_86553 : Lower (oddPrimorial 315) 86553 2039 :=
  lower_step 314 2087 86553 2059 20
    (by decide) prime_314 lower_314_86553 upper_314_42

theorem upper_315_42 : Upper (oddPrimorial 315) 42 20 :=
  upper_divisor_mono (oddPrimorial_dvd (show 13 ≤ 315 by decide)) upper_13_42

theorem lower_316_86553 : Lower (oddPrimorial 316) 86553 2019 :=
  lower_step 315 2089 86553 2039 20
    (by decide) prime_315 lower_315_86553 upper_315_42

theorem upper_316_42 : Upper (oddPrimorial 316) 42 20 :=
  upper_divisor_mono (oddPrimorial_dvd (show 13 ≤ 316 by decide)) upper_13_42

theorem lower_317_86553 : Lower (oddPrimorial 317) 86553 1999 :=
  lower_step 316 2099 86553 2019 20
    (by decide) prime_316 lower_316_86553 upper_316_42

theorem upper_317_42 : Upper (oddPrimorial 317) 42 20 :=
  upper_divisor_mono (oddPrimorial_dvd (show 13 ≤ 317 by decide)) upper_13_42

theorem lower_318_86553 : Lower (oddPrimorial 318) 86553 1979 :=
  lower_step 317 2111 86553 1999 20
    (by decide) prime_317 lower_317_86553 upper_317_42

theorem upper_6_41 : Upper (oddPrimorial 6) 41 20 :=
  upper_base 41 20 wheel_upper_41

theorem upper_7_41 : Upper (oddPrimorial 7) 41 20 :=
  upper_step 6 17 41 20 0
    (by decide) prime_6 upper_6_41 lower_6_2

theorem upper_8_41 : Upper (oddPrimorial 8) 41 20 :=
  upper_step 7 19 41 20 0
    (by decide) prime_7 upper_7_41 lower_7_2

theorem upper_9_41 : Upper (oddPrimorial 9) 41 20 :=
  upper_step 8 23 41 20 0
    (by decide) prime_8 upper_8_41 lower_8_1

theorem upper_10_41 : Upper (oddPrimorial 10) 41 20 :=
  upper_step 9 29 41 20 0
    (by decide) prime_9 upper_9_41 lower_9_1

theorem upper_11_41 : Upper (oddPrimorial 11) 41 20 :=
  upper_step 10 31 41 20 0
    (by decide) prime_10 upper_10_41 lower_10_1

theorem upper_12_41 : Upper (oddPrimorial 12) 41 20 :=
  upper_step 11 37 41 20 0
    (by decide) prime_11 upper_11_41 lower_11_1

theorem upper_13_41 : Upper (oddPrimorial 13) 41 20 :=
  upper_step 12 41 41 20 0
    (by decide) prime_12 upper_12_41 lower_12_1

theorem upper_318_41 : Upper (oddPrimorial 318) 41 20 :=
  upper_divisor_mono (oddPrimorial_dvd (show 13 ≤ 318 by decide)) upper_13_41

theorem lower_319_86553 : Lower (oddPrimorial 319) 86553 1959 :=
  lower_step 318 2113 86553 1979 20
    (by decide) prime_318 lower_318_86553 upper_318_41

theorem upper_319_41 : Upper (oddPrimorial 319) 41 20 :=
  upper_divisor_mono (oddPrimorial_dvd (show 13 ≤ 319 by decide)) upper_13_41

theorem lower_320_86553 : Lower (oddPrimorial 320) 86553 1939 :=
  lower_step 319 2129 86553 1959 20
    (by decide) prime_319 lower_319_86553 upper_319_41

theorem upper_320_41 : Upper (oddPrimorial 320) 41 20 :=
  upper_divisor_mono (oddPrimorial_dvd (show 13 ≤ 320 by decide)) upper_13_41

theorem lower_321_86553 : Lower (oddPrimorial 321) 86553 1919 :=
  lower_step 320 2131 86553 1939 20
    (by decide) prime_320 lower_320_86553 upper_320_41

theorem upper_321_41 : Upper (oddPrimorial 321) 41 20 :=
  upper_divisor_mono (oddPrimorial_dvd (show 13 ≤ 321 by decide)) upper_13_41

theorem lower_322_86553 : Lower (oddPrimorial 322) 86553 1899 :=
  lower_step 321 2137 86553 1919 20
    (by decide) prime_321 lower_321_86553 upper_321_41

theorem upper_322_41 : Upper (oddPrimorial 322) 41 20 :=
  upper_divisor_mono (oddPrimorial_dvd (show 13 ≤ 322 by decide)) upper_13_41

theorem lower_323_86553 : Lower (oddPrimorial 323) 86553 1879 :=
  lower_step 322 2141 86553 1899 20
    (by decide) prime_322 lower_322_86553 upper_322_41

theorem upper_323_41 : Upper (oddPrimorial 323) 41 20 :=
  upper_divisor_mono (oddPrimorial_dvd (show 13 ≤ 323 by decide)) upper_13_41

theorem lower_324_86553 : Lower (oddPrimorial 324) 86553 1859 :=
  lower_step 323 2143 86553 1879 20
    (by decide) prime_323 lower_323_86553 upper_323_41

theorem upper_324_41 : Upper (oddPrimorial 324) 41 20 :=
  upper_divisor_mono (oddPrimorial_dvd (show 13 ≤ 324 by decide)) upper_13_41

theorem lower_325_86553 : Lower (oddPrimorial 325) 86553 1839 :=
  lower_step 324 2153 86553 1859 20
    (by decide) prime_324 lower_324_86553 upper_324_41

theorem upper_325_41 : Upper (oddPrimorial 325) 41 20 :=
  upper_divisor_mono (oddPrimorial_dvd (show 13 ≤ 325 by decide)) upper_13_41

theorem lower_326_86553 : Lower (oddPrimorial 326) 86553 1819 :=
  lower_step 325 2161 86553 1839 20
    (by decide) prime_325 lower_325_86553 upper_325_41

theorem upper_6_40 : Upper (oddPrimorial 6) 40 19 :=
  upper_base 40 19 wheel_upper_40

theorem upper_7_40 : Upper (oddPrimorial 7) 40 19 :=
  upper_step 6 17 40 19 0
    (by decide) prime_6 upper_6_40 lower_6_2

theorem upper_8_40 : Upper (oddPrimorial 8) 40 19 :=
  upper_step 7 19 40 19 0
    (by decide) prime_7 upper_7_40 lower_7_2

theorem upper_9_40 : Upper (oddPrimorial 9) 40 19 :=
  upper_step 8 23 40 19 0
    (by decide) prime_8 upper_8_40 lower_8_1

theorem upper_10_40 : Upper (oddPrimorial 10) 40 19 :=
  upper_step 9 29 40 19 0
    (by decide) prime_9 upper_9_40 lower_9_1

theorem upper_11_40 : Upper (oddPrimorial 11) 40 19 :=
  upper_step 10 31 40 19 0
    (by decide) prime_10 upper_10_40 lower_10_1

theorem upper_12_40 : Upper (oddPrimorial 12) 40 19 :=
  upper_step 11 37 40 19 0
    (by decide) prime_11 upper_11_40 lower_11_1

theorem upper_326_40 : Upper (oddPrimorial 326) 40 19 :=
  upper_divisor_mono (oddPrimorial_dvd (show 12 ≤ 326 by decide)) upper_12_40

theorem lower_327_86553 : Lower (oddPrimorial 327) 86553 1800 :=
  lower_step 326 2179 86553 1819 19
    (by decide) prime_326 lower_326_86553 upper_326_40

theorem upper_327_40 : Upper (oddPrimorial 327) 40 19 :=
  upper_divisor_mono (oddPrimorial_dvd (show 12 ≤ 327 by decide)) upper_12_40

theorem lower_328_86553 : Lower (oddPrimorial 328) 86553 1781 :=
  lower_step 327 2203 86553 1800 19
    (by decide) prime_327 lower_327_86553 upper_327_40

theorem upper_328_40 : Upper (oddPrimorial 328) 40 19 :=
  upper_divisor_mono (oddPrimorial_dvd (show 12 ≤ 328 by decide)) upper_12_40

theorem lower_329_86553 : Lower (oddPrimorial 329) 86553 1762 :=
  lower_step 328 2207 86553 1781 19
    (by decide) prime_328 lower_328_86553 upper_328_40

theorem upper_329_40 : Upper (oddPrimorial 329) 40 19 :=
  upper_divisor_mono (oddPrimorial_dvd (show 12 ≤ 329 by decide)) upper_12_40

theorem lower_330_86553 : Lower (oddPrimorial 330) 86553 1743 :=
  lower_step 329 2213 86553 1762 19
    (by decide) prime_329 lower_329_86553 upper_329_40

theorem upper_6_39 : Upper (oddPrimorial 6) 39 19 :=
  upper_base 39 19 wheel_upper_39

theorem upper_7_39 : Upper (oddPrimorial 7) 39 19 :=
  upper_step 6 17 39 19 0
    (by decide) prime_6 upper_6_39 lower_6_2

end JacobsthalH434
