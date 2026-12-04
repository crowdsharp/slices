import H335.Sieve14


namespace JacobsthalH335
open JacobsthalFormal

theorem lower_260_45831 : Lower (oddPrimorial 260) 45831 993 :=
  lower_step 259 1657 45831 1007 14
    (by decide) prime_259 lower_259_45831 upper_259_28

theorem upper_260_28 : Upper (oddPrimorial 260) 28 14 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 260 by decide)) upper_9_28

theorem lower_261_45831 : Lower (oddPrimorial 261) 45831 979 :=
  lower_step 260 1663 45831 993 14
    (by decide) prime_260 lower_260_45831 upper_260_28

theorem upper_261_28 : Upper (oddPrimorial 261) 28 14 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 261 by decide)) upper_9_28

theorem lower_262_45831 : Lower (oddPrimorial 262) 45831 965 :=
  lower_step 261 1667 45831 979 14
    (by decide) prime_261 lower_261_45831 upper_261_28

theorem upper_262_28 : Upper (oddPrimorial 262) 28 14 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 262 by decide)) upper_9_28

theorem lower_263_45831 : Lower (oddPrimorial 263) 45831 951 :=
  lower_step 262 1669 45831 965 14
    (by decide) prime_262 lower_262_45831 upper_262_28

theorem upper_263_28 : Upper (oddPrimorial 263) 28 14 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 263 by decide)) upper_9_28

theorem lower_264_45831 : Lower (oddPrimorial 264) 45831 937 :=
  lower_step 263 1693 45831 951 14
    (by decide) prime_263 lower_263_45831 upper_263_28

theorem upper_264_28 : Upper (oddPrimorial 264) 28 14 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 264 by decide)) upper_9_28

theorem lower_265_45831 : Lower (oddPrimorial 265) 45831 923 :=
  lower_step 264 1697 45831 937 14
    (by decide) prime_264 lower_264_45831 upper_264_28

theorem upper_6_27 : Upper (oddPrimorial 6) 27 14 :=
  upper_base 27 14 wheel_upper_27

theorem upper_7_27 : Upper (oddPrimorial 7) 27 14 :=
  upper_step 6 17 27 14 0
    (by decide) prime_6 upper_6_27 lower_6_1

theorem upper_8_27 : Upper (oddPrimorial 8) 27 14 :=
  upper_step 7 19 27 14 0
    (by decide) prime_7 upper_7_27 lower_7_1

theorem upper_9_27 : Upper (oddPrimorial 9) 27 14 :=
  upper_step 8 23 27 14 0
    (by decide) prime_8 upper_8_27 lower_8_1

theorem upper_265_27 : Upper (oddPrimorial 265) 27 14 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 265 by decide)) upper_9_27

theorem lower_266_45831 : Lower (oddPrimorial 266) 45831 909 :=
  lower_step 265 1699 45831 923 14
    (by decide) prime_265 lower_265_45831 upper_265_27

theorem upper_266_27 : Upper (oddPrimorial 266) 27 14 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 266 by decide)) upper_9_27

theorem lower_267_45831 : Lower (oddPrimorial 267) 45831 895 :=
  lower_step 266 1709 45831 909 14
    (by decide) prime_266 lower_266_45831 upper_266_27

theorem upper_267_27 : Upper (oddPrimorial 267) 27 14 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 267 by decide)) upper_9_27

theorem lower_268_45831 : Lower (oddPrimorial 268) 45831 881 :=
  lower_step 267 1721 45831 895 14
    (by decide) prime_267 lower_267_45831 upper_267_27

theorem upper_268_27 : Upper (oddPrimorial 268) 27 14 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 268 by decide)) upper_9_27

theorem lower_269_45831 : Lower (oddPrimorial 269) 45831 867 :=
  lower_step 268 1723 45831 881 14
    (by decide) prime_268 lower_268_45831 upper_268_27

theorem upper_269_27 : Upper (oddPrimorial 269) 27 14 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 269 by decide)) upper_9_27

theorem lower_270_45831 : Lower (oddPrimorial 270) 45831 853 :=
  lower_step 269 1733 45831 867 14
    (by decide) prime_269 lower_269_45831 upper_269_27

theorem upper_270_27 : Upper (oddPrimorial 270) 27 14 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 270 by decide)) upper_9_27

theorem lower_271_45831 : Lower (oddPrimorial 271) 45831 839 :=
  lower_step 270 1741 45831 853 14
    (by decide) prime_270 lower_270_45831 upper_270_27

theorem upper_271_27 : Upper (oddPrimorial 271) 27 14 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 271 by decide)) upper_9_27

theorem lower_272_45831 : Lower (oddPrimorial 272) 45831 825 :=
  lower_step 271 1747 45831 839 14
    (by decide) prime_271 lower_271_45831 upper_271_27

theorem upper_272_27 : Upper (oddPrimorial 272) 27 14 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 272 by decide)) upper_9_27

theorem lower_273_45831 : Lower (oddPrimorial 273) 45831 811 :=
  lower_step 272 1753 45831 825 14
    (by decide) prime_272 lower_272_45831 upper_272_27

theorem upper_273_27 : Upper (oddPrimorial 273) 27 14 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 273 by decide)) upper_9_27

theorem lower_274_45831 : Lower (oddPrimorial 274) 45831 797 :=
  lower_step 273 1759 45831 811 14
    (by decide) prime_273 lower_273_45831 upper_273_27

theorem upper_6_26 : Upper (oddPrimorial 6) 26 14 :=
  upper_base 26 14 wheel_upper_26

theorem upper_7_26 : Upper (oddPrimorial 7) 26 14 :=
  upper_step 6 17 26 14 0
    (by decide) prime_6 upper_6_26 lower_6_1

theorem upper_8_26 : Upper (oddPrimorial 8) 26 14 :=
  upper_step 7 19 26 14 0
    (by decide) prime_7 upper_7_26 lower_7_1

theorem upper_9_26 : Upper (oddPrimorial 9) 26 14 :=
  upper_step 8 23 26 14 0
    (by decide) prime_8 upper_8_26 lower_8_1

theorem upper_274_26 : Upper (oddPrimorial 274) 26 14 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 274 by decide)) upper_9_26

theorem lower_275_45831 : Lower (oddPrimorial 275) 45831 783 :=
  lower_step 274 1777 45831 797 14
    (by decide) prime_274 lower_274_45831 upper_274_26

theorem upper_275_26 : Upper (oddPrimorial 275) 26 14 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 275 by decide)) upper_9_26

theorem lower_276_45831 : Lower (oddPrimorial 276) 45831 769 :=
  lower_step 275 1783 45831 783 14
    (by decide) prime_275 lower_275_45831 upper_275_26

theorem upper_276_26 : Upper (oddPrimorial 276) 26 14 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 276 by decide)) upper_9_26

theorem lower_277_45831 : Lower (oddPrimorial 277) 45831 755 :=
  lower_step 276 1787 45831 769 14
    (by decide) prime_276 lower_276_45831 upper_276_26

theorem upper_277_26 : Upper (oddPrimorial 277) 26 14 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 277 by decide)) upper_9_26

theorem lower_278_45831 : Lower (oddPrimorial 278) 45831 741 :=
  lower_step 277 1789 45831 755 14
    (by decide) prime_277 lower_277_45831 upper_277_26

theorem upper_278_26 : Upper (oddPrimorial 278) 26 14 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 278 by decide)) upper_9_26

theorem lower_279_45831 : Lower (oddPrimorial 279) 45831 727 :=
  lower_step 278 1801 45831 741 14
    (by decide) prime_278 lower_278_45831 upper_278_26

theorem upper_279_26 : Upper (oddPrimorial 279) 26 14 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 279 by decide)) upper_9_26

theorem lower_280_45831 : Lower (oddPrimorial 280) 45831 713 :=
  lower_step 279 1811 45831 727 14
    (by decide) prime_279 lower_279_45831 upper_279_26

theorem upper_280_26 : Upper (oddPrimorial 280) 26 14 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 280 by decide)) upper_9_26

theorem lower_281_45831 : Lower (oddPrimorial 281) 45831 699 :=
  lower_step 280 1823 45831 713 14
    (by decide) prime_280 lower_280_45831 upper_280_26

theorem upper_281_26 : Upper (oddPrimorial 281) 26 14 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 281 by decide)) upper_9_26

theorem lower_282_45831 : Lower (oddPrimorial 282) 45831 685 :=
  lower_step 281 1831 45831 699 14
    (by decide) prime_281 lower_281_45831 upper_281_26

theorem upper_6_25 : Upper (oddPrimorial 6) 25 13 :=
  upper_base 25 13 wheel_upper_25

theorem upper_7_25 : Upper (oddPrimorial 7) 25 13 :=
  upper_step 6 17 25 13 0
    (by decide) prime_6 upper_6_25 lower_6_1

theorem upper_8_25 : Upper (oddPrimorial 8) 25 13 :=
  upper_step 7 19 25 13 0
    (by decide) prime_7 upper_7_25 lower_7_1

theorem upper_9_25 : Upper (oddPrimorial 9) 25 13 :=
  upper_step 8 23 25 13 0
    (by decide) prime_8 upper_8_25 lower_8_1

theorem upper_282_25 : Upper (oddPrimorial 282) 25 13 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 282 by decide)) upper_9_25

theorem lower_283_45831 : Lower (oddPrimorial 283) 45831 672 :=
  lower_step 282 1847 45831 685 13
    (by decide) prime_282 lower_282_45831 upper_282_25

theorem upper_283_25 : Upper (oddPrimorial 283) 25 13 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 283 by decide)) upper_9_25

theorem lower_284_45831 : Lower (oddPrimorial 284) 45831 659 :=
  lower_step 283 1861 45831 672 13
    (by decide) prime_283 lower_283_45831 upper_283_25

theorem upper_284_25 : Upper (oddPrimorial 284) 25 13 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 284 by decide)) upper_9_25

theorem lower_285_45831 : Lower (oddPrimorial 285) 45831 646 :=
  lower_step 284 1867 45831 659 13
    (by decide) prime_284 lower_284_45831 upper_284_25

theorem upper_285_25 : Upper (oddPrimorial 285) 25 13 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 285 by decide)) upper_9_25

theorem lower_286_45831 : Lower (oddPrimorial 286) 45831 633 :=
  lower_step 285 1871 45831 646 13
    (by decide) prime_285 lower_285_45831 upper_285_25

theorem upper_286_25 : Upper (oddPrimorial 286) 25 13 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 286 by decide)) upper_9_25

theorem lower_287_45831 : Lower (oddPrimorial 287) 45831 620 :=
  lower_step 286 1873 45831 633 13
    (by decide) prime_286 lower_286_45831 upper_286_25

theorem upper_287_25 : Upper (oddPrimorial 287) 25 13 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 287 by decide)) upper_9_25

theorem lower_288_45831 : Lower (oddPrimorial 288) 45831 607 :=
  lower_step 287 1877 45831 620 13
    (by decide) prime_287 lower_287_45831 upper_287_25

theorem upper_288_25 : Upper (oddPrimorial 288) 25 13 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 288 by decide)) upper_9_25

theorem lower_289_45831 : Lower (oddPrimorial 289) 45831 594 :=
  lower_step 288 1879 45831 607 13
    (by decide) prime_288 lower_288_45831 upper_288_25

theorem upper_289_25 : Upper (oddPrimorial 289) 25 13 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 289 by decide)) upper_9_25

theorem lower_290_45831 : Lower (oddPrimorial 290) 45831 581 :=
  lower_step 289 1889 45831 594 13
    (by decide) prime_289 lower_289_45831 upper_289_25

theorem upper_290_25 : Upper (oddPrimorial 290) 25 13 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 290 by decide)) upper_9_25

theorem lower_291_45831 : Lower (oddPrimorial 291) 45831 568 :=
  lower_step 290 1901 45831 581 13
    (by decide) prime_290 lower_290_45831 upper_290_25

theorem upper_291_25 : Upper (oddPrimorial 291) 25 13 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 291 by decide)) upper_9_25

theorem lower_292_45831 : Lower (oddPrimorial 292) 45831 555 :=
  lower_step 291 1907 45831 568 13
    (by decide) prime_291 lower_291_45831 upper_291_25

theorem upper_6_24 : Upper (oddPrimorial 6) 24 12 :=
  upper_base 24 12 wheel_upper_24

theorem upper_7_24 : Upper (oddPrimorial 7) 24 12 :=
  upper_step 6 17 24 12 0
    (by decide) prime_6 upper_6_24 lower_6_1

theorem upper_8_24 : Upper (oddPrimorial 8) 24 12 :=
  upper_step 7 19 24 12 0
    (by decide) prime_7 upper_7_24 lower_7_1

theorem upper_9_24 : Upper (oddPrimorial 9) 24 12 :=
  upper_step 8 23 24 12 0
    (by decide) prime_8 upper_8_24 lower_8_1

theorem upper_292_24 : Upper (oddPrimorial 292) 24 12 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 292 by decide)) upper_9_24

theorem lower_293_45831 : Lower (oddPrimorial 293) 45831 543 :=
  lower_step 292 1913 45831 555 12
    (by decide) prime_292 lower_292_45831 upper_292_24

theorem upper_293_24 : Upper (oddPrimorial 293) 24 12 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 293 by decide)) upper_9_24

theorem lower_294_45831 : Lower (oddPrimorial 294) 45831 531 :=
  lower_step 293 1931 45831 543 12
    (by decide) prime_293 lower_293_45831 upper_293_24

theorem upper_294_24 : Upper (oddPrimorial 294) 24 12 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 294 by decide)) upper_9_24

theorem lower_295_45831 : Lower (oddPrimorial 295) 45831 519 :=
  lower_step 294 1933 45831 531 12
    (by decide) prime_294 lower_294_45831 upper_294_24

theorem upper_295_24 : Upper (oddPrimorial 295) 24 12 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 295 by decide)) upper_9_24

theorem lower_296_45831 : Lower (oddPrimorial 296) 45831 507 :=
  lower_step 295 1949 45831 519 12
    (by decide) prime_295 lower_295_45831 upper_295_24

theorem upper_296_24 : Upper (oddPrimorial 296) 24 12 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 296 by decide)) upper_9_24

theorem lower_297_45831 : Lower (oddPrimorial 297) 45831 495 :=
  lower_step 296 1951 45831 507 12
    (by decide) prime_296 lower_296_45831 upper_296_24

theorem upper_297_24 : Upper (oddPrimorial 297) 24 12 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 297 by decide)) upper_9_24

theorem lower_298_45831 : Lower (oddPrimorial 298) 45831 483 :=
  lower_step 297 1973 45831 495 12
    (by decide) prime_297 lower_297_45831 upper_297_24

theorem upper_298_24 : Upper (oddPrimorial 298) 24 12 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 298 by decide)) upper_9_24

theorem lower_299_45831 : Lower (oddPrimorial 299) 45831 471 :=
  lower_step 298 1979 45831 483 12
    (by decide) prime_298 lower_298_45831 upper_298_24

theorem upper_299_24 : Upper (oddPrimorial 299) 24 12 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 299 by decide)) upper_9_24

theorem lower_300_45831 : Lower (oddPrimorial 300) 45831 459 :=
  lower_step 299 1987 45831 471 12
    (by decide) prime_299 lower_299_45831 upper_299_24

theorem upper_6_23 : Upper (oddPrimorial 6) 23 12 :=
  upper_base 23 12 wheel_upper_23

theorem upper_7_23 : Upper (oddPrimorial 7) 23 12 :=
  upper_step 6 17 23 12 0
    (by decide) prime_6 upper_6_23 lower_6_1

theorem upper_8_23 : Upper (oddPrimorial 8) 23 12 :=
  upper_step 7 19 23 12 0
    (by decide) prime_7 upper_7_23 lower_7_1

theorem upper_9_23 : Upper (oddPrimorial 9) 23 12 :=
  upper_step 8 23 23 12 0
    (by decide) prime_8 upper_8_23 lower_8_1

theorem upper_300_23 : Upper (oddPrimorial 300) 23 12 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 300 by decide)) upper_9_23

theorem lower_301_45831 : Lower (oddPrimorial 301) 45831 447 :=
  lower_step 300 1993 45831 459 12
    (by decide) prime_300 lower_300_45831 upper_300_23

theorem upper_301_23 : Upper (oddPrimorial 301) 23 12 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 301 by decide)) upper_9_23

theorem lower_302_45831 : Lower (oddPrimorial 302) 45831 435 :=
  lower_step 301 1997 45831 447 12
    (by decide) prime_301 lower_301_45831 upper_301_23

theorem upper_302_23 : Upper (oddPrimorial 302) 23 12 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 302 by decide)) upper_9_23

theorem lower_303_45831 : Lower (oddPrimorial 303) 45831 423 :=
  lower_step 302 1999 45831 435 12
    (by decide) prime_302 lower_302_45831 upper_302_23

theorem upper_303_23 : Upper (oddPrimorial 303) 23 12 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 303 by decide)) upper_9_23

theorem lower_304_45831 : Lower (oddPrimorial 304) 45831 411 :=
  lower_step 303 2003 45831 423 12
    (by decide) prime_303 lower_303_45831 upper_303_23

theorem upper_304_23 : Upper (oddPrimorial 304) 23 12 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 304 by decide)) upper_9_23

theorem lower_305_45831 : Lower (oddPrimorial 305) 45831 399 :=
  lower_step 304 2011 45831 411 12
    (by decide) prime_304 lower_304_45831 upper_304_23

theorem upper_305_23 : Upper (oddPrimorial 305) 23 12 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 305 by decide)) upper_9_23

theorem lower_306_45831 : Lower (oddPrimorial 306) 45831 387 :=
  lower_step 305 2017 45831 399 12
    (by decide) prime_305 lower_305_45831 upper_305_23

theorem upper_306_23 : Upper (oddPrimorial 306) 23 12 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 306 by decide)) upper_9_23

theorem lower_307_45831 : Lower (oddPrimorial 307) 45831 375 :=
  lower_step 306 2027 45831 387 12
    (by decide) prime_306 lower_306_45831 upper_306_23

theorem upper_307_23 : Upper (oddPrimorial 307) 23 12 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 307 by decide)) upper_9_23

theorem lower_308_45831 : Lower (oddPrimorial 308) 45831 363 :=
  lower_step 307 2029 45831 375 12
    (by decide) prime_307 lower_307_45831 upper_307_23

theorem upper_308_23 : Upper (oddPrimorial 308) 23 12 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 308 by decide)) upper_9_23

theorem lower_309_45831 : Lower (oddPrimorial 309) 45831 351 :=
  lower_step 308 2039 45831 363 12
    (by decide) prime_308 lower_308_45831 upper_308_23

theorem upper_309_23 : Upper (oddPrimorial 309) 23 12 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 309 by decide)) upper_9_23

theorem lower_310_45831 : Lower (oddPrimorial 310) 45831 339 :=
  lower_step 309 2053 45831 351 12
    (by decide) prime_309 lower_309_45831 upper_309_23

theorem upper_310_23 : Upper (oddPrimorial 310) 23 12 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 310 by decide)) upper_9_23

theorem lower_311_45831 : Lower (oddPrimorial 311) 45831 327 :=
  lower_step 310 2063 45831 339 12
    (by decide) prime_310 lower_310_45831 upper_310_23

theorem upper_311_23 : Upper (oddPrimorial 311) 23 12 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 311 by decide)) upper_9_23

theorem lower_312_45831 : Lower (oddPrimorial 312) 45831 315 :=
  lower_step 311 2069 45831 327 12
    (by decide) prime_311 lower_311_45831 upper_311_23

theorem upper_312_23 : Upper (oddPrimorial 312) 23 12 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 312 by decide)) upper_9_23

theorem lower_313_45831 : Lower (oddPrimorial 313) 45831 303 :=
  lower_step 312 2081 45831 315 12
    (by decide) prime_312 lower_312_45831 upper_312_23

theorem upper_313_23 : Upper (oddPrimorial 313) 23 12 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 313 by decide)) upper_9_23

theorem lower_314_45831 : Lower (oddPrimorial 314) 45831 291 :=
  lower_step 313 2083 45831 303 12
    (by decide) prime_313 lower_313_45831 upper_313_23

theorem upper_6_22 : Upper (oddPrimorial 6) 22 12 :=
  upper_base 22 12 wheel_upper_22

theorem upper_7_22 : Upper (oddPrimorial 7) 22 12 :=
  upper_step 6 17 22 12 0
    (by decide) prime_6 upper_6_22 lower_6_1

theorem upper_8_22 : Upper (oddPrimorial 8) 22 12 :=
  upper_step 7 19 22 12 0
    (by decide) prime_7 upper_7_22 lower_7_1

theorem upper_314_22 : Upper (oddPrimorial 314) 22 12 :=
  upper_divisor_mono (oddPrimorial_dvd (show 8 ≤ 314 by decide)) upper_8_22

theorem lower_315_45831 : Lower (oddPrimorial 315) 45831 279 :=
  lower_step 314 2087 45831 291 12
    (by decide) prime_314 lower_314_45831 upper_314_22

theorem upper_315_22 : Upper (oddPrimorial 315) 22 12 :=
  upper_divisor_mono (oddPrimorial_dvd (show 8 ≤ 315 by decide)) upper_8_22

theorem lower_316_45831 : Lower (oddPrimorial 316) 45831 267 :=
  lower_step 315 2089 45831 279 12
    (by decide) prime_315 lower_315_45831 upper_315_22

theorem upper_316_22 : Upper (oddPrimorial 316) 22 12 :=
  upper_divisor_mono (oddPrimorial_dvd (show 8 ≤ 316 by decide)) upper_8_22

theorem lower_317_45831 : Lower (oddPrimorial 317) 45831 255 :=
  lower_step 316 2099 45831 267 12
    (by decide) prime_316 lower_316_45831 upper_316_22

theorem upper_317_22 : Upper (oddPrimorial 317) 22 12 :=
  upper_divisor_mono (oddPrimorial_dvd (show 8 ≤ 317 by decide)) upper_8_22

theorem lower_318_45831 : Lower (oddPrimorial 318) 45831 243 :=
  lower_step 317 2111 45831 255 12
    (by decide) prime_317 lower_317_45831 upper_317_22

theorem upper_318_22 : Upper (oddPrimorial 318) 22 12 :=
  upper_divisor_mono (oddPrimorial_dvd (show 8 ≤ 318 by decide)) upper_8_22

theorem lower_319_45831 : Lower (oddPrimorial 319) 45831 231 :=
  lower_step 318 2113 45831 243 12
    (by decide) prime_318 lower_318_45831 upper_318_22

theorem upper_319_22 : Upper (oddPrimorial 319) 22 12 :=
  upper_divisor_mono (oddPrimorial_dvd (show 8 ≤ 319 by decide)) upper_8_22

theorem lower_320_45831 : Lower (oddPrimorial 320) 45831 219 :=
  lower_step 319 2129 45831 231 12
    (by decide) prime_319 lower_319_45831 upper_319_22

theorem upper_320_22 : Upper (oddPrimorial 320) 22 12 :=
  upper_divisor_mono (oddPrimorial_dvd (show 8 ≤ 320 by decide)) upper_8_22

theorem lower_321_45831 : Lower (oddPrimorial 321) 45831 207 :=
  lower_step 320 2131 45831 219 12
    (by decide) prime_320 lower_320_45831 upper_320_22

theorem upper_321_22 : Upper (oddPrimorial 321) 22 12 :=
  upper_divisor_mono (oddPrimorial_dvd (show 8 ≤ 321 by decide)) upper_8_22

theorem lower_322_45831 : Lower (oddPrimorial 322) 45831 195 :=
  lower_step 321 2137 45831 207 12
    (by decide) prime_321 lower_321_45831 upper_321_22

theorem upper_322_22 : Upper (oddPrimorial 322) 22 12 :=
  upper_divisor_mono (oddPrimorial_dvd (show 8 ≤ 322 by decide)) upper_8_22

theorem lower_323_45831 : Lower (oddPrimorial 323) 45831 183 :=
  lower_step 322 2141 45831 195 12
    (by decide) prime_322 lower_322_45831 upper_322_22

theorem upper_323_22 : Upper (oddPrimorial 323) 22 12 :=
  upper_divisor_mono (oddPrimorial_dvd (show 8 ≤ 323 by decide)) upper_8_22

theorem lower_324_45831 : Lower (oddPrimorial 324) 45831 171 :=
  lower_step 323 2143 45831 183 12
    (by decide) prime_323 lower_323_45831 upper_323_22

theorem upper_324_22 : Upper (oddPrimorial 324) 22 12 :=
  upper_divisor_mono (oddPrimorial_dvd (show 8 ≤ 324 by decide)) upper_8_22

theorem lower_325_45831 : Lower (oddPrimorial 325) 45831 159 :=
  lower_step 324 2153 45831 171 12
    (by decide) prime_324 lower_324_45831 upper_324_22

theorem upper_325_22 : Upper (oddPrimorial 325) 22 12 :=
  upper_divisor_mono (oddPrimorial_dvd (show 8 ≤ 325 by decide)) upper_8_22

theorem lower_326_45831 : Lower (oddPrimorial 326) 45831 147 :=
  lower_step 325 2161 45831 159 12
    (by decide) prime_325 lower_325_45831 upper_325_22

theorem upper_326_22 : Upper (oddPrimorial 326) 22 12 :=
  upper_divisor_mono (oddPrimorial_dvd (show 8 ≤ 326 by decide)) upper_8_22

theorem lower_327_45831 : Lower (oddPrimorial 327) 45831 135 :=
  lower_step 326 2179 45831 147 12
    (by decide) prime_326 lower_326_45831 upper_326_22

theorem upper_6_21 : Upper (oddPrimorial 6) 21 11 :=
  upper_base 21 11 wheel_upper_21

theorem upper_7_21 : Upper (oddPrimorial 7) 21 11 :=
  upper_step 6 17 21 11 0
    (by decide) prime_6 upper_6_21 lower_6_1

theorem upper_8_21 : Upper (oddPrimorial 8) 21 11 :=
  upper_step 7 19 21 11 0
    (by decide) prime_7 upper_7_21 lower_7_1

theorem upper_327_21 : Upper (oddPrimorial 327) 21 11 :=
  upper_divisor_mono (oddPrimorial_dvd (show 8 ≤ 327 by decide)) upper_8_21

theorem lower_328_45831 : Lower (oddPrimorial 328) 45831 124 :=
  lower_step 327 2203 45831 135 11
    (by decide) prime_327 lower_327_45831 upper_327_21

theorem upper_328_21 : Upper (oddPrimorial 328) 21 11 :=
  upper_divisor_mono (oddPrimorial_dvd (show 8 ≤ 328 by decide)) upper_8_21

theorem lower_329_45831 : Lower (oddPrimorial 329) 45831 113 :=
  lower_step 328 2207 45831 124 11
    (by decide) prime_328 lower_328_45831 upper_328_21

theorem upper_329_21 : Upper (oddPrimorial 329) 21 11 :=
  upper_divisor_mono (oddPrimorial_dvd (show 8 ≤ 329 by decide)) upper_8_21

theorem lower_330_45831 : Lower (oddPrimorial 330) 45831 102 :=
  lower_step 329 2213 45831 113 11
    (by decide) prime_329 lower_329_45831 upper_329_21

theorem upper_330_21 : Upper (oddPrimorial 330) 21 11 :=
  upper_divisor_mono (oddPrimorial_dvd (show 8 ≤ 330 by decide)) upper_8_21

theorem lower_331_45831 : Lower (oddPrimorial 331) 45831 91 :=
  lower_step 330 2221 45831 102 11
    (by decide) prime_330 lower_330_45831 upper_330_21

theorem upper_331_21 : Upper (oddPrimorial 331) 21 11 :=
  upper_divisor_mono (oddPrimorial_dvd (show 8 ≤ 331 by decide)) upper_8_21

theorem lower_332_45831 : Lower (oddPrimorial 332) 45831 80 :=
  lower_step 331 2237 45831 91 11
    (by decide) prime_331 lower_331_45831 upper_331_21

theorem upper_332_21 : Upper (oddPrimorial 332) 21 11 :=
  upper_divisor_mono (oddPrimorial_dvd (show 8 ≤ 332 by decide)) upper_8_21

theorem lower_333_45831 : Lower (oddPrimorial 333) 45831 69 :=
  lower_step 332 2239 45831 80 11
    (by decide) prime_332 lower_332_45831 upper_332_21

theorem upper_333_21 : Upper (oddPrimorial 333) 21 11 :=
  upper_divisor_mono (oddPrimorial_dvd (show 8 ≤ 333 by decide)) upper_8_21

theorem lower_334_45831 : Lower (oddPrimorial 334) 45831 58 :=
  lower_step 333 2243 45831 69 11
    (by decide) prime_333 lower_333_45831 upper_333_21

theorem upper_334_21 : Upper (oddPrimorial 334) 21 11 :=
  upper_divisor_mono (oddPrimorial_dvd (show 8 ≤ 334 by decide)) upper_8_21

theorem lower_335_45831 : Lower (oddPrimorial 335) 45831 47 :=
  lower_step 334 2251 45831 58 11
    (by decide) prime_334 lower_334_45831 upper_334_21

end JacobsthalH335
