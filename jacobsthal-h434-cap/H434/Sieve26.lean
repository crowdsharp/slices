import H434.Sieve25


namespace JacobsthalH434
open JacobsthalFormal

theorem upper_8_39 : Upper (oddPrimorial 8) 39 19 :=
  upper_step 7 19 39 19 0
    (by decide) prime_7 upper_7_39 lower_7_2

theorem upper_9_39 : Upper (oddPrimorial 9) 39 19 :=
  upper_step 8 23 39 19 0
    (by decide) prime_8 upper_8_39 lower_8_1

theorem upper_10_39 : Upper (oddPrimorial 10) 39 19 :=
  upper_step 9 29 39 19 0
    (by decide) prime_9 upper_9_39 lower_9_1

theorem upper_11_39 : Upper (oddPrimorial 11) 39 19 :=
  upper_step 10 31 39 19 0
    (by decide) prime_10 upper_10_39 lower_10_1

theorem upper_12_39 : Upper (oddPrimorial 12) 39 19 :=
  upper_step 11 37 39 19 0
    (by decide) prime_11 upper_11_39 lower_11_1

theorem upper_330_39 : Upper (oddPrimorial 330) 39 19 :=
  upper_divisor_mono (oddPrimorial_dvd (show 12 ≤ 330 by decide)) upper_12_39

theorem lower_331_86553 : Lower (oddPrimorial 331) 86553 1724 :=
  lower_step 330 2221 86553 1743 19
    (by decide) prime_330 lower_330_86553 upper_330_39

theorem upper_331_39 : Upper (oddPrimorial 331) 39 19 :=
  upper_divisor_mono (oddPrimorial_dvd (show 12 ≤ 331 by decide)) upper_12_39

theorem lower_332_86553 : Lower (oddPrimorial 332) 86553 1705 :=
  lower_step 331 2237 86553 1724 19
    (by decide) prime_331 lower_331_86553 upper_331_39

theorem upper_332_39 : Upper (oddPrimorial 332) 39 19 :=
  upper_divisor_mono (oddPrimorial_dvd (show 12 ≤ 332 by decide)) upper_12_39

theorem lower_333_86553 : Lower (oddPrimorial 333) 86553 1686 :=
  lower_step 332 2239 86553 1705 19
    (by decide) prime_332 lower_332_86553 upper_332_39

theorem upper_333_39 : Upper (oddPrimorial 333) 39 19 :=
  upper_divisor_mono (oddPrimorial_dvd (show 12 ≤ 333 by decide)) upper_12_39

theorem lower_334_86553 : Lower (oddPrimorial 334) 86553 1667 :=
  lower_step 333 2243 86553 1686 19
    (by decide) prime_333 lower_333_86553 upper_333_39

theorem upper_334_39 : Upper (oddPrimorial 334) 39 19 :=
  upper_divisor_mono (oddPrimorial_dvd (show 12 ≤ 334 by decide)) upper_12_39

theorem lower_335_86553 : Lower (oddPrimorial 335) 86553 1648 :=
  lower_step 334 2251 86553 1667 19
    (by decide) prime_334 lower_334_86553 upper_334_39

theorem upper_335_39 : Upper (oddPrimorial 335) 39 19 :=
  upper_divisor_mono (oddPrimorial_dvd (show 12 ≤ 335 by decide)) upper_12_39

theorem lower_336_86553 : Lower (oddPrimorial 336) 86553 1629 :=
  lower_step 335 2267 86553 1648 19
    (by decide) prime_335 lower_335_86553 upper_335_39

theorem upper_336_39 : Upper (oddPrimorial 336) 39 19 :=
  upper_divisor_mono (oddPrimorial_dvd (show 12 ≤ 336 by decide)) upper_12_39

theorem lower_337_86553 : Lower (oddPrimorial 337) 86553 1610 :=
  lower_step 336 2269 86553 1629 19
    (by decide) prime_336 lower_336_86553 upper_336_39

theorem upper_337_39 : Upper (oddPrimorial 337) 39 19 :=
  upper_divisor_mono (oddPrimorial_dvd (show 12 ≤ 337 by decide)) upper_12_39

theorem lower_338_86553 : Lower (oddPrimorial 338) 86553 1591 :=
  lower_step 337 2273 86553 1610 19
    (by decide) prime_337 lower_337_86553 upper_337_39

theorem upper_6_38 : Upper (oddPrimorial 6) 38 18 :=
  upper_base 38 18 wheel_upper_38

theorem upper_7_38 : Upper (oddPrimorial 7) 38 18 :=
  upper_step 6 17 38 18 0
    (by decide) prime_6 upper_6_38 lower_6_2

theorem upper_8_38 : Upper (oddPrimorial 8) 38 18 :=
  upper_step 7 19 38 18 0
    (by decide) prime_7 upper_7_38 lower_7_2

theorem upper_9_38 : Upper (oddPrimorial 9) 38 18 :=
  upper_step 8 23 38 18 0
    (by decide) prime_8 upper_8_38 lower_8_1

theorem upper_10_38 : Upper (oddPrimorial 10) 38 18 :=
  upper_step 9 29 38 18 0
    (by decide) prime_9 upper_9_38 lower_9_1

theorem upper_11_38 : Upper (oddPrimorial 11) 38 18 :=
  upper_step 10 31 38 18 0
    (by decide) prime_10 upper_10_38 lower_10_1

theorem upper_12_38 : Upper (oddPrimorial 12) 38 18 :=
  upper_step 11 37 38 18 0
    (by decide) prime_11 upper_11_38 lower_11_1

theorem upper_338_38 : Upper (oddPrimorial 338) 38 18 :=
  upper_divisor_mono (oddPrimorial_dvd (show 12 ≤ 338 by decide)) upper_12_38

theorem lower_339_86553 : Lower (oddPrimorial 339) 86553 1573 :=
  lower_step 338 2281 86553 1591 18
    (by decide) prime_338 lower_338_86553 upper_338_38

theorem upper_339_38 : Upper (oddPrimorial 339) 38 18 :=
  upper_divisor_mono (oddPrimorial_dvd (show 12 ≤ 339 by decide)) upper_12_38

theorem lower_340_86553 : Lower (oddPrimorial 340) 86553 1555 :=
  lower_step 339 2287 86553 1573 18
    (by decide) prime_339 lower_339_86553 upper_339_38

theorem upper_340_38 : Upper (oddPrimorial 340) 38 18 :=
  upper_divisor_mono (oddPrimorial_dvd (show 12 ≤ 340 by decide)) upper_12_38

theorem lower_341_86553 : Lower (oddPrimorial 341) 86553 1537 :=
  lower_step 340 2293 86553 1555 18
    (by decide) prime_340 lower_340_86553 upper_340_38

theorem upper_341_38 : Upper (oddPrimorial 341) 38 18 :=
  upper_divisor_mono (oddPrimorial_dvd (show 12 ≤ 341 by decide)) upper_12_38

theorem lower_342_86553 : Lower (oddPrimorial 342) 86553 1519 :=
  lower_step 341 2297 86553 1537 18
    (by decide) prime_341 lower_341_86553 upper_341_38

theorem upper_342_38 : Upper (oddPrimorial 342) 38 18 :=
  upper_divisor_mono (oddPrimorial_dvd (show 12 ≤ 342 by decide)) upper_12_38

theorem lower_343_86553 : Lower (oddPrimorial 343) 86553 1501 :=
  lower_step 342 2309 86553 1519 18
    (by decide) prime_342 lower_342_86553 upper_342_38

theorem upper_343_38 : Upper (oddPrimorial 343) 38 18 :=
  upper_divisor_mono (oddPrimorial_dvd (show 12 ≤ 343 by decide)) upper_12_38

theorem lower_344_86553 : Lower (oddPrimorial 344) 86553 1483 :=
  lower_step 343 2311 86553 1501 18
    (by decide) prime_343 lower_343_86553 upper_343_38

theorem upper_344_38 : Upper (oddPrimorial 344) 38 18 :=
  upper_divisor_mono (oddPrimorial_dvd (show 12 ≤ 344 by decide)) upper_12_38

theorem lower_345_86553 : Lower (oddPrimorial 345) 86553 1465 :=
  lower_step 344 2333 86553 1483 18
    (by decide) prime_344 lower_344_86553 upper_344_38

theorem upper_345_38 : Upper (oddPrimorial 345) 38 18 :=
  upper_divisor_mono (oddPrimorial_dvd (show 12 ≤ 345 by decide)) upper_12_38

theorem lower_346_86553 : Lower (oddPrimorial 346) 86553 1447 :=
  lower_step 345 2339 86553 1465 18
    (by decide) prime_345 lower_345_86553 upper_345_38

theorem upper_6_37 : Upper (oddPrimorial 6) 37 18 :=
  upper_base 37 18 wheel_upper_37

theorem upper_7_37 : Upper (oddPrimorial 7) 37 18 :=
  upper_step 6 17 37 18 0
    (by decide) prime_6 upper_6_37 lower_6_2

theorem lower_7_1 : Lower (oddPrimorial 7) 1 0 :=
  lower_trivial _ _

theorem upper_8_37 : Upper (oddPrimorial 8) 37 18 :=
  upper_step 7 19 37 18 0
    (by decide) prime_7 upper_7_37 lower_7_1

theorem upper_9_37 : Upper (oddPrimorial 9) 37 18 :=
  upper_step 8 23 37 18 0
    (by decide) prime_8 upper_8_37 lower_8_1

theorem upper_10_37 : Upper (oddPrimorial 10) 37 18 :=
  upper_step 9 29 37 18 0
    (by decide) prime_9 upper_9_37 lower_9_1

theorem upper_11_37 : Upper (oddPrimorial 11) 37 18 :=
  upper_step 10 31 37 18 0
    (by decide) prime_10 upper_10_37 lower_10_1

theorem upper_12_37 : Upper (oddPrimorial 12) 37 18 :=
  upper_step 11 37 37 18 0
    (by decide) prime_11 upper_11_37 lower_11_1

theorem upper_346_37 : Upper (oddPrimorial 346) 37 18 :=
  upper_divisor_mono (oddPrimorial_dvd (show 12 ≤ 346 by decide)) upper_12_37

theorem lower_347_86553 : Lower (oddPrimorial 347) 86553 1429 :=
  lower_step 346 2341 86553 1447 18
    (by decide) prime_346 lower_346_86553 upper_346_37

theorem upper_347_37 : Upper (oddPrimorial 347) 37 18 :=
  upper_divisor_mono (oddPrimorial_dvd (show 12 ≤ 347 by decide)) upper_12_37

theorem lower_348_86553 : Lower (oddPrimorial 348) 86553 1411 :=
  lower_step 347 2347 86553 1429 18
    (by decide) prime_347 lower_347_86553 upper_347_37

theorem upper_348_37 : Upper (oddPrimorial 348) 37 18 :=
  upper_divisor_mono (oddPrimorial_dvd (show 12 ≤ 348 by decide)) upper_12_37

theorem lower_349_86553 : Lower (oddPrimorial 349) 86553 1393 :=
  lower_step 348 2351 86553 1411 18
    (by decide) prime_348 lower_348_86553 upper_348_37

theorem upper_349_37 : Upper (oddPrimorial 349) 37 18 :=
  upper_divisor_mono (oddPrimorial_dvd (show 12 ≤ 349 by decide)) upper_12_37

theorem lower_350_86553 : Lower (oddPrimorial 350) 86553 1375 :=
  lower_step 349 2357 86553 1393 18
    (by decide) prime_349 lower_349_86553 upper_349_37

theorem upper_350_37 : Upper (oddPrimorial 350) 37 18 :=
  upper_divisor_mono (oddPrimorial_dvd (show 12 ≤ 350 by decide)) upper_12_37

theorem lower_351_86553 : Lower (oddPrimorial 351) 86553 1357 :=
  lower_step 350 2371 86553 1375 18
    (by decide) prime_350 lower_350_86553 upper_350_37

theorem upper_351_37 : Upper (oddPrimorial 351) 37 18 :=
  upper_divisor_mono (oddPrimorial_dvd (show 12 ≤ 351 by decide)) upper_12_37

theorem lower_352_86553 : Lower (oddPrimorial 352) 86553 1339 :=
  lower_step 351 2377 86553 1357 18
    (by decide) prime_351 lower_351_86553 upper_351_37

theorem upper_352_37 : Upper (oddPrimorial 352) 37 18 :=
  upper_divisor_mono (oddPrimorial_dvd (show 12 ≤ 352 by decide)) upper_12_37

theorem lower_353_86553 : Lower (oddPrimorial 353) 86553 1321 :=
  lower_step 352 2381 86553 1339 18
    (by decide) prime_352 lower_352_86553 upper_352_37

theorem upper_353_37 : Upper (oddPrimorial 353) 37 18 :=
  upper_divisor_mono (oddPrimorial_dvd (show 12 ≤ 353 by decide)) upper_12_37

theorem lower_354_86553 : Lower (oddPrimorial 354) 86553 1303 :=
  lower_step 353 2383 86553 1321 18
    (by decide) prime_353 lower_353_86553 upper_353_37

theorem upper_354_37 : Upper (oddPrimorial 354) 37 18 :=
  upper_divisor_mono (oddPrimorial_dvd (show 12 ≤ 354 by decide)) upper_12_37

theorem lower_355_86553 : Lower (oddPrimorial 355) 86553 1285 :=
  lower_step 354 2389 86553 1303 18
    (by decide) prime_354 lower_354_86553 upper_354_37

theorem upper_355_37 : Upper (oddPrimorial 355) 37 18 :=
  upper_divisor_mono (oddPrimorial_dvd (show 12 ≤ 355 by decide)) upper_12_37

theorem lower_356_86553 : Lower (oddPrimorial 356) 86553 1267 :=
  lower_step 355 2393 86553 1285 18
    (by decide) prime_355 lower_355_86553 upper_355_37

theorem upper_356_37 : Upper (oddPrimorial 356) 37 18 :=
  upper_divisor_mono (oddPrimorial_dvd (show 12 ≤ 356 by decide)) upper_12_37

theorem lower_357_86553 : Lower (oddPrimorial 357) 86553 1249 :=
  lower_step 356 2399 86553 1267 18
    (by decide) prime_356 lower_356_86553 upper_356_37

theorem upper_6_36 : Upper (oddPrimorial 6) 36 18 :=
  upper_base 36 18 wheel_upper_36

theorem upper_7_36 : Upper (oddPrimorial 7) 36 18 :=
  upper_step 6 17 36 18 0
    (by decide) prime_6 upper_6_36 lower_6_2

theorem upper_8_36 : Upper (oddPrimorial 8) 36 18 :=
  upper_step 7 19 36 18 0
    (by decide) prime_7 upper_7_36 lower_7_1

theorem upper_9_36 : Upper (oddPrimorial 9) 36 18 :=
  upper_step 8 23 36 18 0
    (by decide) prime_8 upper_8_36 lower_8_1

theorem upper_10_36 : Upper (oddPrimorial 10) 36 18 :=
  upper_step 9 29 36 18 0
    (by decide) prime_9 upper_9_36 lower_9_1

theorem upper_11_36 : Upper (oddPrimorial 11) 36 18 :=
  upper_step 10 31 36 18 0
    (by decide) prime_10 upper_10_36 lower_10_1

theorem upper_357_36 : Upper (oddPrimorial 357) 36 18 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 357 by decide)) upper_11_36

theorem lower_358_86553 : Lower (oddPrimorial 358) 86553 1231 :=
  lower_step 357 2411 86553 1249 18
    (by decide) prime_357 lower_357_86553 upper_357_36

theorem upper_358_36 : Upper (oddPrimorial 358) 36 18 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 358 by decide)) upper_11_36

theorem lower_359_86553 : Lower (oddPrimorial 359) 86553 1213 :=
  lower_step 358 2417 86553 1231 18
    (by decide) prime_358 lower_358_86553 upper_358_36

theorem upper_359_36 : Upper (oddPrimorial 359) 36 18 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 359 by decide)) upper_11_36

theorem lower_360_86553 : Lower (oddPrimorial 360) 86553 1195 :=
  lower_step 359 2423 86553 1213 18
    (by decide) prime_359 lower_359_86553 upper_359_36

theorem upper_360_36 : Upper (oddPrimorial 360) 36 18 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 360 by decide)) upper_11_36

theorem lower_361_86553 : Lower (oddPrimorial 361) 86553 1177 :=
  lower_step 360 2437 86553 1195 18
    (by decide) prime_360 lower_360_86553 upper_360_36

theorem upper_361_36 : Upper (oddPrimorial 361) 36 18 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 361 by decide)) upper_11_36

theorem lower_362_86553 : Lower (oddPrimorial 362) 86553 1159 :=
  lower_step 361 2441 86553 1177 18
    (by decide) prime_361 lower_361_86553 upper_361_36

theorem upper_362_36 : Upper (oddPrimorial 362) 36 18 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 362 by decide)) upper_11_36

theorem lower_363_86553 : Lower (oddPrimorial 363) 86553 1141 :=
  lower_step 362 2447 86553 1159 18
    (by decide) prime_362 lower_362_86553 upper_362_36

theorem upper_363_36 : Upper (oddPrimorial 363) 36 18 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 363 by decide)) upper_11_36

theorem lower_364_86553 : Lower (oddPrimorial 364) 86553 1123 :=
  lower_step 363 2459 86553 1141 18
    (by decide) prime_363 lower_363_86553 upper_363_36

theorem upper_364_36 : Upper (oddPrimorial 364) 36 18 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 364 by decide)) upper_11_36

theorem lower_365_86553 : Lower (oddPrimorial 365) 86553 1105 :=
  lower_step 364 2467 86553 1123 18
    (by decide) prime_364 lower_364_86553 upper_364_36

theorem upper_6_35 : Upper (oddPrimorial 6) 35 17 :=
  upper_base 35 17 wheel_upper_35

theorem upper_7_35 : Upper (oddPrimorial 7) 35 17 :=
  upper_step 6 17 35 17 0
    (by decide) prime_6 upper_6_35 lower_6_2

theorem upper_8_35 : Upper (oddPrimorial 8) 35 17 :=
  upper_step 7 19 35 17 0
    (by decide) prime_7 upper_7_35 lower_7_1

theorem upper_9_35 : Upper (oddPrimorial 9) 35 17 :=
  upper_step 8 23 35 17 0
    (by decide) prime_8 upper_8_35 lower_8_1

theorem upper_10_35 : Upper (oddPrimorial 10) 35 17 :=
  upper_step 9 29 35 17 0
    (by decide) prime_9 upper_9_35 lower_9_1

theorem upper_11_35 : Upper (oddPrimorial 11) 35 17 :=
  upper_step 10 31 35 17 0
    (by decide) prime_10 upper_10_35 lower_10_1

theorem upper_365_35 : Upper (oddPrimorial 365) 35 17 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 365 by decide)) upper_11_35

theorem lower_366_86553 : Lower (oddPrimorial 366) 86553 1088 :=
  lower_step 365 2473 86553 1105 17
    (by decide) prime_365 lower_365_86553 upper_365_35

theorem upper_366_35 : Upper (oddPrimorial 366) 35 17 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 366 by decide)) upper_11_35

theorem lower_367_86553 : Lower (oddPrimorial 367) 86553 1071 :=
  lower_step 366 2477 86553 1088 17
    (by decide) prime_366 lower_366_86553 upper_366_35

theorem upper_367_35 : Upper (oddPrimorial 367) 35 17 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 367 by decide)) upper_11_35

theorem lower_368_86553 : Lower (oddPrimorial 368) 86553 1054 :=
  lower_step 367 2503 86553 1071 17
    (by decide) prime_367 lower_367_86553 upper_367_35

theorem upper_368_35 : Upper (oddPrimorial 368) 35 17 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 368 by decide)) upper_11_35

theorem lower_369_86553 : Lower (oddPrimorial 369) 86553 1037 :=
  lower_step 368 2521 86553 1054 17
    (by decide) prime_368 lower_368_86553 upper_368_35

theorem upper_369_35 : Upper (oddPrimorial 369) 35 17 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 369 by decide)) upper_11_35

theorem lower_370_86553 : Lower (oddPrimorial 370) 86553 1020 :=
  lower_step 369 2531 86553 1037 17
    (by decide) prime_369 lower_369_86553 upper_369_35

theorem upper_370_35 : Upper (oddPrimorial 370) 35 17 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 370 by decide)) upper_11_35

theorem lower_371_86553 : Lower (oddPrimorial 371) 86553 1003 :=
  lower_step 370 2539 86553 1020 17
    (by decide) prime_370 lower_370_86553 upper_370_35

theorem upper_371_35 : Upper (oddPrimorial 371) 35 17 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 371 by decide)) upper_11_35

theorem lower_372_86553 : Lower (oddPrimorial 372) 86553 986 :=
  lower_step 371 2543 86553 1003 17
    (by decide) prime_371 lower_371_86553 upper_371_35

theorem upper_6_34 : Upper (oddPrimorial 6) 34 17 :=
  upper_base 34 17 wheel_upper_34

theorem upper_7_34 : Upper (oddPrimorial 7) 34 17 :=
  upper_step 6 17 34 17 0
    (by decide) prime_6 upper_6_34 lower_6_2

theorem upper_8_34 : Upper (oddPrimorial 8) 34 17 :=
  upper_step 7 19 34 17 0
    (by decide) prime_7 upper_7_34 lower_7_1

theorem upper_9_34 : Upper (oddPrimorial 9) 34 17 :=
  upper_step 8 23 34 17 0
    (by decide) prime_8 upper_8_34 lower_8_1

theorem upper_10_34 : Upper (oddPrimorial 10) 34 17 :=
  upper_step 9 29 34 17 0
    (by decide) prime_9 upper_9_34 lower_9_1

theorem upper_11_34 : Upper (oddPrimorial 11) 34 17 :=
  upper_step 10 31 34 17 0
    (by decide) prime_10 upper_10_34 lower_10_1

theorem upper_372_34 : Upper (oddPrimorial 372) 34 17 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 372 by decide)) upper_11_34

theorem lower_373_86553 : Lower (oddPrimorial 373) 86553 969 :=
  lower_step 372 2549 86553 986 17
    (by decide) prime_372 lower_372_86553 upper_372_34

theorem upper_373_34 : Upper (oddPrimorial 373) 34 17 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 373 by decide)) upper_11_34

theorem lower_374_86553 : Lower (oddPrimorial 374) 86553 952 :=
  lower_step 373 2551 86553 969 17
    (by decide) prime_373 lower_373_86553 upper_373_34

theorem upper_374_34 : Upper (oddPrimorial 374) 34 17 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 374 by decide)) upper_11_34

theorem lower_375_86553 : Lower (oddPrimorial 375) 86553 935 :=
  lower_step 374 2557 86553 952 17
    (by decide) prime_374 lower_374_86553 upper_374_34

theorem upper_375_34 : Upper (oddPrimorial 375) 34 17 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 375 by decide)) upper_11_34

theorem lower_376_86553 : Lower (oddPrimorial 376) 86553 918 :=
  lower_step 375 2579 86553 935 17
    (by decide) prime_375 lower_375_86553 upper_375_34

theorem upper_376_34 : Upper (oddPrimorial 376) 34 17 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 376 by decide)) upper_11_34

theorem lower_377_86553 : Lower (oddPrimorial 377) 86553 901 :=
  lower_step 376 2591 86553 918 17
    (by decide) prime_376 lower_376_86553 upper_376_34

theorem upper_377_34 : Upper (oddPrimorial 377) 34 17 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 377 by decide)) upper_11_34

theorem lower_378_86553 : Lower (oddPrimorial 378) 86553 884 :=
  lower_step 377 2593 86553 901 17
    (by decide) prime_377 lower_377_86553 upper_377_34

theorem upper_378_34 : Upper (oddPrimorial 378) 34 17 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 378 by decide)) upper_11_34

theorem lower_379_86553 : Lower (oddPrimorial 379) 86553 867 :=
  lower_step 378 2609 86553 884 17
    (by decide) prime_378 lower_378_86553 upper_378_34

theorem upper_379_34 : Upper (oddPrimorial 379) 34 17 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 379 by decide)) upper_11_34

theorem lower_380_86553 : Lower (oddPrimorial 380) 86553 850 :=
  lower_step 379 2617 86553 867 17
    (by decide) prime_379 lower_379_86553 upper_379_34

theorem upper_380_34 : Upper (oddPrimorial 380) 34 17 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 380 by decide)) upper_11_34

theorem lower_381_86553 : Lower (oddPrimorial 381) 86553 833 :=
  lower_step 380 2621 86553 850 17
    (by decide) prime_380 lower_380_86553 upper_380_34

theorem upper_6_33 : Upper (oddPrimorial 6) 33 16 :=
  upper_base 33 16 wheel_upper_33

theorem lower_6_1 : Lower (oddPrimorial 6) 1 0 :=
  lower_trivial _ _

theorem upper_7_33 : Upper (oddPrimorial 7) 33 16 :=
  upper_step 6 17 33 16 0
    (by decide) prime_6 upper_6_33 lower_6_1

theorem upper_8_33 : Upper (oddPrimorial 8) 33 16 :=
  upper_step 7 19 33 16 0
    (by decide) prime_7 upper_7_33 lower_7_1

theorem upper_9_33 : Upper (oddPrimorial 9) 33 16 :=
  upper_step 8 23 33 16 0
    (by decide) prime_8 upper_8_33 lower_8_1

theorem upper_10_33 : Upper (oddPrimorial 10) 33 16 :=
  upper_step 9 29 33 16 0
    (by decide) prime_9 upper_9_33 lower_9_1

theorem upper_11_33 : Upper (oddPrimorial 11) 33 16 :=
  upper_step 10 31 33 16 0
    (by decide) prime_10 upper_10_33 lower_10_1

theorem upper_381_33 : Upper (oddPrimorial 381) 33 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 381 by decide)) upper_11_33

theorem lower_382_86553 : Lower (oddPrimorial 382) 86553 817 :=
  lower_step 381 2633 86553 833 16
    (by decide) prime_381 lower_381_86553 upper_381_33

theorem upper_382_33 : Upper (oddPrimorial 382) 33 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 382 by decide)) upper_11_33

theorem lower_383_86553 : Lower (oddPrimorial 383) 86553 801 :=
  lower_step 382 2647 86553 817 16
    (by decide) prime_382 lower_382_86553 upper_382_33

theorem upper_383_33 : Upper (oddPrimorial 383) 33 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 383 by decide)) upper_11_33

theorem lower_384_86553 : Lower (oddPrimorial 384) 86553 785 :=
  lower_step 383 2657 86553 801 16
    (by decide) prime_383 lower_383_86553 upper_383_33

theorem upper_384_33 : Upper (oddPrimorial 384) 33 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 384 by decide)) upper_11_33

theorem lower_385_86553 : Lower (oddPrimorial 385) 86553 769 :=
  lower_step 384 2659 86553 785 16
    (by decide) prime_384 lower_384_86553 upper_384_33

theorem upper_385_33 : Upper (oddPrimorial 385) 33 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 385 by decide)) upper_11_33

theorem lower_386_86553 : Lower (oddPrimorial 386) 86553 753 :=
  lower_step 385 2663 86553 769 16
    (by decide) prime_385 lower_385_86553 upper_385_33

theorem upper_386_33 : Upper (oddPrimorial 386) 33 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 386 by decide)) upper_11_33

theorem lower_387_86553 : Lower (oddPrimorial 387) 86553 737 :=
  lower_step 386 2671 86553 753 16
    (by decide) prime_386 lower_386_86553 upper_386_33

theorem upper_387_33 : Upper (oddPrimorial 387) 33 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 387 by decide)) upper_11_33

theorem lower_388_86553 : Lower (oddPrimorial 388) 86553 721 :=
  lower_step 387 2677 86553 737 16
    (by decide) prime_387 lower_387_86553 upper_387_33

theorem upper_388_33 : Upper (oddPrimorial 388) 33 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 388 by decide)) upper_11_33

theorem lower_389_86553 : Lower (oddPrimorial 389) 86553 705 :=
  lower_step 388 2683 86553 721 16
    (by decide) prime_388 lower_388_86553 upper_388_33

theorem upper_389_33 : Upper (oddPrimorial 389) 33 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 389 by decide)) upper_11_33

theorem lower_390_86553 : Lower (oddPrimorial 390) 86553 689 :=
  lower_step 389 2687 86553 705 16
    (by decide) prime_389 lower_389_86553 upper_389_33

theorem upper_390_33 : Upper (oddPrimorial 390) 33 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 390 by decide)) upper_11_33

theorem lower_391_86553 : Lower (oddPrimorial 391) 86553 673 :=
  lower_step 390 2689 86553 689 16
    (by decide) prime_390 lower_390_86553 upper_390_33

theorem upper_391_33 : Upper (oddPrimorial 391) 33 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 391 by decide)) upper_11_33

theorem lower_392_86553 : Lower (oddPrimorial 392) 86553 657 :=
  lower_step 391 2693 86553 673 16
    (by decide) prime_391 lower_391_86553 upper_391_33

theorem upper_392_33 : Upper (oddPrimorial 392) 33 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 392 by decide)) upper_11_33

theorem lower_393_86553 : Lower (oddPrimorial 393) 86553 641 :=
  lower_step 392 2699 86553 657 16
    (by decide) prime_392 lower_392_86553 upper_392_33

theorem upper_6_32 : Upper (oddPrimorial 6) 32 16 :=
  upper_base 32 16 wheel_upper_32

theorem upper_7_32 : Upper (oddPrimorial 7) 32 16 :=
  upper_step 6 17 32 16 0
    (by decide) prime_6 upper_6_32 lower_6_1

theorem upper_8_32 : Upper (oddPrimorial 8) 32 16 :=
  upper_step 7 19 32 16 0
    (by decide) prime_7 upper_7_32 lower_7_1

theorem upper_9_32 : Upper (oddPrimorial 9) 32 16 :=
  upper_step 8 23 32 16 0
    (by decide) prime_8 upper_8_32 lower_8_1

theorem upper_10_32 : Upper (oddPrimorial 10) 32 16 :=
  upper_step 9 29 32 16 0
    (by decide) prime_9 upper_9_32 lower_9_1

theorem upper_11_32 : Upper (oddPrimorial 11) 32 16 :=
  upper_step 10 31 32 16 0
    (by decide) prime_10 upper_10_32 lower_10_1

theorem upper_393_32 : Upper (oddPrimorial 393) 32 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 393 by decide)) upper_11_32

theorem lower_394_86553 : Lower (oddPrimorial 394) 86553 625 :=
  lower_step 393 2707 86553 641 16
    (by decide) prime_393 lower_393_86553 upper_393_32

theorem upper_394_32 : Upper (oddPrimorial 394) 32 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 394 by decide)) upper_11_32

theorem lower_395_86553 : Lower (oddPrimorial 395) 86553 609 :=
  lower_step 394 2711 86553 625 16
    (by decide) prime_394 lower_394_86553 upper_394_32

theorem upper_395_32 : Upper (oddPrimorial 395) 32 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 395 by decide)) upper_11_32

theorem lower_396_86553 : Lower (oddPrimorial 396) 86553 593 :=
  lower_step 395 2713 86553 609 16
    (by decide) prime_395 lower_395_86553 upper_395_32

theorem upper_396_32 : Upper (oddPrimorial 396) 32 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 396 by decide)) upper_11_32

theorem lower_397_86553 : Lower (oddPrimorial 397) 86553 577 :=
  lower_step 396 2719 86553 593 16
    (by decide) prime_396 lower_396_86553 upper_396_32

theorem upper_397_32 : Upper (oddPrimorial 397) 32 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 397 by decide)) upper_11_32

theorem lower_398_86553 : Lower (oddPrimorial 398) 86553 561 :=
  lower_step 397 2729 86553 577 16
    (by decide) prime_397 lower_397_86553 upper_397_32

theorem upper_398_32 : Upper (oddPrimorial 398) 32 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 398 by decide)) upper_11_32

theorem lower_399_86553 : Lower (oddPrimorial 399) 86553 545 :=
  lower_step 398 2731 86553 561 16
    (by decide) prime_398 lower_398_86553 upper_398_32

theorem upper_399_32 : Upper (oddPrimorial 399) 32 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 399 by decide)) upper_11_32

theorem lower_400_86553 : Lower (oddPrimorial 400) 86553 529 :=
  lower_step 399 2741 86553 545 16
    (by decide) prime_399 lower_399_86553 upper_399_32

theorem upper_400_32 : Upper (oddPrimorial 400) 32 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 400 by decide)) upper_11_32

theorem lower_401_86553 : Lower (oddPrimorial 401) 86553 513 :=
  lower_step 400 2749 86553 529 16
    (by decide) prime_400 lower_400_86553 upper_400_32

theorem upper_401_32 : Upper (oddPrimorial 401) 32 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 401 by decide)) upper_11_32

theorem lower_402_86553 : Lower (oddPrimorial 402) 86553 497 :=
  lower_step 401 2753 86553 513 16
    (by decide) prime_401 lower_401_86553 upper_401_32

theorem upper_402_32 : Upper (oddPrimorial 402) 32 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 402 by decide)) upper_11_32

theorem lower_403_86553 : Lower (oddPrimorial 403) 86553 481 :=
  lower_step 402 2767 86553 497 16
    (by decide) prime_402 lower_402_86553 upper_402_32

theorem upper_403_32 : Upper (oddPrimorial 403) 32 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 403 by decide)) upper_11_32

theorem lower_404_86553 : Lower (oddPrimorial 404) 86553 465 :=
  lower_step 403 2777 86553 481 16
    (by decide) prime_403 lower_403_86553 upper_403_32

theorem upper_404_32 : Upper (oddPrimorial 404) 32 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 404 by decide)) upper_11_32

theorem lower_405_86553 : Lower (oddPrimorial 405) 86553 449 :=
  lower_step 404 2789 86553 465 16
    (by decide) prime_404 lower_404_86553 upper_404_32

theorem upper_405_32 : Upper (oddPrimorial 405) 32 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 405 by decide)) upper_11_32

theorem lower_406_86553 : Lower (oddPrimorial 406) 86553 433 :=
  lower_step 405 2791 86553 449 16
    (by decide) prime_405 lower_405_86553 upper_405_32

theorem upper_6_31 : Upper (oddPrimorial 6) 31 16 :=
  upper_base 31 16 wheel_upper_31

theorem upper_7_31 : Upper (oddPrimorial 7) 31 16 :=
  upper_step 6 17 31 16 0
    (by decide) prime_6 upper_6_31 lower_6_1

theorem upper_8_31 : Upper (oddPrimorial 8) 31 16 :=
  upper_step 7 19 31 16 0
    (by decide) prime_7 upper_7_31 lower_7_1

theorem upper_9_31 : Upper (oddPrimorial 9) 31 16 :=
  upper_step 8 23 31 16 0
    (by decide) prime_8 upper_8_31 lower_8_1

theorem upper_10_31 : Upper (oddPrimorial 10) 31 16 :=
  upper_step 9 29 31 16 0
    (by decide) prime_9 upper_9_31 lower_9_1

theorem upper_11_31 : Upper (oddPrimorial 11) 31 16 :=
  upper_step 10 31 31 16 0
    (by decide) prime_10 upper_10_31 lower_10_1

theorem upper_406_31 : Upper (oddPrimorial 406) 31 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 406 by decide)) upper_11_31

theorem lower_407_86553 : Lower (oddPrimorial 407) 86553 417 :=
  lower_step 406 2797 86553 433 16
    (by decide) prime_406 lower_406_86553 upper_406_31

theorem upper_407_31 : Upper (oddPrimorial 407) 31 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 407 by decide)) upper_11_31

theorem lower_408_86553 : Lower (oddPrimorial 408) 86553 401 :=
  lower_step 407 2801 86553 417 16
    (by decide) prime_407 lower_407_86553 upper_407_31

theorem upper_408_31 : Upper (oddPrimorial 408) 31 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 408 by decide)) upper_11_31

theorem lower_409_86553 : Lower (oddPrimorial 409) 86553 385 :=
  lower_step 408 2803 86553 401 16
    (by decide) prime_408 lower_408_86553 upper_408_31

theorem upper_409_31 : Upper (oddPrimorial 409) 31 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 409 by decide)) upper_11_31

theorem lower_410_86553 : Lower (oddPrimorial 410) 86553 369 :=
  lower_step 409 2819 86553 385 16
    (by decide) prime_409 lower_409_86553 upper_409_31

theorem upper_410_31 : Upper (oddPrimorial 410) 31 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 410 by decide)) upper_11_31

theorem lower_411_86553 : Lower (oddPrimorial 411) 86553 353 :=
  lower_step 410 2833 86553 369 16
    (by decide) prime_410 lower_410_86553 upper_410_31

theorem upper_411_31 : Upper (oddPrimorial 411) 31 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 411 by decide)) upper_11_31

theorem lower_412_86553 : Lower (oddPrimorial 412) 86553 337 :=
  lower_step 411 2837 86553 353 16
    (by decide) prime_411 lower_411_86553 upper_411_31

theorem upper_412_31 : Upper (oddPrimorial 412) 31 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 412 by decide)) upper_11_31

theorem lower_413_86553 : Lower (oddPrimorial 413) 86553 321 :=
  lower_step 412 2843 86553 337 16
    (by decide) prime_412 lower_412_86553 upper_412_31

theorem upper_413_31 : Upper (oddPrimorial 413) 31 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 413 by decide)) upper_11_31

theorem lower_414_86553 : Lower (oddPrimorial 414) 86553 305 :=
  lower_step 413 2851 86553 321 16
    (by decide) prime_413 lower_413_86553 upper_413_31

theorem upper_414_31 : Upper (oddPrimorial 414) 31 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 414 by decide)) upper_11_31

theorem lower_415_86553 : Lower (oddPrimorial 415) 86553 289 :=
  lower_step 414 2857 86553 305 16
    (by decide) prime_414 lower_414_86553 upper_414_31

theorem upper_415_31 : Upper (oddPrimorial 415) 31 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 415 by decide)) upper_11_31

theorem lower_416_86553 : Lower (oddPrimorial 416) 86553 273 :=
  lower_step 415 2861 86553 289 16
    (by decide) prime_415 lower_415_86553 upper_415_31

theorem upper_416_31 : Upper (oddPrimorial 416) 31 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 416 by decide)) upper_11_31

theorem lower_417_86553 : Lower (oddPrimorial 417) 86553 257 :=
  lower_step 416 2879 86553 273 16
    (by decide) prime_416 lower_416_86553 upper_416_31

theorem upper_6_30 : Upper (oddPrimorial 6) 30 15 :=
  upper_base 30 15 wheel_upper_30

theorem upper_7_30 : Upper (oddPrimorial 7) 30 15 :=
  upper_step 6 17 30 15 0
    (by decide) prime_6 upper_6_30 lower_6_1

theorem upper_8_30 : Upper (oddPrimorial 8) 30 15 :=
  upper_step 7 19 30 15 0
    (by decide) prime_7 upper_7_30 lower_7_1

theorem upper_9_30 : Upper (oddPrimorial 9) 30 15 :=
  upper_step 8 23 30 15 0
    (by decide) prime_8 upper_8_30 lower_8_1

theorem upper_10_30 : Upper (oddPrimorial 10) 30 15 :=
  upper_step 9 29 30 15 0
    (by decide) prime_9 upper_9_30 lower_9_1

theorem upper_417_30 : Upper (oddPrimorial 417) 30 15 :=
  upper_divisor_mono (oddPrimorial_dvd (show 10 ≤ 417 by decide)) upper_10_30

theorem lower_418_86553 : Lower (oddPrimorial 418) 86553 242 :=
  lower_step 417 2887 86553 257 15
    (by decide) prime_417 lower_417_86553 upper_417_30

theorem upper_418_30 : Upper (oddPrimorial 418) 30 15 :=
  upper_divisor_mono (oddPrimorial_dvd (show 10 ≤ 418 by decide)) upper_10_30

theorem lower_419_86553 : Lower (oddPrimorial 419) 86553 227 :=
  lower_step 418 2897 86553 242 15
    (by decide) prime_418 lower_418_86553 upper_418_30

theorem upper_419_30 : Upper (oddPrimorial 419) 30 15 :=
  upper_divisor_mono (oddPrimorial_dvd (show 10 ≤ 419 by decide)) upper_10_30

theorem lower_420_86553 : Lower (oddPrimorial 420) 86553 212 :=
  lower_step 419 2903 86553 227 15
    (by decide) prime_419 lower_419_86553 upper_419_30

theorem upper_420_30 : Upper (oddPrimorial 420) 30 15 :=
  upper_divisor_mono (oddPrimorial_dvd (show 10 ≤ 420 by decide)) upper_10_30

theorem lower_421_86553 : Lower (oddPrimorial 421) 86553 197 :=
  lower_step 420 2909 86553 212 15
    (by decide) prime_420 lower_420_86553 upper_420_30

theorem upper_421_30 : Upper (oddPrimorial 421) 30 15 :=
  upper_divisor_mono (oddPrimorial_dvd (show 10 ≤ 421 by decide)) upper_10_30

theorem lower_422_86553 : Lower (oddPrimorial 422) 86553 182 :=
  lower_step 421 2917 86553 197 15
    (by decide) prime_421 lower_421_86553 upper_421_30

theorem upper_422_30 : Upper (oddPrimorial 422) 30 15 :=
  upper_divisor_mono (oddPrimorial_dvd (show 10 ≤ 422 by decide)) upper_10_30

theorem lower_423_86553 : Lower (oddPrimorial 423) 86553 167 :=
  lower_step 422 2927 86553 182 15
    (by decide) prime_422 lower_422_86553 upper_422_30

theorem upper_423_30 : Upper (oddPrimorial 423) 30 15 :=
  upper_divisor_mono (oddPrimorial_dvd (show 10 ≤ 423 by decide)) upper_10_30

theorem lower_424_86553 : Lower (oddPrimorial 424) 86553 152 :=
  lower_step 423 2939 86553 167 15
    (by decide) prime_423 lower_423_86553 upper_423_30

end JacobsthalH434
