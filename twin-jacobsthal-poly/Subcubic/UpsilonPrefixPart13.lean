import Subcubic.UpsilonPrefixPart11

/-! Generated exact upward-rounded Upsilon block masses. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Subcubic.UpsilonFinite

theorem block_table_13 :
    upsilonUpperBlock 100000000 2304 32 = 1751932214 ∧
    upsilonUpperBlock 100000000 2336 32 = 2245824220 ∧
    upsilonUpperBlock 100000000 2368 32 = 2080936368 ∧
    upsilonUpperBlock 100000000 2400 32 = 1991351540 ∧
    upsilonUpperBlock 100000000 2432 32 = 2114777941 ∧
    upsilonUpperBlock 100000000 2464 32 = 2020738602 ∧
    upsilonUpperBlock 100000000 2496 32 = 1568534548 ∧
    upsilonUpperBlock 100000000 2528 32 = 1609784986 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h2305 : upsilonUpperTerm 100000000 2305 = 150652174 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,461] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2306 : upsilonUpperTerm 100000000 2306 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2307 : upsilonUpperTerm 100000000 2307 = 200520834 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,769] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2308 : upsilonUpperTerm 100000000 2308 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2309 : upsilonUpperTerm 100000000 2309 = 100086656 := by
      rw [upsilonUpperTerm_of_factors _ _ [2309] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2310 : upsilonUpperTerm 100000000 2310 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2311 : upsilonUpperTerm 100000000 2311 = 100086581 := by
      rw [upsilonUpperTerm_of_factors _ _ [2311] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2312 : upsilonUpperTerm 100000000 2312 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2313 : upsilonUpperTerm 100000000 2313 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,257] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2314 : upsilonUpperTerm 100000000 2314 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2315 : upsilonUpperTerm 100000000 2315 = 150649351 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,463] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2316 : upsilonUpperTerm 100000000 2316 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2317 : upsilonUpperTerm 100000000 2317 = 134141415 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,331] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2318 : upsilonUpperTerm 100000000 2318 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2319 : upsilonUpperTerm 100000000 2319 = 200518135 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,773] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2320 : upsilonUpperTerm 100000000 2320 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2321 : upsilonUpperTerm 100000000 2321 = 121142858 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,211] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2322 : upsilonUpperTerm 100000000 2322 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2323 : upsilonUpperTerm 100000000 2323 = 111272728 := by
      rw [upsilonUpperTerm_of_factors _ _ [23,101] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2324 : upsilonUpperTerm 100000000 2324 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2325 : upsilonUpperTerm 100000000 2325 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,5,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2326 : upsilonUpperTerm 100000000 2326 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2327 : upsilonUpperTerm 100000000 2327 = 117977529 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,179] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2328 : upsilonUpperTerm 100000000 2328 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2329 : upsilonUpperTerm 100000000 2329 = 114154412 := by
      rw [upsilonUpperTerm_of_factors _ _ [17,137] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2330 : upsilonUpperTerm 100000000 2330 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2331 : upsilonUpperTerm 100000000 2331 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,7,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2332 : upsilonUpperTerm 100000000 2332 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2333 : upsilonUpperTerm 100000000 2333 = 100085764 := by
      rw [upsilonUpperTerm_of_factors _ _ [2333] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2334 : upsilonUpperTerm 100000000 2334 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2335 : upsilonUpperTerm 100000000 2335 = 150643777 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,467] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2336 : upsilonUpperTerm 100000000 2336 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 2304 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 2304 1 = 150652174 := upsilonUpperBlock_step b0 h2305
    have b2 : upsilonUpperBlock 100000000 2304 2 = 150652174 := upsilonUpperBlock_step b1 h2306
    have b3 : upsilonUpperBlock 100000000 2304 3 = 351173008 := upsilonUpperBlock_step b2 h2307
    have b4 : upsilonUpperBlock 100000000 2304 4 = 351173008 := upsilonUpperBlock_step b3 h2308
    have b5 : upsilonUpperBlock 100000000 2304 5 = 451259664 := upsilonUpperBlock_step b4 h2309
    have b6 : upsilonUpperBlock 100000000 2304 6 = 451259664 := upsilonUpperBlock_step b5 h2310
    have b7 : upsilonUpperBlock 100000000 2304 7 = 551346245 := upsilonUpperBlock_step b6 h2311
    have b8 : upsilonUpperBlock 100000000 2304 8 = 551346245 := upsilonUpperBlock_step b7 h2312
    have b9 : upsilonUpperBlock 100000000 2304 9 = 551346245 := upsilonUpperBlock_step b8 h2313
    have b10 : upsilonUpperBlock 100000000 2304 10 = 551346245 := upsilonUpperBlock_step b9 h2314
    have b11 : upsilonUpperBlock 100000000 2304 11 = 701995596 := upsilonUpperBlock_step b10 h2315
    have b12 : upsilonUpperBlock 100000000 2304 12 = 701995596 := upsilonUpperBlock_step b11 h2316
    have b13 : upsilonUpperBlock 100000000 2304 13 = 836137011 := upsilonUpperBlock_step b12 h2317
    have b14 : upsilonUpperBlock 100000000 2304 14 = 836137011 := upsilonUpperBlock_step b13 h2318
    have b15 : upsilonUpperBlock 100000000 2304 15 = 1036655146 := upsilonUpperBlock_step b14 h2319
    have b16 : upsilonUpperBlock 100000000 2304 16 = 1036655146 := upsilonUpperBlock_step b15 h2320
    have b17 : upsilonUpperBlock 100000000 2304 17 = 1157798004 := upsilonUpperBlock_step b16 h2321
    have b18 : upsilonUpperBlock 100000000 2304 18 = 1157798004 := upsilonUpperBlock_step b17 h2322
    have b19 : upsilonUpperBlock 100000000 2304 19 = 1269070732 := upsilonUpperBlock_step b18 h2323
    have b20 : upsilonUpperBlock 100000000 2304 20 = 1269070732 := upsilonUpperBlock_step b19 h2324
    have b21 : upsilonUpperBlock 100000000 2304 21 = 1269070732 := upsilonUpperBlock_step b20 h2325
    have b22 : upsilonUpperBlock 100000000 2304 22 = 1269070732 := upsilonUpperBlock_step b21 h2326
    have b23 : upsilonUpperBlock 100000000 2304 23 = 1387048261 := upsilonUpperBlock_step b22 h2327
    have b24 : upsilonUpperBlock 100000000 2304 24 = 1387048261 := upsilonUpperBlock_step b23 h2328
    have b25 : upsilonUpperBlock 100000000 2304 25 = 1501202673 := upsilonUpperBlock_step b24 h2329
    have b26 : upsilonUpperBlock 100000000 2304 26 = 1501202673 := upsilonUpperBlock_step b25 h2330
    have b27 : upsilonUpperBlock 100000000 2304 27 = 1501202673 := upsilonUpperBlock_step b26 h2331
    have b28 : upsilonUpperBlock 100000000 2304 28 = 1501202673 := upsilonUpperBlock_step b27 h2332
    have b29 : upsilonUpperBlock 100000000 2304 29 = 1601288437 := upsilonUpperBlock_step b28 h2333
    have b30 : upsilonUpperBlock 100000000 2304 30 = 1601288437 := upsilonUpperBlock_step b29 h2334
    have b31 : upsilonUpperBlock 100000000 2304 31 = 1751932214 := upsilonUpperBlock_step b30 h2335
    have b32 : upsilonUpperBlock 100000000 2304 32 = 1751932214 := upsilonUpperBlock_step b31 h2336
    exact b32
  ·
    have h2337 : upsilonUpperTerm 100000000 2337 = 233333334 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,19,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2338 : upsilonUpperTerm 100000000 2338 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2339 : upsilonUpperTerm 100000000 2339 = 100085544 := by
      rw [upsilonUpperTerm_of_factors _ _ [2339] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2340 : upsilonUpperTerm 100000000 2340 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2341 : upsilonUpperTerm 100000000 2341 = 100085471 := by
      rw [upsilonUpperTerm_of_factors _ _ [2341] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2342 : upsilonUpperTerm 100000000 2342 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2343 : upsilonUpperTerm 100000000 2343 = 246857143 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,11,71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2344 : upsilonUpperTerm 100000000 2344 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2345 : upsilonUpperTerm 100000000 2345 = 206060607 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,7,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2346 : upsilonUpperTerm 100000000 2346 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2347 : upsilonUpperTerm 100000000 2347 = 100085252 := by
      rw [upsilonUpperTerm_of_factors _ _ [2347] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2348 : upsilonUpperTerm 100000000 2348 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2349 : upsilonUpperTerm 100000000 2349 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,3,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2350 : upsilonUpperTerm 100000000 2350 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2351 : upsilonUpperTerm 100000000 2351 = 100085107 := by
      rw [upsilonUpperTerm_of_factors _ _ [2351] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2352 : upsilonUpperTerm 100000000 2352 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2353 : upsilonUpperTerm 100000000 2353 = 117962963 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,181] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2354 : upsilonUpperTerm 100000000 2354 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2355 : upsilonUpperTerm 100000000 2355 = 303846154 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,157] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2356 : upsilonUpperTerm 100000000 2356 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2357 : upsilonUpperTerm 100000000 2357 = 100084890 := by
      rw [upsilonUpperTerm_of_factors _ _ [2357] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2358 : upsilonUpperTerm 100000000 2358 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2359 : upsilonUpperTerm 100000000 2359 = 134126985 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,337] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2360 : upsilonUpperTerm 100000000 2360 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2361 : upsilonUpperTerm 100000000 2361 = 200508906 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,787] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2362 : upsilonUpperTerm 100000000 2362 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2363 : upsilonUpperTerm 100000000 2363 = 114130435 := by
      rw [upsilonUpperTerm_of_factors _ _ [17,139] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2364 : upsilonUpperTerm 100000000 2364 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2365 : upsilonUpperTerm 100000000 2365 = 188571429 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,11,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2366 : upsilonUpperTerm 100000000 2366 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2367 : upsilonUpperTerm 100000000 2367 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,263] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2368 : upsilonUpperTerm 100000000 2368 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 2336 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 2336 1 = 233333334 := upsilonUpperBlock_step b0 h2337
    have b2 : upsilonUpperBlock 100000000 2336 2 = 233333334 := upsilonUpperBlock_step b1 h2338
    have b3 : upsilonUpperBlock 100000000 2336 3 = 333418878 := upsilonUpperBlock_step b2 h2339
    have b4 : upsilonUpperBlock 100000000 2336 4 = 333418878 := upsilonUpperBlock_step b3 h2340
    have b5 : upsilonUpperBlock 100000000 2336 5 = 433504349 := upsilonUpperBlock_step b4 h2341
    have b6 : upsilonUpperBlock 100000000 2336 6 = 433504349 := upsilonUpperBlock_step b5 h2342
    have b7 : upsilonUpperBlock 100000000 2336 7 = 680361492 := upsilonUpperBlock_step b6 h2343
    have b8 : upsilonUpperBlock 100000000 2336 8 = 680361492 := upsilonUpperBlock_step b7 h2344
    have b9 : upsilonUpperBlock 100000000 2336 9 = 886422099 := upsilonUpperBlock_step b8 h2345
    have b10 : upsilonUpperBlock 100000000 2336 10 = 886422099 := upsilonUpperBlock_step b9 h2346
    have b11 : upsilonUpperBlock 100000000 2336 11 = 986507351 := upsilonUpperBlock_step b10 h2347
    have b12 : upsilonUpperBlock 100000000 2336 12 = 986507351 := upsilonUpperBlock_step b11 h2348
    have b13 : upsilonUpperBlock 100000000 2336 13 = 986507351 := upsilonUpperBlock_step b12 h2349
    have b14 : upsilonUpperBlock 100000000 2336 14 = 986507351 := upsilonUpperBlock_step b13 h2350
    have b15 : upsilonUpperBlock 100000000 2336 15 = 1086592458 := upsilonUpperBlock_step b14 h2351
    have b16 : upsilonUpperBlock 100000000 2336 16 = 1086592458 := upsilonUpperBlock_step b15 h2352
    have b17 : upsilonUpperBlock 100000000 2336 17 = 1204555421 := upsilonUpperBlock_step b16 h2353
    have b18 : upsilonUpperBlock 100000000 2336 18 = 1204555421 := upsilonUpperBlock_step b17 h2354
    have b19 : upsilonUpperBlock 100000000 2336 19 = 1508401575 := upsilonUpperBlock_step b18 h2355
    have b20 : upsilonUpperBlock 100000000 2336 20 = 1508401575 := upsilonUpperBlock_step b19 h2356
    have b21 : upsilonUpperBlock 100000000 2336 21 = 1608486465 := upsilonUpperBlock_step b20 h2357
    have b22 : upsilonUpperBlock 100000000 2336 22 = 1608486465 := upsilonUpperBlock_step b21 h2358
    have b23 : upsilonUpperBlock 100000000 2336 23 = 1742613450 := upsilonUpperBlock_step b22 h2359
    have b24 : upsilonUpperBlock 100000000 2336 24 = 1742613450 := upsilonUpperBlock_step b23 h2360
    have b25 : upsilonUpperBlock 100000000 2336 25 = 1943122356 := upsilonUpperBlock_step b24 h2361
    have b26 : upsilonUpperBlock 100000000 2336 26 = 1943122356 := upsilonUpperBlock_step b25 h2362
    have b27 : upsilonUpperBlock 100000000 2336 27 = 2057252791 := upsilonUpperBlock_step b26 h2363
    have b28 : upsilonUpperBlock 100000000 2336 28 = 2057252791 := upsilonUpperBlock_step b27 h2364
    have b29 : upsilonUpperBlock 100000000 2336 29 = 2245824220 := upsilonUpperBlock_step b28 h2365
    have b30 : upsilonUpperBlock 100000000 2336 30 = 2245824220 := upsilonUpperBlock_step b29 h2366
    have b31 : upsilonUpperBlock 100000000 2336 31 = 2245824220 := upsilonUpperBlock_step b30 h2367
    have b32 : upsilonUpperBlock 100000000 2336 32 = 2245824220 := upsilonUpperBlock_step b31 h2368
    exact b32
  ·
    have h2369 : upsilonUpperTerm 100000000 2369 = 111229947 := by
      rw [upsilonUpperTerm_of_factors _ _ [23,103] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2370 : upsilonUpperTerm 100000000 2370 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2371 : upsilonUpperTerm 100000000 2371 = 100084389 := by
      rw [upsilonUpperTerm_of_factors _ _ [2371] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2372 : upsilonUpperTerm 100000000 2372 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2373 : upsilonUpperTerm 100000000 2373 = 271428572 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,7,113] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2374 : upsilonUpperTerm 100000000 2374 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2375 : upsilonUpperTerm 100000000 2375 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,5,5,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2376 : upsilonUpperTerm 100000000 2376 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2377 : upsilonUpperTerm 100000000 2377 = 100084176 := by
      rw [upsilonUpperTerm_of_factors _ _ [2377] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2378 : upsilonUpperTerm 100000000 2378 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2379 : upsilonUpperTerm 100000000 2379 = 241111112 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,13,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2380 : upsilonUpperTerm 100000000 2380 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2381 : upsilonUpperTerm 100000000 2381 = 100084034 := by
      rw [upsilonUpperTerm_of_factors _ _ [2381] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2382 : upsilonUpperTerm 100000000 2382 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2383 : upsilonUpperTerm 100000000 2383 = 100083964 := by
      rw [upsilonUpperTerm_of_factors _ _ [2383] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2384 : upsilonUpperTerm 100000000 2384 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2385 : upsilonUpperTerm 100000000 2385 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,5,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2386 : upsilonUpperTerm 100000000 2386 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2387 : upsilonUpperTerm 100000000 2387 = 170666667 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,11,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2388 : upsilonUpperTerm 100000000 2388 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2389 : upsilonUpperTerm 100000000 2389 = 100083753 := by
      rw [upsilonUpperTerm_of_factors _ _ [2389] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2390 : upsilonUpperTerm 100000000 2390 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2391 : upsilonUpperTerm 100000000 2391 = 200502513 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,797] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2392 : upsilonUpperTerm 100000000 2392 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2393 : upsilonUpperTerm 100000000 2393 = 100083613 := by
      rw [upsilonUpperTerm_of_factors _ _ [2393] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2394 : upsilonUpperTerm 100000000 2394 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2395 : upsilonUpperTerm 100000000 2395 = 150627616 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,479] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2396 : upsilonUpperTerm 100000000 2396 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2397 : upsilonUpperTerm 100000000 2397 = 234782609 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,17,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2398 : upsilonUpperTerm 100000000 2398 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2399 : upsilonUpperTerm 100000000 2399 = 100083403 := by
      rw [upsilonUpperTerm_of_factors _ _ [2399] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2400 : upsilonUpperTerm 100000000 2400 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 2368 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 2368 1 = 111229947 := upsilonUpperBlock_step b0 h2369
    have b2 : upsilonUpperBlock 100000000 2368 2 = 111229947 := upsilonUpperBlock_step b1 h2370
    have b3 : upsilonUpperBlock 100000000 2368 3 = 211314336 := upsilonUpperBlock_step b2 h2371
    have b4 : upsilonUpperBlock 100000000 2368 4 = 211314336 := upsilonUpperBlock_step b3 h2372
    have b5 : upsilonUpperBlock 100000000 2368 5 = 482742908 := upsilonUpperBlock_step b4 h2373
    have b6 : upsilonUpperBlock 100000000 2368 6 = 482742908 := upsilonUpperBlock_step b5 h2374
    have b7 : upsilonUpperBlock 100000000 2368 7 = 482742908 := upsilonUpperBlock_step b6 h2375
    have b8 : upsilonUpperBlock 100000000 2368 8 = 482742908 := upsilonUpperBlock_step b7 h2376
    have b9 : upsilonUpperBlock 100000000 2368 9 = 582827084 := upsilonUpperBlock_step b8 h2377
    have b10 : upsilonUpperBlock 100000000 2368 10 = 582827084 := upsilonUpperBlock_step b9 h2378
    have b11 : upsilonUpperBlock 100000000 2368 11 = 823938196 := upsilonUpperBlock_step b10 h2379
    have b12 : upsilonUpperBlock 100000000 2368 12 = 823938196 := upsilonUpperBlock_step b11 h2380
    have b13 : upsilonUpperBlock 100000000 2368 13 = 924022230 := upsilonUpperBlock_step b12 h2381
    have b14 : upsilonUpperBlock 100000000 2368 14 = 924022230 := upsilonUpperBlock_step b13 h2382
    have b15 : upsilonUpperBlock 100000000 2368 15 = 1024106194 := upsilonUpperBlock_step b14 h2383
    have b16 : upsilonUpperBlock 100000000 2368 16 = 1024106194 := upsilonUpperBlock_step b15 h2384
    have b17 : upsilonUpperBlock 100000000 2368 17 = 1024106194 := upsilonUpperBlock_step b16 h2385
    have b18 : upsilonUpperBlock 100000000 2368 18 = 1024106194 := upsilonUpperBlock_step b17 h2386
    have b19 : upsilonUpperBlock 100000000 2368 19 = 1194772861 := upsilonUpperBlock_step b18 h2387
    have b20 : upsilonUpperBlock 100000000 2368 20 = 1194772861 := upsilonUpperBlock_step b19 h2388
    have b21 : upsilonUpperBlock 100000000 2368 21 = 1294856614 := upsilonUpperBlock_step b20 h2389
    have b22 : upsilonUpperBlock 100000000 2368 22 = 1294856614 := upsilonUpperBlock_step b21 h2390
    have b23 : upsilonUpperBlock 100000000 2368 23 = 1495359127 := upsilonUpperBlock_step b22 h2391
    have b24 : upsilonUpperBlock 100000000 2368 24 = 1495359127 := upsilonUpperBlock_step b23 h2392
    have b25 : upsilonUpperBlock 100000000 2368 25 = 1595442740 := upsilonUpperBlock_step b24 h2393
    have b26 : upsilonUpperBlock 100000000 2368 26 = 1595442740 := upsilonUpperBlock_step b25 h2394
    have b27 : upsilonUpperBlock 100000000 2368 27 = 1746070356 := upsilonUpperBlock_step b26 h2395
    have b28 : upsilonUpperBlock 100000000 2368 28 = 1746070356 := upsilonUpperBlock_step b27 h2396
    have b29 : upsilonUpperBlock 100000000 2368 29 = 1980852965 := upsilonUpperBlock_step b28 h2397
    have b30 : upsilonUpperBlock 100000000 2368 30 = 1980852965 := upsilonUpperBlock_step b29 h2398
    have b31 : upsilonUpperBlock 100000000 2368 31 = 2080936368 := upsilonUpperBlock_step b30 h2399
    have b32 : upsilonUpperBlock 100000000 2368 32 = 2080936368 := upsilonUpperBlock_step b31 h2400
    exact b32
  ·
    have h2401 : upsilonUpperTerm 100000000 2401 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,7,7,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2402 : upsilonUpperTerm 100000000 2402 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2403 : upsilonUpperTerm 100000000 2403 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,89] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2404 : upsilonUpperTerm 100000000 2404 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2405 : upsilonUpperTerm 100000000 2405 = 184722223 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,13,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2406 : upsilonUpperTerm 100000000 2406 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2407 : upsilonUpperTerm 100000000 2407 = 109756098 := by
      rw [upsilonUpperTerm_of_factors _ _ [29,83] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2408 : upsilonUpperTerm 100000000 2408 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2409 : upsilonUpperTerm 100000000 2409 = 246666667 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,11,73] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2410 : upsilonUpperTerm 100000000 2410 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2411 : upsilonUpperTerm 100000000 2411 = 100082988 := by
      rw [upsilonUpperTerm_of_factors _ _ [2411] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2412 : upsilonUpperTerm 100000000 2412 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2413 : upsilonUpperTerm 100000000 2413 = 112874780 := by
      rw [upsilonUpperTerm_of_factors _ _ [19,127] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2414 : upsilonUpperTerm 100000000 2414 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2415 : upsilonUpperTerm 100000000 2415 = 436363637 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,7,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2416 : upsilonUpperTerm 100000000 2416 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2417 : upsilonUpperTerm 100000000 2417 = 100082782 := by
      rw [upsilonUpperTerm_of_factors _ _ [2417] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2418 : upsilonUpperTerm 100000000 2418 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2419 : upsilonUpperTerm 100000000 2419 = 108620690 := by
      rw [upsilonUpperTerm_of_factors _ _ [41,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2420 : upsilonUpperTerm 100000000 2420 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2421 : upsilonUpperTerm 100000000 2421 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,269] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2422 : upsilonUpperTerm 100000000 2422 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2423 : upsilonUpperTerm 100000000 2423 = 100082577 := by
      rw [upsilonUpperTerm_of_factors _ _ [2423] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2424 : upsilonUpperTerm 100000000 2424 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2425 : upsilonUpperTerm 100000000 2425 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,5,97] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2426 : upsilonUpperTerm 100000000 2426 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2427 : upsilonUpperTerm 100000000 2427 = 200495050 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,809] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2428 : upsilonUpperTerm 100000000 2428 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2429 : upsilonUpperTerm 100000000 2429 = 134104047 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,347] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2430 : upsilonUpperTerm 100000000 2430 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2431 : upsilonUpperTerm 100000000 2431 = 157500001 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,13,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2432 : upsilonUpperTerm 100000000 2432 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 2400 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 2400 1 = 0 := upsilonUpperBlock_step b0 h2401
    have b2 : upsilonUpperBlock 100000000 2400 2 = 0 := upsilonUpperBlock_step b1 h2402
    have b3 : upsilonUpperBlock 100000000 2400 3 = 0 := upsilonUpperBlock_step b2 h2403
    have b4 : upsilonUpperBlock 100000000 2400 4 = 0 := upsilonUpperBlock_step b3 h2404
    have b5 : upsilonUpperBlock 100000000 2400 5 = 184722223 := upsilonUpperBlock_step b4 h2405
    have b6 : upsilonUpperBlock 100000000 2400 6 = 184722223 := upsilonUpperBlock_step b5 h2406
    have b7 : upsilonUpperBlock 100000000 2400 7 = 294478321 := upsilonUpperBlock_step b6 h2407
    have b8 : upsilonUpperBlock 100000000 2400 8 = 294478321 := upsilonUpperBlock_step b7 h2408
    have b9 : upsilonUpperBlock 100000000 2400 9 = 541144988 := upsilonUpperBlock_step b8 h2409
    have b10 : upsilonUpperBlock 100000000 2400 10 = 541144988 := upsilonUpperBlock_step b9 h2410
    have b11 : upsilonUpperBlock 100000000 2400 11 = 641227976 := upsilonUpperBlock_step b10 h2411
    have b12 : upsilonUpperBlock 100000000 2400 12 = 641227976 := upsilonUpperBlock_step b11 h2412
    have b13 : upsilonUpperBlock 100000000 2400 13 = 754102756 := upsilonUpperBlock_step b12 h2413
    have b14 : upsilonUpperBlock 100000000 2400 14 = 754102756 := upsilonUpperBlock_step b13 h2414
    have b15 : upsilonUpperBlock 100000000 2400 15 = 1190466393 := upsilonUpperBlock_step b14 h2415
    have b16 : upsilonUpperBlock 100000000 2400 16 = 1190466393 := upsilonUpperBlock_step b15 h2416
    have b17 : upsilonUpperBlock 100000000 2400 17 = 1290549175 := upsilonUpperBlock_step b16 h2417
    have b18 : upsilonUpperBlock 100000000 2400 18 = 1290549175 := upsilonUpperBlock_step b17 h2418
    have b19 : upsilonUpperBlock 100000000 2400 19 = 1399169865 := upsilonUpperBlock_step b18 h2419
    have b20 : upsilonUpperBlock 100000000 2400 20 = 1399169865 := upsilonUpperBlock_step b19 h2420
    have b21 : upsilonUpperBlock 100000000 2400 21 = 1399169865 := upsilonUpperBlock_step b20 h2421
    have b22 : upsilonUpperBlock 100000000 2400 22 = 1399169865 := upsilonUpperBlock_step b21 h2422
    have b23 : upsilonUpperBlock 100000000 2400 23 = 1499252442 := upsilonUpperBlock_step b22 h2423
    have b24 : upsilonUpperBlock 100000000 2400 24 = 1499252442 := upsilonUpperBlock_step b23 h2424
    have b25 : upsilonUpperBlock 100000000 2400 25 = 1499252442 := upsilonUpperBlock_step b24 h2425
    have b26 : upsilonUpperBlock 100000000 2400 26 = 1499252442 := upsilonUpperBlock_step b25 h2426
    have b27 : upsilonUpperBlock 100000000 2400 27 = 1699747492 := upsilonUpperBlock_step b26 h2427
    have b28 : upsilonUpperBlock 100000000 2400 28 = 1699747492 := upsilonUpperBlock_step b27 h2428
    have b29 : upsilonUpperBlock 100000000 2400 29 = 1833851539 := upsilonUpperBlock_step b28 h2429
    have b30 : upsilonUpperBlock 100000000 2400 30 = 1833851539 := upsilonUpperBlock_step b29 h2430
    have b31 : upsilonUpperBlock 100000000 2400 31 = 1991351540 := upsilonUpperBlock_step b30 h2431
    have b32 : upsilonUpperBlock 100000000 2400 32 = 1991351540 := upsilonUpperBlock_step b31 h2432
    exact b32
  ·
    have h2433 : upsilonUpperTerm 100000000 2433 = 200493828 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,811] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2434 : upsilonUpperTerm 100000000 2434 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2435 : upsilonUpperTerm 100000000 2435 = 150617284 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,487] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2436 : upsilonUpperTerm 100000000 2436 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2437 : upsilonUpperTerm 100000000 2437 = 100082102 := by
      rw [upsilonUpperTerm_of_factors _ _ [2437] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2438 : upsilonUpperTerm 100000000 2438 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2439 : upsilonUpperTerm 100000000 2439 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,271] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2440 : upsilonUpperTerm 100000000 2440 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2441 : upsilonUpperTerm 100000000 2441 = 100081968 := by
      rw [upsilonUpperTerm_of_factors _ _ [2441] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2442 : upsilonUpperTerm 100000000 2442 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2443 : upsilonUpperTerm 100000000 2443 = 134099617 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,349] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2444 : upsilonUpperTerm 100000000 2444 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2445 : upsilonUpperTerm 100000000 2445 = 303703704 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,163] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2446 : upsilonUpperTerm 100000000 2446 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2447 : upsilonUpperTerm 100000000 2447 = 100081767 := by
      rw [upsilonUpperTerm_of_factors _ _ [2447] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2448 : upsilonUpperTerm 100000000 2448 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2449 : upsilonUpperTerm 100000000 2449 = 109401710 := by
      rw [upsilonUpperTerm_of_factors _ _ [31,79] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2450 : upsilonUpperTerm 100000000 2450 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2451 : upsilonUpperTerm 100000000 2451 = 232804233 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,19,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2452 : upsilonUpperTerm 100000000 2452 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2453 : upsilonUpperTerm 100000000 2453 = 121081082 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,223] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2454 : upsilonUpperTerm 100000000 2454 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2455 : upsilonUpperTerm 100000000 2455 = 150612245 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,491] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2456 : upsilonUpperTerm 100000000 2456 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2457 : upsilonUpperTerm 100000000 2457 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,7,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2458 : upsilonUpperTerm 100000000 2458 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2459 : upsilonUpperTerm 100000000 2459 = 100081367 := by
      rw [upsilonUpperTerm_of_factors _ _ [2459] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2460 : upsilonUpperTerm 100000000 2460 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2461 : upsilonUpperTerm 100000000 2461 = 111149229 := by
      rw [upsilonUpperTerm_of_factors _ _ [23,107] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2462 : upsilonUpperTerm 100000000 2462 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2463 : upsilonUpperTerm 100000000 2463 = 200487805 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,821] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2464 : upsilonUpperTerm 100000000 2464 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 2432 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 2432 1 = 200493828 := upsilonUpperBlock_step b0 h2433
    have b2 : upsilonUpperBlock 100000000 2432 2 = 200493828 := upsilonUpperBlock_step b1 h2434
    have b3 : upsilonUpperBlock 100000000 2432 3 = 351111112 := upsilonUpperBlock_step b2 h2435
    have b4 : upsilonUpperBlock 100000000 2432 4 = 351111112 := upsilonUpperBlock_step b3 h2436
    have b5 : upsilonUpperBlock 100000000 2432 5 = 451193214 := upsilonUpperBlock_step b4 h2437
    have b6 : upsilonUpperBlock 100000000 2432 6 = 451193214 := upsilonUpperBlock_step b5 h2438
    have b7 : upsilonUpperBlock 100000000 2432 7 = 451193214 := upsilonUpperBlock_step b6 h2439
    have b8 : upsilonUpperBlock 100000000 2432 8 = 451193214 := upsilonUpperBlock_step b7 h2440
    have b9 : upsilonUpperBlock 100000000 2432 9 = 551275182 := upsilonUpperBlock_step b8 h2441
    have b10 : upsilonUpperBlock 100000000 2432 10 = 551275182 := upsilonUpperBlock_step b9 h2442
    have b11 : upsilonUpperBlock 100000000 2432 11 = 685374799 := upsilonUpperBlock_step b10 h2443
    have b12 : upsilonUpperBlock 100000000 2432 12 = 685374799 := upsilonUpperBlock_step b11 h2444
    have b13 : upsilonUpperBlock 100000000 2432 13 = 989078503 := upsilonUpperBlock_step b12 h2445
    have b14 : upsilonUpperBlock 100000000 2432 14 = 989078503 := upsilonUpperBlock_step b13 h2446
    have b15 : upsilonUpperBlock 100000000 2432 15 = 1089160270 := upsilonUpperBlock_step b14 h2447
    have b16 : upsilonUpperBlock 100000000 2432 16 = 1089160270 := upsilonUpperBlock_step b15 h2448
    have b17 : upsilonUpperBlock 100000000 2432 17 = 1198561980 := upsilonUpperBlock_step b16 h2449
    have b18 : upsilonUpperBlock 100000000 2432 18 = 1198561980 := upsilonUpperBlock_step b17 h2450
    have b19 : upsilonUpperBlock 100000000 2432 19 = 1431366213 := upsilonUpperBlock_step b18 h2451
    have b20 : upsilonUpperBlock 100000000 2432 20 = 1431366213 := upsilonUpperBlock_step b19 h2452
    have b21 : upsilonUpperBlock 100000000 2432 21 = 1552447295 := upsilonUpperBlock_step b20 h2453
    have b22 : upsilonUpperBlock 100000000 2432 22 = 1552447295 := upsilonUpperBlock_step b21 h2454
    have b23 : upsilonUpperBlock 100000000 2432 23 = 1703059540 := upsilonUpperBlock_step b22 h2455
    have b24 : upsilonUpperBlock 100000000 2432 24 = 1703059540 := upsilonUpperBlock_step b23 h2456
    have b25 : upsilonUpperBlock 100000000 2432 25 = 1703059540 := upsilonUpperBlock_step b24 h2457
    have b26 : upsilonUpperBlock 100000000 2432 26 = 1703059540 := upsilonUpperBlock_step b25 h2458
    have b27 : upsilonUpperBlock 100000000 2432 27 = 1803140907 := upsilonUpperBlock_step b26 h2459
    have b28 : upsilonUpperBlock 100000000 2432 28 = 1803140907 := upsilonUpperBlock_step b27 h2460
    have b29 : upsilonUpperBlock 100000000 2432 29 = 1914290136 := upsilonUpperBlock_step b28 h2461
    have b30 : upsilonUpperBlock 100000000 2432 30 = 1914290136 := upsilonUpperBlock_step b29 h2462
    have b31 : upsilonUpperBlock 100000000 2432 31 = 2114777941 := upsilonUpperBlock_step b30 h2463
    have b32 : upsilonUpperBlock 100000000 2432 32 = 2114777941 := upsilonUpperBlock_step b31 h2464
    exact b32
  ·
    have h2465 : upsilonUpperTerm 100000000 2465 = 180803572 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,17,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2466 : upsilonUpperTerm 100000000 2466 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2467 : upsilonUpperTerm 100000000 2467 = 100081104 := by
      rw [upsilonUpperTerm_of_factors _ _ [2467] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2468 : upsilonUpperTerm 100000000 2468 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2469 : upsilonUpperTerm 100000000 2469 = 200486619 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,823] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2470 : upsilonUpperTerm 100000000 2470 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2471 : upsilonUpperTerm 100000000 2471 = 134090910 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,353] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2472 : upsilonUpperTerm 100000000 2472 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2473 : upsilonUpperTerm 100000000 2473 = 100080907 := by
      rw [upsilonUpperTerm_of_factors _ _ [2473] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2474 : upsilonUpperTerm 100000000 2474 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2475 : upsilonUpperTerm 100000000 2475 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,5,5,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2476 : upsilonUpperTerm 100000000 2476 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2477 : upsilonUpperTerm 100000000 2477 = 100080776 := by
      rw [upsilonUpperTerm_of_factors _ _ [2477] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2478 : upsilonUpperTerm 100000000 2478 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2479 : upsilonUpperTerm 100000000 2479 = 108754209 := by
      rw [upsilonUpperTerm_of_factors _ _ [37,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2480 : upsilonUpperTerm 100000000 2480 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2481 : upsilonUpperTerm 100000000 2481 = 200484262 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,827] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2482 : upsilonUpperTerm 100000000 2482 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2483 : upsilonUpperTerm 100000000 2483 = 117894737 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,191] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2484 : upsilonUpperTerm 100000000 2484 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2485 : upsilonUpperTerm 100000000 2485 = 205714286 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,7,71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2486 : upsilonUpperTerm 100000000 2486 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2487 : upsilonUpperTerm 100000000 2487 = 200483092 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,829] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2488 : upsilonUpperTerm 100000000 2488 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2489 : upsilonUpperTerm 100000000 2489 = 112820513 := by
      rw [upsilonUpperTerm_of_factors _ _ [19,131] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2490 : upsilonUpperTerm 100000000 2490 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2491 : upsilonUpperTerm 100000000 2491 = 108361205 := by
      rw [upsilonUpperTerm_of_factors _ _ [47,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2492 : upsilonUpperTerm 100000000 2492 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2493 : upsilonUpperTerm 100000000 2493 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,277] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2494 : upsilonUpperTerm 100000000 2494 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2495 : upsilonUpperTerm 100000000 2495 = 150602410 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,499] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2496 : upsilonUpperTerm 100000000 2496 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 2464 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 2464 1 = 180803572 := upsilonUpperBlock_step b0 h2465
    have b2 : upsilonUpperBlock 100000000 2464 2 = 180803572 := upsilonUpperBlock_step b1 h2466
    have b3 : upsilonUpperBlock 100000000 2464 3 = 280884676 := upsilonUpperBlock_step b2 h2467
    have b4 : upsilonUpperBlock 100000000 2464 4 = 280884676 := upsilonUpperBlock_step b3 h2468
    have b5 : upsilonUpperBlock 100000000 2464 5 = 481371295 := upsilonUpperBlock_step b4 h2469
    have b6 : upsilonUpperBlock 100000000 2464 6 = 481371295 := upsilonUpperBlock_step b5 h2470
    have b7 : upsilonUpperBlock 100000000 2464 7 = 615462205 := upsilonUpperBlock_step b6 h2471
    have b8 : upsilonUpperBlock 100000000 2464 8 = 615462205 := upsilonUpperBlock_step b7 h2472
    have b9 : upsilonUpperBlock 100000000 2464 9 = 715543112 := upsilonUpperBlock_step b8 h2473
    have b10 : upsilonUpperBlock 100000000 2464 10 = 715543112 := upsilonUpperBlock_step b9 h2474
    have b11 : upsilonUpperBlock 100000000 2464 11 = 715543112 := upsilonUpperBlock_step b10 h2475
    have b12 : upsilonUpperBlock 100000000 2464 12 = 715543112 := upsilonUpperBlock_step b11 h2476
    have b13 : upsilonUpperBlock 100000000 2464 13 = 815623888 := upsilonUpperBlock_step b12 h2477
    have b14 : upsilonUpperBlock 100000000 2464 14 = 815623888 := upsilonUpperBlock_step b13 h2478
    have b15 : upsilonUpperBlock 100000000 2464 15 = 924378097 := upsilonUpperBlock_step b14 h2479
    have b16 : upsilonUpperBlock 100000000 2464 16 = 924378097 := upsilonUpperBlock_step b15 h2480
    have b17 : upsilonUpperBlock 100000000 2464 17 = 1124862359 := upsilonUpperBlock_step b16 h2481
    have b18 : upsilonUpperBlock 100000000 2464 18 = 1124862359 := upsilonUpperBlock_step b17 h2482
    have b19 : upsilonUpperBlock 100000000 2464 19 = 1242757096 := upsilonUpperBlock_step b18 h2483
    have b20 : upsilonUpperBlock 100000000 2464 20 = 1242757096 := upsilonUpperBlock_step b19 h2484
    have b21 : upsilonUpperBlock 100000000 2464 21 = 1448471382 := upsilonUpperBlock_step b20 h2485
    have b22 : upsilonUpperBlock 100000000 2464 22 = 1448471382 := upsilonUpperBlock_step b21 h2486
    have b23 : upsilonUpperBlock 100000000 2464 23 = 1648954474 := upsilonUpperBlock_step b22 h2487
    have b24 : upsilonUpperBlock 100000000 2464 24 = 1648954474 := upsilonUpperBlock_step b23 h2488
    have b25 : upsilonUpperBlock 100000000 2464 25 = 1761774987 := upsilonUpperBlock_step b24 h2489
    have b26 : upsilonUpperBlock 100000000 2464 26 = 1761774987 := upsilonUpperBlock_step b25 h2490
    have b27 : upsilonUpperBlock 100000000 2464 27 = 1870136192 := upsilonUpperBlock_step b26 h2491
    have b28 : upsilonUpperBlock 100000000 2464 28 = 1870136192 := upsilonUpperBlock_step b27 h2492
    have b29 : upsilonUpperBlock 100000000 2464 29 = 1870136192 := upsilonUpperBlock_step b28 h2493
    have b30 : upsilonUpperBlock 100000000 2464 30 = 1870136192 := upsilonUpperBlock_step b29 h2494
    have b31 : upsilonUpperBlock 100000000 2464 31 = 2020738602 := upsilonUpperBlock_step b30 h2495
    have b32 : upsilonUpperBlock 100000000 2464 32 = 2020738602 := upsilonUpperBlock_step b31 h2496
    exact b32
  ·
    have h2497 : upsilonUpperTerm 100000000 2497 = 121061947 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,227] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2498 : upsilonUpperTerm 100000000 2498 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2499 : upsilonUpperTerm 100000000 2499 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,7,7,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2500 : upsilonUpperTerm 100000000 2500 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2501 : upsilonUpperTerm 100000000 2501 = 108500001 := by
      rw [upsilonUpperTerm_of_factors _ _ [41,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2502 : upsilonUpperTerm 100000000 2502 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2503 : upsilonUpperTerm 100000000 2503 = 100079937 := by
      rw [upsilonUpperTerm_of_factors _ _ [2503] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2504 : upsilonUpperTerm 100000000 2504 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2505 : upsilonUpperTerm 100000000 2505 = 303614458 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,167] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2506 : upsilonUpperTerm 100000000 2506 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2507 : upsilonUpperTerm 100000000 2507 = 111111112 := by
      rw [upsilonUpperTerm_of_factors _ _ [23,109] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2508 : upsilonUpperTerm 100000000 2508 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2509 : upsilonUpperTerm 100000000 2509 = 117881945 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,193] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2510 : upsilonUpperTerm 100000000 2510 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2511 : upsilonUpperTerm 100000000 2511 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,3,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2512 : upsilonUpperTerm 100000000 2512 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2513 : upsilonUpperTerm 100000000 2513 = 134078213 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,359] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2514 : upsilonUpperTerm 100000000 2514 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2515 : upsilonUpperTerm 100000000 2515 = 150597610 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,503] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2516 : upsilonUpperTerm 100000000 2516 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2517 : upsilonUpperTerm 100000000 2517 = 200477327 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,839] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2518 : upsilonUpperTerm 100000000 2518 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2519 : upsilonUpperTerm 100000000 2519 = 121052632 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,229] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2520 : upsilonUpperTerm 100000000 2520 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2521 : upsilonUpperTerm 100000000 2521 = 100079366 := by
      rw [upsilonUpperTerm_of_factors _ _ [2521] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2522 : upsilonUpperTerm 100000000 2522 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2523 : upsilonUpperTerm 100000000 2523 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,29,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2524 : upsilonUpperTerm 100000000 2524 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2525 : upsilonUpperTerm 100000000 2525 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,5,101] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2526 : upsilonUpperTerm 100000000 2526 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2527 : upsilonUpperTerm 100000000 2527 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,19,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2528 : upsilonUpperTerm 100000000 2528 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 2496 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 2496 1 = 121061947 := upsilonUpperBlock_step b0 h2497
    have b2 : upsilonUpperBlock 100000000 2496 2 = 121061947 := upsilonUpperBlock_step b1 h2498
    have b3 : upsilonUpperBlock 100000000 2496 3 = 121061947 := upsilonUpperBlock_step b2 h2499
    have b4 : upsilonUpperBlock 100000000 2496 4 = 121061947 := upsilonUpperBlock_step b3 h2500
    have b5 : upsilonUpperBlock 100000000 2496 5 = 229561948 := upsilonUpperBlock_step b4 h2501
    have b6 : upsilonUpperBlock 100000000 2496 6 = 229561948 := upsilonUpperBlock_step b5 h2502
    have b7 : upsilonUpperBlock 100000000 2496 7 = 329641885 := upsilonUpperBlock_step b6 h2503
    have b8 : upsilonUpperBlock 100000000 2496 8 = 329641885 := upsilonUpperBlock_step b7 h2504
    have b9 : upsilonUpperBlock 100000000 2496 9 = 633256343 := upsilonUpperBlock_step b8 h2505
    have b10 : upsilonUpperBlock 100000000 2496 10 = 633256343 := upsilonUpperBlock_step b9 h2506
    have b11 : upsilonUpperBlock 100000000 2496 11 = 744367455 := upsilonUpperBlock_step b10 h2507
    have b12 : upsilonUpperBlock 100000000 2496 12 = 744367455 := upsilonUpperBlock_step b11 h2508
    have b13 : upsilonUpperBlock 100000000 2496 13 = 862249400 := upsilonUpperBlock_step b12 h2509
    have b14 : upsilonUpperBlock 100000000 2496 14 = 862249400 := upsilonUpperBlock_step b13 h2510
    have b15 : upsilonUpperBlock 100000000 2496 15 = 862249400 := upsilonUpperBlock_step b14 h2511
    have b16 : upsilonUpperBlock 100000000 2496 16 = 862249400 := upsilonUpperBlock_step b15 h2512
    have b17 : upsilonUpperBlock 100000000 2496 17 = 996327613 := upsilonUpperBlock_step b16 h2513
    have b18 : upsilonUpperBlock 100000000 2496 18 = 996327613 := upsilonUpperBlock_step b17 h2514
    have b19 : upsilonUpperBlock 100000000 2496 19 = 1146925223 := upsilonUpperBlock_step b18 h2515
    have b20 : upsilonUpperBlock 100000000 2496 20 = 1146925223 := upsilonUpperBlock_step b19 h2516
    have b21 : upsilonUpperBlock 100000000 2496 21 = 1347402550 := upsilonUpperBlock_step b20 h2517
    have b22 : upsilonUpperBlock 100000000 2496 22 = 1347402550 := upsilonUpperBlock_step b21 h2518
    have b23 : upsilonUpperBlock 100000000 2496 23 = 1468455182 := upsilonUpperBlock_step b22 h2519
    have b24 : upsilonUpperBlock 100000000 2496 24 = 1468455182 := upsilonUpperBlock_step b23 h2520
    have b25 : upsilonUpperBlock 100000000 2496 25 = 1568534548 := upsilonUpperBlock_step b24 h2521
    have b26 : upsilonUpperBlock 100000000 2496 26 = 1568534548 := upsilonUpperBlock_step b25 h2522
    have b27 : upsilonUpperBlock 100000000 2496 27 = 1568534548 := upsilonUpperBlock_step b26 h2523
    have b28 : upsilonUpperBlock 100000000 2496 28 = 1568534548 := upsilonUpperBlock_step b27 h2524
    have b29 : upsilonUpperBlock 100000000 2496 29 = 1568534548 := upsilonUpperBlock_step b28 h2525
    have b30 : upsilonUpperBlock 100000000 2496 30 = 1568534548 := upsilonUpperBlock_step b29 h2526
    have b31 : upsilonUpperBlock 100000000 2496 31 = 1568534548 := upsilonUpperBlock_step b30 h2527
    have b32 : upsilonUpperBlock 100000000 2496 32 = 1568534548 := upsilonUpperBlock_step b31 h2528
    exact b32
  ·
    have h2529 : upsilonUpperTerm 100000000 2529 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,281] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2530 : upsilonUpperTerm 100000000 2530 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2531 : upsilonUpperTerm 100000000 2531 = 100079052 := by
      rw [upsilonUpperTerm_of_factors _ _ [2531] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2532 : upsilonUpperTerm 100000000 2532 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2533 : upsilonUpperTerm 100000000 2533 = 114020271 := by
      rw [upsilonUpperTerm_of_factors _ _ [17,149] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2534 : upsilonUpperTerm 100000000 2534 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2535 : upsilonUpperTerm 100000000 2535 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,13,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2536 : upsilonUpperTerm 100000000 2536 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2537 : upsilonUpperTerm 100000000 2537 = 108374385 := by
      rw [upsilonUpperTerm_of_factors _ _ [43,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2538 : upsilonUpperTerm 100000000 2538 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2539 : upsilonUpperTerm 100000000 2539 = 100078803 := by
      rw [upsilonUpperTerm_of_factors _ _ [2539] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2540 : upsilonUpperTerm 100000000 2540 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2541 : upsilonUpperTerm 100000000 2541 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,7,11,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2542 : upsilonUpperTerm 100000000 2542 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2543 : upsilonUpperTerm 100000000 2543 = 100078679 := by
      rw [upsilonUpperTerm_of_factors _ _ [2543] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2544 : upsilonUpperTerm 100000000 2544 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2545 : upsilonUpperTerm 100000000 2545 = 150590552 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,509] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2546 : upsilonUpperTerm 100000000 2546 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2547 : upsilonUpperTerm 100000000 2547 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,283] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2548 : upsilonUpperTerm 100000000 2548 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2549 : upsilonUpperTerm 100000000 2549 = 100078493 := by
      rw [upsilonUpperTerm_of_factors _ _ [2549] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2550 : upsilonUpperTerm 100000000 2550 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2551 : upsilonUpperTerm 100000000 2551 = 100078432 := by
      rw [upsilonUpperTerm_of_factors _ _ [2551] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2552 : upsilonUpperTerm 100000000 2552 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2553 : upsilonUpperTerm 100000000 2553 = 230303031 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,23,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2554 : upsilonUpperTerm 100000000 2554 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2555 : upsilonUpperTerm 100000000 2555 = 205555556 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,7,73] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2556 : upsilonUpperTerm 100000000 2556 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2557 : upsilonUpperTerm 100000000 2557 = 100078248 := by
      rw [upsilonUpperTerm_of_factors _ _ [2557] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2558 : upsilonUpperTerm 100000000 2558 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2559 : upsilonUpperTerm 100000000 2559 = 200469484 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,853] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2560 : upsilonUpperTerm 100000000 2560 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 2528 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 2528 1 = 0 := upsilonUpperBlock_step b0 h2529
    have b2 : upsilonUpperBlock 100000000 2528 2 = 0 := upsilonUpperBlock_step b1 h2530
    have b3 : upsilonUpperBlock 100000000 2528 3 = 100079052 := upsilonUpperBlock_step b2 h2531
    have b4 : upsilonUpperBlock 100000000 2528 4 = 100079052 := upsilonUpperBlock_step b3 h2532
    have b5 : upsilonUpperBlock 100000000 2528 5 = 214099323 := upsilonUpperBlock_step b4 h2533
    have b6 : upsilonUpperBlock 100000000 2528 6 = 214099323 := upsilonUpperBlock_step b5 h2534
    have b7 : upsilonUpperBlock 100000000 2528 7 = 214099323 := upsilonUpperBlock_step b6 h2535
    have b8 : upsilonUpperBlock 100000000 2528 8 = 214099323 := upsilonUpperBlock_step b7 h2536
    have b9 : upsilonUpperBlock 100000000 2528 9 = 322473708 := upsilonUpperBlock_step b8 h2537
    have b10 : upsilonUpperBlock 100000000 2528 10 = 322473708 := upsilonUpperBlock_step b9 h2538
    have b11 : upsilonUpperBlock 100000000 2528 11 = 422552511 := upsilonUpperBlock_step b10 h2539
    have b12 : upsilonUpperBlock 100000000 2528 12 = 422552511 := upsilonUpperBlock_step b11 h2540
    have b13 : upsilonUpperBlock 100000000 2528 13 = 422552511 := upsilonUpperBlock_step b12 h2541
    have b14 : upsilonUpperBlock 100000000 2528 14 = 422552511 := upsilonUpperBlock_step b13 h2542
    have b15 : upsilonUpperBlock 100000000 2528 15 = 522631190 := upsilonUpperBlock_step b14 h2543
    have b16 : upsilonUpperBlock 100000000 2528 16 = 522631190 := upsilonUpperBlock_step b15 h2544
    have b17 : upsilonUpperBlock 100000000 2528 17 = 673221742 := upsilonUpperBlock_step b16 h2545
    have b18 : upsilonUpperBlock 100000000 2528 18 = 673221742 := upsilonUpperBlock_step b17 h2546
    have b19 : upsilonUpperBlock 100000000 2528 19 = 673221742 := upsilonUpperBlock_step b18 h2547
    have b20 : upsilonUpperBlock 100000000 2528 20 = 673221742 := upsilonUpperBlock_step b19 h2548
    have b21 : upsilonUpperBlock 100000000 2528 21 = 773300235 := upsilonUpperBlock_step b20 h2549
    have b22 : upsilonUpperBlock 100000000 2528 22 = 773300235 := upsilonUpperBlock_step b21 h2550
    have b23 : upsilonUpperBlock 100000000 2528 23 = 873378667 := upsilonUpperBlock_step b22 h2551
    have b24 : upsilonUpperBlock 100000000 2528 24 = 873378667 := upsilonUpperBlock_step b23 h2552
    have b25 : upsilonUpperBlock 100000000 2528 25 = 1103681698 := upsilonUpperBlock_step b24 h2553
    have b26 : upsilonUpperBlock 100000000 2528 26 = 1103681698 := upsilonUpperBlock_step b25 h2554
    have b27 : upsilonUpperBlock 100000000 2528 27 = 1309237254 := upsilonUpperBlock_step b26 h2555
    have b28 : upsilonUpperBlock 100000000 2528 28 = 1309237254 := upsilonUpperBlock_step b27 h2556
    have b29 : upsilonUpperBlock 100000000 2528 29 = 1409315502 := upsilonUpperBlock_step b28 h2557
    have b30 : upsilonUpperBlock 100000000 2528 30 = 1409315502 := upsilonUpperBlock_step b29 h2558
    have b31 : upsilonUpperBlock 100000000 2528 31 = 1609784986 := upsilonUpperBlock_step b30 h2559
    have b32 : upsilonUpperBlock 100000000 2528 32 = 1609784986 := upsilonUpperBlock_step b31 h2560
    exact b32

end Subcubic.UpsilonFinite
