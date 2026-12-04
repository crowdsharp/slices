import Subcubic.SelbergPrefixPart12

/-! Generated exact block masses; independent of previous prefix values. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Subcubic.SelbergFinite

theorem block_table_14 :
    selbergScaledBlock 100000000 2304 32 = 657824 ∧
    selbergScaledBlock 100000000 2336 1 = 69444 ∧
    selbergScaledBlock 100000000 2337 31 = 692139 ∧
    selbergScaledBlock 100000000 2368 32 = 720676 ∧
    selbergScaledBlock 100000000 2400 32 = 639062 ∧
    selbergScaledBlock 100000000 2432 32 = 710612 ∧
    selbergScaledBlock 100000000 2464 32 = 686497 ∧
    selbergScaledBlock 100000000 2496 32 = 526231 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h2305 : selbergScaledTerm 100000000 2305 = 54347 := by
      rw [selbergScaledTerm_of_factors _ _ [5,461] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2306 : selbergScaledTerm 100000000 2306 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2307 : selbergScaledTerm 100000000 2307 = 65104 := by
      rw [selbergScaledTerm_of_factors _ _ [3,769] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2308 : selbergScaledTerm 100000000 2308 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2309 : selbergScaledTerm 100000000 2309 = 43327 := by
      rw [selbergScaledTerm_of_factors _ _ [2309] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2310 : selbergScaledTerm 100000000 2310 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2311 : selbergScaledTerm 100000000 2311 = 43290 := by
      rw [selbergScaledTerm_of_factors _ _ [2311] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2312 : selbergScaledTerm 100000000 2312 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2313 : selbergScaledTerm 100000000 2313 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,257] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2314 : selbergScaledTerm 100000000 2314 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2315 : selbergScaledTerm 100000000 2315 = 54112 := by
      rw [selbergScaledTerm_of_factors _ _ [5,463] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2316 : selbergScaledTerm 100000000 2316 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2317 : selbergScaledTerm 100000000 2317 = 50505 := by
      rw [selbergScaledTerm_of_factors _ _ [7,331] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2318 : selbergScaledTerm 100000000 2318 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2319 : selbergScaledTerm 100000000 2319 = 64766 := by
      rw [selbergScaledTerm_of_factors _ _ [3,773] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2320 : selbergScaledTerm 100000000 2320 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2321 : selbergScaledTerm 100000000 2321 = 47619 := by
      rw [selbergScaledTerm_of_factors _ _ [11,211] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2322 : selbergScaledTerm 100000000 2322 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2323 : selbergScaledTerm 100000000 2323 = 45454 := by
      rw [selbergScaledTerm_of_factors _ _ [23,101] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2324 : selbergScaledTerm 100000000 2324 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2325 : selbergScaledTerm 100000000 2325 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,5,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2326 : selbergScaledTerm 100000000 2326 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2327 : selbergScaledTerm 100000000 2327 = 46816 := by
      rw [selbergScaledTerm_of_factors _ _ [13,179] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2328 : selbergScaledTerm 100000000 2328 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2329 : selbergScaledTerm 100000000 2329 = 45955 := by
      rw [selbergScaledTerm_of_factors _ _ [17,137] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2330 : selbergScaledTerm 100000000 2330 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2331 : selbergScaledTerm 100000000 2331 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,7,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2332 : selbergScaledTerm 100000000 2332 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2333 : selbergScaledTerm 100000000 2333 = 42881 := by
      rw [selbergScaledTerm_of_factors _ _ [2333] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2334 : selbergScaledTerm 100000000 2334 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2335 : selbergScaledTerm 100000000 2335 = 53648 := by
      rw [selbergScaledTerm_of_factors _ _ [5,467] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2336 : selbergScaledTerm 100000000 2336 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 2304 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 2304 1 = 54347 := selbergScaledBlock_step b0 h2305
    have b2 : selbergScaledBlock 100000000 2304 2 = 54347 := selbergScaledBlock_step b1 h2306
    have b3 : selbergScaledBlock 100000000 2304 3 = 119451 := selbergScaledBlock_step b2 h2307
    have b4 : selbergScaledBlock 100000000 2304 4 = 119451 := selbergScaledBlock_step b3 h2308
    have b5 : selbergScaledBlock 100000000 2304 5 = 162778 := selbergScaledBlock_step b4 h2309
    have b6 : selbergScaledBlock 100000000 2304 6 = 162778 := selbergScaledBlock_step b5 h2310
    have b7 : selbergScaledBlock 100000000 2304 7 = 206068 := selbergScaledBlock_step b6 h2311
    have b8 : selbergScaledBlock 100000000 2304 8 = 206068 := selbergScaledBlock_step b7 h2312
    have b9 : selbergScaledBlock 100000000 2304 9 = 206068 := selbergScaledBlock_step b8 h2313
    have b10 : selbergScaledBlock 100000000 2304 10 = 206068 := selbergScaledBlock_step b9 h2314
    have b11 : selbergScaledBlock 100000000 2304 11 = 260180 := selbergScaledBlock_step b10 h2315
    have b12 : selbergScaledBlock 100000000 2304 12 = 260180 := selbergScaledBlock_step b11 h2316
    have b13 : selbergScaledBlock 100000000 2304 13 = 310685 := selbergScaledBlock_step b12 h2317
    have b14 : selbergScaledBlock 100000000 2304 14 = 310685 := selbergScaledBlock_step b13 h2318
    have b15 : selbergScaledBlock 100000000 2304 15 = 375451 := selbergScaledBlock_step b14 h2319
    have b16 : selbergScaledBlock 100000000 2304 16 = 375451 := selbergScaledBlock_step b15 h2320
    have b17 : selbergScaledBlock 100000000 2304 17 = 423070 := selbergScaledBlock_step b16 h2321
    have b18 : selbergScaledBlock 100000000 2304 18 = 423070 := selbergScaledBlock_step b17 h2322
    have b19 : selbergScaledBlock 100000000 2304 19 = 468524 := selbergScaledBlock_step b18 h2323
    have b20 : selbergScaledBlock 100000000 2304 20 = 468524 := selbergScaledBlock_step b19 h2324
    have b21 : selbergScaledBlock 100000000 2304 21 = 468524 := selbergScaledBlock_step b20 h2325
    have b22 : selbergScaledBlock 100000000 2304 22 = 468524 := selbergScaledBlock_step b21 h2326
    have b23 : selbergScaledBlock 100000000 2304 23 = 515340 := selbergScaledBlock_step b22 h2327
    have b24 : selbergScaledBlock 100000000 2304 24 = 515340 := selbergScaledBlock_step b23 h2328
    have b25 : selbergScaledBlock 100000000 2304 25 = 561295 := selbergScaledBlock_step b24 h2329
    have b26 : selbergScaledBlock 100000000 2304 26 = 561295 := selbergScaledBlock_step b25 h2330
    have b27 : selbergScaledBlock 100000000 2304 27 = 561295 := selbergScaledBlock_step b26 h2331
    have b28 : selbergScaledBlock 100000000 2304 28 = 561295 := selbergScaledBlock_step b27 h2332
    have b29 : selbergScaledBlock 100000000 2304 29 = 604176 := selbergScaledBlock_step b28 h2333
    have b30 : selbergScaledBlock 100000000 2304 30 = 604176 := selbergScaledBlock_step b29 h2334
    have b31 : selbergScaledBlock 100000000 2304 31 = 657824 := selbergScaledBlock_step b30 h2335
    have b32 : selbergScaledBlock 100000000 2304 32 = 657824 := selbergScaledBlock_step b31 h2336
    exact b32
  ·
    have h2337 : selbergScaledTerm 100000000 2337 = 69444 := by
      rw [selbergScaledTerm_of_factors _ _ [3,19,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have b0 : selbergScaledBlock 100000000 2336 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 2336 1 = 69444 := selbergScaledBlock_step b0 h2337
    exact b1
  ·
    have h2338 : selbergScaledTerm 100000000 2338 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2339 : selbergScaledTerm 100000000 2339 = 42771 := by
      rw [selbergScaledTerm_of_factors _ _ [2339] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2340 : selbergScaledTerm 100000000 2340 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2341 : selbergScaledTerm 100000000 2341 = 42735 := by
      rw [selbergScaledTerm_of_factors _ _ [2341] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2342 : selbergScaledTerm 100000000 2342 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2343 : selbergScaledTerm 100000000 2343 = 71428 := by
      rw [selbergScaledTerm_of_factors _ _ [3,11,71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2344 : selbergScaledTerm 100000000 2344 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2345 : selbergScaledTerm 100000000 2345 = 63131 := by
      rw [selbergScaledTerm_of_factors _ _ [5,7,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2346 : selbergScaledTerm 100000000 2346 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2347 : selbergScaledTerm 100000000 2347 = 42625 := by
      rw [selbergScaledTerm_of_factors _ _ [2347] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2348 : selbergScaledTerm 100000000 2348 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2349 : selbergScaledTerm 100000000 2349 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,3,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2350 : selbergScaledTerm 100000000 2350 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2351 : selbergScaledTerm 100000000 2351 = 42553 := by
      rw [selbergScaledTerm_of_factors _ _ [2351] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2352 : selbergScaledTerm 100000000 2352 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2353 : selbergScaledTerm 100000000 2353 = 46296 := by
      rw [selbergScaledTerm_of_factors _ _ [13,181] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2354 : selbergScaledTerm 100000000 2354 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2355 : selbergScaledTerm 100000000 2355 = 80128 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,157] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2356 : selbergScaledTerm 100000000 2356 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2357 : selbergScaledTerm 100000000 2357 = 42444 := by
      rw [selbergScaledTerm_of_factors _ _ [2357] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2358 : selbergScaledTerm 100000000 2358 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2359 : selbergScaledTerm 100000000 2359 = 49603 := by
      rw [selbergScaledTerm_of_factors _ _ [7,337] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2360 : selbergScaledTerm 100000000 2360 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2361 : selbergScaledTerm 100000000 2361 = 63613 := by
      rw [selbergScaledTerm_of_factors _ _ [3,787] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2362 : selbergScaledTerm 100000000 2362 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2363 : selbergScaledTerm 100000000 2363 = 45289 := by
      rw [selbergScaledTerm_of_factors _ _ [17,139] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2364 : selbergScaledTerm 100000000 2364 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2365 : selbergScaledTerm 100000000 2365 = 59523 := by
      rw [selbergScaledTerm_of_factors _ _ [5,11,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2366 : selbergScaledTerm 100000000 2366 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2367 : selbergScaledTerm 100000000 2367 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,263] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2368 : selbergScaledTerm 100000000 2368 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 2337 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 2337 1 = 0 := selbergScaledBlock_step b0 h2338
    have b2 : selbergScaledBlock 100000000 2337 2 = 42771 := selbergScaledBlock_step b1 h2339
    have b3 : selbergScaledBlock 100000000 2337 3 = 42771 := selbergScaledBlock_step b2 h2340
    have b4 : selbergScaledBlock 100000000 2337 4 = 85506 := selbergScaledBlock_step b3 h2341
    have b5 : selbergScaledBlock 100000000 2337 5 = 85506 := selbergScaledBlock_step b4 h2342
    have b6 : selbergScaledBlock 100000000 2337 6 = 156934 := selbergScaledBlock_step b5 h2343
    have b7 : selbergScaledBlock 100000000 2337 7 = 156934 := selbergScaledBlock_step b6 h2344
    have b8 : selbergScaledBlock 100000000 2337 8 = 220065 := selbergScaledBlock_step b7 h2345
    have b9 : selbergScaledBlock 100000000 2337 9 = 220065 := selbergScaledBlock_step b8 h2346
    have b10 : selbergScaledBlock 100000000 2337 10 = 262690 := selbergScaledBlock_step b9 h2347
    have b11 : selbergScaledBlock 100000000 2337 11 = 262690 := selbergScaledBlock_step b10 h2348
    have b12 : selbergScaledBlock 100000000 2337 12 = 262690 := selbergScaledBlock_step b11 h2349
    have b13 : selbergScaledBlock 100000000 2337 13 = 262690 := selbergScaledBlock_step b12 h2350
    have b14 : selbergScaledBlock 100000000 2337 14 = 305243 := selbergScaledBlock_step b13 h2351
    have b15 : selbergScaledBlock 100000000 2337 15 = 305243 := selbergScaledBlock_step b14 h2352
    have b16 : selbergScaledBlock 100000000 2337 16 = 351539 := selbergScaledBlock_step b15 h2353
    have b17 : selbergScaledBlock 100000000 2337 17 = 351539 := selbergScaledBlock_step b16 h2354
    have b18 : selbergScaledBlock 100000000 2337 18 = 431667 := selbergScaledBlock_step b17 h2355
    have b19 : selbergScaledBlock 100000000 2337 19 = 431667 := selbergScaledBlock_step b18 h2356
    have b20 : selbergScaledBlock 100000000 2337 20 = 474111 := selbergScaledBlock_step b19 h2357
    have b21 : selbergScaledBlock 100000000 2337 21 = 474111 := selbergScaledBlock_step b20 h2358
    have b22 : selbergScaledBlock 100000000 2337 22 = 523714 := selbergScaledBlock_step b21 h2359
    have b23 : selbergScaledBlock 100000000 2337 23 = 523714 := selbergScaledBlock_step b22 h2360
    have b24 : selbergScaledBlock 100000000 2337 24 = 587327 := selbergScaledBlock_step b23 h2361
    have b25 : selbergScaledBlock 100000000 2337 25 = 587327 := selbergScaledBlock_step b24 h2362
    have b26 : selbergScaledBlock 100000000 2337 26 = 632616 := selbergScaledBlock_step b25 h2363
    have b27 : selbergScaledBlock 100000000 2337 27 = 632616 := selbergScaledBlock_step b26 h2364
    have b28 : selbergScaledBlock 100000000 2337 28 = 692139 := selbergScaledBlock_step b27 h2365
    have b29 : selbergScaledBlock 100000000 2337 29 = 692139 := selbergScaledBlock_step b28 h2366
    have b30 : selbergScaledBlock 100000000 2337 30 = 692139 := selbergScaledBlock_step b29 h2367
    have b31 : selbergScaledBlock 100000000 2337 31 = 692139 := selbergScaledBlock_step b30 h2368
    exact b31
  ·
    have h2369 : selbergScaledTerm 100000000 2369 = 44563 := by
      rw [selbergScaledTerm_of_factors _ _ [23,103] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2370 : selbergScaledTerm 100000000 2370 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2371 : selbergScaledTerm 100000000 2371 = 42194 := by
      rw [selbergScaledTerm_of_factors _ _ [2371] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2372 : selbergScaledTerm 100000000 2372 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2373 : selbergScaledTerm 100000000 2373 = 74404 := by
      rw [selbergScaledTerm_of_factors _ _ [3,7,113] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2374 : selbergScaledTerm 100000000 2374 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2375 : selbergScaledTerm 100000000 2375 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [5,5,5,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2376 : selbergScaledTerm 100000000 2376 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2377 : selbergScaledTerm 100000000 2377 = 42087 := by
      rw [selbergScaledTerm_of_factors _ _ [2377] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2378 : selbergScaledTerm 100000000 2378 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2379 : selbergScaledTerm 100000000 2379 = 69444 := by
      rw [selbergScaledTerm_of_factors _ _ [3,13,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2380 : selbergScaledTerm 100000000 2380 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2381 : selbergScaledTerm 100000000 2381 = 42016 := by
      rw [selbergScaledTerm_of_factors _ _ [2381] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2382 : selbergScaledTerm 100000000 2382 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2383 : selbergScaledTerm 100000000 2383 = 41981 := by
      rw [selbergScaledTerm_of_factors _ _ [2383] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2384 : selbergScaledTerm 100000000 2384 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2385 : selbergScaledTerm 100000000 2385 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,5,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2386 : selbergScaledTerm 100000000 2386 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2387 : selbergScaledTerm 100000000 2387 = 55555 := by
      rw [selbergScaledTerm_of_factors _ _ [7,11,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2388 : selbergScaledTerm 100000000 2388 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2389 : selbergScaledTerm 100000000 2389 = 41876 := by
      rw [selbergScaledTerm_of_factors _ _ [2389] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2390 : selbergScaledTerm 100000000 2390 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2391 : selbergScaledTerm 100000000 2391 = 62814 := by
      rw [selbergScaledTerm_of_factors _ _ [3,797] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2392 : selbergScaledTerm 100000000 2392 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2393 : selbergScaledTerm 100000000 2393 = 41806 := by
      rw [selbergScaledTerm_of_factors _ _ [2393] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2394 : selbergScaledTerm 100000000 2394 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2395 : selbergScaledTerm 100000000 2395 = 52301 := by
      rw [selbergScaledTerm_of_factors _ _ [5,479] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2396 : selbergScaledTerm 100000000 2396 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2397 : selbergScaledTerm 100000000 2397 = 67934 := by
      rw [selbergScaledTerm_of_factors _ _ [3,17,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2398 : selbergScaledTerm 100000000 2398 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2399 : selbergScaledTerm 100000000 2399 = 41701 := by
      rw [selbergScaledTerm_of_factors _ _ [2399] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2400 : selbergScaledTerm 100000000 2400 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 2368 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 2368 1 = 44563 := selbergScaledBlock_step b0 h2369
    have b2 : selbergScaledBlock 100000000 2368 2 = 44563 := selbergScaledBlock_step b1 h2370
    have b3 : selbergScaledBlock 100000000 2368 3 = 86757 := selbergScaledBlock_step b2 h2371
    have b4 : selbergScaledBlock 100000000 2368 4 = 86757 := selbergScaledBlock_step b3 h2372
    have b5 : selbergScaledBlock 100000000 2368 5 = 161161 := selbergScaledBlock_step b4 h2373
    have b6 : selbergScaledBlock 100000000 2368 6 = 161161 := selbergScaledBlock_step b5 h2374
    have b7 : selbergScaledBlock 100000000 2368 7 = 161161 := selbergScaledBlock_step b6 h2375
    have b8 : selbergScaledBlock 100000000 2368 8 = 161161 := selbergScaledBlock_step b7 h2376
    have b9 : selbergScaledBlock 100000000 2368 9 = 203248 := selbergScaledBlock_step b8 h2377
    have b10 : selbergScaledBlock 100000000 2368 10 = 203248 := selbergScaledBlock_step b9 h2378
    have b11 : selbergScaledBlock 100000000 2368 11 = 272692 := selbergScaledBlock_step b10 h2379
    have b12 : selbergScaledBlock 100000000 2368 12 = 272692 := selbergScaledBlock_step b11 h2380
    have b13 : selbergScaledBlock 100000000 2368 13 = 314708 := selbergScaledBlock_step b12 h2381
    have b14 : selbergScaledBlock 100000000 2368 14 = 314708 := selbergScaledBlock_step b13 h2382
    have b15 : selbergScaledBlock 100000000 2368 15 = 356689 := selbergScaledBlock_step b14 h2383
    have b16 : selbergScaledBlock 100000000 2368 16 = 356689 := selbergScaledBlock_step b15 h2384
    have b17 : selbergScaledBlock 100000000 2368 17 = 356689 := selbergScaledBlock_step b16 h2385
    have b18 : selbergScaledBlock 100000000 2368 18 = 356689 := selbergScaledBlock_step b17 h2386
    have b19 : selbergScaledBlock 100000000 2368 19 = 412244 := selbergScaledBlock_step b18 h2387
    have b20 : selbergScaledBlock 100000000 2368 20 = 412244 := selbergScaledBlock_step b19 h2388
    have b21 : selbergScaledBlock 100000000 2368 21 = 454120 := selbergScaledBlock_step b20 h2389
    have b22 : selbergScaledBlock 100000000 2368 22 = 454120 := selbergScaledBlock_step b21 h2390
    have b23 : selbergScaledBlock 100000000 2368 23 = 516934 := selbergScaledBlock_step b22 h2391
    have b24 : selbergScaledBlock 100000000 2368 24 = 516934 := selbergScaledBlock_step b23 h2392
    have b25 : selbergScaledBlock 100000000 2368 25 = 558740 := selbergScaledBlock_step b24 h2393
    have b26 : selbergScaledBlock 100000000 2368 26 = 558740 := selbergScaledBlock_step b25 h2394
    have b27 : selbergScaledBlock 100000000 2368 27 = 611041 := selbergScaledBlock_step b26 h2395
    have b28 : selbergScaledBlock 100000000 2368 28 = 611041 := selbergScaledBlock_step b27 h2396
    have b29 : selbergScaledBlock 100000000 2368 29 = 678975 := selbergScaledBlock_step b28 h2397
    have b30 : selbergScaledBlock 100000000 2368 30 = 678975 := selbergScaledBlock_step b29 h2398
    have b31 : selbergScaledBlock 100000000 2368 31 = 720676 := selbergScaledBlock_step b30 h2399
    have b32 : selbergScaledBlock 100000000 2368 32 = 720676 := selbergScaledBlock_step b31 h2400
    exact b32
  ·
    have h2401 : selbergScaledTerm 100000000 2401 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [7,7,7,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2402 : selbergScaledTerm 100000000 2402 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2403 : selbergScaledTerm 100000000 2403 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,89] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2404 : selbergScaledTerm 100000000 2404 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2405 : selbergScaledTerm 100000000 2405 = 57870 := by
      rw [selbergScaledTerm_of_factors _ _ [5,13,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2406 : selbergScaledTerm 100000000 2406 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2407 : selbergScaledTerm 100000000 2407 = 43554 := by
      rw [selbergScaledTerm_of_factors _ _ [29,83] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2408 : selbergScaledTerm 100000000 2408 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2409 : selbergScaledTerm 100000000 2409 = 69444 := by
      rw [selbergScaledTerm_of_factors _ _ [3,11,73] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2410 : selbergScaledTerm 100000000 2410 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2411 : selbergScaledTerm 100000000 2411 = 41493 := by
      rw [selbergScaledTerm_of_factors _ _ [2411] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2412 : selbergScaledTerm 100000000 2412 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2413 : selbergScaledTerm 100000000 2413 = 44091 := by
      rw [selbergScaledTerm_of_factors _ _ [19,127] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2414 : selbergScaledTerm 100000000 2414 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2415 : selbergScaledTerm 100000000 2415 = 94696 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,7,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2416 : selbergScaledTerm 100000000 2416 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2417 : selbergScaledTerm 100000000 2417 = 41390 := by
      rw [selbergScaledTerm_of_factors _ _ [2417] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2418 : selbergScaledTerm 100000000 2418 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2419 : selbergScaledTerm 100000000 2419 = 43103 := by
      rw [selbergScaledTerm_of_factors _ _ [41,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2420 : selbergScaledTerm 100000000 2420 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2421 : selbergScaledTerm 100000000 2421 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,269] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2422 : selbergScaledTerm 100000000 2422 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2423 : selbergScaledTerm 100000000 2423 = 41288 := by
      rw [selbergScaledTerm_of_factors _ _ [2423] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2424 : selbergScaledTerm 100000000 2424 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2425 : selbergScaledTerm 100000000 2425 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [5,5,97] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2426 : selbergScaledTerm 100000000 2426 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2427 : selbergScaledTerm 100000000 2427 = 61881 := by
      rw [selbergScaledTerm_of_factors _ _ [3,809] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2428 : selbergScaledTerm 100000000 2428 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2429 : selbergScaledTerm 100000000 2429 = 48169 := by
      rw [selbergScaledTerm_of_factors _ _ [7,347] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2430 : selbergScaledTerm 100000000 2430 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2431 : selbergScaledTerm 100000000 2431 = 52083 := by
      rw [selbergScaledTerm_of_factors _ _ [11,13,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2432 : selbergScaledTerm 100000000 2432 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 2400 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 2400 1 = 0 := selbergScaledBlock_step b0 h2401
    have b2 : selbergScaledBlock 100000000 2400 2 = 0 := selbergScaledBlock_step b1 h2402
    have b3 : selbergScaledBlock 100000000 2400 3 = 0 := selbergScaledBlock_step b2 h2403
    have b4 : selbergScaledBlock 100000000 2400 4 = 0 := selbergScaledBlock_step b3 h2404
    have b5 : selbergScaledBlock 100000000 2400 5 = 57870 := selbergScaledBlock_step b4 h2405
    have b6 : selbergScaledBlock 100000000 2400 6 = 57870 := selbergScaledBlock_step b5 h2406
    have b7 : selbergScaledBlock 100000000 2400 7 = 101424 := selbergScaledBlock_step b6 h2407
    have b8 : selbergScaledBlock 100000000 2400 8 = 101424 := selbergScaledBlock_step b7 h2408
    have b9 : selbergScaledBlock 100000000 2400 9 = 170868 := selbergScaledBlock_step b8 h2409
    have b10 : selbergScaledBlock 100000000 2400 10 = 170868 := selbergScaledBlock_step b9 h2410
    have b11 : selbergScaledBlock 100000000 2400 11 = 212361 := selbergScaledBlock_step b10 h2411
    have b12 : selbergScaledBlock 100000000 2400 12 = 212361 := selbergScaledBlock_step b11 h2412
    have b13 : selbergScaledBlock 100000000 2400 13 = 256452 := selbergScaledBlock_step b12 h2413
    have b14 : selbergScaledBlock 100000000 2400 14 = 256452 := selbergScaledBlock_step b13 h2414
    have b15 : selbergScaledBlock 100000000 2400 15 = 351148 := selbergScaledBlock_step b14 h2415
    have b16 : selbergScaledBlock 100000000 2400 16 = 351148 := selbergScaledBlock_step b15 h2416
    have b17 : selbergScaledBlock 100000000 2400 17 = 392538 := selbergScaledBlock_step b16 h2417
    have b18 : selbergScaledBlock 100000000 2400 18 = 392538 := selbergScaledBlock_step b17 h2418
    have b19 : selbergScaledBlock 100000000 2400 19 = 435641 := selbergScaledBlock_step b18 h2419
    have b20 : selbergScaledBlock 100000000 2400 20 = 435641 := selbergScaledBlock_step b19 h2420
    have b21 : selbergScaledBlock 100000000 2400 21 = 435641 := selbergScaledBlock_step b20 h2421
    have b22 : selbergScaledBlock 100000000 2400 22 = 435641 := selbergScaledBlock_step b21 h2422
    have b23 : selbergScaledBlock 100000000 2400 23 = 476929 := selbergScaledBlock_step b22 h2423
    have b24 : selbergScaledBlock 100000000 2400 24 = 476929 := selbergScaledBlock_step b23 h2424
    have b25 : selbergScaledBlock 100000000 2400 25 = 476929 := selbergScaledBlock_step b24 h2425
    have b26 : selbergScaledBlock 100000000 2400 26 = 476929 := selbergScaledBlock_step b25 h2426
    have b27 : selbergScaledBlock 100000000 2400 27 = 538810 := selbergScaledBlock_step b26 h2427
    have b28 : selbergScaledBlock 100000000 2400 28 = 538810 := selbergScaledBlock_step b27 h2428
    have b29 : selbergScaledBlock 100000000 2400 29 = 586979 := selbergScaledBlock_step b28 h2429
    have b30 : selbergScaledBlock 100000000 2400 30 = 586979 := selbergScaledBlock_step b29 h2430
    have b31 : selbergScaledBlock 100000000 2400 31 = 639062 := selbergScaledBlock_step b30 h2431
    have b32 : selbergScaledBlock 100000000 2400 32 = 639062 := selbergScaledBlock_step b31 h2432
    exact b32
  ·
    have h2433 : selbergScaledTerm 100000000 2433 = 61728 := by
      rw [selbergScaledTerm_of_factors _ _ [3,811] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2434 : selbergScaledTerm 100000000 2434 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2435 : selbergScaledTerm 100000000 2435 = 51440 := by
      rw [selbergScaledTerm_of_factors _ _ [5,487] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2436 : selbergScaledTerm 100000000 2436 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2437 : selbergScaledTerm 100000000 2437 = 41050 := by
      rw [selbergScaledTerm_of_factors _ _ [2437] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2438 : selbergScaledTerm 100000000 2438 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2439 : selbergScaledTerm 100000000 2439 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,271] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2440 : selbergScaledTerm 100000000 2440 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2441 : selbergScaledTerm 100000000 2441 = 40983 := by
      rw [selbergScaledTerm_of_factors _ _ [2441] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2442 : selbergScaledTerm 100000000 2442 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2443 : selbergScaledTerm 100000000 2443 = 47892 := by
      rw [selbergScaledTerm_of_factors _ _ [7,349] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2444 : selbergScaledTerm 100000000 2444 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2445 : selbergScaledTerm 100000000 2445 = 77160 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,163] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2446 : selbergScaledTerm 100000000 2446 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2447 : selbergScaledTerm 100000000 2447 = 40883 := by
      rw [selbergScaledTerm_of_factors _ _ [2447] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2448 : selbergScaledTerm 100000000 2448 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2449 : selbergScaledTerm 100000000 2449 = 42735 := by
      rw [selbergScaledTerm_of_factors _ _ [31,79] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2450 : selbergScaledTerm 100000000 2450 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2451 : selbergScaledTerm 100000000 2451 = 66137 := by
      rw [selbergScaledTerm_of_factors _ _ [3,19,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2452 : selbergScaledTerm 100000000 2452 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2453 : selbergScaledTerm 100000000 2453 = 45045 := by
      rw [selbergScaledTerm_of_factors _ _ [11,223] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2454 : selbergScaledTerm 100000000 2454 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2455 : selbergScaledTerm 100000000 2455 = 51020 := by
      rw [selbergScaledTerm_of_factors _ _ [5,491] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2456 : selbergScaledTerm 100000000 2456 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2457 : selbergScaledTerm 100000000 2457 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,7,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2458 : selbergScaledTerm 100000000 2458 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2459 : selbergScaledTerm 100000000 2459 = 40683 := by
      rw [selbergScaledTerm_of_factors _ _ [2459] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2460 : selbergScaledTerm 100000000 2460 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2461 : selbergScaledTerm 100000000 2461 = 42881 := by
      rw [selbergScaledTerm_of_factors _ _ [23,107] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2462 : selbergScaledTerm 100000000 2462 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2463 : selbergScaledTerm 100000000 2463 = 60975 := by
      rw [selbergScaledTerm_of_factors _ _ [3,821] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2464 : selbergScaledTerm 100000000 2464 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 2432 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 2432 1 = 61728 := selbergScaledBlock_step b0 h2433
    have b2 : selbergScaledBlock 100000000 2432 2 = 61728 := selbergScaledBlock_step b1 h2434
    have b3 : selbergScaledBlock 100000000 2432 3 = 113168 := selbergScaledBlock_step b2 h2435
    have b4 : selbergScaledBlock 100000000 2432 4 = 113168 := selbergScaledBlock_step b3 h2436
    have b5 : selbergScaledBlock 100000000 2432 5 = 154218 := selbergScaledBlock_step b4 h2437
    have b6 : selbergScaledBlock 100000000 2432 6 = 154218 := selbergScaledBlock_step b5 h2438
    have b7 : selbergScaledBlock 100000000 2432 7 = 154218 := selbergScaledBlock_step b6 h2439
    have b8 : selbergScaledBlock 100000000 2432 8 = 154218 := selbergScaledBlock_step b7 h2440
    have b9 : selbergScaledBlock 100000000 2432 9 = 195201 := selbergScaledBlock_step b8 h2441
    have b10 : selbergScaledBlock 100000000 2432 10 = 195201 := selbergScaledBlock_step b9 h2442
    have b11 : selbergScaledBlock 100000000 2432 11 = 243093 := selbergScaledBlock_step b10 h2443
    have b12 : selbergScaledBlock 100000000 2432 12 = 243093 := selbergScaledBlock_step b11 h2444
    have b13 : selbergScaledBlock 100000000 2432 13 = 320253 := selbergScaledBlock_step b12 h2445
    have b14 : selbergScaledBlock 100000000 2432 14 = 320253 := selbergScaledBlock_step b13 h2446
    have b15 : selbergScaledBlock 100000000 2432 15 = 361136 := selbergScaledBlock_step b14 h2447
    have b16 : selbergScaledBlock 100000000 2432 16 = 361136 := selbergScaledBlock_step b15 h2448
    have b17 : selbergScaledBlock 100000000 2432 17 = 403871 := selbergScaledBlock_step b16 h2449
    have b18 : selbergScaledBlock 100000000 2432 18 = 403871 := selbergScaledBlock_step b17 h2450
    have b19 : selbergScaledBlock 100000000 2432 19 = 470008 := selbergScaledBlock_step b18 h2451
    have b20 : selbergScaledBlock 100000000 2432 20 = 470008 := selbergScaledBlock_step b19 h2452
    have b21 : selbergScaledBlock 100000000 2432 21 = 515053 := selbergScaledBlock_step b20 h2453
    have b22 : selbergScaledBlock 100000000 2432 22 = 515053 := selbergScaledBlock_step b21 h2454
    have b23 : selbergScaledBlock 100000000 2432 23 = 566073 := selbergScaledBlock_step b22 h2455
    have b24 : selbergScaledBlock 100000000 2432 24 = 566073 := selbergScaledBlock_step b23 h2456
    have b25 : selbergScaledBlock 100000000 2432 25 = 566073 := selbergScaledBlock_step b24 h2457
    have b26 : selbergScaledBlock 100000000 2432 26 = 566073 := selbergScaledBlock_step b25 h2458
    have b27 : selbergScaledBlock 100000000 2432 27 = 606756 := selbergScaledBlock_step b26 h2459
    have b28 : selbergScaledBlock 100000000 2432 28 = 606756 := selbergScaledBlock_step b27 h2460
    have b29 : selbergScaledBlock 100000000 2432 29 = 649637 := selbergScaledBlock_step b28 h2461
    have b30 : selbergScaledBlock 100000000 2432 30 = 649637 := selbergScaledBlock_step b29 h2462
    have b31 : selbergScaledBlock 100000000 2432 31 = 710612 := selbergScaledBlock_step b30 h2463
    have b32 : selbergScaledBlock 100000000 2432 32 = 710612 := selbergScaledBlock_step b31 h2464
    exact b32
  ·
    have h2465 : selbergScaledTerm 100000000 2465 = 55803 := by
      rw [selbergScaledTerm_of_factors _ _ [5,17,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2466 : selbergScaledTerm 100000000 2466 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2467 : selbergScaledTerm 100000000 2467 = 40551 := by
      rw [selbergScaledTerm_of_factors _ _ [2467] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2468 : selbergScaledTerm 100000000 2468 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2469 : selbergScaledTerm 100000000 2469 = 60827 := by
      rw [selbergScaledTerm_of_factors _ _ [3,823] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2470 : selbergScaledTerm 100000000 2470 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2471 : selbergScaledTerm 100000000 2471 = 47348 := by
      rw [selbergScaledTerm_of_factors _ _ [7,353] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2472 : selbergScaledTerm 100000000 2472 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2473 : selbergScaledTerm 100000000 2473 = 40453 := by
      rw [selbergScaledTerm_of_factors _ _ [2473] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2474 : selbergScaledTerm 100000000 2474 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2475 : selbergScaledTerm 100000000 2475 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,5,5,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2476 : selbergScaledTerm 100000000 2476 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2477 : selbergScaledTerm 100000000 2477 = 40387 := by
      rw [selbergScaledTerm_of_factors _ _ [2477] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2478 : selbergScaledTerm 100000000 2478 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2479 : selbergScaledTerm 100000000 2479 = 42087 := by
      rw [selbergScaledTerm_of_factors _ _ [37,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2480 : selbergScaledTerm 100000000 2480 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2481 : selbergScaledTerm 100000000 2481 = 60532 := by
      rw [selbergScaledTerm_of_factors _ _ [3,827] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2482 : selbergScaledTerm 100000000 2482 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2483 : selbergScaledTerm 100000000 2483 = 43859 := by
      rw [selbergScaledTerm_of_factors _ _ [13,191] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2484 : selbergScaledTerm 100000000 2484 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2485 : selbergScaledTerm 100000000 2485 = 59523 := by
      rw [selbergScaledTerm_of_factors _ _ [5,7,71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2486 : selbergScaledTerm 100000000 2486 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2487 : selbergScaledTerm 100000000 2487 = 60386 := by
      rw [selbergScaledTerm_of_factors _ _ [3,829] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2488 : selbergScaledTerm 100000000 2488 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2489 : selbergScaledTerm 100000000 2489 = 42735 := by
      rw [selbergScaledTerm_of_factors _ _ [19,131] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2490 : selbergScaledTerm 100000000 2490 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2491 : selbergScaledTerm 100000000 2491 = 41806 := by
      rw [selbergScaledTerm_of_factors _ _ [47,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2492 : selbergScaledTerm 100000000 2492 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2493 : selbergScaledTerm 100000000 2493 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,277] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2494 : selbergScaledTerm 100000000 2494 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2495 : selbergScaledTerm 100000000 2495 = 50200 := by
      rw [selbergScaledTerm_of_factors _ _ [5,499] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2496 : selbergScaledTerm 100000000 2496 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 2464 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 2464 1 = 55803 := selbergScaledBlock_step b0 h2465
    have b2 : selbergScaledBlock 100000000 2464 2 = 55803 := selbergScaledBlock_step b1 h2466
    have b3 : selbergScaledBlock 100000000 2464 3 = 96354 := selbergScaledBlock_step b2 h2467
    have b4 : selbergScaledBlock 100000000 2464 4 = 96354 := selbergScaledBlock_step b3 h2468
    have b5 : selbergScaledBlock 100000000 2464 5 = 157181 := selbergScaledBlock_step b4 h2469
    have b6 : selbergScaledBlock 100000000 2464 6 = 157181 := selbergScaledBlock_step b5 h2470
    have b7 : selbergScaledBlock 100000000 2464 7 = 204529 := selbergScaledBlock_step b6 h2471
    have b8 : selbergScaledBlock 100000000 2464 8 = 204529 := selbergScaledBlock_step b7 h2472
    have b9 : selbergScaledBlock 100000000 2464 9 = 244982 := selbergScaledBlock_step b8 h2473
    have b10 : selbergScaledBlock 100000000 2464 10 = 244982 := selbergScaledBlock_step b9 h2474
    have b11 : selbergScaledBlock 100000000 2464 11 = 244982 := selbergScaledBlock_step b10 h2475
    have b12 : selbergScaledBlock 100000000 2464 12 = 244982 := selbergScaledBlock_step b11 h2476
    have b13 : selbergScaledBlock 100000000 2464 13 = 285369 := selbergScaledBlock_step b12 h2477
    have b14 : selbergScaledBlock 100000000 2464 14 = 285369 := selbergScaledBlock_step b13 h2478
    have b15 : selbergScaledBlock 100000000 2464 15 = 327456 := selbergScaledBlock_step b14 h2479
    have b16 : selbergScaledBlock 100000000 2464 16 = 327456 := selbergScaledBlock_step b15 h2480
    have b17 : selbergScaledBlock 100000000 2464 17 = 387988 := selbergScaledBlock_step b16 h2481
    have b18 : selbergScaledBlock 100000000 2464 18 = 387988 := selbergScaledBlock_step b17 h2482
    have b19 : selbergScaledBlock 100000000 2464 19 = 431847 := selbergScaledBlock_step b18 h2483
    have b20 : selbergScaledBlock 100000000 2464 20 = 431847 := selbergScaledBlock_step b19 h2484
    have b21 : selbergScaledBlock 100000000 2464 21 = 491370 := selbergScaledBlock_step b20 h2485
    have b22 : selbergScaledBlock 100000000 2464 22 = 491370 := selbergScaledBlock_step b21 h2486
    have b23 : selbergScaledBlock 100000000 2464 23 = 551756 := selbergScaledBlock_step b22 h2487
    have b24 : selbergScaledBlock 100000000 2464 24 = 551756 := selbergScaledBlock_step b23 h2488
    have b25 : selbergScaledBlock 100000000 2464 25 = 594491 := selbergScaledBlock_step b24 h2489
    have b26 : selbergScaledBlock 100000000 2464 26 = 594491 := selbergScaledBlock_step b25 h2490
    have b27 : selbergScaledBlock 100000000 2464 27 = 636297 := selbergScaledBlock_step b26 h2491
    have b28 : selbergScaledBlock 100000000 2464 28 = 636297 := selbergScaledBlock_step b27 h2492
    have b29 : selbergScaledBlock 100000000 2464 29 = 636297 := selbergScaledBlock_step b28 h2493
    have b30 : selbergScaledBlock 100000000 2464 30 = 636297 := selbergScaledBlock_step b29 h2494
    have b31 : selbergScaledBlock 100000000 2464 31 = 686497 := selbergScaledBlock_step b30 h2495
    have b32 : selbergScaledBlock 100000000 2464 32 = 686497 := selbergScaledBlock_step b31 h2496
    exact b32
  ·
    have h2497 : selbergScaledTerm 100000000 2497 = 44247 := by
      rw [selbergScaledTerm_of_factors _ _ [11,227] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2498 : selbergScaledTerm 100000000 2498 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2499 : selbergScaledTerm 100000000 2499 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,7,7,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2500 : selbergScaledTerm 100000000 2500 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2501 : selbergScaledTerm 100000000 2501 = 41666 := by
      rw [selbergScaledTerm_of_factors _ _ [41,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2502 : selbergScaledTerm 100000000 2502 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2503 : selbergScaledTerm 100000000 2503 = 39968 := by
      rw [selbergScaledTerm_of_factors _ _ [2503] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2504 : selbergScaledTerm 100000000 2504 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2505 : selbergScaledTerm 100000000 2505 = 75301 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,167] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2506 : selbergScaledTerm 100000000 2506 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2507 : selbergScaledTerm 100000000 2507 = 42087 := by
      rw [selbergScaledTerm_of_factors _ _ [23,109] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2508 : selbergScaledTerm 100000000 2508 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2509 : selbergScaledTerm 100000000 2509 = 43402 := by
      rw [selbergScaledTerm_of_factors _ _ [13,193] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2510 : selbergScaledTerm 100000000 2510 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2511 : selbergScaledTerm 100000000 2511 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,3,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2512 : selbergScaledTerm 100000000 2512 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2513 : selbergScaledTerm 100000000 2513 = 46554 := by
      rw [selbergScaledTerm_of_factors _ _ [7,359] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2514 : selbergScaledTerm 100000000 2514 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2515 : selbergScaledTerm 100000000 2515 = 49800 := by
      rw [selbergScaledTerm_of_factors _ _ [5,503] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2516 : selbergScaledTerm 100000000 2516 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2517 : selbergScaledTerm 100000000 2517 = 59665 := by
      rw [selbergScaledTerm_of_factors _ _ [3,839] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2518 : selbergScaledTerm 100000000 2518 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2519 : selbergScaledTerm 100000000 2519 = 43859 := by
      rw [selbergScaledTerm_of_factors _ _ [11,229] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2520 : selbergScaledTerm 100000000 2520 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2521 : selbergScaledTerm 100000000 2521 = 39682 := by
      rw [selbergScaledTerm_of_factors _ _ [2521] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2522 : selbergScaledTerm 100000000 2522 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2523 : selbergScaledTerm 100000000 2523 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,29,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2524 : selbergScaledTerm 100000000 2524 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2525 : selbergScaledTerm 100000000 2525 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [5,5,101] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2526 : selbergScaledTerm 100000000 2526 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2527 : selbergScaledTerm 100000000 2527 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [7,19,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2528 : selbergScaledTerm 100000000 2528 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 2496 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 2496 1 = 44247 := selbergScaledBlock_step b0 h2497
    have b2 : selbergScaledBlock 100000000 2496 2 = 44247 := selbergScaledBlock_step b1 h2498
    have b3 : selbergScaledBlock 100000000 2496 3 = 44247 := selbergScaledBlock_step b2 h2499
    have b4 : selbergScaledBlock 100000000 2496 4 = 44247 := selbergScaledBlock_step b3 h2500
    have b5 : selbergScaledBlock 100000000 2496 5 = 85913 := selbergScaledBlock_step b4 h2501
    have b6 : selbergScaledBlock 100000000 2496 6 = 85913 := selbergScaledBlock_step b5 h2502
    have b7 : selbergScaledBlock 100000000 2496 7 = 125881 := selbergScaledBlock_step b6 h2503
    have b8 : selbergScaledBlock 100000000 2496 8 = 125881 := selbergScaledBlock_step b7 h2504
    have b9 : selbergScaledBlock 100000000 2496 9 = 201182 := selbergScaledBlock_step b8 h2505
    have b10 : selbergScaledBlock 100000000 2496 10 = 201182 := selbergScaledBlock_step b9 h2506
    have b11 : selbergScaledBlock 100000000 2496 11 = 243269 := selbergScaledBlock_step b10 h2507
    have b12 : selbergScaledBlock 100000000 2496 12 = 243269 := selbergScaledBlock_step b11 h2508
    have b13 : selbergScaledBlock 100000000 2496 13 = 286671 := selbergScaledBlock_step b12 h2509
    have b14 : selbergScaledBlock 100000000 2496 14 = 286671 := selbergScaledBlock_step b13 h2510
    have b15 : selbergScaledBlock 100000000 2496 15 = 286671 := selbergScaledBlock_step b14 h2511
    have b16 : selbergScaledBlock 100000000 2496 16 = 286671 := selbergScaledBlock_step b15 h2512
    have b17 : selbergScaledBlock 100000000 2496 17 = 333225 := selbergScaledBlock_step b16 h2513
    have b18 : selbergScaledBlock 100000000 2496 18 = 333225 := selbergScaledBlock_step b17 h2514
    have b19 : selbergScaledBlock 100000000 2496 19 = 383025 := selbergScaledBlock_step b18 h2515
    have b20 : selbergScaledBlock 100000000 2496 20 = 383025 := selbergScaledBlock_step b19 h2516
    have b21 : selbergScaledBlock 100000000 2496 21 = 442690 := selbergScaledBlock_step b20 h2517
    have b22 : selbergScaledBlock 100000000 2496 22 = 442690 := selbergScaledBlock_step b21 h2518
    have b23 : selbergScaledBlock 100000000 2496 23 = 486549 := selbergScaledBlock_step b22 h2519
    have b24 : selbergScaledBlock 100000000 2496 24 = 486549 := selbergScaledBlock_step b23 h2520
    have b25 : selbergScaledBlock 100000000 2496 25 = 526231 := selbergScaledBlock_step b24 h2521
    have b26 : selbergScaledBlock 100000000 2496 26 = 526231 := selbergScaledBlock_step b25 h2522
    have b27 : selbergScaledBlock 100000000 2496 27 = 526231 := selbergScaledBlock_step b26 h2523
    have b28 : selbergScaledBlock 100000000 2496 28 = 526231 := selbergScaledBlock_step b27 h2524
    have b29 : selbergScaledBlock 100000000 2496 29 = 526231 := selbergScaledBlock_step b28 h2525
    have b30 : selbergScaledBlock 100000000 2496 30 = 526231 := selbergScaledBlock_step b29 h2526
    have b31 : selbergScaledBlock 100000000 2496 31 = 526231 := selbergScaledBlock_step b30 h2527
    have b32 : selbergScaledBlock 100000000 2496 32 = 526231 := selbergScaledBlock_step b31 h2528
    exact b32

end Subcubic.SelbergFinite
