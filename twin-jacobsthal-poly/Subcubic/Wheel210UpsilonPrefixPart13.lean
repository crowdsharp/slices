import Subcubic.Wheel210UpsilonPrefixPart11

/-! Generated exact upward-rounded Upsilon block masses. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Subcubic.Wheel210.UpsilonFinite

theorem block_table_13 :
    wheelUpsilonUpperBlock 100000000 2304 32 = 764806528 ∧
    wheelUpsilonUpperBlock 100000000 2336 32 = 732519662 ∧
    wheelUpsilonUpperBlock 100000000 2368 32 = 811817279 ∧
    wheelUpsilonUpperBlock 100000000 2400 32 = 788999916 ∧
    wheelUpsilonUpperBlock 100000000 2432 32 = 741959225 ∧
    wheelUpsilonUpperBlock 100000000 2464 32 = 748073451 ∧
    wheelUpsilonUpperBlock 100000000 2496 4 = 121061947 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h2305 : wheelUpsilonUpperTerm 100000000 2305 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2306 : wheelUpsilonUpperTerm 100000000 2306 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2307 : wheelUpsilonUpperTerm 100000000 2307 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2308 : wheelUpsilonUpperTerm 100000000 2308 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2309 : wheelUpsilonUpperTerm 100000000 2309 = 100086656 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2309] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2310 : wheelUpsilonUpperTerm 100000000 2310 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2311 : wheelUpsilonUpperTerm 100000000 2311 = 100086581 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2311] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2312 : wheelUpsilonUpperTerm 100000000 2312 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2313 : wheelUpsilonUpperTerm 100000000 2313 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2314 : wheelUpsilonUpperTerm 100000000 2314 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2315 : wheelUpsilonUpperTerm 100000000 2315 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2316 : wheelUpsilonUpperTerm 100000000 2316 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2317 : wheelUpsilonUpperTerm 100000000 2317 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2318 : wheelUpsilonUpperTerm 100000000 2318 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2319 : wheelUpsilonUpperTerm 100000000 2319 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2320 : wheelUpsilonUpperTerm 100000000 2320 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2321 : wheelUpsilonUpperTerm 100000000 2321 = 121142858 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [11,211] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2322 : wheelUpsilonUpperTerm 100000000 2322 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2323 : wheelUpsilonUpperTerm 100000000 2323 = 111272728 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [23,101] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2324 : wheelUpsilonUpperTerm 100000000 2324 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2325 : wheelUpsilonUpperTerm 100000000 2325 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2326 : wheelUpsilonUpperTerm 100000000 2326 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2327 : wheelUpsilonUpperTerm 100000000 2327 = 117977529 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [13,179] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2328 : wheelUpsilonUpperTerm 100000000 2328 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2329 : wheelUpsilonUpperTerm 100000000 2329 = 114154412 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [17,137] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2330 : wheelUpsilonUpperTerm 100000000 2330 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2331 : wheelUpsilonUpperTerm 100000000 2331 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2332 : wheelUpsilonUpperTerm 100000000 2332 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2333 : wheelUpsilonUpperTerm 100000000 2333 = 100085764 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2333] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2334 : wheelUpsilonUpperTerm 100000000 2334 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2335 : wheelUpsilonUpperTerm 100000000 2335 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2336 : wheelUpsilonUpperTerm 100000000 2336 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 2304 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 2304 1 = 0 := wheelUpsilonUpperBlock_step b0 h2305
    have b2 : wheelUpsilonUpperBlock 100000000 2304 2 = 0 := wheelUpsilonUpperBlock_step b1 h2306
    have b3 : wheelUpsilonUpperBlock 100000000 2304 3 = 0 := wheelUpsilonUpperBlock_step b2 h2307
    have b4 : wheelUpsilonUpperBlock 100000000 2304 4 = 0 := wheelUpsilonUpperBlock_step b3 h2308
    have b5 : wheelUpsilonUpperBlock 100000000 2304 5 = 100086656 := wheelUpsilonUpperBlock_step b4 h2309
    have b6 : wheelUpsilonUpperBlock 100000000 2304 6 = 100086656 := wheelUpsilonUpperBlock_step b5 h2310
    have b7 : wheelUpsilonUpperBlock 100000000 2304 7 = 200173237 := wheelUpsilonUpperBlock_step b6 h2311
    have b8 : wheelUpsilonUpperBlock 100000000 2304 8 = 200173237 := wheelUpsilonUpperBlock_step b7 h2312
    have b9 : wheelUpsilonUpperBlock 100000000 2304 9 = 200173237 := wheelUpsilonUpperBlock_step b8 h2313
    have b10 : wheelUpsilonUpperBlock 100000000 2304 10 = 200173237 := wheelUpsilonUpperBlock_step b9 h2314
    have b11 : wheelUpsilonUpperBlock 100000000 2304 11 = 200173237 := wheelUpsilonUpperBlock_step b10 h2315
    have b12 : wheelUpsilonUpperBlock 100000000 2304 12 = 200173237 := wheelUpsilonUpperBlock_step b11 h2316
    have b13 : wheelUpsilonUpperBlock 100000000 2304 13 = 200173237 := wheelUpsilonUpperBlock_step b12 h2317
    have b14 : wheelUpsilonUpperBlock 100000000 2304 14 = 200173237 := wheelUpsilonUpperBlock_step b13 h2318
    have b15 : wheelUpsilonUpperBlock 100000000 2304 15 = 200173237 := wheelUpsilonUpperBlock_step b14 h2319
    have b16 : wheelUpsilonUpperBlock 100000000 2304 16 = 200173237 := wheelUpsilonUpperBlock_step b15 h2320
    have b17 : wheelUpsilonUpperBlock 100000000 2304 17 = 321316095 := wheelUpsilonUpperBlock_step b16 h2321
    have b18 : wheelUpsilonUpperBlock 100000000 2304 18 = 321316095 := wheelUpsilonUpperBlock_step b17 h2322
    have b19 : wheelUpsilonUpperBlock 100000000 2304 19 = 432588823 := wheelUpsilonUpperBlock_step b18 h2323
    have b20 : wheelUpsilonUpperBlock 100000000 2304 20 = 432588823 := wheelUpsilonUpperBlock_step b19 h2324
    have b21 : wheelUpsilonUpperBlock 100000000 2304 21 = 432588823 := wheelUpsilonUpperBlock_step b20 h2325
    have b22 : wheelUpsilonUpperBlock 100000000 2304 22 = 432588823 := wheelUpsilonUpperBlock_step b21 h2326
    have b23 : wheelUpsilonUpperBlock 100000000 2304 23 = 550566352 := wheelUpsilonUpperBlock_step b22 h2327
    have b24 : wheelUpsilonUpperBlock 100000000 2304 24 = 550566352 := wheelUpsilonUpperBlock_step b23 h2328
    have b25 : wheelUpsilonUpperBlock 100000000 2304 25 = 664720764 := wheelUpsilonUpperBlock_step b24 h2329
    have b26 : wheelUpsilonUpperBlock 100000000 2304 26 = 664720764 := wheelUpsilonUpperBlock_step b25 h2330
    have b27 : wheelUpsilonUpperBlock 100000000 2304 27 = 664720764 := wheelUpsilonUpperBlock_step b26 h2331
    have b28 : wheelUpsilonUpperBlock 100000000 2304 28 = 664720764 := wheelUpsilonUpperBlock_step b27 h2332
    have b29 : wheelUpsilonUpperBlock 100000000 2304 29 = 764806528 := wheelUpsilonUpperBlock_step b28 h2333
    have b30 : wheelUpsilonUpperBlock 100000000 2304 30 = 764806528 := wheelUpsilonUpperBlock_step b29 h2334
    have b31 : wheelUpsilonUpperBlock 100000000 2304 31 = 764806528 := wheelUpsilonUpperBlock_step b30 h2335
    have b32 : wheelUpsilonUpperBlock 100000000 2304 32 = 764806528 := wheelUpsilonUpperBlock_step b31 h2336
    exact b32
  ·
    have h2337 : wheelUpsilonUpperTerm 100000000 2337 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2338 : wheelUpsilonUpperTerm 100000000 2338 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2339 : wheelUpsilonUpperTerm 100000000 2339 = 100085544 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2339] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2340 : wheelUpsilonUpperTerm 100000000 2340 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2341 : wheelUpsilonUpperTerm 100000000 2341 = 100085471 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2341] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2342 : wheelUpsilonUpperTerm 100000000 2342 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2343 : wheelUpsilonUpperTerm 100000000 2343 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2344 : wheelUpsilonUpperTerm 100000000 2344 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2345 : wheelUpsilonUpperTerm 100000000 2345 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2346 : wheelUpsilonUpperTerm 100000000 2346 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2347 : wheelUpsilonUpperTerm 100000000 2347 = 100085252 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2347] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2348 : wheelUpsilonUpperTerm 100000000 2348 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2349 : wheelUpsilonUpperTerm 100000000 2349 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2350 : wheelUpsilonUpperTerm 100000000 2350 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2351 : wheelUpsilonUpperTerm 100000000 2351 = 100085107 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2351] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2352 : wheelUpsilonUpperTerm 100000000 2352 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2353 : wheelUpsilonUpperTerm 100000000 2353 = 117962963 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [13,181] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2354 : wheelUpsilonUpperTerm 100000000 2354 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2355 : wheelUpsilonUpperTerm 100000000 2355 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2356 : wheelUpsilonUpperTerm 100000000 2356 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2357 : wheelUpsilonUpperTerm 100000000 2357 = 100084890 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2357] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2358 : wheelUpsilonUpperTerm 100000000 2358 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2359 : wheelUpsilonUpperTerm 100000000 2359 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2360 : wheelUpsilonUpperTerm 100000000 2360 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2361 : wheelUpsilonUpperTerm 100000000 2361 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2362 : wheelUpsilonUpperTerm 100000000 2362 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2363 : wheelUpsilonUpperTerm 100000000 2363 = 114130435 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [17,139] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2364 : wheelUpsilonUpperTerm 100000000 2364 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2365 : wheelUpsilonUpperTerm 100000000 2365 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2366 : wheelUpsilonUpperTerm 100000000 2366 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2367 : wheelUpsilonUpperTerm 100000000 2367 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2368 : wheelUpsilonUpperTerm 100000000 2368 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 2336 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 2336 1 = 0 := wheelUpsilonUpperBlock_step b0 h2337
    have b2 : wheelUpsilonUpperBlock 100000000 2336 2 = 0 := wheelUpsilonUpperBlock_step b1 h2338
    have b3 : wheelUpsilonUpperBlock 100000000 2336 3 = 100085544 := wheelUpsilonUpperBlock_step b2 h2339
    have b4 : wheelUpsilonUpperBlock 100000000 2336 4 = 100085544 := wheelUpsilonUpperBlock_step b3 h2340
    have b5 : wheelUpsilonUpperBlock 100000000 2336 5 = 200171015 := wheelUpsilonUpperBlock_step b4 h2341
    have b6 : wheelUpsilonUpperBlock 100000000 2336 6 = 200171015 := wheelUpsilonUpperBlock_step b5 h2342
    have b7 : wheelUpsilonUpperBlock 100000000 2336 7 = 200171015 := wheelUpsilonUpperBlock_step b6 h2343
    have b8 : wheelUpsilonUpperBlock 100000000 2336 8 = 200171015 := wheelUpsilonUpperBlock_step b7 h2344
    have b9 : wheelUpsilonUpperBlock 100000000 2336 9 = 200171015 := wheelUpsilonUpperBlock_step b8 h2345
    have b10 : wheelUpsilonUpperBlock 100000000 2336 10 = 200171015 := wheelUpsilonUpperBlock_step b9 h2346
    have b11 : wheelUpsilonUpperBlock 100000000 2336 11 = 300256267 := wheelUpsilonUpperBlock_step b10 h2347
    have b12 : wheelUpsilonUpperBlock 100000000 2336 12 = 300256267 := wheelUpsilonUpperBlock_step b11 h2348
    have b13 : wheelUpsilonUpperBlock 100000000 2336 13 = 300256267 := wheelUpsilonUpperBlock_step b12 h2349
    have b14 : wheelUpsilonUpperBlock 100000000 2336 14 = 300256267 := wheelUpsilonUpperBlock_step b13 h2350
    have b15 : wheelUpsilonUpperBlock 100000000 2336 15 = 400341374 := wheelUpsilonUpperBlock_step b14 h2351
    have b16 : wheelUpsilonUpperBlock 100000000 2336 16 = 400341374 := wheelUpsilonUpperBlock_step b15 h2352
    have b17 : wheelUpsilonUpperBlock 100000000 2336 17 = 518304337 := wheelUpsilonUpperBlock_step b16 h2353
    have b18 : wheelUpsilonUpperBlock 100000000 2336 18 = 518304337 := wheelUpsilonUpperBlock_step b17 h2354
    have b19 : wheelUpsilonUpperBlock 100000000 2336 19 = 518304337 := wheelUpsilonUpperBlock_step b18 h2355
    have b20 : wheelUpsilonUpperBlock 100000000 2336 20 = 518304337 := wheelUpsilonUpperBlock_step b19 h2356
    have b21 : wheelUpsilonUpperBlock 100000000 2336 21 = 618389227 := wheelUpsilonUpperBlock_step b20 h2357
    have b22 : wheelUpsilonUpperBlock 100000000 2336 22 = 618389227 := wheelUpsilonUpperBlock_step b21 h2358
    have b23 : wheelUpsilonUpperBlock 100000000 2336 23 = 618389227 := wheelUpsilonUpperBlock_step b22 h2359
    have b24 : wheelUpsilonUpperBlock 100000000 2336 24 = 618389227 := wheelUpsilonUpperBlock_step b23 h2360
    have b25 : wheelUpsilonUpperBlock 100000000 2336 25 = 618389227 := wheelUpsilonUpperBlock_step b24 h2361
    have b26 : wheelUpsilonUpperBlock 100000000 2336 26 = 618389227 := wheelUpsilonUpperBlock_step b25 h2362
    have b27 : wheelUpsilonUpperBlock 100000000 2336 27 = 732519662 := wheelUpsilonUpperBlock_step b26 h2363
    have b28 : wheelUpsilonUpperBlock 100000000 2336 28 = 732519662 := wheelUpsilonUpperBlock_step b27 h2364
    have b29 : wheelUpsilonUpperBlock 100000000 2336 29 = 732519662 := wheelUpsilonUpperBlock_step b28 h2365
    have b30 : wheelUpsilonUpperBlock 100000000 2336 30 = 732519662 := wheelUpsilonUpperBlock_step b29 h2366
    have b31 : wheelUpsilonUpperBlock 100000000 2336 31 = 732519662 := wheelUpsilonUpperBlock_step b30 h2367
    have b32 : wheelUpsilonUpperBlock 100000000 2336 32 = 732519662 := wheelUpsilonUpperBlock_step b31 h2368
    exact b32
  ·
    have h2369 : wheelUpsilonUpperTerm 100000000 2369 = 111229947 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [23,103] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2370 : wheelUpsilonUpperTerm 100000000 2370 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2371 : wheelUpsilonUpperTerm 100000000 2371 = 100084389 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2371] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2372 : wheelUpsilonUpperTerm 100000000 2372 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2373 : wheelUpsilonUpperTerm 100000000 2373 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2374 : wheelUpsilonUpperTerm 100000000 2374 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2375 : wheelUpsilonUpperTerm 100000000 2375 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2376 : wheelUpsilonUpperTerm 100000000 2376 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2377 : wheelUpsilonUpperTerm 100000000 2377 = 100084176 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2377] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2378 : wheelUpsilonUpperTerm 100000000 2378 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2379 : wheelUpsilonUpperTerm 100000000 2379 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2380 : wheelUpsilonUpperTerm 100000000 2380 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2381 : wheelUpsilonUpperTerm 100000000 2381 = 100084034 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2381] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2382 : wheelUpsilonUpperTerm 100000000 2382 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2383 : wheelUpsilonUpperTerm 100000000 2383 = 100083964 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2383] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2384 : wheelUpsilonUpperTerm 100000000 2384 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2385 : wheelUpsilonUpperTerm 100000000 2385 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2386 : wheelUpsilonUpperTerm 100000000 2386 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2387 : wheelUpsilonUpperTerm 100000000 2387 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2388 : wheelUpsilonUpperTerm 100000000 2388 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2389 : wheelUpsilonUpperTerm 100000000 2389 = 100083753 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2389] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2390 : wheelUpsilonUpperTerm 100000000 2390 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2391 : wheelUpsilonUpperTerm 100000000 2391 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2392 : wheelUpsilonUpperTerm 100000000 2392 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2393 : wheelUpsilonUpperTerm 100000000 2393 = 100083613 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2393] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2394 : wheelUpsilonUpperTerm 100000000 2394 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2395 : wheelUpsilonUpperTerm 100000000 2395 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2396 : wheelUpsilonUpperTerm 100000000 2396 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2397 : wheelUpsilonUpperTerm 100000000 2397 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2398 : wheelUpsilonUpperTerm 100000000 2398 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2399 : wheelUpsilonUpperTerm 100000000 2399 = 100083403 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2399] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2400 : wheelUpsilonUpperTerm 100000000 2400 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 2368 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 2368 1 = 111229947 := wheelUpsilonUpperBlock_step b0 h2369
    have b2 : wheelUpsilonUpperBlock 100000000 2368 2 = 111229947 := wheelUpsilonUpperBlock_step b1 h2370
    have b3 : wheelUpsilonUpperBlock 100000000 2368 3 = 211314336 := wheelUpsilonUpperBlock_step b2 h2371
    have b4 : wheelUpsilonUpperBlock 100000000 2368 4 = 211314336 := wheelUpsilonUpperBlock_step b3 h2372
    have b5 : wheelUpsilonUpperBlock 100000000 2368 5 = 211314336 := wheelUpsilonUpperBlock_step b4 h2373
    have b6 : wheelUpsilonUpperBlock 100000000 2368 6 = 211314336 := wheelUpsilonUpperBlock_step b5 h2374
    have b7 : wheelUpsilonUpperBlock 100000000 2368 7 = 211314336 := wheelUpsilonUpperBlock_step b6 h2375
    have b8 : wheelUpsilonUpperBlock 100000000 2368 8 = 211314336 := wheelUpsilonUpperBlock_step b7 h2376
    have b9 : wheelUpsilonUpperBlock 100000000 2368 9 = 311398512 := wheelUpsilonUpperBlock_step b8 h2377
    have b10 : wheelUpsilonUpperBlock 100000000 2368 10 = 311398512 := wheelUpsilonUpperBlock_step b9 h2378
    have b11 : wheelUpsilonUpperBlock 100000000 2368 11 = 311398512 := wheelUpsilonUpperBlock_step b10 h2379
    have b12 : wheelUpsilonUpperBlock 100000000 2368 12 = 311398512 := wheelUpsilonUpperBlock_step b11 h2380
    have b13 : wheelUpsilonUpperBlock 100000000 2368 13 = 411482546 := wheelUpsilonUpperBlock_step b12 h2381
    have b14 : wheelUpsilonUpperBlock 100000000 2368 14 = 411482546 := wheelUpsilonUpperBlock_step b13 h2382
    have b15 : wheelUpsilonUpperBlock 100000000 2368 15 = 511566510 := wheelUpsilonUpperBlock_step b14 h2383
    have b16 : wheelUpsilonUpperBlock 100000000 2368 16 = 511566510 := wheelUpsilonUpperBlock_step b15 h2384
    have b17 : wheelUpsilonUpperBlock 100000000 2368 17 = 511566510 := wheelUpsilonUpperBlock_step b16 h2385
    have b18 : wheelUpsilonUpperBlock 100000000 2368 18 = 511566510 := wheelUpsilonUpperBlock_step b17 h2386
    have b19 : wheelUpsilonUpperBlock 100000000 2368 19 = 511566510 := wheelUpsilonUpperBlock_step b18 h2387
    have b20 : wheelUpsilonUpperBlock 100000000 2368 20 = 511566510 := wheelUpsilonUpperBlock_step b19 h2388
    have b21 : wheelUpsilonUpperBlock 100000000 2368 21 = 611650263 := wheelUpsilonUpperBlock_step b20 h2389
    have b22 : wheelUpsilonUpperBlock 100000000 2368 22 = 611650263 := wheelUpsilonUpperBlock_step b21 h2390
    have b23 : wheelUpsilonUpperBlock 100000000 2368 23 = 611650263 := wheelUpsilonUpperBlock_step b22 h2391
    have b24 : wheelUpsilonUpperBlock 100000000 2368 24 = 611650263 := wheelUpsilonUpperBlock_step b23 h2392
    have b25 : wheelUpsilonUpperBlock 100000000 2368 25 = 711733876 := wheelUpsilonUpperBlock_step b24 h2393
    have b26 : wheelUpsilonUpperBlock 100000000 2368 26 = 711733876 := wheelUpsilonUpperBlock_step b25 h2394
    have b27 : wheelUpsilonUpperBlock 100000000 2368 27 = 711733876 := wheelUpsilonUpperBlock_step b26 h2395
    have b28 : wheelUpsilonUpperBlock 100000000 2368 28 = 711733876 := wheelUpsilonUpperBlock_step b27 h2396
    have b29 : wheelUpsilonUpperBlock 100000000 2368 29 = 711733876 := wheelUpsilonUpperBlock_step b28 h2397
    have b30 : wheelUpsilonUpperBlock 100000000 2368 30 = 711733876 := wheelUpsilonUpperBlock_step b29 h2398
    have b31 : wheelUpsilonUpperBlock 100000000 2368 31 = 811817279 := wheelUpsilonUpperBlock_step b30 h2399
    have b32 : wheelUpsilonUpperBlock 100000000 2368 32 = 811817279 := wheelUpsilonUpperBlock_step b31 h2400
    exact b32
  ·
    have h2401 : wheelUpsilonUpperTerm 100000000 2401 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2402 : wheelUpsilonUpperTerm 100000000 2402 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2403 : wheelUpsilonUpperTerm 100000000 2403 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2404 : wheelUpsilonUpperTerm 100000000 2404 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2405 : wheelUpsilonUpperTerm 100000000 2405 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2406 : wheelUpsilonUpperTerm 100000000 2406 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2407 : wheelUpsilonUpperTerm 100000000 2407 = 109756098 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [29,83] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2408 : wheelUpsilonUpperTerm 100000000 2408 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2409 : wheelUpsilonUpperTerm 100000000 2409 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2410 : wheelUpsilonUpperTerm 100000000 2410 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2411 : wheelUpsilonUpperTerm 100000000 2411 = 100082988 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2411] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2412 : wheelUpsilonUpperTerm 100000000 2412 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2413 : wheelUpsilonUpperTerm 100000000 2413 = 112874780 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [19,127] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2414 : wheelUpsilonUpperTerm 100000000 2414 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2415 : wheelUpsilonUpperTerm 100000000 2415 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2416 : wheelUpsilonUpperTerm 100000000 2416 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2417 : wheelUpsilonUpperTerm 100000000 2417 = 100082782 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2417] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2418 : wheelUpsilonUpperTerm 100000000 2418 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2419 : wheelUpsilonUpperTerm 100000000 2419 = 108620690 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [41,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2420 : wheelUpsilonUpperTerm 100000000 2420 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2421 : wheelUpsilonUpperTerm 100000000 2421 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2422 : wheelUpsilonUpperTerm 100000000 2422 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2423 : wheelUpsilonUpperTerm 100000000 2423 = 100082577 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2423] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2424 : wheelUpsilonUpperTerm 100000000 2424 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2425 : wheelUpsilonUpperTerm 100000000 2425 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2426 : wheelUpsilonUpperTerm 100000000 2426 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2427 : wheelUpsilonUpperTerm 100000000 2427 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2428 : wheelUpsilonUpperTerm 100000000 2428 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2429 : wheelUpsilonUpperTerm 100000000 2429 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2430 : wheelUpsilonUpperTerm 100000000 2430 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2431 : wheelUpsilonUpperTerm 100000000 2431 = 157500001 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [11,13,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2432 : wheelUpsilonUpperTerm 100000000 2432 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 2400 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 2400 1 = 0 := wheelUpsilonUpperBlock_step b0 h2401
    have b2 : wheelUpsilonUpperBlock 100000000 2400 2 = 0 := wheelUpsilonUpperBlock_step b1 h2402
    have b3 : wheelUpsilonUpperBlock 100000000 2400 3 = 0 := wheelUpsilonUpperBlock_step b2 h2403
    have b4 : wheelUpsilonUpperBlock 100000000 2400 4 = 0 := wheelUpsilonUpperBlock_step b3 h2404
    have b5 : wheelUpsilonUpperBlock 100000000 2400 5 = 0 := wheelUpsilonUpperBlock_step b4 h2405
    have b6 : wheelUpsilonUpperBlock 100000000 2400 6 = 0 := wheelUpsilonUpperBlock_step b5 h2406
    have b7 : wheelUpsilonUpperBlock 100000000 2400 7 = 109756098 := wheelUpsilonUpperBlock_step b6 h2407
    have b8 : wheelUpsilonUpperBlock 100000000 2400 8 = 109756098 := wheelUpsilonUpperBlock_step b7 h2408
    have b9 : wheelUpsilonUpperBlock 100000000 2400 9 = 109756098 := wheelUpsilonUpperBlock_step b8 h2409
    have b10 : wheelUpsilonUpperBlock 100000000 2400 10 = 109756098 := wheelUpsilonUpperBlock_step b9 h2410
    have b11 : wheelUpsilonUpperBlock 100000000 2400 11 = 209839086 := wheelUpsilonUpperBlock_step b10 h2411
    have b12 : wheelUpsilonUpperBlock 100000000 2400 12 = 209839086 := wheelUpsilonUpperBlock_step b11 h2412
    have b13 : wheelUpsilonUpperBlock 100000000 2400 13 = 322713866 := wheelUpsilonUpperBlock_step b12 h2413
    have b14 : wheelUpsilonUpperBlock 100000000 2400 14 = 322713866 := wheelUpsilonUpperBlock_step b13 h2414
    have b15 : wheelUpsilonUpperBlock 100000000 2400 15 = 322713866 := wheelUpsilonUpperBlock_step b14 h2415
    have b16 : wheelUpsilonUpperBlock 100000000 2400 16 = 322713866 := wheelUpsilonUpperBlock_step b15 h2416
    have b17 : wheelUpsilonUpperBlock 100000000 2400 17 = 422796648 := wheelUpsilonUpperBlock_step b16 h2417
    have b18 : wheelUpsilonUpperBlock 100000000 2400 18 = 422796648 := wheelUpsilonUpperBlock_step b17 h2418
    have b19 : wheelUpsilonUpperBlock 100000000 2400 19 = 531417338 := wheelUpsilonUpperBlock_step b18 h2419
    have b20 : wheelUpsilonUpperBlock 100000000 2400 20 = 531417338 := wheelUpsilonUpperBlock_step b19 h2420
    have b21 : wheelUpsilonUpperBlock 100000000 2400 21 = 531417338 := wheelUpsilonUpperBlock_step b20 h2421
    have b22 : wheelUpsilonUpperBlock 100000000 2400 22 = 531417338 := wheelUpsilonUpperBlock_step b21 h2422
    have b23 : wheelUpsilonUpperBlock 100000000 2400 23 = 631499915 := wheelUpsilonUpperBlock_step b22 h2423
    have b24 : wheelUpsilonUpperBlock 100000000 2400 24 = 631499915 := wheelUpsilonUpperBlock_step b23 h2424
    have b25 : wheelUpsilonUpperBlock 100000000 2400 25 = 631499915 := wheelUpsilonUpperBlock_step b24 h2425
    have b26 : wheelUpsilonUpperBlock 100000000 2400 26 = 631499915 := wheelUpsilonUpperBlock_step b25 h2426
    have b27 : wheelUpsilonUpperBlock 100000000 2400 27 = 631499915 := wheelUpsilonUpperBlock_step b26 h2427
    have b28 : wheelUpsilonUpperBlock 100000000 2400 28 = 631499915 := wheelUpsilonUpperBlock_step b27 h2428
    have b29 : wheelUpsilonUpperBlock 100000000 2400 29 = 631499915 := wheelUpsilonUpperBlock_step b28 h2429
    have b30 : wheelUpsilonUpperBlock 100000000 2400 30 = 631499915 := wheelUpsilonUpperBlock_step b29 h2430
    have b31 : wheelUpsilonUpperBlock 100000000 2400 31 = 788999916 := wheelUpsilonUpperBlock_step b30 h2431
    have b32 : wheelUpsilonUpperBlock 100000000 2400 32 = 788999916 := wheelUpsilonUpperBlock_step b31 h2432
    exact b32
  ·
    have h2433 : wheelUpsilonUpperTerm 100000000 2433 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2434 : wheelUpsilonUpperTerm 100000000 2434 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2435 : wheelUpsilonUpperTerm 100000000 2435 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2436 : wheelUpsilonUpperTerm 100000000 2436 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2437 : wheelUpsilonUpperTerm 100000000 2437 = 100082102 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2437] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2438 : wheelUpsilonUpperTerm 100000000 2438 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2439 : wheelUpsilonUpperTerm 100000000 2439 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2440 : wheelUpsilonUpperTerm 100000000 2440 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2441 : wheelUpsilonUpperTerm 100000000 2441 = 100081968 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2441] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2442 : wheelUpsilonUpperTerm 100000000 2442 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2443 : wheelUpsilonUpperTerm 100000000 2443 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2444 : wheelUpsilonUpperTerm 100000000 2444 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2445 : wheelUpsilonUpperTerm 100000000 2445 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2446 : wheelUpsilonUpperTerm 100000000 2446 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2447 : wheelUpsilonUpperTerm 100000000 2447 = 100081767 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2447] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2448 : wheelUpsilonUpperTerm 100000000 2448 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2449 : wheelUpsilonUpperTerm 100000000 2449 = 109401710 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [31,79] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2450 : wheelUpsilonUpperTerm 100000000 2450 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2451 : wheelUpsilonUpperTerm 100000000 2451 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2452 : wheelUpsilonUpperTerm 100000000 2452 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2453 : wheelUpsilonUpperTerm 100000000 2453 = 121081082 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [11,223] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2454 : wheelUpsilonUpperTerm 100000000 2454 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2455 : wheelUpsilonUpperTerm 100000000 2455 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2456 : wheelUpsilonUpperTerm 100000000 2456 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2457 : wheelUpsilonUpperTerm 100000000 2457 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2458 : wheelUpsilonUpperTerm 100000000 2458 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2459 : wheelUpsilonUpperTerm 100000000 2459 = 100081367 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2459] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2460 : wheelUpsilonUpperTerm 100000000 2460 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2461 : wheelUpsilonUpperTerm 100000000 2461 = 111149229 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [23,107] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2462 : wheelUpsilonUpperTerm 100000000 2462 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2463 : wheelUpsilonUpperTerm 100000000 2463 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2464 : wheelUpsilonUpperTerm 100000000 2464 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 2432 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 2432 1 = 0 := wheelUpsilonUpperBlock_step b0 h2433
    have b2 : wheelUpsilonUpperBlock 100000000 2432 2 = 0 := wheelUpsilonUpperBlock_step b1 h2434
    have b3 : wheelUpsilonUpperBlock 100000000 2432 3 = 0 := wheelUpsilonUpperBlock_step b2 h2435
    have b4 : wheelUpsilonUpperBlock 100000000 2432 4 = 0 := wheelUpsilonUpperBlock_step b3 h2436
    have b5 : wheelUpsilonUpperBlock 100000000 2432 5 = 100082102 := wheelUpsilonUpperBlock_step b4 h2437
    have b6 : wheelUpsilonUpperBlock 100000000 2432 6 = 100082102 := wheelUpsilonUpperBlock_step b5 h2438
    have b7 : wheelUpsilonUpperBlock 100000000 2432 7 = 100082102 := wheelUpsilonUpperBlock_step b6 h2439
    have b8 : wheelUpsilonUpperBlock 100000000 2432 8 = 100082102 := wheelUpsilonUpperBlock_step b7 h2440
    have b9 : wheelUpsilonUpperBlock 100000000 2432 9 = 200164070 := wheelUpsilonUpperBlock_step b8 h2441
    have b10 : wheelUpsilonUpperBlock 100000000 2432 10 = 200164070 := wheelUpsilonUpperBlock_step b9 h2442
    have b11 : wheelUpsilonUpperBlock 100000000 2432 11 = 200164070 := wheelUpsilonUpperBlock_step b10 h2443
    have b12 : wheelUpsilonUpperBlock 100000000 2432 12 = 200164070 := wheelUpsilonUpperBlock_step b11 h2444
    have b13 : wheelUpsilonUpperBlock 100000000 2432 13 = 200164070 := wheelUpsilonUpperBlock_step b12 h2445
    have b14 : wheelUpsilonUpperBlock 100000000 2432 14 = 200164070 := wheelUpsilonUpperBlock_step b13 h2446
    have b15 : wheelUpsilonUpperBlock 100000000 2432 15 = 300245837 := wheelUpsilonUpperBlock_step b14 h2447
    have b16 : wheelUpsilonUpperBlock 100000000 2432 16 = 300245837 := wheelUpsilonUpperBlock_step b15 h2448
    have b17 : wheelUpsilonUpperBlock 100000000 2432 17 = 409647547 := wheelUpsilonUpperBlock_step b16 h2449
    have b18 : wheelUpsilonUpperBlock 100000000 2432 18 = 409647547 := wheelUpsilonUpperBlock_step b17 h2450
    have b19 : wheelUpsilonUpperBlock 100000000 2432 19 = 409647547 := wheelUpsilonUpperBlock_step b18 h2451
    have b20 : wheelUpsilonUpperBlock 100000000 2432 20 = 409647547 := wheelUpsilonUpperBlock_step b19 h2452
    have b21 : wheelUpsilonUpperBlock 100000000 2432 21 = 530728629 := wheelUpsilonUpperBlock_step b20 h2453
    have b22 : wheelUpsilonUpperBlock 100000000 2432 22 = 530728629 := wheelUpsilonUpperBlock_step b21 h2454
    have b23 : wheelUpsilonUpperBlock 100000000 2432 23 = 530728629 := wheelUpsilonUpperBlock_step b22 h2455
    have b24 : wheelUpsilonUpperBlock 100000000 2432 24 = 530728629 := wheelUpsilonUpperBlock_step b23 h2456
    have b25 : wheelUpsilonUpperBlock 100000000 2432 25 = 530728629 := wheelUpsilonUpperBlock_step b24 h2457
    have b26 : wheelUpsilonUpperBlock 100000000 2432 26 = 530728629 := wheelUpsilonUpperBlock_step b25 h2458
    have b27 : wheelUpsilonUpperBlock 100000000 2432 27 = 630809996 := wheelUpsilonUpperBlock_step b26 h2459
    have b28 : wheelUpsilonUpperBlock 100000000 2432 28 = 630809996 := wheelUpsilonUpperBlock_step b27 h2460
    have b29 : wheelUpsilonUpperBlock 100000000 2432 29 = 741959225 := wheelUpsilonUpperBlock_step b28 h2461
    have b30 : wheelUpsilonUpperBlock 100000000 2432 30 = 741959225 := wheelUpsilonUpperBlock_step b29 h2462
    have b31 : wheelUpsilonUpperBlock 100000000 2432 31 = 741959225 := wheelUpsilonUpperBlock_step b30 h2463
    have b32 : wheelUpsilonUpperBlock 100000000 2432 32 = 741959225 := wheelUpsilonUpperBlock_step b31 h2464
    exact b32
  ·
    have h2465 : wheelUpsilonUpperTerm 100000000 2465 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2466 : wheelUpsilonUpperTerm 100000000 2466 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2467 : wheelUpsilonUpperTerm 100000000 2467 = 100081104 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2467] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2468 : wheelUpsilonUpperTerm 100000000 2468 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2469 : wheelUpsilonUpperTerm 100000000 2469 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2470 : wheelUpsilonUpperTerm 100000000 2470 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2471 : wheelUpsilonUpperTerm 100000000 2471 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2472 : wheelUpsilonUpperTerm 100000000 2472 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2473 : wheelUpsilonUpperTerm 100000000 2473 = 100080907 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2473] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2474 : wheelUpsilonUpperTerm 100000000 2474 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2475 : wheelUpsilonUpperTerm 100000000 2475 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2476 : wheelUpsilonUpperTerm 100000000 2476 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2477 : wheelUpsilonUpperTerm 100000000 2477 = 100080776 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2477] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2478 : wheelUpsilonUpperTerm 100000000 2478 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2479 : wheelUpsilonUpperTerm 100000000 2479 = 108754209 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [37,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2480 : wheelUpsilonUpperTerm 100000000 2480 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2481 : wheelUpsilonUpperTerm 100000000 2481 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2482 : wheelUpsilonUpperTerm 100000000 2482 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2483 : wheelUpsilonUpperTerm 100000000 2483 = 117894737 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [13,191] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2484 : wheelUpsilonUpperTerm 100000000 2484 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2485 : wheelUpsilonUpperTerm 100000000 2485 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2486 : wheelUpsilonUpperTerm 100000000 2486 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2487 : wheelUpsilonUpperTerm 100000000 2487 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2488 : wheelUpsilonUpperTerm 100000000 2488 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2489 : wheelUpsilonUpperTerm 100000000 2489 = 112820513 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [19,131] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2490 : wheelUpsilonUpperTerm 100000000 2490 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2491 : wheelUpsilonUpperTerm 100000000 2491 = 108361205 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [47,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2492 : wheelUpsilonUpperTerm 100000000 2492 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2493 : wheelUpsilonUpperTerm 100000000 2493 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2494 : wheelUpsilonUpperTerm 100000000 2494 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2495 : wheelUpsilonUpperTerm 100000000 2495 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2496 : wheelUpsilonUpperTerm 100000000 2496 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 2464 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 2464 1 = 0 := wheelUpsilonUpperBlock_step b0 h2465
    have b2 : wheelUpsilonUpperBlock 100000000 2464 2 = 0 := wheelUpsilonUpperBlock_step b1 h2466
    have b3 : wheelUpsilonUpperBlock 100000000 2464 3 = 100081104 := wheelUpsilonUpperBlock_step b2 h2467
    have b4 : wheelUpsilonUpperBlock 100000000 2464 4 = 100081104 := wheelUpsilonUpperBlock_step b3 h2468
    have b5 : wheelUpsilonUpperBlock 100000000 2464 5 = 100081104 := wheelUpsilonUpperBlock_step b4 h2469
    have b6 : wheelUpsilonUpperBlock 100000000 2464 6 = 100081104 := wheelUpsilonUpperBlock_step b5 h2470
    have b7 : wheelUpsilonUpperBlock 100000000 2464 7 = 100081104 := wheelUpsilonUpperBlock_step b6 h2471
    have b8 : wheelUpsilonUpperBlock 100000000 2464 8 = 100081104 := wheelUpsilonUpperBlock_step b7 h2472
    have b9 : wheelUpsilonUpperBlock 100000000 2464 9 = 200162011 := wheelUpsilonUpperBlock_step b8 h2473
    have b10 : wheelUpsilonUpperBlock 100000000 2464 10 = 200162011 := wheelUpsilonUpperBlock_step b9 h2474
    have b11 : wheelUpsilonUpperBlock 100000000 2464 11 = 200162011 := wheelUpsilonUpperBlock_step b10 h2475
    have b12 : wheelUpsilonUpperBlock 100000000 2464 12 = 200162011 := wheelUpsilonUpperBlock_step b11 h2476
    have b13 : wheelUpsilonUpperBlock 100000000 2464 13 = 300242787 := wheelUpsilonUpperBlock_step b12 h2477
    have b14 : wheelUpsilonUpperBlock 100000000 2464 14 = 300242787 := wheelUpsilonUpperBlock_step b13 h2478
    have b15 : wheelUpsilonUpperBlock 100000000 2464 15 = 408996996 := wheelUpsilonUpperBlock_step b14 h2479
    have b16 : wheelUpsilonUpperBlock 100000000 2464 16 = 408996996 := wheelUpsilonUpperBlock_step b15 h2480
    have b17 : wheelUpsilonUpperBlock 100000000 2464 17 = 408996996 := wheelUpsilonUpperBlock_step b16 h2481
    have b18 : wheelUpsilonUpperBlock 100000000 2464 18 = 408996996 := wheelUpsilonUpperBlock_step b17 h2482
    have b19 : wheelUpsilonUpperBlock 100000000 2464 19 = 526891733 := wheelUpsilonUpperBlock_step b18 h2483
    have b20 : wheelUpsilonUpperBlock 100000000 2464 20 = 526891733 := wheelUpsilonUpperBlock_step b19 h2484
    have b21 : wheelUpsilonUpperBlock 100000000 2464 21 = 526891733 := wheelUpsilonUpperBlock_step b20 h2485
    have b22 : wheelUpsilonUpperBlock 100000000 2464 22 = 526891733 := wheelUpsilonUpperBlock_step b21 h2486
    have b23 : wheelUpsilonUpperBlock 100000000 2464 23 = 526891733 := wheelUpsilonUpperBlock_step b22 h2487
    have b24 : wheelUpsilonUpperBlock 100000000 2464 24 = 526891733 := wheelUpsilonUpperBlock_step b23 h2488
    have b25 : wheelUpsilonUpperBlock 100000000 2464 25 = 639712246 := wheelUpsilonUpperBlock_step b24 h2489
    have b26 : wheelUpsilonUpperBlock 100000000 2464 26 = 639712246 := wheelUpsilonUpperBlock_step b25 h2490
    have b27 : wheelUpsilonUpperBlock 100000000 2464 27 = 748073451 := wheelUpsilonUpperBlock_step b26 h2491
    have b28 : wheelUpsilonUpperBlock 100000000 2464 28 = 748073451 := wheelUpsilonUpperBlock_step b27 h2492
    have b29 : wheelUpsilonUpperBlock 100000000 2464 29 = 748073451 := wheelUpsilonUpperBlock_step b28 h2493
    have b30 : wheelUpsilonUpperBlock 100000000 2464 30 = 748073451 := wheelUpsilonUpperBlock_step b29 h2494
    have b31 : wheelUpsilonUpperBlock 100000000 2464 31 = 748073451 := wheelUpsilonUpperBlock_step b30 h2495
    have b32 : wheelUpsilonUpperBlock 100000000 2464 32 = 748073451 := wheelUpsilonUpperBlock_step b31 h2496
    exact b32
  ·
    have h2497 : wheelUpsilonUpperTerm 100000000 2497 = 121061947 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [11,227] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2498 : wheelUpsilonUpperTerm 100000000 2498 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2499 : wheelUpsilonUpperTerm 100000000 2499 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2500 : wheelUpsilonUpperTerm 100000000 2500 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 2496 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 2496 1 = 121061947 := wheelUpsilonUpperBlock_step b0 h2497
    have b2 : wheelUpsilonUpperBlock 100000000 2496 2 = 121061947 := wheelUpsilonUpperBlock_step b1 h2498
    have b3 : wheelUpsilonUpperBlock 100000000 2496 3 = 121061947 := wheelUpsilonUpperBlock_step b2 h2499
    have b4 : wheelUpsilonUpperBlock 100000000 2496 4 = 121061947 := wheelUpsilonUpperBlock_step b3 h2500
    exact b4

end Subcubic.Wheel210.UpsilonFinite
