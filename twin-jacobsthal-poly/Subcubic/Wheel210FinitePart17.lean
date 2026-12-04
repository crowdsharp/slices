import Subcubic.Wheel210FinitePart16

/-! Generated exact downward-rounded block sums. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
namespace Subcubic.Wheel210.Finite

theorem block_table_17 :
    wheelScaledBlock 100000000 2304 15 = 86617 ∧
    wheelScaledBlock 100000000 2319 49 = 533438 ∧
    wheelScaledBlock 100000000 2368 64 = 645226 ∧
    wheelScaledBlock 100000000 2432 64 = 586138 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    have h2305 : wheelScaledTerm 100000000 2305 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2306 : wheelScaledTerm 100000000 2306 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2307 : wheelScaledTerm 100000000 2307 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2308 : wheelScaledTerm 100000000 2308 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2309 : wheelScaledTerm 100000000 2309 = 43327 := by
      rw [wheelScaledTerm_of_factors _ _ [2309] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2310 : wheelScaledTerm 100000000 2310 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2311 : wheelScaledTerm 100000000 2311 = 43290 := by
      rw [wheelScaledTerm_of_factors _ _ [2311] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2312 : wheelScaledTerm 100000000 2312 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2313 : wheelScaledTerm 100000000 2313 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2314 : wheelScaledTerm 100000000 2314 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2315 : wheelScaledTerm 100000000 2315 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2316 : wheelScaledTerm 100000000 2316 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2317 : wheelScaledTerm 100000000 2317 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2318 : wheelScaledTerm 100000000 2318 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2319 : wheelScaledTerm 100000000 2319 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 2304 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 2304 1 = 0 := wheelScaledBlock_step b0 h2305
    have b2 : wheelScaledBlock 100000000 2304 2 = 0 := wheelScaledBlock_step b1 h2306
    have b3 : wheelScaledBlock 100000000 2304 3 = 0 := wheelScaledBlock_step b2 h2307
    have b4 : wheelScaledBlock 100000000 2304 4 = 0 := wheelScaledBlock_step b3 h2308
    have b5 : wheelScaledBlock 100000000 2304 5 = 43327 := wheelScaledBlock_step b4 h2309
    have b6 : wheelScaledBlock 100000000 2304 6 = 43327 := wheelScaledBlock_step b5 h2310
    have b7 : wheelScaledBlock 100000000 2304 7 = 86617 := wheelScaledBlock_step b6 h2311
    have b8 : wheelScaledBlock 100000000 2304 8 = 86617 := wheelScaledBlock_step b7 h2312
    have b9 : wheelScaledBlock 100000000 2304 9 = 86617 := wheelScaledBlock_step b8 h2313
    have b10 : wheelScaledBlock 100000000 2304 10 = 86617 := wheelScaledBlock_step b9 h2314
    have b11 : wheelScaledBlock 100000000 2304 11 = 86617 := wheelScaledBlock_step b10 h2315
    have b12 : wheelScaledBlock 100000000 2304 12 = 86617 := wheelScaledBlock_step b11 h2316
    have b13 : wheelScaledBlock 100000000 2304 13 = 86617 := wheelScaledBlock_step b12 h2317
    have b14 : wheelScaledBlock 100000000 2304 14 = 86617 := wheelScaledBlock_step b13 h2318
    have b15 : wheelScaledBlock 100000000 2304 15 = 86617 := wheelScaledBlock_step b14 h2319
    exact b15
  ·
    have h2320 : wheelScaledTerm 100000000 2320 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2321 : wheelScaledTerm 100000000 2321 = 47619 := by
      rw [wheelScaledTerm_of_factors _ _ [11,211] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2322 : wheelScaledTerm 100000000 2322 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2323 : wheelScaledTerm 100000000 2323 = 45454 := by
      rw [wheelScaledTerm_of_factors _ _ [23,101] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2324 : wheelScaledTerm 100000000 2324 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2325 : wheelScaledTerm 100000000 2325 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2326 : wheelScaledTerm 100000000 2326 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2327 : wheelScaledTerm 100000000 2327 = 46816 := by
      rw [wheelScaledTerm_of_factors _ _ [13,179] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2328 : wheelScaledTerm 100000000 2328 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2329 : wheelScaledTerm 100000000 2329 = 45955 := by
      rw [wheelScaledTerm_of_factors _ _ [17,137] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2330 : wheelScaledTerm 100000000 2330 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2331 : wheelScaledTerm 100000000 2331 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2332 : wheelScaledTerm 100000000 2332 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2333 : wheelScaledTerm 100000000 2333 = 42881 := by
      rw [wheelScaledTerm_of_factors _ _ [2333] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2334 : wheelScaledTerm 100000000 2334 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2335 : wheelScaledTerm 100000000 2335 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2336 : wheelScaledTerm 100000000 2336 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2337 : wheelScaledTerm 100000000 2337 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2338 : wheelScaledTerm 100000000 2338 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2339 : wheelScaledTerm 100000000 2339 = 42771 := by
      rw [wheelScaledTerm_of_factors _ _ [2339] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2340 : wheelScaledTerm 100000000 2340 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2341 : wheelScaledTerm 100000000 2341 = 42735 := by
      rw [wheelScaledTerm_of_factors _ _ [2341] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2342 : wheelScaledTerm 100000000 2342 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2343 : wheelScaledTerm 100000000 2343 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2344 : wheelScaledTerm 100000000 2344 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2345 : wheelScaledTerm 100000000 2345 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2346 : wheelScaledTerm 100000000 2346 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2347 : wheelScaledTerm 100000000 2347 = 42625 := by
      rw [wheelScaledTerm_of_factors _ _ [2347] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2348 : wheelScaledTerm 100000000 2348 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2349 : wheelScaledTerm 100000000 2349 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2350 : wheelScaledTerm 100000000 2350 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2351 : wheelScaledTerm 100000000 2351 = 42553 := by
      rw [wheelScaledTerm_of_factors _ _ [2351] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2352 : wheelScaledTerm 100000000 2352 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2353 : wheelScaledTerm 100000000 2353 = 46296 := by
      rw [wheelScaledTerm_of_factors _ _ [13,181] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2354 : wheelScaledTerm 100000000 2354 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2355 : wheelScaledTerm 100000000 2355 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2356 : wheelScaledTerm 100000000 2356 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2357 : wheelScaledTerm 100000000 2357 = 42444 := by
      rw [wheelScaledTerm_of_factors _ _ [2357] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2358 : wheelScaledTerm 100000000 2358 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2359 : wheelScaledTerm 100000000 2359 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2360 : wheelScaledTerm 100000000 2360 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2361 : wheelScaledTerm 100000000 2361 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2362 : wheelScaledTerm 100000000 2362 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2363 : wheelScaledTerm 100000000 2363 = 45289 := by
      rw [wheelScaledTerm_of_factors _ _ [17,139] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2364 : wheelScaledTerm 100000000 2364 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2365 : wheelScaledTerm 100000000 2365 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2366 : wheelScaledTerm 100000000 2366 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2367 : wheelScaledTerm 100000000 2367 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2368 : wheelScaledTerm 100000000 2368 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 2319 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 2319 1 = 0 := wheelScaledBlock_step b0 h2320
    have b2 : wheelScaledBlock 100000000 2319 2 = 47619 := wheelScaledBlock_step b1 h2321
    have b3 : wheelScaledBlock 100000000 2319 3 = 47619 := wheelScaledBlock_step b2 h2322
    have b4 : wheelScaledBlock 100000000 2319 4 = 93073 := wheelScaledBlock_step b3 h2323
    have b5 : wheelScaledBlock 100000000 2319 5 = 93073 := wheelScaledBlock_step b4 h2324
    have b6 : wheelScaledBlock 100000000 2319 6 = 93073 := wheelScaledBlock_step b5 h2325
    have b7 : wheelScaledBlock 100000000 2319 7 = 93073 := wheelScaledBlock_step b6 h2326
    have b8 : wheelScaledBlock 100000000 2319 8 = 139889 := wheelScaledBlock_step b7 h2327
    have b9 : wheelScaledBlock 100000000 2319 9 = 139889 := wheelScaledBlock_step b8 h2328
    have b10 : wheelScaledBlock 100000000 2319 10 = 185844 := wheelScaledBlock_step b9 h2329
    have b11 : wheelScaledBlock 100000000 2319 11 = 185844 := wheelScaledBlock_step b10 h2330
    have b12 : wheelScaledBlock 100000000 2319 12 = 185844 := wheelScaledBlock_step b11 h2331
    have b13 : wheelScaledBlock 100000000 2319 13 = 185844 := wheelScaledBlock_step b12 h2332
    have b14 : wheelScaledBlock 100000000 2319 14 = 228725 := wheelScaledBlock_step b13 h2333
    have b15 : wheelScaledBlock 100000000 2319 15 = 228725 := wheelScaledBlock_step b14 h2334
    have b16 : wheelScaledBlock 100000000 2319 16 = 228725 := wheelScaledBlock_step b15 h2335
    have b17 : wheelScaledBlock 100000000 2319 17 = 228725 := wheelScaledBlock_step b16 h2336
    have b18 : wheelScaledBlock 100000000 2319 18 = 228725 := wheelScaledBlock_step b17 h2337
    have b19 : wheelScaledBlock 100000000 2319 19 = 228725 := wheelScaledBlock_step b18 h2338
    have b20 : wheelScaledBlock 100000000 2319 20 = 271496 := wheelScaledBlock_step b19 h2339
    have b21 : wheelScaledBlock 100000000 2319 21 = 271496 := wheelScaledBlock_step b20 h2340
    have b22 : wheelScaledBlock 100000000 2319 22 = 314231 := wheelScaledBlock_step b21 h2341
    have b23 : wheelScaledBlock 100000000 2319 23 = 314231 := wheelScaledBlock_step b22 h2342
    have b24 : wheelScaledBlock 100000000 2319 24 = 314231 := wheelScaledBlock_step b23 h2343
    have b25 : wheelScaledBlock 100000000 2319 25 = 314231 := wheelScaledBlock_step b24 h2344
    have b26 : wheelScaledBlock 100000000 2319 26 = 314231 := wheelScaledBlock_step b25 h2345
    have b27 : wheelScaledBlock 100000000 2319 27 = 314231 := wheelScaledBlock_step b26 h2346
    have b28 : wheelScaledBlock 100000000 2319 28 = 356856 := wheelScaledBlock_step b27 h2347
    have b29 : wheelScaledBlock 100000000 2319 29 = 356856 := wheelScaledBlock_step b28 h2348
    have b30 : wheelScaledBlock 100000000 2319 30 = 356856 := wheelScaledBlock_step b29 h2349
    have b31 : wheelScaledBlock 100000000 2319 31 = 356856 := wheelScaledBlock_step b30 h2350
    have b32 : wheelScaledBlock 100000000 2319 32 = 399409 := wheelScaledBlock_step b31 h2351
    have b33 : wheelScaledBlock 100000000 2319 33 = 399409 := wheelScaledBlock_step b32 h2352
    have b34 : wheelScaledBlock 100000000 2319 34 = 445705 := wheelScaledBlock_step b33 h2353
    have b35 : wheelScaledBlock 100000000 2319 35 = 445705 := wheelScaledBlock_step b34 h2354
    have b36 : wheelScaledBlock 100000000 2319 36 = 445705 := wheelScaledBlock_step b35 h2355
    have b37 : wheelScaledBlock 100000000 2319 37 = 445705 := wheelScaledBlock_step b36 h2356
    have b38 : wheelScaledBlock 100000000 2319 38 = 488149 := wheelScaledBlock_step b37 h2357
    have b39 : wheelScaledBlock 100000000 2319 39 = 488149 := wheelScaledBlock_step b38 h2358
    have b40 : wheelScaledBlock 100000000 2319 40 = 488149 := wheelScaledBlock_step b39 h2359
    have b41 : wheelScaledBlock 100000000 2319 41 = 488149 := wheelScaledBlock_step b40 h2360
    have b42 : wheelScaledBlock 100000000 2319 42 = 488149 := wheelScaledBlock_step b41 h2361
    have b43 : wheelScaledBlock 100000000 2319 43 = 488149 := wheelScaledBlock_step b42 h2362
    have b44 : wheelScaledBlock 100000000 2319 44 = 533438 := wheelScaledBlock_step b43 h2363
    have b45 : wheelScaledBlock 100000000 2319 45 = 533438 := wheelScaledBlock_step b44 h2364
    have b46 : wheelScaledBlock 100000000 2319 46 = 533438 := wheelScaledBlock_step b45 h2365
    have b47 : wheelScaledBlock 100000000 2319 47 = 533438 := wheelScaledBlock_step b46 h2366
    have b48 : wheelScaledBlock 100000000 2319 48 = 533438 := wheelScaledBlock_step b47 h2367
    have b49 : wheelScaledBlock 100000000 2319 49 = 533438 := wheelScaledBlock_step b48 h2368
    exact b49
  ·
    have h2369 : wheelScaledTerm 100000000 2369 = 44563 := by
      rw [wheelScaledTerm_of_factors _ _ [23,103] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2370 : wheelScaledTerm 100000000 2370 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2371 : wheelScaledTerm 100000000 2371 = 42194 := by
      rw [wheelScaledTerm_of_factors _ _ [2371] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2372 : wheelScaledTerm 100000000 2372 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2373 : wheelScaledTerm 100000000 2373 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2374 : wheelScaledTerm 100000000 2374 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2375 : wheelScaledTerm 100000000 2375 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2376 : wheelScaledTerm 100000000 2376 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2377 : wheelScaledTerm 100000000 2377 = 42087 := by
      rw [wheelScaledTerm_of_factors _ _ [2377] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2378 : wheelScaledTerm 100000000 2378 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2379 : wheelScaledTerm 100000000 2379 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2380 : wheelScaledTerm 100000000 2380 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2381 : wheelScaledTerm 100000000 2381 = 42016 := by
      rw [wheelScaledTerm_of_factors _ _ [2381] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2382 : wheelScaledTerm 100000000 2382 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2383 : wheelScaledTerm 100000000 2383 = 41981 := by
      rw [wheelScaledTerm_of_factors _ _ [2383] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2384 : wheelScaledTerm 100000000 2384 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2385 : wheelScaledTerm 100000000 2385 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2386 : wheelScaledTerm 100000000 2386 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2387 : wheelScaledTerm 100000000 2387 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2388 : wheelScaledTerm 100000000 2388 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2389 : wheelScaledTerm 100000000 2389 = 41876 := by
      rw [wheelScaledTerm_of_factors _ _ [2389] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2390 : wheelScaledTerm 100000000 2390 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2391 : wheelScaledTerm 100000000 2391 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2392 : wheelScaledTerm 100000000 2392 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2393 : wheelScaledTerm 100000000 2393 = 41806 := by
      rw [wheelScaledTerm_of_factors _ _ [2393] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2394 : wheelScaledTerm 100000000 2394 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2395 : wheelScaledTerm 100000000 2395 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2396 : wheelScaledTerm 100000000 2396 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2397 : wheelScaledTerm 100000000 2397 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2398 : wheelScaledTerm 100000000 2398 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2399 : wheelScaledTerm 100000000 2399 = 41701 := by
      rw [wheelScaledTerm_of_factors _ _ [2399] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2400 : wheelScaledTerm 100000000 2400 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2401 : wheelScaledTerm 100000000 2401 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2402 : wheelScaledTerm 100000000 2402 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2403 : wheelScaledTerm 100000000 2403 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2404 : wheelScaledTerm 100000000 2404 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2405 : wheelScaledTerm 100000000 2405 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2406 : wheelScaledTerm 100000000 2406 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2407 : wheelScaledTerm 100000000 2407 = 43554 := by
      rw [wheelScaledTerm_of_factors _ _ [29,83] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2408 : wheelScaledTerm 100000000 2408 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2409 : wheelScaledTerm 100000000 2409 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2410 : wheelScaledTerm 100000000 2410 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2411 : wheelScaledTerm 100000000 2411 = 41493 := by
      rw [wheelScaledTerm_of_factors _ _ [2411] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2412 : wheelScaledTerm 100000000 2412 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2413 : wheelScaledTerm 100000000 2413 = 44091 := by
      rw [wheelScaledTerm_of_factors _ _ [19,127] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2414 : wheelScaledTerm 100000000 2414 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2415 : wheelScaledTerm 100000000 2415 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2416 : wheelScaledTerm 100000000 2416 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2417 : wheelScaledTerm 100000000 2417 = 41390 := by
      rw [wheelScaledTerm_of_factors _ _ [2417] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2418 : wheelScaledTerm 100000000 2418 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2419 : wheelScaledTerm 100000000 2419 = 43103 := by
      rw [wheelScaledTerm_of_factors _ _ [41,59] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2420 : wheelScaledTerm 100000000 2420 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2421 : wheelScaledTerm 100000000 2421 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2422 : wheelScaledTerm 100000000 2422 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2423 : wheelScaledTerm 100000000 2423 = 41288 := by
      rw [wheelScaledTerm_of_factors _ _ [2423] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2424 : wheelScaledTerm 100000000 2424 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2425 : wheelScaledTerm 100000000 2425 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2426 : wheelScaledTerm 100000000 2426 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2427 : wheelScaledTerm 100000000 2427 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2428 : wheelScaledTerm 100000000 2428 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2429 : wheelScaledTerm 100000000 2429 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2430 : wheelScaledTerm 100000000 2430 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2431 : wheelScaledTerm 100000000 2431 = 52083 := by
      rw [wheelScaledTerm_of_factors _ _ [11,13,17] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2432 : wheelScaledTerm 100000000 2432 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 2368 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 2368 1 = 44563 := wheelScaledBlock_step b0 h2369
    have b2 : wheelScaledBlock 100000000 2368 2 = 44563 := wheelScaledBlock_step b1 h2370
    have b3 : wheelScaledBlock 100000000 2368 3 = 86757 := wheelScaledBlock_step b2 h2371
    have b4 : wheelScaledBlock 100000000 2368 4 = 86757 := wheelScaledBlock_step b3 h2372
    have b5 : wheelScaledBlock 100000000 2368 5 = 86757 := wheelScaledBlock_step b4 h2373
    have b6 : wheelScaledBlock 100000000 2368 6 = 86757 := wheelScaledBlock_step b5 h2374
    have b7 : wheelScaledBlock 100000000 2368 7 = 86757 := wheelScaledBlock_step b6 h2375
    have b8 : wheelScaledBlock 100000000 2368 8 = 86757 := wheelScaledBlock_step b7 h2376
    have b9 : wheelScaledBlock 100000000 2368 9 = 128844 := wheelScaledBlock_step b8 h2377
    have b10 : wheelScaledBlock 100000000 2368 10 = 128844 := wheelScaledBlock_step b9 h2378
    have b11 : wheelScaledBlock 100000000 2368 11 = 128844 := wheelScaledBlock_step b10 h2379
    have b12 : wheelScaledBlock 100000000 2368 12 = 128844 := wheelScaledBlock_step b11 h2380
    have b13 : wheelScaledBlock 100000000 2368 13 = 170860 := wheelScaledBlock_step b12 h2381
    have b14 : wheelScaledBlock 100000000 2368 14 = 170860 := wheelScaledBlock_step b13 h2382
    have b15 : wheelScaledBlock 100000000 2368 15 = 212841 := wheelScaledBlock_step b14 h2383
    have b16 : wheelScaledBlock 100000000 2368 16 = 212841 := wheelScaledBlock_step b15 h2384
    have b17 : wheelScaledBlock 100000000 2368 17 = 212841 := wheelScaledBlock_step b16 h2385
    have b18 : wheelScaledBlock 100000000 2368 18 = 212841 := wheelScaledBlock_step b17 h2386
    have b19 : wheelScaledBlock 100000000 2368 19 = 212841 := wheelScaledBlock_step b18 h2387
    have b20 : wheelScaledBlock 100000000 2368 20 = 212841 := wheelScaledBlock_step b19 h2388
    have b21 : wheelScaledBlock 100000000 2368 21 = 254717 := wheelScaledBlock_step b20 h2389
    have b22 : wheelScaledBlock 100000000 2368 22 = 254717 := wheelScaledBlock_step b21 h2390
    have b23 : wheelScaledBlock 100000000 2368 23 = 254717 := wheelScaledBlock_step b22 h2391
    have b24 : wheelScaledBlock 100000000 2368 24 = 254717 := wheelScaledBlock_step b23 h2392
    have b25 : wheelScaledBlock 100000000 2368 25 = 296523 := wheelScaledBlock_step b24 h2393
    have b26 : wheelScaledBlock 100000000 2368 26 = 296523 := wheelScaledBlock_step b25 h2394
    have b27 : wheelScaledBlock 100000000 2368 27 = 296523 := wheelScaledBlock_step b26 h2395
    have b28 : wheelScaledBlock 100000000 2368 28 = 296523 := wheelScaledBlock_step b27 h2396
    have b29 : wheelScaledBlock 100000000 2368 29 = 296523 := wheelScaledBlock_step b28 h2397
    have b30 : wheelScaledBlock 100000000 2368 30 = 296523 := wheelScaledBlock_step b29 h2398
    have b31 : wheelScaledBlock 100000000 2368 31 = 338224 := wheelScaledBlock_step b30 h2399
    have b32 : wheelScaledBlock 100000000 2368 32 = 338224 := wheelScaledBlock_step b31 h2400
    have b33 : wheelScaledBlock 100000000 2368 33 = 338224 := wheelScaledBlock_step b32 h2401
    have b34 : wheelScaledBlock 100000000 2368 34 = 338224 := wheelScaledBlock_step b33 h2402
    have b35 : wheelScaledBlock 100000000 2368 35 = 338224 := wheelScaledBlock_step b34 h2403
    have b36 : wheelScaledBlock 100000000 2368 36 = 338224 := wheelScaledBlock_step b35 h2404
    have b37 : wheelScaledBlock 100000000 2368 37 = 338224 := wheelScaledBlock_step b36 h2405
    have b38 : wheelScaledBlock 100000000 2368 38 = 338224 := wheelScaledBlock_step b37 h2406
    have b39 : wheelScaledBlock 100000000 2368 39 = 381778 := wheelScaledBlock_step b38 h2407
    have b40 : wheelScaledBlock 100000000 2368 40 = 381778 := wheelScaledBlock_step b39 h2408
    have b41 : wheelScaledBlock 100000000 2368 41 = 381778 := wheelScaledBlock_step b40 h2409
    have b42 : wheelScaledBlock 100000000 2368 42 = 381778 := wheelScaledBlock_step b41 h2410
    have b43 : wheelScaledBlock 100000000 2368 43 = 423271 := wheelScaledBlock_step b42 h2411
    have b44 : wheelScaledBlock 100000000 2368 44 = 423271 := wheelScaledBlock_step b43 h2412
    have b45 : wheelScaledBlock 100000000 2368 45 = 467362 := wheelScaledBlock_step b44 h2413
    have b46 : wheelScaledBlock 100000000 2368 46 = 467362 := wheelScaledBlock_step b45 h2414
    have b47 : wheelScaledBlock 100000000 2368 47 = 467362 := wheelScaledBlock_step b46 h2415
    have b48 : wheelScaledBlock 100000000 2368 48 = 467362 := wheelScaledBlock_step b47 h2416
    have b49 : wheelScaledBlock 100000000 2368 49 = 508752 := wheelScaledBlock_step b48 h2417
    have b50 : wheelScaledBlock 100000000 2368 50 = 508752 := wheelScaledBlock_step b49 h2418
    have b51 : wheelScaledBlock 100000000 2368 51 = 551855 := wheelScaledBlock_step b50 h2419
    have b52 : wheelScaledBlock 100000000 2368 52 = 551855 := wheelScaledBlock_step b51 h2420
    have b53 : wheelScaledBlock 100000000 2368 53 = 551855 := wheelScaledBlock_step b52 h2421
    have b54 : wheelScaledBlock 100000000 2368 54 = 551855 := wheelScaledBlock_step b53 h2422
    have b55 : wheelScaledBlock 100000000 2368 55 = 593143 := wheelScaledBlock_step b54 h2423
    have b56 : wheelScaledBlock 100000000 2368 56 = 593143 := wheelScaledBlock_step b55 h2424
    have b57 : wheelScaledBlock 100000000 2368 57 = 593143 := wheelScaledBlock_step b56 h2425
    have b58 : wheelScaledBlock 100000000 2368 58 = 593143 := wheelScaledBlock_step b57 h2426
    have b59 : wheelScaledBlock 100000000 2368 59 = 593143 := wheelScaledBlock_step b58 h2427
    have b60 : wheelScaledBlock 100000000 2368 60 = 593143 := wheelScaledBlock_step b59 h2428
    have b61 : wheelScaledBlock 100000000 2368 61 = 593143 := wheelScaledBlock_step b60 h2429
    have b62 : wheelScaledBlock 100000000 2368 62 = 593143 := wheelScaledBlock_step b61 h2430
    have b63 : wheelScaledBlock 100000000 2368 63 = 645226 := wheelScaledBlock_step b62 h2431
    have b64 : wheelScaledBlock 100000000 2368 64 = 645226 := wheelScaledBlock_step b63 h2432
    exact b64
  ·
    have h2433 : wheelScaledTerm 100000000 2433 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2434 : wheelScaledTerm 100000000 2434 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2435 : wheelScaledTerm 100000000 2435 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2436 : wheelScaledTerm 100000000 2436 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2437 : wheelScaledTerm 100000000 2437 = 41050 := by
      rw [wheelScaledTerm_of_factors _ _ [2437] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2438 : wheelScaledTerm 100000000 2438 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2439 : wheelScaledTerm 100000000 2439 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2440 : wheelScaledTerm 100000000 2440 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2441 : wheelScaledTerm 100000000 2441 = 40983 := by
      rw [wheelScaledTerm_of_factors _ _ [2441] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2442 : wheelScaledTerm 100000000 2442 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2443 : wheelScaledTerm 100000000 2443 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2444 : wheelScaledTerm 100000000 2444 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2445 : wheelScaledTerm 100000000 2445 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2446 : wheelScaledTerm 100000000 2446 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2447 : wheelScaledTerm 100000000 2447 = 40883 := by
      rw [wheelScaledTerm_of_factors _ _ [2447] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2448 : wheelScaledTerm 100000000 2448 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2449 : wheelScaledTerm 100000000 2449 = 42735 := by
      rw [wheelScaledTerm_of_factors _ _ [31,79] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2450 : wheelScaledTerm 100000000 2450 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2451 : wheelScaledTerm 100000000 2451 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2452 : wheelScaledTerm 100000000 2452 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2453 : wheelScaledTerm 100000000 2453 = 45045 := by
      rw [wheelScaledTerm_of_factors _ _ [11,223] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2454 : wheelScaledTerm 100000000 2454 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2455 : wheelScaledTerm 100000000 2455 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2456 : wheelScaledTerm 100000000 2456 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2457 : wheelScaledTerm 100000000 2457 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2458 : wheelScaledTerm 100000000 2458 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2459 : wheelScaledTerm 100000000 2459 = 40683 := by
      rw [wheelScaledTerm_of_factors _ _ [2459] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2460 : wheelScaledTerm 100000000 2460 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2461 : wheelScaledTerm 100000000 2461 = 42881 := by
      rw [wheelScaledTerm_of_factors _ _ [23,107] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2462 : wheelScaledTerm 100000000 2462 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2463 : wheelScaledTerm 100000000 2463 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2464 : wheelScaledTerm 100000000 2464 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2465 : wheelScaledTerm 100000000 2465 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2466 : wheelScaledTerm 100000000 2466 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2467 : wheelScaledTerm 100000000 2467 = 40551 := by
      rw [wheelScaledTerm_of_factors _ _ [2467] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2468 : wheelScaledTerm 100000000 2468 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2469 : wheelScaledTerm 100000000 2469 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2470 : wheelScaledTerm 100000000 2470 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2471 : wheelScaledTerm 100000000 2471 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2472 : wheelScaledTerm 100000000 2472 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2473 : wheelScaledTerm 100000000 2473 = 40453 := by
      rw [wheelScaledTerm_of_factors _ _ [2473] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2474 : wheelScaledTerm 100000000 2474 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2475 : wheelScaledTerm 100000000 2475 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2476 : wheelScaledTerm 100000000 2476 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2477 : wheelScaledTerm 100000000 2477 = 40387 := by
      rw [wheelScaledTerm_of_factors _ _ [2477] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2478 : wheelScaledTerm 100000000 2478 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2479 : wheelScaledTerm 100000000 2479 = 42087 := by
      rw [wheelScaledTerm_of_factors _ _ [37,67] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2480 : wheelScaledTerm 100000000 2480 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2481 : wheelScaledTerm 100000000 2481 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2482 : wheelScaledTerm 100000000 2482 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2483 : wheelScaledTerm 100000000 2483 = 43859 := by
      rw [wheelScaledTerm_of_factors _ _ [13,191] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2484 : wheelScaledTerm 100000000 2484 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2485 : wheelScaledTerm 100000000 2485 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2486 : wheelScaledTerm 100000000 2486 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2487 : wheelScaledTerm 100000000 2487 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2488 : wheelScaledTerm 100000000 2488 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2489 : wheelScaledTerm 100000000 2489 = 42735 := by
      rw [wheelScaledTerm_of_factors _ _ [19,131] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2490 : wheelScaledTerm 100000000 2490 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2491 : wheelScaledTerm 100000000 2491 = 41806 := by
      rw [wheelScaledTerm_of_factors _ _ [47,53] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2492 : wheelScaledTerm 100000000 2492 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2493 : wheelScaledTerm 100000000 2493 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2494 : wheelScaledTerm 100000000 2494 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2495 : wheelScaledTerm 100000000 2495 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2496 : wheelScaledTerm 100000000 2496 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 2432 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 2432 1 = 0 := wheelScaledBlock_step b0 h2433
    have b2 : wheelScaledBlock 100000000 2432 2 = 0 := wheelScaledBlock_step b1 h2434
    have b3 : wheelScaledBlock 100000000 2432 3 = 0 := wheelScaledBlock_step b2 h2435
    have b4 : wheelScaledBlock 100000000 2432 4 = 0 := wheelScaledBlock_step b3 h2436
    have b5 : wheelScaledBlock 100000000 2432 5 = 41050 := wheelScaledBlock_step b4 h2437
    have b6 : wheelScaledBlock 100000000 2432 6 = 41050 := wheelScaledBlock_step b5 h2438
    have b7 : wheelScaledBlock 100000000 2432 7 = 41050 := wheelScaledBlock_step b6 h2439
    have b8 : wheelScaledBlock 100000000 2432 8 = 41050 := wheelScaledBlock_step b7 h2440
    have b9 : wheelScaledBlock 100000000 2432 9 = 82033 := wheelScaledBlock_step b8 h2441
    have b10 : wheelScaledBlock 100000000 2432 10 = 82033 := wheelScaledBlock_step b9 h2442
    have b11 : wheelScaledBlock 100000000 2432 11 = 82033 := wheelScaledBlock_step b10 h2443
    have b12 : wheelScaledBlock 100000000 2432 12 = 82033 := wheelScaledBlock_step b11 h2444
    have b13 : wheelScaledBlock 100000000 2432 13 = 82033 := wheelScaledBlock_step b12 h2445
    have b14 : wheelScaledBlock 100000000 2432 14 = 82033 := wheelScaledBlock_step b13 h2446
    have b15 : wheelScaledBlock 100000000 2432 15 = 122916 := wheelScaledBlock_step b14 h2447
    have b16 : wheelScaledBlock 100000000 2432 16 = 122916 := wheelScaledBlock_step b15 h2448
    have b17 : wheelScaledBlock 100000000 2432 17 = 165651 := wheelScaledBlock_step b16 h2449
    have b18 : wheelScaledBlock 100000000 2432 18 = 165651 := wheelScaledBlock_step b17 h2450
    have b19 : wheelScaledBlock 100000000 2432 19 = 165651 := wheelScaledBlock_step b18 h2451
    have b20 : wheelScaledBlock 100000000 2432 20 = 165651 := wheelScaledBlock_step b19 h2452
    have b21 : wheelScaledBlock 100000000 2432 21 = 210696 := wheelScaledBlock_step b20 h2453
    have b22 : wheelScaledBlock 100000000 2432 22 = 210696 := wheelScaledBlock_step b21 h2454
    have b23 : wheelScaledBlock 100000000 2432 23 = 210696 := wheelScaledBlock_step b22 h2455
    have b24 : wheelScaledBlock 100000000 2432 24 = 210696 := wheelScaledBlock_step b23 h2456
    have b25 : wheelScaledBlock 100000000 2432 25 = 210696 := wheelScaledBlock_step b24 h2457
    have b26 : wheelScaledBlock 100000000 2432 26 = 210696 := wheelScaledBlock_step b25 h2458
    have b27 : wheelScaledBlock 100000000 2432 27 = 251379 := wheelScaledBlock_step b26 h2459
    have b28 : wheelScaledBlock 100000000 2432 28 = 251379 := wheelScaledBlock_step b27 h2460
    have b29 : wheelScaledBlock 100000000 2432 29 = 294260 := wheelScaledBlock_step b28 h2461
    have b30 : wheelScaledBlock 100000000 2432 30 = 294260 := wheelScaledBlock_step b29 h2462
    have b31 : wheelScaledBlock 100000000 2432 31 = 294260 := wheelScaledBlock_step b30 h2463
    have b32 : wheelScaledBlock 100000000 2432 32 = 294260 := wheelScaledBlock_step b31 h2464
    have b33 : wheelScaledBlock 100000000 2432 33 = 294260 := wheelScaledBlock_step b32 h2465
    have b34 : wheelScaledBlock 100000000 2432 34 = 294260 := wheelScaledBlock_step b33 h2466
    have b35 : wheelScaledBlock 100000000 2432 35 = 334811 := wheelScaledBlock_step b34 h2467
    have b36 : wheelScaledBlock 100000000 2432 36 = 334811 := wheelScaledBlock_step b35 h2468
    have b37 : wheelScaledBlock 100000000 2432 37 = 334811 := wheelScaledBlock_step b36 h2469
    have b38 : wheelScaledBlock 100000000 2432 38 = 334811 := wheelScaledBlock_step b37 h2470
    have b39 : wheelScaledBlock 100000000 2432 39 = 334811 := wheelScaledBlock_step b38 h2471
    have b40 : wheelScaledBlock 100000000 2432 40 = 334811 := wheelScaledBlock_step b39 h2472
    have b41 : wheelScaledBlock 100000000 2432 41 = 375264 := wheelScaledBlock_step b40 h2473
    have b42 : wheelScaledBlock 100000000 2432 42 = 375264 := wheelScaledBlock_step b41 h2474
    have b43 : wheelScaledBlock 100000000 2432 43 = 375264 := wheelScaledBlock_step b42 h2475
    have b44 : wheelScaledBlock 100000000 2432 44 = 375264 := wheelScaledBlock_step b43 h2476
    have b45 : wheelScaledBlock 100000000 2432 45 = 415651 := wheelScaledBlock_step b44 h2477
    have b46 : wheelScaledBlock 100000000 2432 46 = 415651 := wheelScaledBlock_step b45 h2478
    have b47 : wheelScaledBlock 100000000 2432 47 = 457738 := wheelScaledBlock_step b46 h2479
    have b48 : wheelScaledBlock 100000000 2432 48 = 457738 := wheelScaledBlock_step b47 h2480
    have b49 : wheelScaledBlock 100000000 2432 49 = 457738 := wheelScaledBlock_step b48 h2481
    have b50 : wheelScaledBlock 100000000 2432 50 = 457738 := wheelScaledBlock_step b49 h2482
    have b51 : wheelScaledBlock 100000000 2432 51 = 501597 := wheelScaledBlock_step b50 h2483
    have b52 : wheelScaledBlock 100000000 2432 52 = 501597 := wheelScaledBlock_step b51 h2484
    have b53 : wheelScaledBlock 100000000 2432 53 = 501597 := wheelScaledBlock_step b52 h2485
    have b54 : wheelScaledBlock 100000000 2432 54 = 501597 := wheelScaledBlock_step b53 h2486
    have b55 : wheelScaledBlock 100000000 2432 55 = 501597 := wheelScaledBlock_step b54 h2487
    have b56 : wheelScaledBlock 100000000 2432 56 = 501597 := wheelScaledBlock_step b55 h2488
    have b57 : wheelScaledBlock 100000000 2432 57 = 544332 := wheelScaledBlock_step b56 h2489
    have b58 : wheelScaledBlock 100000000 2432 58 = 544332 := wheelScaledBlock_step b57 h2490
    have b59 : wheelScaledBlock 100000000 2432 59 = 586138 := wheelScaledBlock_step b58 h2491
    have b60 : wheelScaledBlock 100000000 2432 60 = 586138 := wheelScaledBlock_step b59 h2492
    have b61 : wheelScaledBlock 100000000 2432 61 = 586138 := wheelScaledBlock_step b60 h2493
    have b62 : wheelScaledBlock 100000000 2432 62 = 586138 := wheelScaledBlock_step b61 h2494
    have b63 : wheelScaledBlock 100000000 2432 63 = 586138 := wheelScaledBlock_step b62 h2495
    have b64 : wheelScaledBlock 100000000 2432 64 = 586138 := wheelScaledBlock_step b63 h2496
    exact b64

end Subcubic.Wheel210.Finite
