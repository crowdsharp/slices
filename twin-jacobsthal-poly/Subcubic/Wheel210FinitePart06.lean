import Subcubic.Wheel210FinitePart05

/-! Generated exact downward-rounded block sums. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
namespace Subcubic.Wheel210.Finite

theorem block_table_06 :
    wheelScaledBlock 100000000 320 17 = 947871 ∧
    wheelScaledBlock 100000000 337 47 = 2839115 ∧
    wheelScaledBlock 100000000 384 4 = 0 ∧
    wheelScaledBlock 100000000 388 46 = 2786366 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    have h321 : wheelScaledTerm 100000000 321 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h322 : wheelScaledTerm 100000000 322 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h323 : wheelScaledTerm 100000000 323 = 347222 := by
      rw [wheelScaledTerm_of_factors _ _ [17,19] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h324 : wheelScaledTerm 100000000 324 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h325 : wheelScaledTerm 100000000 325 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h326 : wheelScaledTerm 100000000 326 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h327 : wheelScaledTerm 100000000 327 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h328 : wheelScaledTerm 100000000 328 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h329 : wheelScaledTerm 100000000 329 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h330 : wheelScaledTerm 100000000 330 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h331 : wheelScaledTerm 100000000 331 = 303030 := by
      rw [wheelScaledTerm_of_factors _ _ [331] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h332 : wheelScaledTerm 100000000 332 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h333 : wheelScaledTerm 100000000 333 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h334 : wheelScaledTerm 100000000 334 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h335 : wheelScaledTerm 100000000 335 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h336 : wheelScaledTerm 100000000 336 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h337 : wheelScaledTerm 100000000 337 = 297619 := by
      rw [wheelScaledTerm_of_factors _ _ [337] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have b0 : wheelScaledBlock 100000000 320 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 320 1 = 0 := wheelScaledBlock_step b0 h321
    have b2 : wheelScaledBlock 100000000 320 2 = 0 := wheelScaledBlock_step b1 h322
    have b3 : wheelScaledBlock 100000000 320 3 = 347222 := wheelScaledBlock_step b2 h323
    have b4 : wheelScaledBlock 100000000 320 4 = 347222 := wheelScaledBlock_step b3 h324
    have b5 : wheelScaledBlock 100000000 320 5 = 347222 := wheelScaledBlock_step b4 h325
    have b6 : wheelScaledBlock 100000000 320 6 = 347222 := wheelScaledBlock_step b5 h326
    have b7 : wheelScaledBlock 100000000 320 7 = 347222 := wheelScaledBlock_step b6 h327
    have b8 : wheelScaledBlock 100000000 320 8 = 347222 := wheelScaledBlock_step b7 h328
    have b9 : wheelScaledBlock 100000000 320 9 = 347222 := wheelScaledBlock_step b8 h329
    have b10 : wheelScaledBlock 100000000 320 10 = 347222 := wheelScaledBlock_step b9 h330
    have b11 : wheelScaledBlock 100000000 320 11 = 650252 := wheelScaledBlock_step b10 h331
    have b12 : wheelScaledBlock 100000000 320 12 = 650252 := wheelScaledBlock_step b11 h332
    have b13 : wheelScaledBlock 100000000 320 13 = 650252 := wheelScaledBlock_step b12 h333
    have b14 : wheelScaledBlock 100000000 320 14 = 650252 := wheelScaledBlock_step b13 h334
    have b15 : wheelScaledBlock 100000000 320 15 = 650252 := wheelScaledBlock_step b14 h335
    have b16 : wheelScaledBlock 100000000 320 16 = 650252 := wheelScaledBlock_step b15 h336
    have b17 : wheelScaledBlock 100000000 320 17 = 947871 := wheelScaledBlock_step b16 h337
    exact b17
  ·
    have h338 : wheelScaledTerm 100000000 338 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h339 : wheelScaledTerm 100000000 339 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h340 : wheelScaledTerm 100000000 340 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h341 : wheelScaledTerm 100000000 341 = 333333 := by
      rw [wheelScaledTerm_of_factors _ _ [11,31] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h342 : wheelScaledTerm 100000000 342 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h343 : wheelScaledTerm 100000000 343 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h344 : wheelScaledTerm 100000000 344 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h345 : wheelScaledTerm 100000000 345 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h346 : wheelScaledTerm 100000000 346 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h347 : wheelScaledTerm 100000000 347 = 289017 := by
      rw [wheelScaledTerm_of_factors _ _ [347] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h348 : wheelScaledTerm 100000000 348 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h349 : wheelScaledTerm 100000000 349 = 287356 := by
      rw [wheelScaledTerm_of_factors _ _ [349] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h350 : wheelScaledTerm 100000000 350 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h351 : wheelScaledTerm 100000000 351 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h352 : wheelScaledTerm 100000000 352 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h353 : wheelScaledTerm 100000000 353 = 284090 := by
      rw [wheelScaledTerm_of_factors _ _ [353] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h354 : wheelScaledTerm 100000000 354 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h355 : wheelScaledTerm 100000000 355 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h356 : wheelScaledTerm 100000000 356 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h357 : wheelScaledTerm 100000000 357 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h358 : wheelScaledTerm 100000000 358 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h359 : wheelScaledTerm 100000000 359 = 279329 := by
      rw [wheelScaledTerm_of_factors _ _ [359] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h360 : wheelScaledTerm 100000000 360 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h361 : wheelScaledTerm 100000000 361 = 0 := by
      rw [wheelScaledTerm_of_factors _ _ [19,19] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h362 : wheelScaledTerm 100000000 362 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h363 : wheelScaledTerm 100000000 363 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h364 : wheelScaledTerm 100000000 364 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h365 : wheelScaledTerm 100000000 365 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h366 : wheelScaledTerm 100000000 366 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h367 : wheelScaledTerm 100000000 367 = 273224 := by
      rw [wheelScaledTerm_of_factors _ _ [367] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h368 : wheelScaledTerm 100000000 368 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h369 : wheelScaledTerm 100000000 369 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h370 : wheelScaledTerm 100000000 370 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h371 : wheelScaledTerm 100000000 371 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h372 : wheelScaledTerm 100000000 372 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h373 : wheelScaledTerm 100000000 373 = 268817 := by
      rw [wheelScaledTerm_of_factors _ _ [373] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h374 : wheelScaledTerm 100000000 374 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h375 : wheelScaledTerm 100000000 375 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h376 : wheelScaledTerm 100000000 376 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h377 : wheelScaledTerm 100000000 377 = 297619 := by
      rw [wheelScaledTerm_of_factors _ _ [13,29] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h378 : wheelScaledTerm 100000000 378 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h379 : wheelScaledTerm 100000000 379 = 264550 := by
      rw [wheelScaledTerm_of_factors _ _ [379] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h380 : wheelScaledTerm 100000000 380 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h381 : wheelScaledTerm 100000000 381 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h382 : wheelScaledTerm 100000000 382 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h383 : wheelScaledTerm 100000000 383 = 261780 := by
      rw [wheelScaledTerm_of_factors _ _ [383] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h384 : wheelScaledTerm 100000000 384 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 337 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 337 1 = 0 := wheelScaledBlock_step b0 h338
    have b2 : wheelScaledBlock 100000000 337 2 = 0 := wheelScaledBlock_step b1 h339
    have b3 : wheelScaledBlock 100000000 337 3 = 0 := wheelScaledBlock_step b2 h340
    have b4 : wheelScaledBlock 100000000 337 4 = 333333 := wheelScaledBlock_step b3 h341
    have b5 : wheelScaledBlock 100000000 337 5 = 333333 := wheelScaledBlock_step b4 h342
    have b6 : wheelScaledBlock 100000000 337 6 = 333333 := wheelScaledBlock_step b5 h343
    have b7 : wheelScaledBlock 100000000 337 7 = 333333 := wheelScaledBlock_step b6 h344
    have b8 : wheelScaledBlock 100000000 337 8 = 333333 := wheelScaledBlock_step b7 h345
    have b9 : wheelScaledBlock 100000000 337 9 = 333333 := wheelScaledBlock_step b8 h346
    have b10 : wheelScaledBlock 100000000 337 10 = 622350 := wheelScaledBlock_step b9 h347
    have b11 : wheelScaledBlock 100000000 337 11 = 622350 := wheelScaledBlock_step b10 h348
    have b12 : wheelScaledBlock 100000000 337 12 = 909706 := wheelScaledBlock_step b11 h349
    have b13 : wheelScaledBlock 100000000 337 13 = 909706 := wheelScaledBlock_step b12 h350
    have b14 : wheelScaledBlock 100000000 337 14 = 909706 := wheelScaledBlock_step b13 h351
    have b15 : wheelScaledBlock 100000000 337 15 = 909706 := wheelScaledBlock_step b14 h352
    have b16 : wheelScaledBlock 100000000 337 16 = 1193796 := wheelScaledBlock_step b15 h353
    have b17 : wheelScaledBlock 100000000 337 17 = 1193796 := wheelScaledBlock_step b16 h354
    have b18 : wheelScaledBlock 100000000 337 18 = 1193796 := wheelScaledBlock_step b17 h355
    have b19 : wheelScaledBlock 100000000 337 19 = 1193796 := wheelScaledBlock_step b18 h356
    have b20 : wheelScaledBlock 100000000 337 20 = 1193796 := wheelScaledBlock_step b19 h357
    have b21 : wheelScaledBlock 100000000 337 21 = 1193796 := wheelScaledBlock_step b20 h358
    have b22 : wheelScaledBlock 100000000 337 22 = 1473125 := wheelScaledBlock_step b21 h359
    have b23 : wheelScaledBlock 100000000 337 23 = 1473125 := wheelScaledBlock_step b22 h360
    have b24 : wheelScaledBlock 100000000 337 24 = 1473125 := wheelScaledBlock_step b23 h361
    have b25 : wheelScaledBlock 100000000 337 25 = 1473125 := wheelScaledBlock_step b24 h362
    have b26 : wheelScaledBlock 100000000 337 26 = 1473125 := wheelScaledBlock_step b25 h363
    have b27 : wheelScaledBlock 100000000 337 27 = 1473125 := wheelScaledBlock_step b26 h364
    have b28 : wheelScaledBlock 100000000 337 28 = 1473125 := wheelScaledBlock_step b27 h365
    have b29 : wheelScaledBlock 100000000 337 29 = 1473125 := wheelScaledBlock_step b28 h366
    have b30 : wheelScaledBlock 100000000 337 30 = 1746349 := wheelScaledBlock_step b29 h367
    have b31 : wheelScaledBlock 100000000 337 31 = 1746349 := wheelScaledBlock_step b30 h368
    have b32 : wheelScaledBlock 100000000 337 32 = 1746349 := wheelScaledBlock_step b31 h369
    have b33 : wheelScaledBlock 100000000 337 33 = 1746349 := wheelScaledBlock_step b32 h370
    have b34 : wheelScaledBlock 100000000 337 34 = 1746349 := wheelScaledBlock_step b33 h371
    have b35 : wheelScaledBlock 100000000 337 35 = 1746349 := wheelScaledBlock_step b34 h372
    have b36 : wheelScaledBlock 100000000 337 36 = 2015166 := wheelScaledBlock_step b35 h373
    have b37 : wheelScaledBlock 100000000 337 37 = 2015166 := wheelScaledBlock_step b36 h374
    have b38 : wheelScaledBlock 100000000 337 38 = 2015166 := wheelScaledBlock_step b37 h375
    have b39 : wheelScaledBlock 100000000 337 39 = 2015166 := wheelScaledBlock_step b38 h376
    have b40 : wheelScaledBlock 100000000 337 40 = 2312785 := wheelScaledBlock_step b39 h377
    have b41 : wheelScaledBlock 100000000 337 41 = 2312785 := wheelScaledBlock_step b40 h378
    have b42 : wheelScaledBlock 100000000 337 42 = 2577335 := wheelScaledBlock_step b41 h379
    have b43 : wheelScaledBlock 100000000 337 43 = 2577335 := wheelScaledBlock_step b42 h380
    have b44 : wheelScaledBlock 100000000 337 44 = 2577335 := wheelScaledBlock_step b43 h381
    have b45 : wheelScaledBlock 100000000 337 45 = 2577335 := wheelScaledBlock_step b44 h382
    have b46 : wheelScaledBlock 100000000 337 46 = 2839115 := wheelScaledBlock_step b45 h383
    have b47 : wheelScaledBlock 100000000 337 47 = 2839115 := wheelScaledBlock_step b46 h384
    exact b47
  ·
    have h385 : wheelScaledTerm 100000000 385 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h386 : wheelScaledTerm 100000000 386 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h387 : wheelScaledTerm 100000000 387 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h388 : wheelScaledTerm 100000000 388 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 384 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 384 1 = 0 := wheelScaledBlock_step b0 h385
    have b2 : wheelScaledBlock 100000000 384 2 = 0 := wheelScaledBlock_step b1 h386
    have b3 : wheelScaledBlock 100000000 384 3 = 0 := wheelScaledBlock_step b2 h387
    have b4 : wheelScaledBlock 100000000 384 4 = 0 := wheelScaledBlock_step b3 h388
    exact b4
  ·
    have h389 : wheelScaledTerm 100000000 389 = 257731 := by
      rw [wheelScaledTerm_of_factors _ _ [389] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h390 : wheelScaledTerm 100000000 390 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h391 : wheelScaledTerm 100000000 391 = 284090 := by
      rw [wheelScaledTerm_of_factors _ _ [17,23] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h392 : wheelScaledTerm 100000000 392 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h393 : wheelScaledTerm 100000000 393 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h394 : wheelScaledTerm 100000000 394 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h395 : wheelScaledTerm 100000000 395 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h396 : wheelScaledTerm 100000000 396 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h397 : wheelScaledTerm 100000000 397 = 252525 := by
      rw [wheelScaledTerm_of_factors _ _ [397] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h398 : wheelScaledTerm 100000000 398 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h399 : wheelScaledTerm 100000000 399 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h400 : wheelScaledTerm 100000000 400 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h401 : wheelScaledTerm 100000000 401 = 250000 := by
      rw [wheelScaledTerm_of_factors _ _ [401] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h402 : wheelScaledTerm 100000000 402 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h403 : wheelScaledTerm 100000000 403 = 277777 := by
      rw [wheelScaledTerm_of_factors _ _ [13,31] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h404 : wheelScaledTerm 100000000 404 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h405 : wheelScaledTerm 100000000 405 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h406 : wheelScaledTerm 100000000 406 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h407 : wheelScaledTerm 100000000 407 = 277777 := by
      rw [wheelScaledTerm_of_factors _ _ [11,37] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h408 : wheelScaledTerm 100000000 408 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h409 : wheelScaledTerm 100000000 409 = 245098 := by
      rw [wheelScaledTerm_of_factors _ _ [409] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h410 : wheelScaledTerm 100000000 410 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h411 : wheelScaledTerm 100000000 411 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h412 : wheelScaledTerm 100000000 412 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h413 : wheelScaledTerm 100000000 413 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h414 : wheelScaledTerm 100000000 414 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h415 : wheelScaledTerm 100000000 415 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h416 : wheelScaledTerm 100000000 416 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h417 : wheelScaledTerm 100000000 417 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h418 : wheelScaledTerm 100000000 418 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h419 : wheelScaledTerm 100000000 419 = 239234 := by
      rw [wheelScaledTerm_of_factors _ _ [419] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h420 : wheelScaledTerm 100000000 420 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h421 : wheelScaledTerm 100000000 421 = 238095 := by
      rw [wheelScaledTerm_of_factors _ _ [421] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h422 : wheelScaledTerm 100000000 422 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h423 : wheelScaledTerm 100000000 423 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h424 : wheelScaledTerm 100000000 424 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h425 : wheelScaledTerm 100000000 425 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h426 : wheelScaledTerm 100000000 426 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h427 : wheelScaledTerm 100000000 427 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h428 : wheelScaledTerm 100000000 428 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h429 : wheelScaledTerm 100000000 429 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h430 : wheelScaledTerm 100000000 430 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h431 : wheelScaledTerm 100000000 431 = 232558 := by
      rw [wheelScaledTerm_of_factors _ _ [431] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h432 : wheelScaledTerm 100000000 432 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h433 : wheelScaledTerm 100000000 433 = 231481 := by
      rw [wheelScaledTerm_of_factors _ _ [433] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h434 : wheelScaledTerm 100000000 434 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 388 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 388 1 = 257731 := wheelScaledBlock_step b0 h389
    have b2 : wheelScaledBlock 100000000 388 2 = 257731 := wheelScaledBlock_step b1 h390
    have b3 : wheelScaledBlock 100000000 388 3 = 541821 := wheelScaledBlock_step b2 h391
    have b4 : wheelScaledBlock 100000000 388 4 = 541821 := wheelScaledBlock_step b3 h392
    have b5 : wheelScaledBlock 100000000 388 5 = 541821 := wheelScaledBlock_step b4 h393
    have b6 : wheelScaledBlock 100000000 388 6 = 541821 := wheelScaledBlock_step b5 h394
    have b7 : wheelScaledBlock 100000000 388 7 = 541821 := wheelScaledBlock_step b6 h395
    have b8 : wheelScaledBlock 100000000 388 8 = 541821 := wheelScaledBlock_step b7 h396
    have b9 : wheelScaledBlock 100000000 388 9 = 794346 := wheelScaledBlock_step b8 h397
    have b10 : wheelScaledBlock 100000000 388 10 = 794346 := wheelScaledBlock_step b9 h398
    have b11 : wheelScaledBlock 100000000 388 11 = 794346 := wheelScaledBlock_step b10 h399
    have b12 : wheelScaledBlock 100000000 388 12 = 794346 := wheelScaledBlock_step b11 h400
    have b13 : wheelScaledBlock 100000000 388 13 = 1044346 := wheelScaledBlock_step b12 h401
    have b14 : wheelScaledBlock 100000000 388 14 = 1044346 := wheelScaledBlock_step b13 h402
    have b15 : wheelScaledBlock 100000000 388 15 = 1322123 := wheelScaledBlock_step b14 h403
    have b16 : wheelScaledBlock 100000000 388 16 = 1322123 := wheelScaledBlock_step b15 h404
    have b17 : wheelScaledBlock 100000000 388 17 = 1322123 := wheelScaledBlock_step b16 h405
    have b18 : wheelScaledBlock 100000000 388 18 = 1322123 := wheelScaledBlock_step b17 h406
    have b19 : wheelScaledBlock 100000000 388 19 = 1599900 := wheelScaledBlock_step b18 h407
    have b20 : wheelScaledBlock 100000000 388 20 = 1599900 := wheelScaledBlock_step b19 h408
    have b21 : wheelScaledBlock 100000000 388 21 = 1844998 := wheelScaledBlock_step b20 h409
    have b22 : wheelScaledBlock 100000000 388 22 = 1844998 := wheelScaledBlock_step b21 h410
    have b23 : wheelScaledBlock 100000000 388 23 = 1844998 := wheelScaledBlock_step b22 h411
    have b24 : wheelScaledBlock 100000000 388 24 = 1844998 := wheelScaledBlock_step b23 h412
    have b25 : wheelScaledBlock 100000000 388 25 = 1844998 := wheelScaledBlock_step b24 h413
    have b26 : wheelScaledBlock 100000000 388 26 = 1844998 := wheelScaledBlock_step b25 h414
    have b27 : wheelScaledBlock 100000000 388 27 = 1844998 := wheelScaledBlock_step b26 h415
    have b28 : wheelScaledBlock 100000000 388 28 = 1844998 := wheelScaledBlock_step b27 h416
    have b29 : wheelScaledBlock 100000000 388 29 = 1844998 := wheelScaledBlock_step b28 h417
    have b30 : wheelScaledBlock 100000000 388 30 = 1844998 := wheelScaledBlock_step b29 h418
    have b31 : wheelScaledBlock 100000000 388 31 = 2084232 := wheelScaledBlock_step b30 h419
    have b32 : wheelScaledBlock 100000000 388 32 = 2084232 := wheelScaledBlock_step b31 h420
    have b33 : wheelScaledBlock 100000000 388 33 = 2322327 := wheelScaledBlock_step b32 h421
    have b34 : wheelScaledBlock 100000000 388 34 = 2322327 := wheelScaledBlock_step b33 h422
    have b35 : wheelScaledBlock 100000000 388 35 = 2322327 := wheelScaledBlock_step b34 h423
    have b36 : wheelScaledBlock 100000000 388 36 = 2322327 := wheelScaledBlock_step b35 h424
    have b37 : wheelScaledBlock 100000000 388 37 = 2322327 := wheelScaledBlock_step b36 h425
    have b38 : wheelScaledBlock 100000000 388 38 = 2322327 := wheelScaledBlock_step b37 h426
    have b39 : wheelScaledBlock 100000000 388 39 = 2322327 := wheelScaledBlock_step b38 h427
    have b40 : wheelScaledBlock 100000000 388 40 = 2322327 := wheelScaledBlock_step b39 h428
    have b41 : wheelScaledBlock 100000000 388 41 = 2322327 := wheelScaledBlock_step b40 h429
    have b42 : wheelScaledBlock 100000000 388 42 = 2322327 := wheelScaledBlock_step b41 h430
    have b43 : wheelScaledBlock 100000000 388 43 = 2554885 := wheelScaledBlock_step b42 h431
    have b44 : wheelScaledBlock 100000000 388 44 = 2554885 := wheelScaledBlock_step b43 h432
    have b45 : wheelScaledBlock 100000000 388 45 = 2786366 := wheelScaledBlock_step b44 h433
    have b46 : wheelScaledBlock 100000000 388 46 = 2786366 := wheelScaledBlock_step b45 h434
    exact b46

end Subcubic.Wheel210.Finite
