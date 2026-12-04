import Subcubic.SelbergPrefixPart03

/-! Generated exact block masses; independent of previous prefix values. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Subcubic.SelbergFinite

theorem block_table_05 :
    selbergScaledBlock 100000000 334 18 = 2600721 ∧
    selbergScaledBlock 100000000 352 32 = 3871943 ∧
    selbergScaledBlock 100000000 384 10 = 1343102 ∧
    selbergScaledBlock 100000000 394 22 = 3046532 ∧
    selbergScaledBlock 100000000 416 32 = 3773563 ∧
    selbergScaledBlock 100000000 448 13 = 1590458 ∧
    selbergScaledBlock 100000000 461 19 = 1868045 ∧
    selbergScaledBlock 100000000 480 32 = 3430017 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h335 : selbergScaledTerm 100000000 335 = 378787 := by
      rw [selbergScaledTerm_of_factors _ _ [5,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h336 : selbergScaledTerm 100000000 336 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h337 : selbergScaledTerm 100000000 337 = 297619 := by
      rw [selbergScaledTerm_of_factors _ _ [337] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h338 : selbergScaledTerm 100000000 338 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h339 : selbergScaledTerm 100000000 339 = 446428 := by
      rw [selbergScaledTerm_of_factors _ _ [3,113] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h340 : selbergScaledTerm 100000000 340 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h341 : selbergScaledTerm 100000000 341 = 333333 := by
      rw [selbergScaledTerm_of_factors _ _ [11,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h342 : selbergScaledTerm 100000000 342 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h343 : selbergScaledTerm 100000000 343 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [7,7,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h344 : selbergScaledTerm 100000000 344 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h345 : selbergScaledTerm 100000000 345 = 568181 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h346 : selbergScaledTerm 100000000 346 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h347 : selbergScaledTerm 100000000 347 = 289017 := by
      rw [selbergScaledTerm_of_factors _ _ [347] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h348 : selbergScaledTerm 100000000 348 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h349 : selbergScaledTerm 100000000 349 = 287356 := by
      rw [selbergScaledTerm_of_factors _ _ [349] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h350 : selbergScaledTerm 100000000 350 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h351 : selbergScaledTerm 100000000 351 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h352 : selbergScaledTerm 100000000 352 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 334 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 334 1 = 378787 := selbergScaledBlock_step b0 h335
    have b2 : selbergScaledBlock 100000000 334 2 = 378787 := selbergScaledBlock_step b1 h336
    have b3 : selbergScaledBlock 100000000 334 3 = 676406 := selbergScaledBlock_step b2 h337
    have b4 : selbergScaledBlock 100000000 334 4 = 676406 := selbergScaledBlock_step b3 h338
    have b5 : selbergScaledBlock 100000000 334 5 = 1122834 := selbergScaledBlock_step b4 h339
    have b6 : selbergScaledBlock 100000000 334 6 = 1122834 := selbergScaledBlock_step b5 h340
    have b7 : selbergScaledBlock 100000000 334 7 = 1456167 := selbergScaledBlock_step b6 h341
    have b8 : selbergScaledBlock 100000000 334 8 = 1456167 := selbergScaledBlock_step b7 h342
    have b9 : selbergScaledBlock 100000000 334 9 = 1456167 := selbergScaledBlock_step b8 h343
    have b10 : selbergScaledBlock 100000000 334 10 = 1456167 := selbergScaledBlock_step b9 h344
    have b11 : selbergScaledBlock 100000000 334 11 = 2024348 := selbergScaledBlock_step b10 h345
    have b12 : selbergScaledBlock 100000000 334 12 = 2024348 := selbergScaledBlock_step b11 h346
    have b13 : selbergScaledBlock 100000000 334 13 = 2313365 := selbergScaledBlock_step b12 h347
    have b14 : selbergScaledBlock 100000000 334 14 = 2313365 := selbergScaledBlock_step b13 h348
    have b15 : selbergScaledBlock 100000000 334 15 = 2600721 := selbergScaledBlock_step b14 h349
    have b16 : selbergScaledBlock 100000000 334 16 = 2600721 := selbergScaledBlock_step b15 h350
    have b17 : selbergScaledBlock 100000000 334 17 = 2600721 := selbergScaledBlock_step b16 h351
    have b18 : selbergScaledBlock 100000000 334 18 = 2600721 := selbergScaledBlock_step b17 h352
    exact b18
  ·
    have h353 : selbergScaledTerm 100000000 353 = 284090 := by
      rw [selbergScaledTerm_of_factors _ _ [353] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h354 : selbergScaledTerm 100000000 354 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h355 : selbergScaledTerm 100000000 355 = 357142 := by
      rw [selbergScaledTerm_of_factors _ _ [5,71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h356 : selbergScaledTerm 100000000 356 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h357 : selbergScaledTerm 100000000 357 = 520833 := by
      rw [selbergScaledTerm_of_factors _ _ [3,7,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h358 : selbergScaledTerm 100000000 358 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h359 : selbergScaledTerm 100000000 359 = 279329 := by
      rw [selbergScaledTerm_of_factors _ _ [359] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h360 : selbergScaledTerm 100000000 360 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h361 : selbergScaledTerm 100000000 361 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [19,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h362 : selbergScaledTerm 100000000 362 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h363 : selbergScaledTerm 100000000 363 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,11,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h364 : selbergScaledTerm 100000000 364 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h365 : selbergScaledTerm 100000000 365 = 347222 := by
      rw [selbergScaledTerm_of_factors _ _ [5,73] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h366 : selbergScaledTerm 100000000 366 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h367 : selbergScaledTerm 100000000 367 = 273224 := by
      rw [selbergScaledTerm_of_factors _ _ [367] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h368 : selbergScaledTerm 100000000 368 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h369 : selbergScaledTerm 100000000 369 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h370 : selbergScaledTerm 100000000 370 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h371 : selbergScaledTerm 100000000 371 = 320512 := by
      rw [selbergScaledTerm_of_factors _ _ [7,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h372 : selbergScaledTerm 100000000 372 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h373 : selbergScaledTerm 100000000 373 = 268817 := by
      rw [selbergScaledTerm_of_factors _ _ [373] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h374 : selbergScaledTerm 100000000 374 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h375 : selbergScaledTerm 100000000 375 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,5,5] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h376 : selbergScaledTerm 100000000 376 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h377 : selbergScaledTerm 100000000 377 = 297619 := by
      rw [selbergScaledTerm_of_factors _ _ [13,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h378 : selbergScaledTerm 100000000 378 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h379 : selbergScaledTerm 100000000 379 = 264550 := by
      rw [selbergScaledTerm_of_factors _ _ [379] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h380 : selbergScaledTerm 100000000 380 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h381 : selbergScaledTerm 100000000 381 = 396825 := by
      rw [selbergScaledTerm_of_factors _ _ [3,127] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h382 : selbergScaledTerm 100000000 382 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h383 : selbergScaledTerm 100000000 383 = 261780 := by
      rw [selbergScaledTerm_of_factors _ _ [383] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h384 : selbergScaledTerm 100000000 384 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 352 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 352 1 = 284090 := selbergScaledBlock_step b0 h353
    have b2 : selbergScaledBlock 100000000 352 2 = 284090 := selbergScaledBlock_step b1 h354
    have b3 : selbergScaledBlock 100000000 352 3 = 641232 := selbergScaledBlock_step b2 h355
    have b4 : selbergScaledBlock 100000000 352 4 = 641232 := selbergScaledBlock_step b3 h356
    have b5 : selbergScaledBlock 100000000 352 5 = 1162065 := selbergScaledBlock_step b4 h357
    have b6 : selbergScaledBlock 100000000 352 6 = 1162065 := selbergScaledBlock_step b5 h358
    have b7 : selbergScaledBlock 100000000 352 7 = 1441394 := selbergScaledBlock_step b6 h359
    have b8 : selbergScaledBlock 100000000 352 8 = 1441394 := selbergScaledBlock_step b7 h360
    have b9 : selbergScaledBlock 100000000 352 9 = 1441394 := selbergScaledBlock_step b8 h361
    have b10 : selbergScaledBlock 100000000 352 10 = 1441394 := selbergScaledBlock_step b9 h362
    have b11 : selbergScaledBlock 100000000 352 11 = 1441394 := selbergScaledBlock_step b10 h363
    have b12 : selbergScaledBlock 100000000 352 12 = 1441394 := selbergScaledBlock_step b11 h364
    have b13 : selbergScaledBlock 100000000 352 13 = 1788616 := selbergScaledBlock_step b12 h365
    have b14 : selbergScaledBlock 100000000 352 14 = 1788616 := selbergScaledBlock_step b13 h366
    have b15 : selbergScaledBlock 100000000 352 15 = 2061840 := selbergScaledBlock_step b14 h367
    have b16 : selbergScaledBlock 100000000 352 16 = 2061840 := selbergScaledBlock_step b15 h368
    have b17 : selbergScaledBlock 100000000 352 17 = 2061840 := selbergScaledBlock_step b16 h369
    have b18 : selbergScaledBlock 100000000 352 18 = 2061840 := selbergScaledBlock_step b17 h370
    have b19 : selbergScaledBlock 100000000 352 19 = 2382352 := selbergScaledBlock_step b18 h371
    have b20 : selbergScaledBlock 100000000 352 20 = 2382352 := selbergScaledBlock_step b19 h372
    have b21 : selbergScaledBlock 100000000 352 21 = 2651169 := selbergScaledBlock_step b20 h373
    have b22 : selbergScaledBlock 100000000 352 22 = 2651169 := selbergScaledBlock_step b21 h374
    have b23 : selbergScaledBlock 100000000 352 23 = 2651169 := selbergScaledBlock_step b22 h375
    have b24 : selbergScaledBlock 100000000 352 24 = 2651169 := selbergScaledBlock_step b23 h376
    have b25 : selbergScaledBlock 100000000 352 25 = 2948788 := selbergScaledBlock_step b24 h377
    have b26 : selbergScaledBlock 100000000 352 26 = 2948788 := selbergScaledBlock_step b25 h378
    have b27 : selbergScaledBlock 100000000 352 27 = 3213338 := selbergScaledBlock_step b26 h379
    have b28 : selbergScaledBlock 100000000 352 28 = 3213338 := selbergScaledBlock_step b27 h380
    have b29 : selbergScaledBlock 100000000 352 29 = 3610163 := selbergScaledBlock_step b28 h381
    have b30 : selbergScaledBlock 100000000 352 30 = 3610163 := selbergScaledBlock_step b29 h382
    have b31 : selbergScaledBlock 100000000 352 31 = 3871943 := selbergScaledBlock_step b30 h383
    have b32 : selbergScaledBlock 100000000 352 32 = 3871943 := selbergScaledBlock_step b31 h384
    exact b32
  ·
    have h385 : selbergScaledTerm 100000000 385 = 416666 := by
      rw [selbergScaledTerm_of_factors _ _ [5,7,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h386 : selbergScaledTerm 100000000 386 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h387 : selbergScaledTerm 100000000 387 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h388 : selbergScaledTerm 100000000 388 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h389 : selbergScaledTerm 100000000 389 = 257731 := by
      rw [selbergScaledTerm_of_factors _ _ [389] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h390 : selbergScaledTerm 100000000 390 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h391 : selbergScaledTerm 100000000 391 = 284090 := by
      rw [selbergScaledTerm_of_factors _ _ [17,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h392 : selbergScaledTerm 100000000 392 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h393 : selbergScaledTerm 100000000 393 = 384615 := by
      rw [selbergScaledTerm_of_factors _ _ [3,131] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h394 : selbergScaledTerm 100000000 394 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 384 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 384 1 = 416666 := selbergScaledBlock_step b0 h385
    have b2 : selbergScaledBlock 100000000 384 2 = 416666 := selbergScaledBlock_step b1 h386
    have b3 : selbergScaledBlock 100000000 384 3 = 416666 := selbergScaledBlock_step b2 h387
    have b4 : selbergScaledBlock 100000000 384 4 = 416666 := selbergScaledBlock_step b3 h388
    have b5 : selbergScaledBlock 100000000 384 5 = 674397 := selbergScaledBlock_step b4 h389
    have b6 : selbergScaledBlock 100000000 384 6 = 674397 := selbergScaledBlock_step b5 h390
    have b7 : selbergScaledBlock 100000000 384 7 = 958487 := selbergScaledBlock_step b6 h391
    have b8 : selbergScaledBlock 100000000 384 8 = 958487 := selbergScaledBlock_step b7 h392
    have b9 : selbergScaledBlock 100000000 384 9 = 1343102 := selbergScaledBlock_step b8 h393
    have b10 : selbergScaledBlock 100000000 384 10 = 1343102 := selbergScaledBlock_step b9 h394
    exact b10
  ·
    have h395 : selbergScaledTerm 100000000 395 = 320512 := by
      rw [selbergScaledTerm_of_factors _ _ [5,79] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h396 : selbergScaledTerm 100000000 396 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h397 : selbergScaledTerm 100000000 397 = 252525 := by
      rw [selbergScaledTerm_of_factors _ _ [397] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h398 : selbergScaledTerm 100000000 398 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h399 : selbergScaledTerm 100000000 399 = 462962 := by
      rw [selbergScaledTerm_of_factors _ _ [3,7,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h400 : selbergScaledTerm 100000000 400 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h401 : selbergScaledTerm 100000000 401 = 250000 := by
      rw [selbergScaledTerm_of_factors _ _ [401] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h402 : selbergScaledTerm 100000000 402 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h403 : selbergScaledTerm 100000000 403 = 277777 := by
      rw [selbergScaledTerm_of_factors _ _ [13,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h404 : selbergScaledTerm 100000000 404 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h405 : selbergScaledTerm 100000000 405 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,3,5] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h406 : selbergScaledTerm 100000000 406 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h407 : selbergScaledTerm 100000000 407 = 277777 := by
      rw [selbergScaledTerm_of_factors _ _ [11,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h408 : selbergScaledTerm 100000000 408 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h409 : selbergScaledTerm 100000000 409 = 245098 := by
      rw [selbergScaledTerm_of_factors _ _ [409] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h410 : selbergScaledTerm 100000000 410 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h411 : selbergScaledTerm 100000000 411 = 367647 := by
      rw [selbergScaledTerm_of_factors _ _ [3,137] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h412 : selbergScaledTerm 100000000 412 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h413 : selbergScaledTerm 100000000 413 = 287356 := by
      rw [selbergScaledTerm_of_factors _ _ [7,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h414 : selbergScaledTerm 100000000 414 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h415 : selbergScaledTerm 100000000 415 = 304878 := by
      rw [selbergScaledTerm_of_factors _ _ [5,83] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h416 : selbergScaledTerm 100000000 416 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 394 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 394 1 = 320512 := selbergScaledBlock_step b0 h395
    have b2 : selbergScaledBlock 100000000 394 2 = 320512 := selbergScaledBlock_step b1 h396
    have b3 : selbergScaledBlock 100000000 394 3 = 573037 := selbergScaledBlock_step b2 h397
    have b4 : selbergScaledBlock 100000000 394 4 = 573037 := selbergScaledBlock_step b3 h398
    have b5 : selbergScaledBlock 100000000 394 5 = 1035999 := selbergScaledBlock_step b4 h399
    have b6 : selbergScaledBlock 100000000 394 6 = 1035999 := selbergScaledBlock_step b5 h400
    have b7 : selbergScaledBlock 100000000 394 7 = 1285999 := selbergScaledBlock_step b6 h401
    have b8 : selbergScaledBlock 100000000 394 8 = 1285999 := selbergScaledBlock_step b7 h402
    have b9 : selbergScaledBlock 100000000 394 9 = 1563776 := selbergScaledBlock_step b8 h403
    have b10 : selbergScaledBlock 100000000 394 10 = 1563776 := selbergScaledBlock_step b9 h404
    have b11 : selbergScaledBlock 100000000 394 11 = 1563776 := selbergScaledBlock_step b10 h405
    have b12 : selbergScaledBlock 100000000 394 12 = 1563776 := selbergScaledBlock_step b11 h406
    have b13 : selbergScaledBlock 100000000 394 13 = 1841553 := selbergScaledBlock_step b12 h407
    have b14 : selbergScaledBlock 100000000 394 14 = 1841553 := selbergScaledBlock_step b13 h408
    have b15 : selbergScaledBlock 100000000 394 15 = 2086651 := selbergScaledBlock_step b14 h409
    have b16 : selbergScaledBlock 100000000 394 16 = 2086651 := selbergScaledBlock_step b15 h410
    have b17 : selbergScaledBlock 100000000 394 17 = 2454298 := selbergScaledBlock_step b16 h411
    have b18 : selbergScaledBlock 100000000 394 18 = 2454298 := selbergScaledBlock_step b17 h412
    have b19 : selbergScaledBlock 100000000 394 19 = 2741654 := selbergScaledBlock_step b18 h413
    have b20 : selbergScaledBlock 100000000 394 20 = 2741654 := selbergScaledBlock_step b19 h414
    have b21 : selbergScaledBlock 100000000 394 21 = 3046532 := selbergScaledBlock_step b20 h415
    have b22 : selbergScaledBlock 100000000 394 22 = 3046532 := selbergScaledBlock_step b21 h416
    exact b22
  ·
    have h417 : selbergScaledTerm 100000000 417 = 362318 := by
      rw [selbergScaledTerm_of_factors _ _ [3,139] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h418 : selbergScaledTerm 100000000 418 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h419 : selbergScaledTerm 100000000 419 = 239234 := by
      rw [selbergScaledTerm_of_factors _ _ [419] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h420 : selbergScaledTerm 100000000 420 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h421 : selbergScaledTerm 100000000 421 = 238095 := by
      rw [selbergScaledTerm_of_factors _ _ [421] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h422 : selbergScaledTerm 100000000 422 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h423 : selbergScaledTerm 100000000 423 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h424 : selbergScaledTerm 100000000 424 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h425 : selbergScaledTerm 100000000 425 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [5,5,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h426 : selbergScaledTerm 100000000 426 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h427 : selbergScaledTerm 100000000 427 = 277777 := by
      rw [selbergScaledTerm_of_factors _ _ [7,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h428 : selbergScaledTerm 100000000 428 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h429 : selbergScaledTerm 100000000 429 = 416666 := by
      rw [selbergScaledTerm_of_factors _ _ [3,11,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h430 : selbergScaledTerm 100000000 430 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h431 : selbergScaledTerm 100000000 431 = 232558 := by
      rw [selbergScaledTerm_of_factors _ _ [431] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h432 : selbergScaledTerm 100000000 432 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h433 : selbergScaledTerm 100000000 433 = 231481 := by
      rw [selbergScaledTerm_of_factors _ _ [433] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h434 : selbergScaledTerm 100000000 434 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h435 : selbergScaledTerm 100000000 435 = 446428 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h436 : selbergScaledTerm 100000000 436 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h437 : selbergScaledTerm 100000000 437 = 252525 := by
      rw [selbergScaledTerm_of_factors _ _ [19,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h438 : selbergScaledTerm 100000000 438 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h439 : selbergScaledTerm 100000000 439 = 228310 := by
      rw [selbergScaledTerm_of_factors _ _ [439] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h440 : selbergScaledTerm 100000000 440 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h441 : selbergScaledTerm 100000000 441 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,7,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h442 : selbergScaledTerm 100000000 442 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h443 : selbergScaledTerm 100000000 443 = 226244 := by
      rw [selbergScaledTerm_of_factors _ _ [443] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h444 : selbergScaledTerm 100000000 444 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h445 : selbergScaledTerm 100000000 445 = 284090 := by
      rw [selbergScaledTerm_of_factors _ _ [5,89] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h446 : selbergScaledTerm 100000000 446 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h447 : selbergScaledTerm 100000000 447 = 337837 := by
      rw [selbergScaledTerm_of_factors _ _ [3,149] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h448 : selbergScaledTerm 100000000 448 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 416 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 416 1 = 362318 := selbergScaledBlock_step b0 h417
    have b2 : selbergScaledBlock 100000000 416 2 = 362318 := selbergScaledBlock_step b1 h418
    have b3 : selbergScaledBlock 100000000 416 3 = 601552 := selbergScaledBlock_step b2 h419
    have b4 : selbergScaledBlock 100000000 416 4 = 601552 := selbergScaledBlock_step b3 h420
    have b5 : selbergScaledBlock 100000000 416 5 = 839647 := selbergScaledBlock_step b4 h421
    have b6 : selbergScaledBlock 100000000 416 6 = 839647 := selbergScaledBlock_step b5 h422
    have b7 : selbergScaledBlock 100000000 416 7 = 839647 := selbergScaledBlock_step b6 h423
    have b8 : selbergScaledBlock 100000000 416 8 = 839647 := selbergScaledBlock_step b7 h424
    have b9 : selbergScaledBlock 100000000 416 9 = 839647 := selbergScaledBlock_step b8 h425
    have b10 : selbergScaledBlock 100000000 416 10 = 839647 := selbergScaledBlock_step b9 h426
    have b11 : selbergScaledBlock 100000000 416 11 = 1117424 := selbergScaledBlock_step b10 h427
    have b12 : selbergScaledBlock 100000000 416 12 = 1117424 := selbergScaledBlock_step b11 h428
    have b13 : selbergScaledBlock 100000000 416 13 = 1534090 := selbergScaledBlock_step b12 h429
    have b14 : selbergScaledBlock 100000000 416 14 = 1534090 := selbergScaledBlock_step b13 h430
    have b15 : selbergScaledBlock 100000000 416 15 = 1766648 := selbergScaledBlock_step b14 h431
    have b16 : selbergScaledBlock 100000000 416 16 = 1766648 := selbergScaledBlock_step b15 h432
    have b17 : selbergScaledBlock 100000000 416 17 = 1998129 := selbergScaledBlock_step b16 h433
    have b18 : selbergScaledBlock 100000000 416 18 = 1998129 := selbergScaledBlock_step b17 h434
    have b19 : selbergScaledBlock 100000000 416 19 = 2444557 := selbergScaledBlock_step b18 h435
    have b20 : selbergScaledBlock 100000000 416 20 = 2444557 := selbergScaledBlock_step b19 h436
    have b21 : selbergScaledBlock 100000000 416 21 = 2697082 := selbergScaledBlock_step b20 h437
    have b22 : selbergScaledBlock 100000000 416 22 = 2697082 := selbergScaledBlock_step b21 h438
    have b23 : selbergScaledBlock 100000000 416 23 = 2925392 := selbergScaledBlock_step b22 h439
    have b24 : selbergScaledBlock 100000000 416 24 = 2925392 := selbergScaledBlock_step b23 h440
    have b25 : selbergScaledBlock 100000000 416 25 = 2925392 := selbergScaledBlock_step b24 h441
    have b26 : selbergScaledBlock 100000000 416 26 = 2925392 := selbergScaledBlock_step b25 h442
    have b27 : selbergScaledBlock 100000000 416 27 = 3151636 := selbergScaledBlock_step b26 h443
    have b28 : selbergScaledBlock 100000000 416 28 = 3151636 := selbergScaledBlock_step b27 h444
    have b29 : selbergScaledBlock 100000000 416 29 = 3435726 := selbergScaledBlock_step b28 h445
    have b30 : selbergScaledBlock 100000000 416 30 = 3435726 := selbergScaledBlock_step b29 h446
    have b31 : selbergScaledBlock 100000000 416 31 = 3773563 := selbergScaledBlock_step b30 h447
    have b32 : selbergScaledBlock 100000000 416 32 = 3773563 := selbergScaledBlock_step b31 h448
    exact b32
  ·
    have h449 : selbergScaledTerm 100000000 449 = 223214 := by
      rw [selbergScaledTerm_of_factors _ _ [449] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h450 : selbergScaledTerm 100000000 450 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h451 : selbergScaledTerm 100000000 451 = 250000 := by
      rw [selbergScaledTerm_of_factors _ _ [11,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h452 : selbergScaledTerm 100000000 452 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h453 : selbergScaledTerm 100000000 453 = 333333 := by
      rw [selbergScaledTerm_of_factors _ _ [3,151] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h454 : selbergScaledTerm 100000000 454 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h455 : selbergScaledTerm 100000000 455 = 347222 := by
      rw [selbergScaledTerm_of_factors _ _ [5,7,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h456 : selbergScaledTerm 100000000 456 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h457 : selbergScaledTerm 100000000 457 = 219298 := by
      rw [selbergScaledTerm_of_factors _ _ [457] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h458 : selbergScaledTerm 100000000 458 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h459 : selbergScaledTerm 100000000 459 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h460 : selbergScaledTerm 100000000 460 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h461 : selbergScaledTerm 100000000 461 = 217391 := by
      rw [selbergScaledTerm_of_factors _ _ [461] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have b0 : selbergScaledBlock 100000000 448 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 448 1 = 223214 := selbergScaledBlock_step b0 h449
    have b2 : selbergScaledBlock 100000000 448 2 = 223214 := selbergScaledBlock_step b1 h450
    have b3 : selbergScaledBlock 100000000 448 3 = 473214 := selbergScaledBlock_step b2 h451
    have b4 : selbergScaledBlock 100000000 448 4 = 473214 := selbergScaledBlock_step b3 h452
    have b5 : selbergScaledBlock 100000000 448 5 = 806547 := selbergScaledBlock_step b4 h453
    have b6 : selbergScaledBlock 100000000 448 6 = 806547 := selbergScaledBlock_step b5 h454
    have b7 : selbergScaledBlock 100000000 448 7 = 1153769 := selbergScaledBlock_step b6 h455
    have b8 : selbergScaledBlock 100000000 448 8 = 1153769 := selbergScaledBlock_step b7 h456
    have b9 : selbergScaledBlock 100000000 448 9 = 1373067 := selbergScaledBlock_step b8 h457
    have b10 : selbergScaledBlock 100000000 448 10 = 1373067 := selbergScaledBlock_step b9 h458
    have b11 : selbergScaledBlock 100000000 448 11 = 1373067 := selbergScaledBlock_step b10 h459
    have b12 : selbergScaledBlock 100000000 448 12 = 1373067 := selbergScaledBlock_step b11 h460
    have b13 : selbergScaledBlock 100000000 448 13 = 1590458 := selbergScaledBlock_step b12 h461
    exact b13
  ·
    have h462 : selbergScaledTerm 100000000 462 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h463 : selbergScaledTerm 100000000 463 = 216450 := by
      rw [selbergScaledTerm_of_factors _ _ [463] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h464 : selbergScaledTerm 100000000 464 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h465 : selbergScaledTerm 100000000 465 = 416666 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h466 : selbergScaledTerm 100000000 466 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h467 : selbergScaledTerm 100000000 467 = 214592 := by
      rw [selbergScaledTerm_of_factors _ _ [467] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h468 : selbergScaledTerm 100000000 468 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h469 : selbergScaledTerm 100000000 469 = 252525 := by
      rw [selbergScaledTerm_of_factors _ _ [7,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h470 : selbergScaledTerm 100000000 470 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h471 : selbergScaledTerm 100000000 471 = 320512 := by
      rw [selbergScaledTerm_of_factors _ _ [3,157] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h472 : selbergScaledTerm 100000000 472 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h473 : selbergScaledTerm 100000000 473 = 238095 := by
      rw [selbergScaledTerm_of_factors _ _ [11,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h474 : selbergScaledTerm 100000000 474 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h475 : selbergScaledTerm 100000000 475 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [5,5,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h476 : selbergScaledTerm 100000000 476 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h477 : selbergScaledTerm 100000000 477 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h478 : selbergScaledTerm 100000000 478 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h479 : selbergScaledTerm 100000000 479 = 209205 := by
      rw [selbergScaledTerm_of_factors _ _ [479] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h480 : selbergScaledTerm 100000000 480 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 461 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 461 1 = 0 := selbergScaledBlock_step b0 h462
    have b2 : selbergScaledBlock 100000000 461 2 = 216450 := selbergScaledBlock_step b1 h463
    have b3 : selbergScaledBlock 100000000 461 3 = 216450 := selbergScaledBlock_step b2 h464
    have b4 : selbergScaledBlock 100000000 461 4 = 633116 := selbergScaledBlock_step b3 h465
    have b5 : selbergScaledBlock 100000000 461 5 = 633116 := selbergScaledBlock_step b4 h466
    have b6 : selbergScaledBlock 100000000 461 6 = 847708 := selbergScaledBlock_step b5 h467
    have b7 : selbergScaledBlock 100000000 461 7 = 847708 := selbergScaledBlock_step b6 h468
    have b8 : selbergScaledBlock 100000000 461 8 = 1100233 := selbergScaledBlock_step b7 h469
    have b9 : selbergScaledBlock 100000000 461 9 = 1100233 := selbergScaledBlock_step b8 h470
    have b10 : selbergScaledBlock 100000000 461 10 = 1420745 := selbergScaledBlock_step b9 h471
    have b11 : selbergScaledBlock 100000000 461 11 = 1420745 := selbergScaledBlock_step b10 h472
    have b12 : selbergScaledBlock 100000000 461 12 = 1658840 := selbergScaledBlock_step b11 h473
    have b13 : selbergScaledBlock 100000000 461 13 = 1658840 := selbergScaledBlock_step b12 h474
    have b14 : selbergScaledBlock 100000000 461 14 = 1658840 := selbergScaledBlock_step b13 h475
    have b15 : selbergScaledBlock 100000000 461 15 = 1658840 := selbergScaledBlock_step b14 h476
    have b16 : selbergScaledBlock 100000000 461 16 = 1658840 := selbergScaledBlock_step b15 h477
    have b17 : selbergScaledBlock 100000000 461 17 = 1658840 := selbergScaledBlock_step b16 h478
    have b18 : selbergScaledBlock 100000000 461 18 = 1868045 := selbergScaledBlock_step b17 h479
    have b19 : selbergScaledBlock 100000000 461 19 = 1868045 := selbergScaledBlock_step b18 h480
    exact b19
  ·
    have h481 : selbergScaledTerm 100000000 481 = 231481 := by
      rw [selbergScaledTerm_of_factors _ _ [13,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h482 : selbergScaledTerm 100000000 482 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h483 : selbergScaledTerm 100000000 483 = 378787 := by
      rw [selbergScaledTerm_of_factors _ _ [3,7,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h484 : selbergScaledTerm 100000000 484 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h485 : selbergScaledTerm 100000000 485 = 260416 := by
      rw [selbergScaledTerm_of_factors _ _ [5,97] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h486 : selbergScaledTerm 100000000 486 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h487 : selbergScaledTerm 100000000 487 = 205761 := by
      rw [selbergScaledTerm_of_factors _ _ [487] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h488 : selbergScaledTerm 100000000 488 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h489 : selbergScaledTerm 100000000 489 = 308641 := by
      rw [selbergScaledTerm_of_factors _ _ [3,163] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h490 : selbergScaledTerm 100000000 490 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h491 : selbergScaledTerm 100000000 491 = 204081 := by
      rw [selbergScaledTerm_of_factors _ _ [491] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h492 : selbergScaledTerm 100000000 492 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h493 : selbergScaledTerm 100000000 493 = 223214 := by
      rw [selbergScaledTerm_of_factors _ _ [17,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h494 : selbergScaledTerm 100000000 494 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h495 : selbergScaledTerm 100000000 495 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,5,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h496 : selbergScaledTerm 100000000 496 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h497 : selbergScaledTerm 100000000 497 = 238095 := by
      rw [selbergScaledTerm_of_factors _ _ [7,71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h498 : selbergScaledTerm 100000000 498 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h499 : selbergScaledTerm 100000000 499 = 200803 := by
      rw [selbergScaledTerm_of_factors _ _ [499] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h500 : selbergScaledTerm 100000000 500 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h501 : selbergScaledTerm 100000000 501 = 301204 := by
      rw [selbergScaledTerm_of_factors _ _ [3,167] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h502 : selbergScaledTerm 100000000 502 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h503 : selbergScaledTerm 100000000 503 = 199203 := by
      rw [selbergScaledTerm_of_factors _ _ [503] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h504 : selbergScaledTerm 100000000 504 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h505 : selbergScaledTerm 100000000 505 = 250000 := by
      rw [selbergScaledTerm_of_factors _ _ [5,101] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h506 : selbergScaledTerm 100000000 506 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h507 : selbergScaledTerm 100000000 507 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,13,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h508 : selbergScaledTerm 100000000 508 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h509 : selbergScaledTerm 100000000 509 = 196850 := by
      rw [selbergScaledTerm_of_factors _ _ [509] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h510 : selbergScaledTerm 100000000 510 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h511 : selbergScaledTerm 100000000 511 = 231481 := by
      rw [selbergScaledTerm_of_factors _ _ [7,73] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h512 : selbergScaledTerm 100000000 512 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 480 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 480 1 = 231481 := selbergScaledBlock_step b0 h481
    have b2 : selbergScaledBlock 100000000 480 2 = 231481 := selbergScaledBlock_step b1 h482
    have b3 : selbergScaledBlock 100000000 480 3 = 610268 := selbergScaledBlock_step b2 h483
    have b4 : selbergScaledBlock 100000000 480 4 = 610268 := selbergScaledBlock_step b3 h484
    have b5 : selbergScaledBlock 100000000 480 5 = 870684 := selbergScaledBlock_step b4 h485
    have b6 : selbergScaledBlock 100000000 480 6 = 870684 := selbergScaledBlock_step b5 h486
    have b7 : selbergScaledBlock 100000000 480 7 = 1076445 := selbergScaledBlock_step b6 h487
    have b8 : selbergScaledBlock 100000000 480 8 = 1076445 := selbergScaledBlock_step b7 h488
    have b9 : selbergScaledBlock 100000000 480 9 = 1385086 := selbergScaledBlock_step b8 h489
    have b10 : selbergScaledBlock 100000000 480 10 = 1385086 := selbergScaledBlock_step b9 h490
    have b11 : selbergScaledBlock 100000000 480 11 = 1589167 := selbergScaledBlock_step b10 h491
    have b12 : selbergScaledBlock 100000000 480 12 = 1589167 := selbergScaledBlock_step b11 h492
    have b13 : selbergScaledBlock 100000000 480 13 = 1812381 := selbergScaledBlock_step b12 h493
    have b14 : selbergScaledBlock 100000000 480 14 = 1812381 := selbergScaledBlock_step b13 h494
    have b15 : selbergScaledBlock 100000000 480 15 = 1812381 := selbergScaledBlock_step b14 h495
    have b16 : selbergScaledBlock 100000000 480 16 = 1812381 := selbergScaledBlock_step b15 h496
    have b17 : selbergScaledBlock 100000000 480 17 = 2050476 := selbergScaledBlock_step b16 h497
    have b18 : selbergScaledBlock 100000000 480 18 = 2050476 := selbergScaledBlock_step b17 h498
    have b19 : selbergScaledBlock 100000000 480 19 = 2251279 := selbergScaledBlock_step b18 h499
    have b20 : selbergScaledBlock 100000000 480 20 = 2251279 := selbergScaledBlock_step b19 h500
    have b21 : selbergScaledBlock 100000000 480 21 = 2552483 := selbergScaledBlock_step b20 h501
    have b22 : selbergScaledBlock 100000000 480 22 = 2552483 := selbergScaledBlock_step b21 h502
    have b23 : selbergScaledBlock 100000000 480 23 = 2751686 := selbergScaledBlock_step b22 h503
    have b24 : selbergScaledBlock 100000000 480 24 = 2751686 := selbergScaledBlock_step b23 h504
    have b25 : selbergScaledBlock 100000000 480 25 = 3001686 := selbergScaledBlock_step b24 h505
    have b26 : selbergScaledBlock 100000000 480 26 = 3001686 := selbergScaledBlock_step b25 h506
    have b27 : selbergScaledBlock 100000000 480 27 = 3001686 := selbergScaledBlock_step b26 h507
    have b28 : selbergScaledBlock 100000000 480 28 = 3001686 := selbergScaledBlock_step b27 h508
    have b29 : selbergScaledBlock 100000000 480 29 = 3198536 := selbergScaledBlock_step b28 h509
    have b30 : selbergScaledBlock 100000000 480 30 = 3198536 := selbergScaledBlock_step b29 h510
    have b31 : selbergScaledBlock 100000000 480 31 = 3430017 := selbergScaledBlock_step b30 h511
    have b32 : selbergScaledBlock 100000000 480 32 = 3430017 := selbergScaledBlock_step b31 h512
    exact b32

end Subcubic.SelbergFinite
