import Subcubic.Wheel210FinitePart06

/-! Generated exact downward-rounded block sums. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
namespace Subcubic.Wheel210.Finite

theorem block_table_07 :
    wheelScaledBlock 100000000 434 14 = 707079 ∧
    wheelScaledBlock 100000000 448 34 = 2019726 ∧
    wheelScaledBlock 100000000 482 30 = 1229912 ∧
    wheelScaledBlock 100000000 512 50 = 1962949 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    have h435 : wheelScaledTerm 100000000 435 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h436 : wheelScaledTerm 100000000 436 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h437 : wheelScaledTerm 100000000 437 = 252525 := by
      rw [wheelScaledTerm_of_factors _ _ [19,23] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h438 : wheelScaledTerm 100000000 438 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h439 : wheelScaledTerm 100000000 439 = 228310 := by
      rw [wheelScaledTerm_of_factors _ _ [439] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h440 : wheelScaledTerm 100000000 440 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h441 : wheelScaledTerm 100000000 441 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h442 : wheelScaledTerm 100000000 442 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h443 : wheelScaledTerm 100000000 443 = 226244 := by
      rw [wheelScaledTerm_of_factors _ _ [443] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h444 : wheelScaledTerm 100000000 444 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h445 : wheelScaledTerm 100000000 445 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h446 : wheelScaledTerm 100000000 446 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h447 : wheelScaledTerm 100000000 447 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h448 : wheelScaledTerm 100000000 448 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 434 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 434 1 = 0 := wheelScaledBlock_step b0 h435
    have b2 : wheelScaledBlock 100000000 434 2 = 0 := wheelScaledBlock_step b1 h436
    have b3 : wheelScaledBlock 100000000 434 3 = 252525 := wheelScaledBlock_step b2 h437
    have b4 : wheelScaledBlock 100000000 434 4 = 252525 := wheelScaledBlock_step b3 h438
    have b5 : wheelScaledBlock 100000000 434 5 = 480835 := wheelScaledBlock_step b4 h439
    have b6 : wheelScaledBlock 100000000 434 6 = 480835 := wheelScaledBlock_step b5 h440
    have b7 : wheelScaledBlock 100000000 434 7 = 480835 := wheelScaledBlock_step b6 h441
    have b8 : wheelScaledBlock 100000000 434 8 = 480835 := wheelScaledBlock_step b7 h442
    have b9 : wheelScaledBlock 100000000 434 9 = 707079 := wheelScaledBlock_step b8 h443
    have b10 : wheelScaledBlock 100000000 434 10 = 707079 := wheelScaledBlock_step b9 h444
    have b11 : wheelScaledBlock 100000000 434 11 = 707079 := wheelScaledBlock_step b10 h445
    have b12 : wheelScaledBlock 100000000 434 12 = 707079 := wheelScaledBlock_step b11 h446
    have b13 : wheelScaledBlock 100000000 434 13 = 707079 := wheelScaledBlock_step b12 h447
    have b14 : wheelScaledBlock 100000000 434 14 = 707079 := wheelScaledBlock_step b13 h448
    exact b14
  ·
    have h449 : wheelScaledTerm 100000000 449 = 223214 := by
      rw [wheelScaledTerm_of_factors _ _ [449] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h450 : wheelScaledTerm 100000000 450 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h451 : wheelScaledTerm 100000000 451 = 250000 := by
      rw [wheelScaledTerm_of_factors _ _ [11,41] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h452 : wheelScaledTerm 100000000 452 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h453 : wheelScaledTerm 100000000 453 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h454 : wheelScaledTerm 100000000 454 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h455 : wheelScaledTerm 100000000 455 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h456 : wheelScaledTerm 100000000 456 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h457 : wheelScaledTerm 100000000 457 = 219298 := by
      rw [wheelScaledTerm_of_factors _ _ [457] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h458 : wheelScaledTerm 100000000 458 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h459 : wheelScaledTerm 100000000 459 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h460 : wheelScaledTerm 100000000 460 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h461 : wheelScaledTerm 100000000 461 = 217391 := by
      rw [wheelScaledTerm_of_factors _ _ [461] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h462 : wheelScaledTerm 100000000 462 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h463 : wheelScaledTerm 100000000 463 = 216450 := by
      rw [wheelScaledTerm_of_factors _ _ [463] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h464 : wheelScaledTerm 100000000 464 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h465 : wheelScaledTerm 100000000 465 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h466 : wheelScaledTerm 100000000 466 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h467 : wheelScaledTerm 100000000 467 = 214592 := by
      rw [wheelScaledTerm_of_factors _ _ [467] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h468 : wheelScaledTerm 100000000 468 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h469 : wheelScaledTerm 100000000 469 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h470 : wheelScaledTerm 100000000 470 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h471 : wheelScaledTerm 100000000 471 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h472 : wheelScaledTerm 100000000 472 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h473 : wheelScaledTerm 100000000 473 = 238095 := by
      rw [wheelScaledTerm_of_factors _ _ [11,43] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h474 : wheelScaledTerm 100000000 474 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h475 : wheelScaledTerm 100000000 475 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h476 : wheelScaledTerm 100000000 476 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h477 : wheelScaledTerm 100000000 477 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h478 : wheelScaledTerm 100000000 478 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h479 : wheelScaledTerm 100000000 479 = 209205 := by
      rw [wheelScaledTerm_of_factors _ _ [479] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h480 : wheelScaledTerm 100000000 480 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h481 : wheelScaledTerm 100000000 481 = 231481 := by
      rw [wheelScaledTerm_of_factors _ _ [13,37] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h482 : wheelScaledTerm 100000000 482 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 448 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 448 1 = 223214 := wheelScaledBlock_step b0 h449
    have b2 : wheelScaledBlock 100000000 448 2 = 223214 := wheelScaledBlock_step b1 h450
    have b3 : wheelScaledBlock 100000000 448 3 = 473214 := wheelScaledBlock_step b2 h451
    have b4 : wheelScaledBlock 100000000 448 4 = 473214 := wheelScaledBlock_step b3 h452
    have b5 : wheelScaledBlock 100000000 448 5 = 473214 := wheelScaledBlock_step b4 h453
    have b6 : wheelScaledBlock 100000000 448 6 = 473214 := wheelScaledBlock_step b5 h454
    have b7 : wheelScaledBlock 100000000 448 7 = 473214 := wheelScaledBlock_step b6 h455
    have b8 : wheelScaledBlock 100000000 448 8 = 473214 := wheelScaledBlock_step b7 h456
    have b9 : wheelScaledBlock 100000000 448 9 = 692512 := wheelScaledBlock_step b8 h457
    have b10 : wheelScaledBlock 100000000 448 10 = 692512 := wheelScaledBlock_step b9 h458
    have b11 : wheelScaledBlock 100000000 448 11 = 692512 := wheelScaledBlock_step b10 h459
    have b12 : wheelScaledBlock 100000000 448 12 = 692512 := wheelScaledBlock_step b11 h460
    have b13 : wheelScaledBlock 100000000 448 13 = 909903 := wheelScaledBlock_step b12 h461
    have b14 : wheelScaledBlock 100000000 448 14 = 909903 := wheelScaledBlock_step b13 h462
    have b15 : wheelScaledBlock 100000000 448 15 = 1126353 := wheelScaledBlock_step b14 h463
    have b16 : wheelScaledBlock 100000000 448 16 = 1126353 := wheelScaledBlock_step b15 h464
    have b17 : wheelScaledBlock 100000000 448 17 = 1126353 := wheelScaledBlock_step b16 h465
    have b18 : wheelScaledBlock 100000000 448 18 = 1126353 := wheelScaledBlock_step b17 h466
    have b19 : wheelScaledBlock 100000000 448 19 = 1340945 := wheelScaledBlock_step b18 h467
    have b20 : wheelScaledBlock 100000000 448 20 = 1340945 := wheelScaledBlock_step b19 h468
    have b21 : wheelScaledBlock 100000000 448 21 = 1340945 := wheelScaledBlock_step b20 h469
    have b22 : wheelScaledBlock 100000000 448 22 = 1340945 := wheelScaledBlock_step b21 h470
    have b23 : wheelScaledBlock 100000000 448 23 = 1340945 := wheelScaledBlock_step b22 h471
    have b24 : wheelScaledBlock 100000000 448 24 = 1340945 := wheelScaledBlock_step b23 h472
    have b25 : wheelScaledBlock 100000000 448 25 = 1579040 := wheelScaledBlock_step b24 h473
    have b26 : wheelScaledBlock 100000000 448 26 = 1579040 := wheelScaledBlock_step b25 h474
    have b27 : wheelScaledBlock 100000000 448 27 = 1579040 := wheelScaledBlock_step b26 h475
    have b28 : wheelScaledBlock 100000000 448 28 = 1579040 := wheelScaledBlock_step b27 h476
    have b29 : wheelScaledBlock 100000000 448 29 = 1579040 := wheelScaledBlock_step b28 h477
    have b30 : wheelScaledBlock 100000000 448 30 = 1579040 := wheelScaledBlock_step b29 h478
    have b31 : wheelScaledBlock 100000000 448 31 = 1788245 := wheelScaledBlock_step b30 h479
    have b32 : wheelScaledBlock 100000000 448 32 = 1788245 := wheelScaledBlock_step b31 h480
    have b33 : wheelScaledBlock 100000000 448 33 = 2019726 := wheelScaledBlock_step b32 h481
    have b34 : wheelScaledBlock 100000000 448 34 = 2019726 := wheelScaledBlock_step b33 h482
    exact b34
  ·
    have h483 : wheelScaledTerm 100000000 483 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h484 : wheelScaledTerm 100000000 484 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h485 : wheelScaledTerm 100000000 485 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h486 : wheelScaledTerm 100000000 486 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h487 : wheelScaledTerm 100000000 487 = 205761 := by
      rw [wheelScaledTerm_of_factors _ _ [487] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h488 : wheelScaledTerm 100000000 488 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h489 : wheelScaledTerm 100000000 489 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h490 : wheelScaledTerm 100000000 490 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h491 : wheelScaledTerm 100000000 491 = 204081 := by
      rw [wheelScaledTerm_of_factors _ _ [491] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h492 : wheelScaledTerm 100000000 492 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h493 : wheelScaledTerm 100000000 493 = 223214 := by
      rw [wheelScaledTerm_of_factors _ _ [17,29] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h494 : wheelScaledTerm 100000000 494 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h495 : wheelScaledTerm 100000000 495 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h496 : wheelScaledTerm 100000000 496 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h497 : wheelScaledTerm 100000000 497 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h498 : wheelScaledTerm 100000000 498 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h499 : wheelScaledTerm 100000000 499 = 200803 := by
      rw [wheelScaledTerm_of_factors _ _ [499] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h500 : wheelScaledTerm 100000000 500 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h501 : wheelScaledTerm 100000000 501 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h502 : wheelScaledTerm 100000000 502 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h503 : wheelScaledTerm 100000000 503 = 199203 := by
      rw [wheelScaledTerm_of_factors _ _ [503] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h504 : wheelScaledTerm 100000000 504 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h505 : wheelScaledTerm 100000000 505 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h506 : wheelScaledTerm 100000000 506 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h507 : wheelScaledTerm 100000000 507 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h508 : wheelScaledTerm 100000000 508 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h509 : wheelScaledTerm 100000000 509 = 196850 := by
      rw [wheelScaledTerm_of_factors _ _ [509] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h510 : wheelScaledTerm 100000000 510 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h511 : wheelScaledTerm 100000000 511 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h512 : wheelScaledTerm 100000000 512 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 482 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 482 1 = 0 := wheelScaledBlock_step b0 h483
    have b2 : wheelScaledBlock 100000000 482 2 = 0 := wheelScaledBlock_step b1 h484
    have b3 : wheelScaledBlock 100000000 482 3 = 0 := wheelScaledBlock_step b2 h485
    have b4 : wheelScaledBlock 100000000 482 4 = 0 := wheelScaledBlock_step b3 h486
    have b5 : wheelScaledBlock 100000000 482 5 = 205761 := wheelScaledBlock_step b4 h487
    have b6 : wheelScaledBlock 100000000 482 6 = 205761 := wheelScaledBlock_step b5 h488
    have b7 : wheelScaledBlock 100000000 482 7 = 205761 := wheelScaledBlock_step b6 h489
    have b8 : wheelScaledBlock 100000000 482 8 = 205761 := wheelScaledBlock_step b7 h490
    have b9 : wheelScaledBlock 100000000 482 9 = 409842 := wheelScaledBlock_step b8 h491
    have b10 : wheelScaledBlock 100000000 482 10 = 409842 := wheelScaledBlock_step b9 h492
    have b11 : wheelScaledBlock 100000000 482 11 = 633056 := wheelScaledBlock_step b10 h493
    have b12 : wheelScaledBlock 100000000 482 12 = 633056 := wheelScaledBlock_step b11 h494
    have b13 : wheelScaledBlock 100000000 482 13 = 633056 := wheelScaledBlock_step b12 h495
    have b14 : wheelScaledBlock 100000000 482 14 = 633056 := wheelScaledBlock_step b13 h496
    have b15 : wheelScaledBlock 100000000 482 15 = 633056 := wheelScaledBlock_step b14 h497
    have b16 : wheelScaledBlock 100000000 482 16 = 633056 := wheelScaledBlock_step b15 h498
    have b17 : wheelScaledBlock 100000000 482 17 = 833859 := wheelScaledBlock_step b16 h499
    have b18 : wheelScaledBlock 100000000 482 18 = 833859 := wheelScaledBlock_step b17 h500
    have b19 : wheelScaledBlock 100000000 482 19 = 833859 := wheelScaledBlock_step b18 h501
    have b20 : wheelScaledBlock 100000000 482 20 = 833859 := wheelScaledBlock_step b19 h502
    have b21 : wheelScaledBlock 100000000 482 21 = 1033062 := wheelScaledBlock_step b20 h503
    have b22 : wheelScaledBlock 100000000 482 22 = 1033062 := wheelScaledBlock_step b21 h504
    have b23 : wheelScaledBlock 100000000 482 23 = 1033062 := wheelScaledBlock_step b22 h505
    have b24 : wheelScaledBlock 100000000 482 24 = 1033062 := wheelScaledBlock_step b23 h506
    have b25 : wheelScaledBlock 100000000 482 25 = 1033062 := wheelScaledBlock_step b24 h507
    have b26 : wheelScaledBlock 100000000 482 26 = 1033062 := wheelScaledBlock_step b25 h508
    have b27 : wheelScaledBlock 100000000 482 27 = 1229912 := wheelScaledBlock_step b26 h509
    have b28 : wheelScaledBlock 100000000 482 28 = 1229912 := wheelScaledBlock_step b27 h510
    have b29 : wheelScaledBlock 100000000 482 29 = 1229912 := wheelScaledBlock_step b28 h511
    have b30 : wheelScaledBlock 100000000 482 30 = 1229912 := wheelScaledBlock_step b29 h512
    exact b30
  ·
    have h513 : wheelScaledTerm 100000000 513 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h514 : wheelScaledTerm 100000000 514 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h515 : wheelScaledTerm 100000000 515 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h516 : wheelScaledTerm 100000000 516 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h517 : wheelScaledTerm 100000000 517 = 217391 := by
      rw [wheelScaledTerm_of_factors _ _ [11,47] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h518 : wheelScaledTerm 100000000 518 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h519 : wheelScaledTerm 100000000 519 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h520 : wheelScaledTerm 100000000 520 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h521 : wheelScaledTerm 100000000 521 = 192307 := by
      rw [wheelScaledTerm_of_factors _ _ [521] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h522 : wheelScaledTerm 100000000 522 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h523 : wheelScaledTerm 100000000 523 = 191570 := by
      rw [wheelScaledTerm_of_factors _ _ [523] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h524 : wheelScaledTerm 100000000 524 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h525 : wheelScaledTerm 100000000 525 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h526 : wheelScaledTerm 100000000 526 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h527 : wheelScaledTerm 100000000 527 = 208333 := by
      rw [wheelScaledTerm_of_factors _ _ [17,31] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h528 : wheelScaledTerm 100000000 528 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h529 : wheelScaledTerm 100000000 529 = 0 := by
      rw [wheelScaledTerm_of_factors _ _ [23,23] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h530 : wheelScaledTerm 100000000 530 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h531 : wheelScaledTerm 100000000 531 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h532 : wheelScaledTerm 100000000 532 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h533 : wheelScaledTerm 100000000 533 = 208333 := by
      rw [wheelScaledTerm_of_factors _ _ [13,41] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h534 : wheelScaledTerm 100000000 534 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h535 : wheelScaledTerm 100000000 535 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h536 : wheelScaledTerm 100000000 536 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h537 : wheelScaledTerm 100000000 537 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h538 : wheelScaledTerm 100000000 538 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h539 : wheelScaledTerm 100000000 539 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h540 : wheelScaledTerm 100000000 540 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h541 : wheelScaledTerm 100000000 541 = 185185 := by
      rw [wheelScaledTerm_of_factors _ _ [541] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h542 : wheelScaledTerm 100000000 542 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h543 : wheelScaledTerm 100000000 543 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h544 : wheelScaledTerm 100000000 544 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h545 : wheelScaledTerm 100000000 545 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h546 : wheelScaledTerm 100000000 546 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h547 : wheelScaledTerm 100000000 547 = 183150 := by
      rw [wheelScaledTerm_of_factors _ _ [547] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h548 : wheelScaledTerm 100000000 548 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h549 : wheelScaledTerm 100000000 549 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h550 : wheelScaledTerm 100000000 550 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h551 : wheelScaledTerm 100000000 551 = 198412 := by
      rw [wheelScaledTerm_of_factors _ _ [19,29] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h552 : wheelScaledTerm 100000000 552 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h553 : wheelScaledTerm 100000000 553 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h554 : wheelScaledTerm 100000000 554 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h555 : wheelScaledTerm 100000000 555 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h556 : wheelScaledTerm 100000000 556 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h557 : wheelScaledTerm 100000000 557 = 179856 := by
      rw [wheelScaledTerm_of_factors _ _ [557] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h558 : wheelScaledTerm 100000000 558 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h559 : wheelScaledTerm 100000000 559 = 198412 := by
      rw [wheelScaledTerm_of_factors _ _ [13,43] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h560 : wheelScaledTerm 100000000 560 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h561 : wheelScaledTerm 100000000 561 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h562 : wheelScaledTerm 100000000 562 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 512 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 512 1 = 0 := wheelScaledBlock_step b0 h513
    have b2 : wheelScaledBlock 100000000 512 2 = 0 := wheelScaledBlock_step b1 h514
    have b3 : wheelScaledBlock 100000000 512 3 = 0 := wheelScaledBlock_step b2 h515
    have b4 : wheelScaledBlock 100000000 512 4 = 0 := wheelScaledBlock_step b3 h516
    have b5 : wheelScaledBlock 100000000 512 5 = 217391 := wheelScaledBlock_step b4 h517
    have b6 : wheelScaledBlock 100000000 512 6 = 217391 := wheelScaledBlock_step b5 h518
    have b7 : wheelScaledBlock 100000000 512 7 = 217391 := wheelScaledBlock_step b6 h519
    have b8 : wheelScaledBlock 100000000 512 8 = 217391 := wheelScaledBlock_step b7 h520
    have b9 : wheelScaledBlock 100000000 512 9 = 409698 := wheelScaledBlock_step b8 h521
    have b10 : wheelScaledBlock 100000000 512 10 = 409698 := wheelScaledBlock_step b9 h522
    have b11 : wheelScaledBlock 100000000 512 11 = 601268 := wheelScaledBlock_step b10 h523
    have b12 : wheelScaledBlock 100000000 512 12 = 601268 := wheelScaledBlock_step b11 h524
    have b13 : wheelScaledBlock 100000000 512 13 = 601268 := wheelScaledBlock_step b12 h525
    have b14 : wheelScaledBlock 100000000 512 14 = 601268 := wheelScaledBlock_step b13 h526
    have b15 : wheelScaledBlock 100000000 512 15 = 809601 := wheelScaledBlock_step b14 h527
    have b16 : wheelScaledBlock 100000000 512 16 = 809601 := wheelScaledBlock_step b15 h528
    have b17 : wheelScaledBlock 100000000 512 17 = 809601 := wheelScaledBlock_step b16 h529
    have b18 : wheelScaledBlock 100000000 512 18 = 809601 := wheelScaledBlock_step b17 h530
    have b19 : wheelScaledBlock 100000000 512 19 = 809601 := wheelScaledBlock_step b18 h531
    have b20 : wheelScaledBlock 100000000 512 20 = 809601 := wheelScaledBlock_step b19 h532
    have b21 : wheelScaledBlock 100000000 512 21 = 1017934 := wheelScaledBlock_step b20 h533
    have b22 : wheelScaledBlock 100000000 512 22 = 1017934 := wheelScaledBlock_step b21 h534
    have b23 : wheelScaledBlock 100000000 512 23 = 1017934 := wheelScaledBlock_step b22 h535
    have b24 : wheelScaledBlock 100000000 512 24 = 1017934 := wheelScaledBlock_step b23 h536
    have b25 : wheelScaledBlock 100000000 512 25 = 1017934 := wheelScaledBlock_step b24 h537
    have b26 : wheelScaledBlock 100000000 512 26 = 1017934 := wheelScaledBlock_step b25 h538
    have b27 : wheelScaledBlock 100000000 512 27 = 1017934 := wheelScaledBlock_step b26 h539
    have b28 : wheelScaledBlock 100000000 512 28 = 1017934 := wheelScaledBlock_step b27 h540
    have b29 : wheelScaledBlock 100000000 512 29 = 1203119 := wheelScaledBlock_step b28 h541
    have b30 : wheelScaledBlock 100000000 512 30 = 1203119 := wheelScaledBlock_step b29 h542
    have b31 : wheelScaledBlock 100000000 512 31 = 1203119 := wheelScaledBlock_step b30 h543
    have b32 : wheelScaledBlock 100000000 512 32 = 1203119 := wheelScaledBlock_step b31 h544
    have b33 : wheelScaledBlock 100000000 512 33 = 1203119 := wheelScaledBlock_step b32 h545
    have b34 : wheelScaledBlock 100000000 512 34 = 1203119 := wheelScaledBlock_step b33 h546
    have b35 : wheelScaledBlock 100000000 512 35 = 1386269 := wheelScaledBlock_step b34 h547
    have b36 : wheelScaledBlock 100000000 512 36 = 1386269 := wheelScaledBlock_step b35 h548
    have b37 : wheelScaledBlock 100000000 512 37 = 1386269 := wheelScaledBlock_step b36 h549
    have b38 : wheelScaledBlock 100000000 512 38 = 1386269 := wheelScaledBlock_step b37 h550
    have b39 : wheelScaledBlock 100000000 512 39 = 1584681 := wheelScaledBlock_step b38 h551
    have b40 : wheelScaledBlock 100000000 512 40 = 1584681 := wheelScaledBlock_step b39 h552
    have b41 : wheelScaledBlock 100000000 512 41 = 1584681 := wheelScaledBlock_step b40 h553
    have b42 : wheelScaledBlock 100000000 512 42 = 1584681 := wheelScaledBlock_step b41 h554
    have b43 : wheelScaledBlock 100000000 512 43 = 1584681 := wheelScaledBlock_step b42 h555
    have b44 : wheelScaledBlock 100000000 512 44 = 1584681 := wheelScaledBlock_step b43 h556
    have b45 : wheelScaledBlock 100000000 512 45 = 1764537 := wheelScaledBlock_step b44 h557
    have b46 : wheelScaledBlock 100000000 512 46 = 1764537 := wheelScaledBlock_step b45 h558
    have b47 : wheelScaledBlock 100000000 512 47 = 1962949 := wheelScaledBlock_step b46 h559
    have b48 : wheelScaledBlock 100000000 512 48 = 1962949 := wheelScaledBlock_step b47 h560
    have b49 : wheelScaledBlock 100000000 512 49 = 1962949 := wheelScaledBlock_step b48 h561
    have b50 : wheelScaledBlock 100000000 512 50 = 1962949 := wheelScaledBlock_step b49 h562
    exact b50

end Subcubic.Wheel210.Finite
